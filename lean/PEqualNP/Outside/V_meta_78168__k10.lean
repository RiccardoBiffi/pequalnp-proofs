import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78168__k10_aux
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

private def goal : Nat := 18369900215343574760
private def dom_63 : Nat := 18446744073709551615
private def roots_63 : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
private def limbs : List Nat → Nat := List.foldr (fun w a => w + (a <<< 64)) 0
private def wordWidth : Nat := 11
private def wordMask : Nat := 2047

private def wireAtBlocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xf0f,0x5555,0xaaaa,0xff00,0xffff,0xf000f0,0xffffff,0x3030303])
    | 1 => (limbs [0xf0f0f0f,0xfff0fff,0x11111111,0x22222222,0x33003300,0x33333333,0x3333ffff,0x33ff33ff])
    | 2 => (limbs [0x44444444,0x55005500,0x55555555,0x55ff55ff,0x77777777,0xaa00aa00,0xaaaaaaaa,0xcccc0000])
    | 3 => (limbs [0xcccccccc,0xf000f000,0xf0f0f0f0,0xff000000,0xff00ff00,0xffaaffaa,0xfff0fff0,0xffff0000])
    | 4 => (limbs [0xffffaaaa,0xffffcccc,0xffffffff,0xf0000000f,0x3300000033,0xaa000000aa,0xff000000ff,0xff00ff00ff])
    | 5 => (limbs [0xffffffffff,0x50500000505,0xc0c00000c0c,0xf0f00000000,0xf0f0000ffff,0x111100001111,0x333300000000,0x333300003333])
    | 6 => (limbs [0x33330000ffff,0x333333333333,0x505000005050,0x555500000000,0x555500005555,0x55550000ffff,0x5555ffffffff,0x55ff000055ff])
    | 7 => (limbs [0x5f5f00005f5f,0x777700007777,0x888800008888,0xaa000000aa00,0xaaaa0000aaaa,0xcccc00000000,0xcccc0000cccc,0xcccccccccccc])
    | 8 => (limbs [0xeeee0000eeee,0xf0f00000f0f0,0xf0f0f0f0f0f0,0xff000000ff00,0xffaa0000ffaa,0xffcc0000ffcc,0xffff00000000,0xffff0000ff00])
    | 9 => (limbs [0xffff0000ffff,0xffff3333ffff,0xffff5555ffff,0xffffffffffff,0x5000500050005,0xc000c000c000c,0xf0000ffff0000,0xf000f00000000])
    | 10 => (limbs [0xf000f000f000f,0xf000f00ff00ff,0xfffff000fffff,0x33003300ff00ff,0x33003333333333,0x3300ff003300ff,0x33333300333333,0x33ffff00000000])
    | 11 => (limbs [0x50005000500050,0x550000ffff0000,0x55005500550055,0x55ffff0055ffff,0x5f005f005f005f,0x77007700770077,0xa000a000a000a0,0xaa00aa00000000])
    | 12 => (limbs [0xaa00aa00aa00aa,0xaa00aaaaaaaaaa,0xaaaaaa00aaaaaa,0xcc00cc00cc00cc,0xf0000000f00000,0xf000f000f000f0,0xf0f0f000f0f0f0,0xff000000000000])
    | 13 => (limbs [0xff000000ff0000,0xff000033ff0000,0xff0000ffff0000,0xff00aaffffaaaa,0xff00ff00000000,0xff00ff00ff0000,0xff00ff00ff00ff,0xff00ff0fff0fff])
    | 14 => (limbs [0xff00ff33ff33ff,0xff00ffffffffff,0xff33ff00000000,0xff55ff00000000,0xff55ff00ff55ff,0xffffff00000000,0xffffff00ffffff,0xffffffffffffff])
    | 15 => (limbs [0x101010101010101,0x202020202020202,0x303030300000000,0x3030f0f03030f0f,0x30f030f030f030f,0x333033303330333,0x505000055550000,0x505050500000000])
    | 16 => (limbs [0x505050505050505,0x5050505ffffffff,0x5ff05ff05ff05ff,0x808080808080808,0xa0a0a0a0a0a0a0a,0xaaa0aaa0aaa0aaa,0xaaa0aaaaaaaaaaa,0xaaaaaaa0aaaaaaa])
    | 17 => (limbs [0xc0c0c0c00000000,0xc0c0c0c0c0c0c0c,0xccc0ccc0ccc0ccc,0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf0c0f0c0f0c0f0c,0xf0f00000f0f0000,0xf0f0000ffff0000])
    | 18 => (limbs [0xf0f0a0a0f0f0a0a,0xf0f0c0c0f0f0c0c,0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0f0f0f0f0f0f0f,0xf0f0f0f0f0fffff,0xf0f0f0f5f5f5f5f,0xf0f0f0fffffffff])
    | 19 => (limbs [0xf0fffff00000000,0xff00ff00ff00ff0,0xfff00000fff0000,0xfff0000ffff0000,0xfff0fff0fff0fff,0xfffffff0fffffff,0x1100110011001100,0x1111000011110000])
    | 20 => (limbs [0x1111111100000000,0x1111111111111111,0x1111111133333333,0x11111111ffffffff,0x1111333311113333,0x1111555511115555,0x1133113311331133,0x1155115511551155])
    | 21 => (limbs [0x1313131300000000,0x1515000015150000,0x1515151515151515,0x1f001f001f001f00,0x1f1f1f1f00000000,0x1f1f1f1f1f1f1f1f,0x2200220022002200,0x2222222222222222])
    | 22 => (limbs [0x22222222aaaaaaaa,0x22222a2a22222a2a,0x2222aaaa2222aaaa,0x2222aaaaaaaaaaaa,0x22aa22aa22aa22aa,0x2a2a2a2a2a2a2a2a,0x3000300030003000,0x3030303000000000])
    | 23 => (limbs [0x3030303030303030,0x303030f0303030f0,0x3030f0f03030f0f0,0x30f030f030f030f0,0x3300000033000000,0x3300330033003300,0x3300ff003300ff00,0x3322332233223322])
    | 24 => (limbs [0x3333000000000000,0x3333000033330000,0x3333222233332222,0x3333303033333030,0x3333333300000000,0x3333333320202020,0x3333333322222222,0x3333333330300000])
    | 25 => (limbs [0x3333333333003300,0x3333333333330000,0x3333333333333333,0x333333333333ffff,0x3333333333ff33ff,0x33333333ffffffff,0x33333f3f00000000,0x3333777700000000])
    | 26 => (limbs [0x3333ffff00000000,0x3333ffff0000cccc,0x3333ffff3333ffff,0x333f333f00000000,0x333f333f333f333f,0x33ff000033ff0000,0x33ff22aa33ff22aa,0x33ff33ff00000000])
    | 27 => (limbs [0x33ff33ff33ff33ff,0x33ff33ffffffffff,0x33ffffff33ffffff,0x3737000037370000,0x3737373700000000,0x3f003f003f003f00,0x3f00ff003f00ff00,0x3f3f00003f3f0000])
    | 28 => (limbs [0x3f3f3f3f00000000,0x3f3f3f3f3f3f3f3f,0x3f3fffff00000000,0x4444000044440000,0x4444444400000000,0x4444444444444444,0x44444444cccccccc,0x4444cccc4444cccc])
    | 29 => (limbs [0x444c444c444c444c,0x44cc44cc44cc44cc,0x4c4c4c4c4c4c4c4c,0x4c4c4c4ccccccccc,0x4c4ccccc4c4ccccc,0x4ccc4ccc4ccc4ccc,0x5050505050505050,0x5050505070707070])
    | 30 => (limbs [0x50505050f0f0f0f0,0x50f050f050f050f0,0x50f0f0f050f0f0f0,0x5454000054540000,0x5500000055000000,0x5500550055005500,0x5500550077007700,0x55005500ff00ff00])
    | 31 => (limbs [0x5500ff005500ff00,0x5500ff00ff00ff00,0x5550555055505550,0x5555000055550000,0x55550000ffff0000,0x5555555500000000,0x5555555544444444,0x5555555555555555])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x5555555555ff55ff,0x5555555577777777,0x55555555ffffffff,0x5555777755557777,0x5555aaaa5555aaaa,0x5555ffff00000000,0x5555ffff5555ffff,0x5555ffffffffffff])
    | 1 => (limbs [0x555f555f00000000,0x55ff000055ff0000,0x55ff55ff00000000,0x55ff55ff55ff55ff,0x55ffffff00000000,0x5700570057005700,0x5757575757575757,0x5f005f005f005f00])
    | 2 => (limbs [0x5f5f00005f5f0000,0x5f5f0a0a5f5f0a0a,0x5f5f5f5f00000000,0x5f5f5f5f5f5f5f5f,0x5fff00005fff0000,0x5fff5fff00000000,0x5fff5fff5fff5fff,0x7070707070707070])
    | 3 => (limbs [0x7070f0f07070f0f0,0x70f070f070f070f0,0x7700770077007700,0x7777000077770000,0x7777222277772222,0x7777333355550000,0x7777777700000000,0x7777777777777777])
    | 4 => (limbs [0x7777ffff00000000,0x7777ffff7777ffff,0x77ff77ff77ff77ff,0x7f7f7f7f00000000,0x8000800080008000,0x8080808080808080,0x8800000088000000,0x8800880088008800])
    | 5 => (limbs [0x8880888088808880,0x8888000000000000,0x8888000088880000,0x8888880088888800,0x8888888800000000,0x8888888888880000,0x8888888888888888,0x88888888ffffffff])
    | 6 => (limbs [0x8888aaaa8888aaaa,0x8888cccc8888cccc,0x88ff88ff88ff88ff,0x8a8a8a8a8a8a8a8a,0x8f8f8f8f8f8f8f8f,0xa000a00000000000,0xa000a000a000a000,0xa0a0000000000000])
    | 7 => (limbs [0xa0a0a000a0a0a000,0xa0a0a0a000000000,0xa0a0a0a080808080,0xa0a0a0a0a000a000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0ffffffff,0xa0a0aaaaa0a0aaaa,0xa0aaa0aaa0aaa0aa])
    | 8 => (limbs [0xa0f0a0f0a0f0a0f0,0xa8a0a8a0a8a0a8a0,0xa8a80000a8a80000,0xa8a88888a8a88888,0xa8a8a0a0a8a8a0a0,0xa8a8a8a8a0a0a0a0,0xa8a8a8a8a8a8a8a8,0xaa000000aa000000])
    | 9 => (limbs [0xaa008800aa008800,0xaa00aa0000000000,0xaa00aa0088008800,0xaa00aa00aa00aa00,0xaa00ffffaa00ffff,0xaa22aa22aa22aa22,0xaa22aaaaaa22aaaa,0xaa2aaa2aaa2aaa2a])
    | 10 => (limbs [0xaa88aa88aa88aa88,0xaaa00000aaa00000,0xaaa0aa00aaa0aa00,0xaaa0aaa000000000,0xaaa0aaa0aa00aa00,0xaaa0aaa0aaa0aaa0,0xaaaa000000000000,0xaaaa000088880000])
    | 11 => (limbs [0xaaaa0000aaaa0000,0xaaaa0000aaaaaaaa,0xaaaa0000ffff0000,0xaaaa0000ffffffff,0xaaaa2222aaaa2222,0xaaaa8800aaaa8800,0xaaaa888888888888,0xaaaa8888aaaa0000])
    | 12 => (limbs [0xaaaa8888aaaa8888,0xaaaaa000aaaaa000,0xaaaaa0a0aaaa0000,0xaaaaa0a0aaaaa0a0,0xaaaaaaa0aaaaaaa0,0xaaaaaaaa00000000,0xaaaaaaaa0000aaaa,0xaaaaaaaa22222222])
    | 13 => (limbs [0xaaaaaaaa2222aaaa,0xaaaaaaaa88888888,0xaaaaaaaaa000a000,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaaaa8aaa8,0xaaaaaaaaaaaa8888])
    | 14 => (limbs [0xaaaaaaaaaaffaaff,0xaaaaaaaaeeeeaaaa,0xaaaaaaaaeeeeeeee,0xaaaaaaaaffaaffaa,0xaaaaaaaaffffffff,0xaaaaaaffaaaaaaff,0xaaaaafafaaaaafaf,0xaaaabbbb00000000])
    | 15 => (limbs [0xaaaabbbbaaaabbbb,0xaaaaeaeaaaaaeaea,0xaaaaffaa00000000,0xaaaaffff00000000,0xaaaaffff0000ffff,0xaaaaffff8888cccc,0xaaaaffffaaaaaaaa,0xaaaaffffaaaaffff])
    | 16 => (limbs [0xaaafaaafaaafaaaf,0xaaeeaaeeaaeeaaee,0xaafaaafaaafaaafa,0xaaff00ffaaff00ff,0xaaffaaff00000000,0xaaffaaffaaaaaaaa,0xaeaeaeaeaeaeaeae,0xaf0faf0faf0faf0f])
    | 17 => (limbs [0xafaf0000afaf0000,0xafafaaaaffffaaaa,0xafafafafafafafaf,0xafafffff00000000,0xafafffffafafffff,0xafffafffafffafff,0xb0f0b0f0b0f0b0f0,0xbb00bb00bb00bb00])
    | 18 => (limbs [0xbb00ff00bb00ff00,0xbb33bb33bb33bb33,0xbbaabbaabbaabbaa,0xbbbb333300000000,0xbbbbbbbb00000000,0xbbbbbbbb33333333,0xbbbbbbbbaaaaaaaa,0xbbbbbbbbbbbbbbbb])
    | 19 => (limbs [0xbbbbffff00000000,0xbfbf0000bfbf0000,0xbfbfaaaabfbfaaaa,0xbfbfbfbf00000000,0xc000c00000000000,0xc000c000c000c000,0xc0c00000c0c00000,0xc0c0c0c000000000])
    | 20 => (limbs [0xc0c0c0c0c0c0c0c0,0xc0c0c0c0f0f0f0f0,0xc0c0c0c0ffffffff,0xc0ffc0ffc0ffc0ff,0xc4c4c4c4c4c4c4c4,0xc800c800c800c800,0xc888c888c888c888,0xc8c80000c8c80000])
    | 21 => (limbs [0xc8c8c8c8c8c8c8c8,0xcc000000cc000000,0xcc00cc0000000000,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xcc00cccccc00cccc,0xcc00ff00cc00ff00,0xcc00ffffcc00ffff])
    | 22 => (limbs [0xcc80cc80cc80cc80,0xcc888888cc888888,0xcc88cc8800000000,0xcc88cc88cc00cc00,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xccc8ccc8ccc8ccc8,0xcccc000000000000])
    | 23 => (limbs [0xcccc000088880000,0xcccc0000cc000000,0xcccc0000cccc0000,0xcccc0000ffff0000,0xcccc00cccccc00cc,0xcccc4c4ccccc4c4c,0xcccc8080cccc8080,0xcccc8800cccc8800])
    | 24 => (limbs [0xcccc888800000000,0xcccc8888cccc0000,0xcccc8888cccc8888,0xccccc0c000000000,0xccccc0c0cccc0000,0xccccc0c0ccccc0c0,0xcccccc00cc00cc00,0xcccccc00cccccc00])
    | 25 => (limbs [0xcccccc88cccccc88,0xccccccc0ccccccc0,0xcccccccc00000000,0xcccccccc00cc00cc,0xcccccccc44444444,0xcccccccc44cc44cc,0xcccccccc88888888,0xcccccccccc00cc00])
    | 26 => (limbs [0xcccccccccc88cc88,0xcccccccccccc0000,0xcccccccccccccc00,0xccccccccccccffff,0xccccccccdddddddd,0xcccccccceeeeeeee,0xccccccccfcfcfcfc,0xccccccccffccffcc])
    | 27 => (limbs [0xccccccccffffffff,0xccccddddccccdddd,0xcccceecccccceecc,0xcccceeeecccceeee,0xccccffffcccccccc,0xccccffffccccffff,0xccccffffffffffff,0xccecccecccecccec])
    | 28 => (limbs [0xccff00ffccff00ff,0xccffccffccffccff,0xccffffff00000000,0xcdcdcdcdcdcdcdcd,0xcececececccccccc,0xcfcf0f0fcfcf0f0f,0xcfcfcfcfcccccccc,0xcfcfcfcfcfcfcfcf])
    | 29 => (limbs [0xcfcfffffcfcfffff,0xd5d5c0c0d5d5c0c0,0xdd550000dd550000,0xdd55dd55dd55dd55,0xddcc0000ddcc0000,0xdddd0000dddd0000,0xdddd5555dddd5555,0xdddd8888dddd8888])
    | 30 => (limbs [0xddddccccddddcccc,0xdddddddd00000000,0xdddddddd55555555,0xddddddddcccccccc,0xdddddddddddddddd,0xddddddddffffffff,0xddddffffddddffff,0xdfdfdfdfdfdfdfdf])
    | 31 => (limbs [0xe000e000e000e000,0xe0a0e0a0e0a0e0a0,0xe0c0e0c0e0c0e0c0,0xe0e0c0c0e0e0c0c0,0xe0e0e0e000000000,0xe0e0e0e0c0c0c0c0,0xe0e0e0e0e0e0e0e0,0xeaaaaaaaeaaaaaaa])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xeaaaeaaaaaaaaaaa,0xeaaaeaaaeaaaeaaa,0xeaeaaaaaeaeaaaaa,0xeaeaeaeaaaaaaaaa,0xeaeaeaeaeaeaeaea,0xeca0eca0eca0eca0,0xeccceccceccceccc,0xececcccccccccccc])
    | 1 => (limbs [0xececccccececcccc,0xecececec00000000,0xececececa0a0a0a0,0xececececcccccccc,0xecececececececec,0xee00ee00cc00cc00,0xee00ee00ee00ee00,0xeeaa0000eeaa0000])
    | 2 => (limbs [0xeeaaaaaaeeaaaaaa,0xeeaaeaaaeeaaeaaa,0xeeaaeeaa00000000,0xeeaaeeaaaaaaaaaa,0xeeaaeeaaeeaaeeaa,0xeecc0000eecc0000,0xeeccaa00eeccaa00,0xeecccccceecccccc])
    | 3 => (limbs [0xeecceccceecceccc,0xeecceecccccccccc,0xeecceecceecccccc,0xeecceecceecceecc,0xeee0eee0eee0eee0,0xeeeaaaaaeeeaaaaa,0xeeeaeeaaeeeaeeaa,0xeeeaeeeaaaaaaaaa])
    | 4 => (limbs [0xeeeaeeeaeeeaeeea,0xeeecececeeececec,0xeeeceeeceeeceeec,0xeeee000000000000,0xeeee0000aaaa0000,0xeeee0000cccc0000,0xeeee0000eeee0000,0xeeeeaaaa00000000])
    | 5 => (limbs [0xeeeeaaaaaaaaaaaa,0xeeeeaaaacccc0000,0xeeeeaaaaeeeeaaaa,0xeeeeaaaaffffaaaa,0xeeeeccccaaaa0000,0xeeeecccccccccccc,0xeeeecccceeeecccc,0xeeeeeaeaeeeeaaaa])
    | 6 => (limbs [0xeeeeeaeaeeeeeaea,0xeeeeececeeeeecec,0xeeeeeeaaaaaaaaaa,0xeeeeeeaaeeaaeeaa,0xeeeeeeaaeeeeeeaa,0xeeeeeecccccccccc,0xeeeeeeeaeeeeeeea,0xeeeeeeee00000000])
    | 7 => (limbs [0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccccccc,0xeeeeeeeee0e0e0e0,0xeeeeeeeeeaeaeaea,0xeeeeeeeeeccceccc,0xeeeeeeeeecececec,0xeeeeeeeeeecccccc,0xeeeeeeeeeecceecc])
    | 8 => (limbs [0xeeeeeeeeeeeceeec,0xeeeeeeeeeeee0000,0xeeeeeeeeeeeeaaaa,0xeeeeeeeeeeeeeeee,0xeeeeeeeeffffffff,0xeeeeffff00000000,0xeeeeffffeeeeffff,0xeeffeeffeeffeeff])
    | 9 => (limbs [0xf000000000000000,0xf0000000f0000000,0xf000a000f000a000,0xf000f00000000000,0xf000f000a000a000,0xf000f000c000c000,0xf000f000f0000000,0xf000f000f000f000])
    | 10 => (limbs [0xf000f0f0f0f0f0f0,0xf000ff00f000ff00,0xf000fffff000ffff,0xf00ff00ff00ff00f,0xf080f080f080f080,0xf0a0f0a000000000,0xf0a0f0a0f0a0f0a0,0xf0c0f000f0c0f000])
    | 11 => (limbs [0xf0c0f0c000000000,0xf0c0f0c0f0c0f0c0,0xf0e0f0e0f0e0f0e0,0xf0f00000f0f00000,0xf0f00000ffffffff,0xf0f030f0f0f030f0,0xf0f07070f0f07070,0xf0f08080f0f08080])
    | 12 => (limbs [0xf0f0a000f0f0a000,0xf0f0a0a000000000,0xf0f0a0a0f0f00000,0xf0f0a0a0f0f0a0a0,0xf0f0c000f0f0c000,0xf0f0c0c0c0c0c0c0,0xf0f0c0c0f0f00000,0xf0f0c0c0f0f0c0c0])
    | 13 => (limbs [0xf0f0f000f000f000,0xf0f0f000f0f00000,0xf0f0f0c0f0f0f0c0,0xf0f0f0f000000000,0xf0f0f0f030303030,0xf0f0f0f03030f0f0,0xf0f0f0f050505050,0xf0f0f0f0a0a0a0a0])
    | 14 => (limbs [0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f0e0f0e0,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f000f0,0xf0f0f0f0f0f0a0a0,0xf0f0f0f0f0f0c0c0,0xf0f0f0f0f0f0e0e0,0xf0f0f0f0f0f0fff0])
    | 15 => (limbs [0xf0f0f0f0f3f3f3f3,0xf0f0f0f0f8f8f8f8,0xf0f0f0f0fafafafa,0xf0f0f0f0fcf0fcf0,0xf0f0f0f0ffffffff,0xf0f0fafaf0f0f0f0,0xf0f0fafaf0f0fafa,0xf0f0fff0f0f0fff0])
    | 16 => (limbs [0xf0f0ffff00000000,0xf0f0ffffffffffff,0xf0f1f0f1f0f1f0f1,0xf0f50000f0f50000,0xf0faf0faf0faf0fa,0xf0ff0000f0ff0000,0xf0ff0000ffff0000,0xf0fff0ff00000000])
    | 17 => (limbs [0xf0fff0ff00ff00ff,0xf0fff0fff0fff0ff,0xf0fffffff0ffffff,0xf1f1f1f1f1f1f1f1,0xf2f2f2f2f0f0f0f0,0xf300f300f300f300,0xf300ff00f300ff00,0xf333f333f333f333])
    | 18 => (limbs [0xf3f3333300000000,0xf3f33333f0f00000,0xf3f33333f3f33333,0xf3f3f3f300000000,0xf3f3f3f3ffffffff,0xf3f3ffff00000000,0xf3ff0000f3ff0000,0xf4f4f4f4f4f4f4f4])
    | 19 => (limbs [0xf5550000f5550000,0xf5f50000f5f50000,0xf5f5f0f0f5f5f0f0,0xf5f5f5f5f0f0f0f0,0xf5f5f5f5f5f5f5f5,0xf5f5f5f5ffffffff,0xf700f700f700f700,0xf7f7f7f700000000])
    | 20 => (limbs [0xf800f800f800f800,0xf888f888f888f888,0xf8f0f0f0f8f0f0f0,0xf8f0f8f0f8f0f8f0,0xf8f88888f8f88888,0xf8f8f0f0f0f0f0f0,0xf8f8f0f0f8f8f0f0,0xf8f8f8f0f8f8f8f0])
    | 21 => (limbs [0xf8f8f8f8f0f0f0f0,0xf8f8f8f8f8f8f0f0,0xf8f8f8f8f8f8f8f8,0xfa00fa0000000000,0xfa00fa00aa00aa00,0xfa00fa00fa00fa00,0xfa00ff00fa00ff00,0xfaa0faa0faa0faa0])
    | 22 => (limbs [0xfaaa0000faaa0000,0xfaaaaaaafaaaaaaa,0xfaaafaaa00000000,0xfaaafaaaaaaaaaaa,0xfaaafaaac888c888,0xfaaafaaaeaaaeaaa,0xfaaafaaaf000f000,0xfaaafaaafaaaaaaa])
    | 23 => (limbs [0xfaaafaaafaaafaaa,0xfaf0f0f0f0f0f0f0,0xfaf0f0f0faf0f0f0,0xfaf0faf0f0f0f0f0,0xfaf0faf0faf0f0f0,0xfaf0faf0faf0faf0,0xfaf8faf8faf8faf8,0xfafa000000000000])
    | 24 => (limbs [0xfafa0000fafa0000,0xfafaaaaa00000000,0xfafaaaaaf0f00000,0xfafac8c8fafac8c8,0xfafaeaeafafaeaea,0xfafaf0f0f0f0f0f0,0xfafaf0f0f8f8f0f0,0xfafaf0f0faf0f0f0])
    | 25 => (limbs [0xfafaf0f0fafaf0f0,0xfafaf8f8f0f0f0f0,0xfafaf8f8fafaf8f8,0xfafafaaafafafaaa,0xfafafaf0fafafaf0,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfafafafac8c8c8c8])
    | 26 => (limbs [0xfafafafaeaeaeaea,0xfafafafaf0f0f0f0,0xfafafafaf8f8f0f0,0xfafafafaf8f8f8f8,0xfafafafafa000000,0xfafafafafaf0faf0,0xfafafafafafafafa,0xfafafafaffffffff])
    | 27 => (limbs [0xfaff0000faff0000,0xfc00f000fc00f000,0xfc00fc00cc00cc00,0xfc00fc00f000f000,0xfc00fc00fc00fc00,0xfca8fca8fca8fca8,0xfccc0000fccc0000,0xfccccccccccccccc])
    | 28 => (limbs [0xfcccccccfccccccc,0xfcccfccccccccccc,0xfcccfccceccceccc,0xfcccfcccf000f000,0xfcccfcccfcccfccc,0xfcecccccfceccccc,0xfcecfceccccccccc,0xfcf00000fcf00000])
    | 29 => (limbs [0xfcf0f0f0fcf0f0f0,0xfcf0fcf000000000,0xfcf0fcf0f0f0f0f0,0xfcf0fcf0fcf0fcf0,0xfcf8fcf8fcf0fcf0,0xfcf8fcf8fcf8fcf8,0xfcfc0000fccc0000,0xfcfc0000fcfc0000])
    | 30 => (limbs [0xfcfc8888fcfc8888,0xfcfcccccfcfccccc,0xfcfcf0f0f0f0f0f0,0xfcfcf0f0fcfc0000,0xfcfcf0f0fcfcf0f0,0xfcfcf8f8f0f0f0f0,0xfcfcf8f8f8f8f8f8,0xfcfcf8f8fcfcf8f8])
    | 31 => (limbs [0xfcfcfcccfcfcfccc,0xfcfcfcf0fcf0fcf0,0xfcfcfcf0fcfcfcf0,0xfcfcfcfc00000000,0xfcfcfcfccccccccc,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcfcf0f0,0xfcfcfcfcfcfcfcfc])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xfcfffcffcccccccc,0xfcfffcfffcfffcff,0xfdfd0000fdfd0000,0xfe00fe00fe00fe00,0xfeaafeaa00000000,0xfeaafeaaeeaaeeaa,0xfeaafeaafeaafeaa,0xfeccfecccccccccc])
    | 1 => (limbs [0xfeccfecceecceecc,0xfeccfeccfeccfecc,0xfee0fee0fee0fee0,0xfeeeaaaafeeeaaaa,0xfeeefeee00000000,0xfeeefeeecccccccc,0xfeeefeeefeeefeee,0xfef0faf0fef0faf0])
    | 2 => (limbs [0xfef0fef0f0f0f0f0,0xfef0fef0fcf0fcf0,0xfef0fef0fef0fef0,0xfefafefacc00cc00,0xfefafefaf0f0f0f0,0xfefcfefcfefcfefc,0xfefe0000fefe0000,0xfefeaaaafcfc0000])
    | 3 => (limbs [0xfefef0f0f0f0f0f0,0xfefef0f0fcfcf0f0,0xfefefafa00000000,0xfefefafaf0f0f0f0,0xfefefafafcfc0000,0xfefefafafefefafa,0xfefefcfcfefefcfc,0xfefefefe00000000])
    | 4 => (limbs [0xfefefefecccccccc,0xfefefefef0f0f0f0,0xfefefefefcfcfcfc,0xfefefefefefefefe,0xff00000000000000,0xff000000ff000000,0xff000f00ff000f00,0xff005f00ff005f00])
    | 5 => (limbs [0xff00aa0000000000,0xff00aa00ff000000,0xff00aa00ff00aa00,0xff00cc0000000000,0xff00cc00ff00cc00,0xff00f00000000000,0xff00f000ff00f000,0xff00fa00ff00fa00])
    | 6 => (limbs [0xff00fe00ff00fe00,0xff00ff0000000000,0xff00ff000000ff00,0xff00ff00aa00aa00,0xff00ff00cc00cc00,0xff00ff00ee00ee00,0xff00ff00f0000000,0xff00ff00f000f000])
    | 7 => (limbs [0xff00ff00fc00fc00,0xff00ff00ff000000,0xff00ff00ff00aa00,0xff00ff00ff00ee00,0xff00ff00ff00f000,0xff00ff00ff00ffff,0xff00ff00ff0fff0f,0xff00ff00ff55ff55])
    | 8 => (limbs [0xff00ff00ffa0ffa0,0xff00ff00ffffffff,0xff00ff55ff00ff55,0xff00ffffff00ff00,0xff00ffffff00ffff,0xff03ff03ff00ff00,0xff03ff03ff03ff03,0xff08ff08ff08ff08])
    | 9 => (limbs [0xff0aff0aff00ff00,0xff0c0000ff0c0000,0xff0f0000ff0f0000,0xff0fff00ff00ff00,0xff0fff0f00000000,0xff0fff0fcc0ccc0c,0xff0fff0fff00ff00,0xff0fff0fff0fff0f])
    | 10 => (limbs [0xff22ff2200000000,0xff22ff22ff00ff00,0xff30ff30ff30ff30,0xff330000ff330000,0xff33ff3300000000,0xff33ff3333333333,0xff33ff33cc00cc00,0xff33ff33ff00ff00])
    | 11 => (limbs [0xff33ff33ff33ff33,0xff3fff3f00000000,0xff3fff3fff3fff3f,0xff40ff40ff40ff40,0xff44ff00ff44ff00,0xff550000ff550000,0xff55ff00ff55ff00,0xff55ff55ff55ff55])
    | 12 => (limbs [0xff77ff77ff77ff77,0xff80ff80ff80ff80,0xff880000ff880000,0xff88ff00ff88ff00,0xff88ff8800000000,0xff88ff88ff00ff00,0xff88ff88ff88ff88,0xffa0a0a0ffa0a0a0])
    | 13 => (limbs [0xffa0ff00ffa0ff00,0xffa0ffa000000000,0xffa0ffa0ff00ff00,0xffa0ffa0ffa0ffa0,0xffa8ff00ffa8ff00,0xffa8ff88ffa8ff88,0xffa8ffa8ff88ff88,0xffa8ffa8ffa0ffa0])
    | 14 => (limbs [0xffa8ffa8ffa8ffa8,0xffaa000000000000,0xffaa0000ff000000,0xffaa0000ffaa0000,0xffaaaaaaaaaaaaaa,0xffaaaaaaffaaaaaa,0xffaaff0000000000,0xffaaff00ff00ff00])
    | 15 => (limbs [0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaaa00aa00,0xffaaffaaaaaaaaaa,0xffaaffaacc88cc88,0xffaaffaaeeaaeeaa,0xffaaffaaff00ff00,0xffaaffaaff88ff88])
    | 16 => (limbs [0xffaaffaaffa0ff00,0xffaaffaaffa0ffa0,0xffaaffaaffa8ffa8,0xffaaffaaffaa0000,0xffaaffaaffaaaaaa,0xffaaffaaffaaffaa,0xffc0c0c0ffc0c0c0,0xffc0ff00ffc0ff00])
    | 17 => (limbs [0xffc0ff80ffc0ff80,0xffc0ffc0ff00ff00,0xffc0ffc0ff80ff80,0xffc0ffc0ffc0ffc0,0xffc8ff00ffc8ff00,0xffc8ffc8ff00ff00,0xffc8ffc8ffc0ffc0,0xffc8ffc8ffc8ffc8])
    | 18 => (limbs [0xffcc0000ffcc0000,0xffcc0000ffff0000,0xffcca080ffcca080,0xffccaa00ffccaa00,0xffccaa88ffcc0000,0xffccaa88ffccaa88,0xffccc0c0ffccc0c0,0xffcccc00ffcccc00])
    | 19 => (limbs [0xffcccccc00000000,0xffccccccff000000,0xffccccccffcccccc,0xffccf0c0ffccf0c0,0xffccff0000000000,0xffccff00ff00ff00,0xffccff00ffc0ff00,0xffccff00ffccff00])
    | 20 => (limbs [0xffccff80ffccff80,0xffccff88ffccff00,0xffccff88ffccff88,0xffccffc0ffccffc0,0xffccffc8ffccffc8,0xffccffcc00000000,0xffccffcccccccccc,0xffccffccf0c0f0c0])
    | 21 => (limbs [0xffccffccff00ff00,0xffccffccffccffcc,0xffccffccffffffff,0xffcf0000ffcf0000,0xffddffddffddffdd,0xffe0ffe0ffa0ffa0,0xffe0ffe0ffe0ffe0,0xffeaffea00000000])
    | 22 => (limbs [0xffeaffeaff00ff00,0xffeaffeaffc0ffc0,0xffec0000ffec0000,0xffecffecffecffec,0xffee0000ffee0000,0xffeeaaaaffeeaaaa,0xffeeccccffeecccc,0xffeeffaaffccff00])
    | 23 => (limbs [0xffeeffee00000000,0xffeeffeecccccccc,0xffeeffeeeeeeeeee,0xffeeffeeffccffcc,0xffeeffeeffeeffee,0xfff0000000000000,0xfff00000ff000000,0xfff00000fff00000])
    | 24 => (limbs [0xfff0aaa0fff0aaa0,0xfff0f0f0fff0f0f0,0xfff0ff00f0f00000,0xfff0ff00ff00ff00,0xfff0ff00fff0ff00,0xfff0fff000000000,0xfff0fff0aaa0aaa0,0xfff0fff0ccc0ccc0])
    | 25 => (limbs [0xfff0fff0f0f0f0f0,0xfff0fff0faf0faf0,0xfff0fff0fcf0fcf0,0xfff0fff0ff00ff00,0xfff0fff0fff00000,0xfff0fff0fff0ff00,0xfff0fff0fff0fff0,0xfff0fff0ffffffff])
    | 26 => (limbs [0xfff50000fff50000,0xfff5fff5fff5fff5,0xfff8fff8fff8fff8,0xfffafafa00000000,0xfffafafaff000000,0xfffafff0fffafff0,0xfffafffa00000000,0xfffafffaaaaaaaaa])
    | 27 => (limbs [0xfffafffaf0f0f0f0,0xfffafffafafafafa,0xfffafffaff00ff00,0xfffafffafff0fff0,0xfffafffafffafffa,0xfffc0000fffc0000,0xfffcaaa8fffcaaa8,0xfffcff00fffcff00])
    | 28 => (limbs [0xfffcfff0fffcfff0,0xfffcfffc00000000,0xfffcfffccccccccc,0xfffcfffcfcfcfcfc,0xfffcfffcff00ff00,0xfffcfffcfffcfffc,0xfffe0000fffe0000,0xfffeffaafcfc0000])
    | 29 => (limbs [0xfffefffecccccccc,0xfffefffefffefffe,0xffff000000000000,0xffff000000ff0000,0xffff000055550000,0xffff000077770000,0xffff000088880000,0xffff0000a0a00000])
    | 30 => (limbs [0xffff0000aaaa0000,0xffff0000cccc0000,0xffff0000dddd0000,0xffff0000f0000000,0xffff0000f0f00000,0xffff0000f5f50000,0xffff0000fccc0000,0xffff0000fcfc0000])
    | 31 => (limbs [0xffff0000ff000000,0xffff0000ffcc0000,0xffff0000ffee0000,0xffff0000fff00000,0xffff0000fffc0000,0xffff0000ffff0303,0xffff0000ffff0a0a,0xffff0000ffff0f00])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0xffff0000ffff0f0f,0xffff0000ffff2222,0xffff0000ffff5555,0xffff0000ffffa0a0,0xffff0000ffffaaaa,0xffff0000ffffc0c0,0xffff0000fffff0f0,0xffff0000ffffffff])
    | 1 => (limbs [0xffff0003ffff0003,0xffff000fffff000f,0xffff0030ffff0030,0xffff00aaffff00aa,0xffff00ccffff00cc,0xffff00f0ffff00f0,0xffff00faffff00fa,0xffff00ff00ff00ff])
    | 2 => (limbs [0xffff00ffffff00ff,0xffff0101ffff0101,0xffff0202ffff0202,0xffff0303ffff0000,0xffff0303ffff0303,0xffff0333ffff0333,0xffff0a0affff0000,0xffff0a0affff0a0a])
    | 3 => (limbs [0xffff0f00ffff0f00,0xffff0f0fffff0f0f,0xffff0f0fffffffff,0xffff0fffffff0fff,0xffff1111ffff0000,0xffff2222ffff2222,0xffff22aaffff22aa,0xffff3300ffff0000])
    | 4 => (limbs [0xffff333300000000,0xffff333333333333,0xffff3333ffcc0000,0xffff3333ffff0000,0xffff3333ffff2222,0xffff3333ffff3333,0xffff33ff00000000,0xffff3f3fffff3f3f])
    | 5 => (limbs [0xffff4400ffff4400,0xffff555500000000,0xffff5555ffff5555,0xffff55ff00000000,0xffff8080ffff0000,0xffff8080ffff8080,0xffff8800ffff8800,0xffff8880ffff8880])
    | 6 => (limbs [0xffff888800000000,0xffff888888888888,0xffff8888ffff0000,0xffff8888ffff8888,0xffff8888ffffaaaa,0xffffa000ffff0000,0xffffa000ffffa000,0xffffa080ffffa080])
    | 7 => (limbs [0xffffa0a0ffff0000,0xffffa0a0ffffa0a0,0xffffa888ffffa888,0xffffa8a8ffffa8a8,0xffffaa0000000000,0xffffaa00ffff0000,0xffffaa00ffff8800,0xffffaa00ffffaa00])
    | 8 => (limbs [0xffffaa00ffffaaaa,0xffffaa0affffaa0a,0xffffaa22ffffaa22,0xffffaa80ffffaa80,0xffffaa88ffffaa88,0xffffaaa0ffff0000,0xffffaaa0ffffaa00,0xffffaaa0ffffaaa0])
    | 9 => (limbs [0xffffaaa8ffffaaa8,0xffffaaaa00000000,0xffffaaaa55550000,0xffffaaaaaaaaaaaa,0xffffaaaacccc8888,0xffffaaaaeeeeaaaa,0xffffaaaaf0f0a0a0,0xffffaaaafcfca8a8])
    | 10 => (limbs [0xffffaaaafefeaaaa,0xffffaaaaffccaa88,0xffffaaaaffeeaaaa,0xffffaaaaffff0000,0xffffaaaaffff2222,0xffffaaaaffff8080,0xffffaaaaffff8800,0xffffaaaaffff8888])
    | 11 => (limbs [0xffffaaaaffffa000,0xffffaaaaffffa0a0,0xffffaaaaffffaa00,0xffffaaaaffffaa88,0xffffaaaaffffaaa0,0xffffaaaaffffaaaa,0xffffaaaaffffffff,0xffffaabbffffaabb])
    | 12 => (limbs [0xffffaaffffffaaff,0xffffbbbb00000000,0xffffbbbbffff0000,0xffffbbbbffffaaaa,0xffffbbbbffffbbbb,0xffffc000ffff0000,0xffffc000ffffc000,0xffffc0c000000000])
    | 13 => (limbs [0xffffc0c0ffff0000,0xffffc0c0ffff8080,0xffffc0c0ffffc0c0,0xffffc888ffffc888,0xffffc8c0ffffc8c0,0xffffc8c8ffff0000,0xffffc8c8ffff8888,0xffffc8c8ffffc0c0])
    | 14 => (limbs [0xffffcc00cc00cc00,0xffffcc00ffff0000,0xffffcc00ffffcc00,0xffffcc88ffff0000,0xffffcc88ffffcc00,0xffffcc88ffffcc88,0xffffccc0ffff0000,0xffffccc0ffffccc0])
    | 15 => (limbs [0xffffccc8ffffccc8,0xffffcccc00000000,0xffffccccaaaa8888,0xffffcccccccccccc,0xffffcccceeeecccc,0xffffccccfcfccccc,0xffffccccffff0000,0xffffccccffff8888])
    | 16 => (limbs [0xffffccccffffcccc,0xffffddddffffdddd,0xffffe000ffffe000,0xffffe0c0ffffe0c0,0xffffe0e0ffffa0a0,0xffffe0e0ffffe0e0,0xffffeaaaffffeaaa,0xffffeaeaffffaaaa])
    | 17 => (limbs [0xffffeaeaffffeaea,0xffffec00ffffec00,0xffffeca0ffffeca0,0xffffececffffecec,0xffffee00ffff0000,0xffffee00ffffcc00,0xffffee00ffffee00,0xffffeeaaffffeeaa])
    | 18 => (limbs [0xffffeeccffffeecc,0xffffeeeaffffeeea,0xffffeeee00000000,0xffffeeeeeeeeeeee,0xffffeeeeffff0000,0xffffeeeeffffaaaa,0xffffeeeeffffeeee,0xfffff000f000f000])
    | 19 => (limbs [0xfffff000ffff0000,0xfffff000ffffc000,0xfffff000fffff000,0xfffff0a0ffff0000,0xfffff0c0ffffc0c0,0xfffff0c0fffff0c0,0xfffff0f000000000,0xfffff0f0aaaaa0a0])
    | 20 => (limbs [0xfffff0f0f0f0f0f0,0xfffff0f0fafaf0f0,0xfffff0f0ff00f000,0xfffff0f0fff0f0f0,0xfffff0f0ffff0000,0xfffff0f0ffff8080,0xfffff0f0ffffa000,0xfffff0f0ffffa0a0])
    | 21 => (limbs [0xfffff0f0ffffc000,0xfffff0f0ffffc0c0,0xfffff0f0fffff0f0,0xfffff3f3ffff0000,0xfffff5f5fffff5f5,0xfffff8f8ffff0000,0xfffff8f8ffff8888,0xfffff8f8fffff8f8])
    | 22 => (limbs [0xfffffaaa00000000,0xfffffaaaffff0000,0xfffffaaaffffaaaa,0xfffffaaafffffaaa,0xfffffafa00000000,0xfffffafaf0f0f0f0,0xfffffafaffff0000,0xfffffafaffffa0a0])
    | 23 => (limbs [0xfffffafaffffaaaa,0xfffffafaffffeaea,0xfffffafafffff0f0,0xfffffafafffffafa,0xfffffcf0ffff0000,0xfffffcf0ffffcc00,0xfffffcfc00000000,0xfffffefe00000000])
    | 24 => (limbs [0xfffffefefffffefe,0xffffff0000000000,0xffffff00ff00ff00,0xffffff00ffff0000,0xffffff00ffff0f00,0xffffff00ffffaa00,0xffffff00ffffc000,0xffffff00ffffcc00])
    | 25 => (limbs [0xffffff00ffffee00,0xffffff00fffff000,0xffffff00ffffff00,0xffffff00ffffffff,0xffffff0f00000000,0xffffff0fffffff0f,0xffffff33ffff0000,0xffffffa0ffff0000])
    | 26 => (limbs [0xffffffa0ffffa0a0,0xffffffa0ffffffa0,0xffffffaa00000000,0xffffffaacccccc88,0xffffffaaffff0000,0xffffffaaffffaaaa,0xffffffaaffffcc88,0xffffffaaffffff00])
    | 27 => (limbs [0xffffffaaffffffaa,0xffffffcccccccccc,0xffffffccffccffcc,0xffffffccffffcccc,0xfffffff0fff0fff0,0xfffffff0ffff0000,0xfffffff0ffffaaa0,0xfffffff0fffff0f0])
    | 28 => (limbs [0xfffffff0fffffff0,0xfffffffa00000000,0xfffffffaffff0000,0xfffffffcfffffffc,0xffffffff00000055,0xffffffff00004444,0xffffffff00005555,0xffffffff00008888])
    | 29 => (limbs [0xffffffff0000aaaa,0xffffffff0000cccc,0xffffffff0000ffff,0xffffffff000c000c,0xffffffff00880088,0xffffffff00a000a0,0xffffffff00cc00cc,0xffffffff00f000f0])
    | 30 => (limbs [0xffffffff00ff0000,0xffffffff00ff00ff,0xffffffff03000300,0xffffffff03030303,0xffffffff05050505,0xffffffff0c000c00,0xffffffff0c0c0c0c,0xffffffff0c0ccccc])
    | 31 => (limbs [0xffffffff0ccc0ccc,0xffffffff0f000000,0xffffffff0f000f00,0xffffffff0f0f0f0f,0xffffffff11110000,0xffffffff11111111,0xffffffff22222222,0xffffffff30300000])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0xffffffff33003300,0xffffffff33330000,0xffffffff33333333,0xffffffff3333ffff,0xffffffff3f3f3f3f,0xffffffff40404040,0xffffffff44440000,0xffffffff44444444])
    | 1 => (limbs [0xffffffff4444cccc,0xffffffff55005500,0xffffffff55550000,0xffffffff55555555,0xffffffff5555ffff,0xffffffff77777777,0xffffffff80008000,0xffffffff80808080])
    | 2 => (limbs [0xffffffff88008800,0xffffffff88880000,0xffffffff88888080,0xffffffff88888888,0xffffffff88cc88cc,0xffffffffa000a000,0xffffffffa0a00000,0xffffffffa0a0a0a0])
    | 3 => (limbs [0xffffffffa800a800,0xffffffffa8a8a8a8,0xffffffffaa000000,0xffffffffaa00a000,0xffffffffaa00aa00,0xffffffffaa80aa80,0xffffffffaa88aa88,0xffffffffaaa0a0a0])
    | 4 => (limbs [0xffffffffaaa0aaa0,0xffffffffaaaa0000,0xffffffffaaaaa0a0,0xffffffffaaaaaaaa,0xffffffffaaaaffff,0xffffffffaaffaaff,0xffffffffaf00af00,0xffffffffc000c000])
    | 5 => (limbs [0xffffffffc0c00000,0xffffffffc0c0c0c0,0xffffffffc0f0c0f0,0xffffffffc8c8c0c0,0xffffffffcc000000,0xffffffffcc008800,0xffffffffcc00c000,0xffffffffcc00cc00])
    | 6 => (limbs [0xffffffffcc80cc80,0xffffffffcc880000,0xffffffffcc888888,0xffffffffcc88cc88,0xffffffffccc0ccc0,0xffffffffcccc0000,0xffffffffcccc0c0c,0xffffffffcccc8888])
    | 7 => (limbs [0xffffffffccccc0c0,0xffffffffcccccc00,0xffffffffcccccccc,0xffffffffccccffff,0xffffffffccfcccfc,0xffffffffccffccff,0xffffffffdddd0000,0xffffffffddddcccc])
    | 8 => (limbs [0xffffffffdddddddd,0xffffffffe0e0e0e0,0xffffffffec00ec00,0xffffffffeccceccc,0xffffffffecec0000,0xffffffffececa0a0,0xffffffffececcccc,0xffffffffecececec])
    | 9 => (limbs [0xffffffffee00ee00,0xffffffffeecc0000,0xffffffffeecceecc,0xffffffffeee0eee0,0xffffffffeeeeaaaa,0xffffffffeeeeeeee,0xfffffffff0000000,0xfffffffff000a000])
    | 10 => (limbs [0xfffffffff000c000,0xfffffffff000f000,0xfffffffff0c00000,0xfffffffff0c0f0c0,0xfffffffff0f00000,0xfffffffff0f0a0a0,0xfffffffff0f0c0c0,0xfffffffff0f0e0e0])
    | 11 => (limbs [0xfffffffff0f0f0f0,0xfffffffffa000000,0xfffffffffaaafaaa,0xfffffffffafa0000,0xfffffffffafaaaaa,0xfffffffffafafafa,0xfffffffffc00cc00,0xfffffffffccc0000])
    | 12 => (limbs [0xfffffffffccccccc,0xfffffffffcccfccc,0xfffffffffcf00000,0xfffffffffcf0fcf0,0xfffffffffcfc0000,0xfffffffffcfca0a0,0xfffffffffcfccccc,0xfffffffffcfcfcfc])
    | 13 => (limbs [0xfffffffffefefefe,0xffffffffff000000,0xffffffffff008800,0xffffffffff00aa00,0xffffffffff00c000,0xffffffffff00cc00,0xffffffffff00ff00,0xffffffffff55ff55])
    | 14 => (limbs [0xffffffffff880000,0xffffffffff88ff88,0xffffffffffa00000,0xffffffffffa0ffa0,0xffffffffffaaff00,0xffffffffffaaffaa,0xffffffffffcc0000,0xffffffffffccaa88])
    | 15 => (limbs [0xffffffffffcccccc,0xffffffffffccffcc,0xfffffffffff00000,0xfffffffffff0aaa0,0xfffffffffff0f0f0,0xfffffffffff0fff0,0xfffffffffffc0000,0xfffffffffffccccc])
    | 16 => (limbs [0xfffffffffffcfffc,0xffffffffffff0000,0xffffffffffff0f0f,0xffffffffffff3333,0xffffffffffff8888,0xffffffffffffa0a0,0xffffffffffffaaaa,0xffffffffffffcc00])
    | 17 => (limbs [0xffffffffffffcccc,0xffffffffffffeeee,0xfffffffffffff000,0xfffffffffffff0f0,0xfffffffffffffafa,0xffffffffffffff00,0xfffffffffffffff0])
    | _ => 0
  | _, _ => 0
private def wireAt (i : Nat) : Nat :=
  (wireAtBlocks (i / 256) (i / 8 % 32) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xa0000226276486c8,0x55c4029d45d79cc3,0x45d79cc3])
    | _ => 0
  | _, _ => 0
private def states3 (i : Nat) : Nat :=
  (states3Blocks (i / 256) (i / 8 % 32) >>> (53 * (i % 8))) &&& 0x1fffffffffffff
private def jumps3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x4
    | _ => 0
  | _, _ => 0
private def jumps3 (i : Nat) : Nat :=
  (jumps3Blocks (i / 256) (i / 8 % 32) >>> (3 * (i % 8))) &&& 0x7
private def states4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x45d480ac,0x58176e87,0x14ea2eb9f48704,0x2c344c486cc,0x5695e88b,0x2a5385486d4,0xa75175e724f48740,0x2b345d486cc])
    | 1 => (limbs [0x5665e88b,0x30b5c0ac,0x4a75a28b,0x4c35aa8b,0x8444f,0x1e72b8444f0,0x29d48f486cc,0x23a4f])
    | 2 => (limbs [0x4a45a28b,0x29bc5d486cc,0x29d3b5486cc,0x14ea2eaaa48708,0x4234728d,0x2e15a299,0x291b8547ed4,0x4986fc87])
    | 3 => (limbs [0x55f73e87,0x14e9b5ad648710,0x4a44728d,0x5544688e,0x5564548e,0x22eaf7486e8,0x7ce4f,0x22ebce570e2])
    | 4 => (limbs [0x6384f,0x1e730b49ee2,0x22eb0d570cc,0x55574487,0x5784548e,0x223bce570e2,0x37e5cc95,0x55474487])
    | 5 => (limbs [0x4fc4548e,0x4dd4728d,0x4b75a28b,0x4c370287,0x29d417486cc,0x2c0a39454cc,0x22ebce61ce2,0x29d45d486cc])
    | 6 => (limbs [0x29d3a35fed1,0x26a37e5a2c3,0x22ead647ae8,0x56b4548e,0x2c0b7e5e8c3,0x4d46fc87,0x2b4af4454ca,0x2c0b1b454ca])
    | 7 => (limbs [0x54e4548e,0x29d45b486cc,0x2e0454ac,0x4d44728d,0x61473,0x4c75a28b,0x23bbce5c8e1,0x269c5d486cc])
    | 8 => (limbs [0x55273e87,0x14e9e72e45bd01,0x55673e87,0x44c67687,0x56974487,0x4b66fc87,0x2b4b9f5e8c3,0x26a37e472c5])
    | 9 => (limbs [0x14de2eaf748708,0x2c4c4c486cc,0x50a6b887,0x39a5f4a9,0x3ce56eb2,0x57774487,0x1175e72e448720,0x14e9bfad348710])
    | 10 => (limbs [0x57674487,0x5645f48b,0x44f486ac,0x22ebce60ce2,0x14ea2eb7f48704,0x29d4b9486cc,0x2ff46cb8,0x14ea2eb1248708])
    | 11 => (limbs [0x14ea2ebce5c901,0x14ea2eabd48708,0x2ce47a9c,0x1175d4b1248720,0x4a95a28b,0x22eba4486e4,0x29d450486cc,0x14ea2ea7648708])
    | 12 => (limbs [0x1e730b5c8e2,0x5555ee8b,0x37e61a95,0x4e26fc87,0x261b7e472c5,0x2d15669a,0x2c0c4c486cc,0x2c0b9f472c5])
    | 13 => (limbs [0x29d45d61ccc,0x4dd6fc87,0x29d4d6486cc,0x5785e88b,0x5655e88b,0x53a6168e,0x4b161a8d,0x14ea2eb0348704])
    | 14 => (limbs [0x61a5d,0x2403a95f4e1,0x50a73e87,0x5544608e])
    | _ => 0
  | _, _ => 0
private def states4 (i : Nat) : Nat :=
  (states4Blocks (i / 256) (i / 8 % 32) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def jumps4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x96257268700402,0x28])
    | 1 => (limbs [0x2004e401018001c,0x7])
    | 2 => (limbs [0x1100004130c000ee,0xb])
    | 3 => (limbs [0x860482c0001068d3,0x73])
    | 4 => 0x60ed4000051080a
    | _ => 0
  | _, _ => 0
private def jumps4 (i : Nat) : Nat :=
  (jumps4Blocks (i / 256) (i / 8 % 32) >>> (9 * (i % 8))) &&& 0x1ff
private def states5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x166000005588468f,0x9fba3c0000073abd,0x25220c5680000159,0x433550ab00000,0xc000008ba8655a00,0xa5d000000d987da9,0x168a2])
    | 1 => (limbs [0x9660021fbce49ee3,0xd1cb3400000752c4,0x4620af67000b0314,0x9ce5f00117,0xc003ae5ac90de400,0xb37800900e7d7a38,0x3a])
    | 2 => (limbs [0xd4e0000050a1f68f,0xd134300000073ee5,0x26a3d847d3a8ba90,0xa2ea432d30c00000,0x400000a530fd1f4e,0xe3d800000b451eae,0x25])
    | 3 => (limbs [0xd5a0000000019e5f,0x1599f8000004723e,0x1020e04f00000000,0x29d39f5e8d300000,0xc00000000bd8f600,0x45b00000130e24a3,0x1c5a1])
    | 4 => (limbs [0x95c000000008565f,0x6d9bc000004e48a,0x1bf3796380000000,0x5297208f00135,0xc00000a74a151e00,0x376000001175bfa9,0x14de2ea4])
    | 5 => (limbs [0xd4e0000053a47e9d,0x50dae400000872e2,0x52189486000000af,0x2ef59a8fa7517,0xc00000986b455600,0x2598008e4f3927b8,0x1de31])
    | 6 => (limbs [0x51e0022ea433b2ec,0x96f23c00000ad717,0x5b5ad6718000014e,0x1a05f00117,0x800000a741a51e00,0x647800a752011533,0x28e4a])
    | 7 => (limbs [0x1d8000000002405f,0x2051bc0045d48672,0xc52f80000000,0x31a4549e00000,0xc000000007b0de00,0xe57000000002219b,0x22e97])
    | 8 => (limbs [0x8ee000000008f06f,0xcb6278000000002f,0x49c37800000de,0x8106f00000,0xc00000000e80ee00,0x653800000002489b,0x21936])
    | 9 => (limbs [0xd360000039f658a7,0x9152d8000006f2ba,0x43437800000d9,0x5787208f00000,0xc0037e6628e5aa00,0x53800a752a57fb2,0x21db7])
    | 10 => (limbs [0x578000000002ee5f,0xce13b0000005c0ac,0x10610f5a8008ba90,0x3165f00000,0xc000000013fcbe00,0xc4b8000000018017,0x1bc81])
    | 11 => (limbs [0xe50000000007d05f,0xe19a3d7faef5ac90,0x4a9378000014d,0xa105f00000,0xc00000001014de00,0xa3b800001175eb23,0x38])
    | 12 => (limbs [0xdd0000005546fc97,0x5d131c0045d5ee90,0x22ea2a57000a7517,0x53a8168f00000,0xc0000000053cfc00,0x65c800000001369e,0x15ea0])
    | 13 => (limbs [0xdcc001e72b149ef2,0x977a3c0045d6d690,0x450378000014e,0x8506f00000,0x400529716bfda600,0x5378000010fd0dab,0x44])
    | 14 => (limbs [0x174000000002dc7e,0x566a6c000005fe81,0x52180d66000000b5,0x53a88e8f00117,0xc00000a1438d1e00,0x637800001551b5a5,0x3e])
    | 15 => (limbs [0x53a000005818988f,0x619a3c00000a7472,0x22ea03570000014d,0x46a57aab00000,0xc000008a6bd15600,0x486000000e2c7da9,0xa751752183])
    | 16 => (limbs [0x9960000039f5f4b3,0x5152f0005178bab5,0x45a378000008e,0x31f62c8f00000,0xa9d45d79c90e1800,0x38600079cae121bc,0xb134ea2ea4])
    | 17 => (limbs [0xd4e00000000a325f,0xa5a23c0000087243,0x5122f8000012d,0x43f6cca700000,0xc000006d6b352e00,0xa4b8000004788d25,0x29d11])
    | 18 => (limbs [0xd360029d46a716c7,0x9cfa9c00000a38ba,0x85109478000011a,0x8e66f00000,0x400000a6ae1d2e00,0x366800a74ed121b3,0x14e977a4])
    | 19 => (limbs [0x51e000004ca674a7,0xa2ea3c00000a2b17,0x1c2b7e6380000155,0x5e66f00135,0xc0045d48686dd800,0x34f000001485bf25,0x167a4])
    | 20 => (limbs [0xdb800000000a6c5f,0x1c01dc0053a89a90,0x2e13e80000000,0xabc5f00000,0xc00000000310be00,0x38a000000002349b,0xa74f39c2a4])
    | 21 => (limbs [0x4de000000006da77,0xd69acc000000010d,0x21b20656800000df,0x43357aab00000,0x40000087eae95600,0x96a8000000011a9f,0x148dbf23])
    | 22 => (limbs [0xcfc0029d457472cd,0x2b517c00000000c2,0x2b59c24780000000,0x2fa5f00000,0xc00000a6a8a13c00,0xb538000000014817,0x1b58f])
    | 23 => (limbs [0x52e0000053a3a69d,0xa5c23c00000a52d8,0x1152f8000014e,0x5134189d00000,0xc00000a748053c00,0x82f800000002071b,0x4f])
    | 24 => (limbs [0x13c000005515669e,0x2af97c000001ae2d,0x2b4af44580000000,0x6b25f00000,0x8ba2c15c00,0x14d800a7512d21b7,0x29d27])
    | 25 => (limbs [0xd2e001e72ef49ee3,0x2629bc00000a38e7,0x28f3664b80000000,0xa2eb2a4870c00000,0x4000008a63dd4f4e,0x547800000f151ca7,0x2b74c])
    | 26 => (limbs [0x8be000000006d677,0x9c2a5c00000000c6,0x521a39760000013e,0x22a03eae00117,0xc00000a268a93c00,0x8378000014ea28a3,0x2d])
    | 27 => (limbs [0xd1e0000053a73e97,0x97234c000008e435,0x3fd37800a74f3,0x53a8ee8f00000,0xc0053a8ba2bd9c00,0x85d0000000028817,0x17a22])
    | 28 => (limbs [0x95c0000052998c8f,0x91ca74000008a68a,0x28d21b4e80000161,0x3d249eb300000,0x800000a270b51e00,0x72f800a7517521b3,0x53])
    | 29 => (limbs [0xa0800000472436ad,0xd082ea9d45d4861b,0x2c322a57000000ba,0x37758ab300000,0x800000001460be00,0xb718000011a9152b,0x11c9d4ae])
    | 30 => (limbs [0x13a00000259418b9,0xd1ca7400000aa882,0x1713f000000c7,0x6265f00000,0x4000000009d8f600,0xb2f8000014d50da7,0x19])
    | 31 => (limbs [0xcfa0029d2eb428da,0xd00bc80000000086,0x5e724f6980079c93,0x53a7d88f0014d,0xc00000aece7d1e00,0xf478000014ea4c23,0x29d43])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xd9c000002d14e49b,0x921b64005378ba90,0x1552145d000a7496,0x5198ba8f00000,0xc00000a750b51e00,0xd37800001175bba9,0x1e])
    | 1 => (limbs [0xdc6002c0caa5a2cb,0x9f623c0044779c93,0x23e3e80000142,0x30759a9d00000,0xc00000001540be00,0x3670000000014c9b,0x144e2ea4])
    | 2 => (limbs [0xcfc0000053a2dc9e,0x1b1a9c000000007f,0x39137800000e4,0x8486f00000,0x400000001444be00,0xf538000010f51cab,0x22eb9])
    | 3 => (limbs [0xd1e000002f7454ba,0xd31aac00000a2646,0x6b72f465800000bd,0x3e05b2b300160,0x80045d5a2b359600,0x937800000bfd102e,0x3f])
    | 4 => (limbs [0x55c000000006926f,0x2ab97c00000994ac,0xe2ea436700000000,0x453742a700145,0x8000004968e53a00,0xd478000011c900ab,0x2a3c5])
    | 5 => (limbs [0x936002c0a3944acd,0x2b217c00000a74aa,0x9bfa436b00000000,0x1727b0014e,0xc00000aa92911e00,0xf69800aa8bd0dd32,0x144de724])
    | 6 => (limbs [0x52e000004a4436ad,0xcd6490000006fcb3,0x2192d155c5d75290,0xfb1888f00000,0xc000004183113a00,0xa790000014dd7ba6,0xf3927a2])
    | 7 => (limbs [0xd5c0000045a47ead,0x5d9ec000008d480,0x1752145d00000000,0x5679868f00000,0xc00000000b50be00,0x54e8000000029d17,0x29d1d])
    | 8 => (limbs [0x1660021fabd436e9,0x6b1bc000007a4a8,0x10c2f80000000,0xa0c5f00000,0x800000000868fa00,0x2478000014bd00a7,0x294c7])
    | 9 => (limbs [0x51e0000037e5d8b3,0x127bc400000a7517,0x22e8f75380079cb8,0x6de7700000,0xc00000ad2dad2e00,0x43e8000000029717,0x1e])
    | 10 => (limbs [0x8f60000053a4ec9b,0x479bc00000000bc,0x4b83780000000,0x3be7d00000,0xc00000a2a8313a00,0x847800000001c09d,0x2ac49])
    | 11 => (limbs [0xde0000025b454ae,0x927acc0000000101,0x5312f800000eb,0x39059a8f00000,0x4000008ba3c55600,0xb5c8006fcb451cbc,0x17a21])
    | 12 => (limbs [0x12e000000001ec77,0xd5eb2c000006fcbf,0x11c37800a390f,0x5378ba8f00000,0x80053a8ba2859800,0x14d800000fd1152b,0x1e2ad])
    | 13 => (limbs [0x174000002bd444b9,0xd1cad4000005e885,0x2b3cc747800000da,0x7487700000,0x986b351e00,0xa3d800af2e1521bd,0x2b])
    | 14 => (limbs [0xdb2000000009e45f,0xce54300053a57a90,0x2b4c3947d3a8ba90,0x4885feab00000,0xc00000001338de00,0xe66800000001ef1b,0x14e9722d])
    | 15 => (limbs [0xd1e000000009ac6f,0x27597c00000a2730,0x2503d80000000,0x1585f00000,0xc0000087e3111e00,0x3f0000014d175a6,0x20])
    | 16 => (limbs [0xdc6000003665dab3,0x11e1f40039f5e896,0x29d4014780000000,0x291c536fcc700000,0xc000000010dcde00,0x55b0000000027797,0x1c58b])
    | 17 => (limbs [0x966000003f973ea7,0x1cfa9c000006c6aa,0x294b8b4b80000162,0x28abce49ed300000,0x400000001508be00,0x64d800000001109f,0x16884])
    | 18 => (limbs [0x936000005558728f,0x95925c00000a72be,0x19a37800000df,0x53a5d49b00000,0x40000085cd994e00,0x847800a6f17521b3,0x27d41])
    | 19 => (limbs [0x15c000000006247b,0x121b700000072085,0x97fa046d000a74b4,0x36b5e8b30014e,0xc0053a79cab5a600,0xf3780000044087a9,0x45])
    | 20 => (limbs [0xd1e000000001a65f,0x521b30000008ba5e,0x17f9c95c800a6f17,0x4c346e8f00000,0xc00000000878fc00,0x337800a74e7d2db1,0x4c])
    | 21 => (limbs [0x53a0022ebce5c8e3,0x175aac000009f68e,0x96f24f718000012f,0x2d1432b9000f3,0x8000000012fcbe00,0x63800a46f395c3c,0x14d5cfb9])
    | 22 => (limbs [0xde0000037e4aa97,0x2541bc0000000121,0x28e23f4e80000000,0x2391e0b900000,0xc000008ba2d15c00,0x9638000000027097,0x15a6653a])
    | 23 => (limbs [0x1660000051322e9b,0x2681bc0000049e87,0x2ae3b80000000,0x297c72428ce00000,0x8000009aa90d5c00,0x637800000accb2a7,0x39])
    | 24 => (limbs [0xbe00297c72752c7,0xc50c300000000037,0x11521b5e53a8ba90,0x438416ad00000,0xc00000a228a93c00,0x95c8000000005417,0x188a3])
    | 25 => (limbs [0x8be000000d01649e,0x121c300000000109,0x261a3956d3a8bb13,0xe45f00000,0xc00000a2eaf53600,0xb47800000ed5cfa9,0x29f8f])
    | 26 => (limbs [0x13c0029d3ce5c8d5,0x1c91bc0000040831,0x1932f80000000,0x45d164ae00000,0xc000004368117800,0x9478000000014f1d,0x25c44])
    | 27 => (limbs [0x15c000003906fca7,0xd1cb340000064a8d,0x41637800a7514,0xa4b45d4870c00000,0xc005238a68e59b4e,0x33d8000015ea2ea3,0x2a])
    | 28 => (limbs [0x8ee000000006ac5f,0x28717c00000000db,0x5592f80000000,0x229b7e662c700000,0xc00000a749113a00,0x36e0000012017baa,0x14e9c2a4])
    | 29 => (limbs [0x4be0000000072e6f,0xb623c000000013d,0x2c0a305700000129,0x6307b00000,0x8000001be3754e00,0x391000001175212b,0x8baf3927a4])
    | 30 => (limbs [0x8fc000003665dea7,0x1ee9bc0000000053,0x1bc8594780000000,0x53a4449d00000,0xc000008e48315a00,0x37c0000000006897,0x11757ba4])
    | 31 => (limbs [0x94e0000039f726a7,0xdbca5c0000090aeb,0x29d37f4b800000e2,0x29d45d486cc00000,0xa2eba970a90e4800,0xf5700000117558ab,0x25222])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x1740000046a746a7,0x1c79dc0000057a81,0x5d8b45d00000000,0x39057cab00000,0x73edd54e00,0x947d3a6fe90cb4c5,0x29abf])
    | 1 => (limbs [0x1d4000005138e48f,0x54ab8002ff5de81,0x1c5aeb5980000081,0x3904b4ab00000,0x40047779c93dc600,0x37800872b59063a,0x3d])
    | 2 => (limbs [0xd5a000000005dc6f,0x14c1bc0000094882,0x25d3d80000000,0x294c5d408ce00000,0x40000000085cfa00,0xe568000016051ca7,0x1702d])
    | 3 => (limbs [0x15a00229b7e5a2e3,0x57faac000008ba83,0x2013f0000012a,0xa2eb854870c00000,0xc0053a4860f1b94e,0xd4e800000001411e,0x11c8f])
    | 4 => (limbs [0xfa0000000073c77,0x1b329c000000003a,0x3943780000129,0x51c1ea9700000,0xc00000a5f23d1e00,0x45b0000015a575a6,0x1d4a3])
    | 5 => (limbs [0x53b4ea2ea432cb0c,0x25e9bc00000a428e,0x29d43b4780000000,0x6cc7700000,0x12c8de00,0x947d3a8ba90c9e43,0x2b3ca])
    | 6 => (limbs [0x4de000002aa408ba,0x1c99bc0000000035,0x2392045700000000,0x2bd212ab00000,0xc000000003b4fa00,0xc5a800000000f51b,0x1b520])
    | 7 => (limbs [0x9360000051c1e29b,0x849bc00000a74c4,0x2793d80000000,0x293bce49ed300000,0xc00000000bdcf600,0x54d8000014723923,0x2c0ad])
    | 8 => (limbs [0xd5c0000000091e6f,0x9b2a5c00000948ac,0x24438b538000014e,0x5354049e00000,0x800000b02df92e00,0x547800910e2d0239,0x2ac4d])
    | 9 => (limbs [0x94e000000008906f,0x29e17c000008e8df,0x1bca394e80000000,0x2391889d00000,0xc0000087e85d5a00,0x54b800000e7d68ac,0x289b6])
    | 10 => (limbs [0x4f6000000006085f,0xe19a3c0000000046,0x1d7a044f00000144,0xdf16aae00000,0xc00000a32bbd1e00,0xf718000000015a17,0x1291e724])
    | 11 => (limbs [0xdca0000054891c8f,0x521b380048075271,0x3ff37800a9117,0xa4045d4870c00000,0x400000a522d53d4e,0xa55800000aed1cae,0x229aa])
    | 12 => (limbs [0x9660000037f6f897,0x914278000006e0b5,0x1bca134f0000014e,0x50f6c29700000,0xc00000af53811e00,0x52f800001605d129,0x29])
    | 13 => (limbs [0x5aa002c0ad1374cb,0x2a317c0037e4d68e,0xab3b80000000,0x51c7700000,0xc000004364293a00,0x457000000ce568a6,0x20f0b])
    | 14 => (limbs [0xd1e0000051a5749b,0x2211bc00000a5f0c,0xe22f80000000,0x291c5d5a2cb00000,0xc00000000a18de00,0x959800a53175c5b1,0x1e730])
    | 15 => (limbs [0x51e000000009985f,0x51cab400000a750f,0xf93b80000123,0x37f486b600000,0xc000000011d8de00,0xe438000014555ea6,0x26a37])
    | 16 => (limbs [0x51e0000028750a8f,0x1649ec0000093059,0x1d936b5380000000,0x8386f00000,0x8000005a29c13600,0xf74800aa917521b3,0x12a9cd2f])
    | 17 => (limbs [0x4be000000005bc6f,0x10da740000000145,0x216b665380000152,0x29d488408ce00000,0xc005818ba8e59a00,0x64b800000002bd97,0x2b4b6])
    | 18 => (limbs [0xde000005563748f,0x566a3c0000000126,0x1e72af598000011b,0x51d7169700000,0xc000008ba2bd5c00,0x73e80000145d2ca6,0x30])
    | 19 => (limbs [0xcf6000000009146f,0x4b2a3c000000009d,0x2390b4570000012a,0x4e67b00000,0x400000948b455600,0x44d8000012911ca3,0x1688c])
    | 20 => (limbs [0xd740000054d5a69b,0x450274000005d684,0x3502f8000008e,0x45d6caa700000,0xc00000a748a93c00,0x53780000144d51a6,0x3b])
    | 21 => (limbs [0x1660000042e436ad,0x5ead80000073ebd,0x22ea3b5700000085,0x6a27700000,0xc000008ba5d95c00,0x84d8000000003997,0x2b4ae])
    | 22 => (limbs [0xcde00000000a145f,0x521ab80000000116,0x9bfad36980000117,0x5814528f0014e,0xc00000a4e8113c00,0x4f000000002089b,0x1150d])
    | 23 => (limbs [0x91e00000472750a7,0x8b9ec00000aa870,0xdd8c44780000000,0x8ca6f00000,0xc0057a79c93da600,0xd3b8000000021d1b,0x38])
    | 24 => (limbs [0x98e000004b65a2ab,0x51cb34005818badf,0x28b45d47800a7517,0x46a5e8ab00000,0xc000000008b4fa00,0x45b0000010c9b2a9,0x1b0a0])
    | 25 => (limbs [0x4de00000000ae45f,0x57a32c0000000044,0x24023457000ad2c9,0x29d3a938ed500000,0x400000a6b0e51e00,0x6478000015090627,0x28bc3])
    | 26 => (limbs [0x4de000002d1418b9,0x8c1ec00000000fd,0x2830fb4780000000,0x3d26f00000,0xc00000a38af53600,0xb4b800000001a697,0x2b4b8])
    | 27 => (limbs [0x4de000003345a29b,0xd113c4000000012e,0x9cf9ba6380079c93,0x61a5d0015d,0xc00000001310de00,0xb47800000002359b,0x2898f])
    | 28 => (limbs [0xdd8000005348ee8f,0x521c30005678ba90,0x289c3247d3a8bac9,0x466402ae00000,0x2c353a8ba90e1800,0x37c00000113121af,0xbfd6b24])
    | 29 => (limbs [0x53c000000009f25f,0x48923c00000ad2ac,0x2bb3b54780000117,0x48e436ad00000,0xc000000014b4be00,0x253800000ed1cfa9,0x2c33a])
    | 30 => (limbs [0x5360000053a7e48f,0x9d1a5c00000a74af,0x2a73d8000014e,0x31f5de8f00000,0x2c4fc00,0x6598008babc521bb,0x1c5a5])
    | 31 => (limbs [0x174000003ce4a8b3,0x28d97c0000057a85,0x95c2b26980000000,0x488460ae000f3,0x40053a89890db800,0x44d80000111d112b,0x1460c])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x966002b74d470ac7,0x751f4000006ccaa,0x289b7f4b80000000,0x39f580a700000,0x800000a742c93c00,0x14d800001174bc2b,0x198ad])
    | 1 => (limbs [0x94e0000000068e77,0x6397c000008bada,0x2352045700000000,0x3815acb300000,0xc00000001050de00,0xa570000015ee2ea3,0x21ca2])
    | 2 => (limbs [0xde0000000083c6f,0x968b2c00000000bc,0x1e72a159800b032e,0x53a8e48f00000,0x4000006d6b596600,0xe37800000c355927,0x4d])
    | 3 => (limbs [0x91e0000056d8e48f,0x20a9bc00000962ac,0x1902434e80000000,0x29d4536fcc700000,0x4000000009ecf600,0x23d80000114c732b,0x2a])
    | 4 => (limbs [0x51e000005334289e,0x3f1bc0000084659,0x9b32aa6980000000,0x56b9548f0014e,0xc0045d73ebd1c600,0x3e8000014816b26,0x24])
    | 5 => (limbs [0xd66000004dd2ca8f,0x1be17c0000073eba,0x2b4a394e80000000,0x56911c8f00000,0xc000000015b0be00,0x73e800000000cc9b,0x20])
    | 6 => (limbs [0xcf600000468716a7,0xd0239800000000ae,0x1b58ee598008d4e2,0x3d66fc9700000,0xc000005de8515c00,0x34b800000002179b,0x29d30])
    | 7 => (limbs [0xcee00000000a8a5f,0x27697c00000000c9,0x31f2f80000000,0x5105d69b00000,0xc00000a6b14d1e00,0xe59800000000bd97,0x1819f])
    | 8 => (limbs [0xdb8000000009d85f,0xd722b80053a6ea90,0x17922a5d000000c2,0x2c453a73ec700000,0x4000008a6b155600,0xa47800000bbd0dab,0x2a749])
    | 9 => (limbs [0x1e20000000068a77,0xd21b340053a79cb9,0x1b311759800a74fd,0x2086f00000,0xc00000001158de00,0x5558000014e9c125,0x22eaf])
    | 10 => (limbs [0xe18000000001647e,0x22a1be9d4bb8ba90,0x5892437500000000,0x480454ae00117,0x800000866bad5600,0x237800001174b3ab,0x48])
    | 11 => (limbs [0xbe00000000a645f,0x2b817c000000014d,0xec3e80000000,0x5278ba8f00000,0xc000006068516c00,0xb4b8000014e9b0a5,0x1bfa6])
    | 12 => (limbs [0x19a000000006327b,0xd6e38c0053a8bab9,0x261ad14d80079cbb,0x24f132b300000,0xc00000000c5cde00,0xb4b800000f8127ac,0x29836])
    | 13 => (limbs [0xdc60000037857ab3,0xd062740038b5febb,0x294a2a4f00000151,0xafc5f00000,0xc005544546e99c00,0x538000000017c9e,0x1ceb9])
    | 14 => (limbs [0x9a6000005138ba8f,0x935b1c005136ccaa,0x4612f8008a6df,0x8dc6f00000,0xc00000720d994e00,0x14d8000014e878a6,0x297ad])
    | 15 => (limbs [0x11e000004ad554ab,0x12297c00000a74ff,0x26e24f5980000000,0x37e59c9700000,0xc0000083e3111e00,0x598000014d63523,0x1bf0f])
    | 16 => (limbs [0x8ee0000045d47ead,0xe16a3c0000000037,0x29d4a44780000145,0x1d67d00000,0xc0000059c8e53a00,0xb478000014be1fa3,0x29d11])
    | 17 => (limbs [0xcde0000000058c7b,0x439f8000000001a,0x29d2034f00000000,0x5071f68f00000,0xc00000a742293a00,0xe2f800000f396eac,0xc])
    | 18 => (limbs [0x8fc0029d3ce49ed3,0xd0dad4000000008c,0x5432f800000e7,0x3126f00000,0xc00000a743f11e00,0x4598000000020f9b,0x1e72e])
    | 19 => (limbs [0xcde0000051c5549b,0x566a3c000000007b,0x29d4d6478000010e,0x4721888f00000,0xc00000a8e90d3a00,0xb2f8000014e9fd23,0x54])
    | 20 => (limbs [0x92e0000053a5629e,0xd6aa6c00000a5edf,0x22ba435700000148,0xa525f00000,0xc00000af53291e00,0x14b8000015f9eea3,0x28bb6])
    | 21 => (limbs [0x4de000005789948f,0x96e2cc0000000123,0xa3520467000000f3,0x29d2431f6cd0014e,0xc0053a73e8a9ac00,0xf53800000e15bd25,0x22eb8])
    | 22 => (limbs [0xd1e0029d2f4486d9,0x48923c00000956a4,0xa2bb7f638000010e,0xa0a5f0014e,0xc00000a752e51e00,0x96c8000000008d9b,0x160568a3])
    | 23 => (limbs [0x95c000000004fa7b,0xd1cab4000005808a,0x4e3780000115,0x2465f00000,0xc005298ba90d9c00,0x38c000a74bd12db2,0xab14e96b24])
    | 24 => (limbs [0x11e000004a45a29b,0x1a41dc000008bac8,0x1bfa704b80000000,0x3b5454ae00000,0xc00000000450de00,0x8710000000028b97,0x1175e72b])
    | 25 => (limbs [0x12f4ea2ba432d30c,0xc3623c00000a2eda,0xa2eaf46580000130,0x87a6f0014e,0xc000009a8df92e00,0x2478000015526523,0x29d43])
    | 26 => (limbs [0x5360000053a1de9b,0x5b825c000009e2b4,0x297a104f00000146,0x375454ae00000,0xe9d45d79c93e0600,0xb2f800000002429b,0x52])
    | 27 => (limbs [0xdb4000000009066f,0x10dab4005175ac90,0x17d25b55800000e4,0x52985a8f00000,0x1170de00,0xa47d67a74b5921c6,0x2b6ca])
    | 28 => (limbs [0x5560029d36b5acd3,0x521bc8000008baaf,0x38e3b80070aaf,0x5544369d00000,0xc000000008fcfa00,0x386000000f3927ac,0xa7517591a4])
    | 29 => (limbs [0xd360000000071877,0x4bfb38000005feb3,0x18fb034b800a7517,0x1daba9486ec00000,0xc00000634bd13600,0x42f80000114d542a,0x54])
    | 30 => (limbs [0xd660000053a8a48f,0x1c025c0000079c95,0x29d45b4780000155,0x36b454b600000,0xc0000000026cde00,0x6598000012c22ea3,0x1e72b])
    | 31 => (limbs [0xfc000000f01ccb9,0xa1f23c0000000088,0x244a0c568000014e,0x1d4a140dcf400000,0xc003ce5c86d5e200,0x32f8000000029517,0x53])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x4ee000000002f27e,0xd012d800000000eb,0x2ac4a447800000e1,0x53a8468f00000,0xc00000001160de00,0x4750000004688bac,0x117575a1])
    | 1 => (limbs [0xee000005351f68f,0xd023a800000000e2,0x28ac3f478008babf,0x5527208f00000,0x40000059aaed3600,0x6538000015817027,0x23936])
    | 2 => (limbs [0xd5c000005549c08f,0x921b64000008ba5f,0x1e725a59800a74aa,0x2c0c535a2cb00000,0xc000008a68e55a00,0xf570000011746223,0x2198a])
    | 3 => (limbs [0xd1e0000043f418ad,0xa6423c00000a1730,0x2bb4ca478000014e,0x5885a29b00000,0xc000000014d4be00,0x9478000014be38a3,0x2b4bf])
    | 4 => (limbs [0x51e0000000076e77,0x4ae2b800000a5315,0x527a438600000117,0x43f576aba7517,0x800000000ff8de00,0xb568000000015a9f,0x21ea1])
    | 5 => (limbs [0x13c0000051057a9b,0x24c9bc00000a2681,0x24b2f45580000000,0x3335a29b00000,0x4005814545959c00,0x3538000014e8eb27,0x22eba])
    | 6 => (limbs [0x55c000002a8472b9,0x9702b40000090c80,0x28529a478000012a,0x2c453a454ce00000,0xe9d45d7d490e1800,0x367000000002bf97,0x14d62ea4])
    | 7 => (limbs [0xd6600000000ac45f,0x9c7a5c00000624c0,0x521a0e8a0000014e,0x38b4b4b3a74e1,0x800000a9f1751e00,0x5478000000010f9f,0x26a16])
    | 8 => (limbs [0xd2e0000052957a9b,0x2199bc00000a26e7,0x29d2b54f00000000,0x51e4369d00000,0xc000008ba8055c00,0x65a80000114d5eaa,0x1bf0e])
    | 9 => (limbs [0xd2e0000052057a9b,0x21723c00000a6ada,0x29d0b44f00000144,0x52f4369d00000,0x800000000218fc00,0xf478008bae7d1539,0x28e2e])
    | 10 => (limbs [0xd9a001ee2ff486f8,0x1879ec0054a87e86,0x22e8754780000000,0x8806f00000,0xc000008a6b351e00,0x94780000130dcfa9,0x29d45])
    | 11 => (limbs [0xd1e00000366236a7,0xd68a6c00000ac8bb,0x572f80000148,0x53a1ee9700000,0xc00000a272951e00,0x5478000013d22ea3,0x25c16])
    | 12 => (limbs [0x218000000007da6f,0x21fa3e9d45d48612,0x3af2f80000147,0x5354289e00000,0xc000000008ccfc00,0xe66800001551cfa3,0x14ea2ea2])
    | 13 => (limbs [0x94e0000000083a6f,0x521bb0000008a6df,0x1bcb6b4b8008bae5,0x3ce49cb300000,0xc0000079cc396600,0x256800000000869d,0x22ea2])
    | 14 => (limbs [0x92e000002cd5669e,0x10c1f400000a2eda,0x23ba205700000000,0x51c9488f00000,0xe9d3ce5c893e2200,0x45b000000001881e,0x1d720])
    | 15 => (limbs [0xcfc0000036b554b3,0x47da3c000000002c,0x22e8e0478000015a,0x2d14d69b00000,0x80000000118cde00,0x2478000010fd022b,0x28bc7])
    | 16 => (limbs [0xa180000053a7ee8f,0xed1f69d45d4864b,0x4f72f80000000,0x6967700000,0xc0000058a8b57200,0x247800001175c429,0x29cc7])
    | 17 => (limbs [0x4ee000000005727b,0x8b2b1c00000000d9,0x294b9f4b800948df,0x487406ae00000,0xc000008baae15c00,0x386000001175752a,0xadd4ea2ea4])
    | 18 => (limbs [0x178002c0b7e5a2d3,0x28f97c0000041881,0x3303b80000000,0x38147ab500000,0xc00000a2ee7d2e00,0x95a800000f3929ac,0x1bf23])
    | 19 => (limbs [0x8be00229a6b472cd,0x62ea3c000000005e,0x42c378000014d,0x1bf379472d500000,0x800000a52bd13600,0x46980000126159ab,0xf39278c])
    | 20 => (limbs [0x5c6002ac4c35accb,0xe69f40045d79cab,0x3053f00000000,0xa7c5f00000,0xc00000000c20fa00,0x13d8000011c9d4a9,0x2d])
    | 21 => (limbs [0x95c000005548a68f,0xcc17c000006588a,0x1d1a5b5380000000,0x7a85f00000,0xc000001a02e93600,0xe3d8000011d5d4a9,0x18])
    | 22 => (limbs [0xd1e0000036c5dea7,0x27297c00000aa930,0x1e72db5980000000,0x6b67700000,0xc00000000adcfc00,0xc4780000147a2223,0x2c444])
    | 23 => (limbs [0xd56000002f4404ba,0xd152b8000005e8bc,0x287a0c4e8000010c,0x491440ae00000,0xc000009c91751e00,0xa5d000001239d4a9,0x18da2])
    | 24 => (limbs [0x9560000038b1bea7,0x55532c0000087eaa,0x29d41d47800a7517,0x5648ba8f00000,0x29d45d4868e61800,0xf6e00000081044af,0x14e92196])
    | 25 => (limbs [0x156000000008ee6f,0x2289bc00000832bd,0x17ea045d00000000,0x37e6f69700000,0x15e8be00,0x637d3a8ba90d0743,0x29])
    | 26 => (limbs [0xd740017fa43408f8,0xa4723c000005d484,0x5262f8000014e,0xa285f00000,0x800000000d00ee00,0x459800a751750a33,0x1b1af])
    | 27 => (limbs [0x11e000000005de6f,0x90ba74000009acdf,0x2772434e80000146,0x29d45d486dc00000,0x400000a747b51e00,0x14f000a8eb590636,0x2a72b])
    | 28 => (limbs [0x51e0000053a3b69d,0x14897c00000a74e5,0x4033780000000,0x2d07e00000,0xc000000012b8de00,0x1f800000e4168aa])
    | 29 => (limbs [0x9960000039f1a097,0x5872b80053a8ba9d,0x4133780000117,0x5179488f00000,0x800000000b48f600,0x32f80000145d1527,0x3d])
    | 30 => (limbs [0x8de000005559548f,0x1059f400000000c0,0x2522045700000000,0x88c6f00000,0x400000a74da92e00,0xa3780000154570a7,0x34])
    | 31 => (limbs [0x93a0000036b5d6b3,0x927b8c00000a748b,0x2aa3684b8007baf3,0x58e7b00000,0xc00000000b94fa00,0x22f80000154661a3,0x1e])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0xe180000045d420ae,0x9702769d45d7e290,0x21b36b538000014e,0x5c47d00000,0xc00000948b451600,0xe2f800000000c81d,0x4e])
    | 1 => (limbs [0xf6000000006185f,0x568aac00000000af,0x2b49ba4780000116,0x5898988f00000,0xc000006c2aa96600,0xf570000002f85d2c,0x185a4])
    | 2 => (limbs [0x9960000052c5e89b,0x55eaac005138baaa,0x1e70b6598000010e,0x4bb4e8ab00000,0xc000006c6a996600,0x94b800001188ca23,0x1bf37])
    | 3 => (limbs [0x99c00000263454ae,0xd2daac0056964a8a,0x29d40447800000bd,0x1d4aeb428f200000,0xc00000000c34be00,0x547800000df9552c,0x2aa1c])
    | 4 => (limbs [0x11e000005136cc97,0x51ca74000005de31,0x927a0c7880000153,0x53a6129d000f3,0xc00000001230de00,0xf4e8000010e168aa,0x1dcaf])
    | 5 => (limbs [0xcde0000043d576ab,0x29397c000000008a,0x1b52d15980000000,0x2aa1cab900000,0xc00000000aa4f600,0x96380000133db5a9,0x15ba6533])
    | 6 => (limbs [0xd4e000005697208f,0x87ea5c00000866e7,0x294ca447800000df,0x11e2368f00000,0xa9d3ce752bfe2200,0x45b000a7496d1533,0x1c7a0])
    | 7 => (limbs [0x4fa000000001e47b,0x2361bc000000006f,0x166a2a4f00000000,0x37e4969700000,0xc00000001128de00,0x359800a270cd5532,0x1e72e])
    | 8 => (limbs [0xdb8000000001e66f,0x16f9f40053a48665,0x1bf0fb5380000000,0x4386d6a700000,0xc0053a6fc90daa00,0xf53800001175dc23,0x1fa39])
    | 9 => (limbs [0x11e0000000060677,0x2379bc00000ab135,0x29d3774b80000000,0x43359a8f00000,0x5626e95c00,0xf71800a74f7121b7,0x1261e724])
    | 10 => (limbs [0x95c0000049e5a29b,0x1529ec00000aa88a,0x29d40d4780000000,0x2522d14d6cb00000,0x8000008bad511e00,0x3670008babdd21ba,0x15ae2ea4])
    | 11 => (limbs [0xdc60028e385436d5,0x9012b80039f5e8bb,0x1082f8000011a,0x45d450ae00000,0xc00000876aa95600,0x966800000001fb1b,0x16065523])
    | 12 => (limbs [0x5aa0000045d19e8f,0x10e9f80053a6fe8e,0xa2eaeb6580000000,0x53a4189d0014e,0xc0000000126cde00,0x974800000e89c829,0x114d68a3])
    | 13 => (limbs [0xdd8000004a44728f,0x18a1ec0045d5ee90,0x4413780000000,0x22eae4486ec00000,0xc0045d2fe5ed9c00,0x13f0000014721ea3,0x21])
    | 14 => (limbs [0xde000000004547e,0x1d89dc000000011a,0x2352cd4780000000,0x8405f00000,0x800000a9286d3a00,0x36b000001174c0ab,0x1521c2a4])
    | 15 => (limbs [0x156000003b0408b6,0x61b23c000005e8b0,0x2522d14780000145,0x325460ae00000,0x80045d48618dd800,0x53800001174a6ab,0x21cba])
    | 16 => (limbs [0xcde000005679488f,0x2091bc00000000a0,0xe2ea436e00000000,0x45d5c0ad0014d,0x2c0d3a8ba90e1800,0x39853a8ba90c6543,0x79ce157fa4])
    | 17 => 0x53e5f
    | _ => 0
  | _, _ => 0
private def states5 (i : Nat) : Nat :=
  (states5Blocks (i / 256) (i / 8 % 32) >>> (53 * (i % 8))) &&& 0x1fffffffffffff
private def jumps5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x200600803f03e00a,0x5b00a00])
    | 1 => 0xa03a00000c065
    | 2 => (limbs [0x700000400a00e006,0x1808407])
    | 3 => (limbs [0x803407f00000000a,0x400800])
    | 4 => (limbs [0x400000200200400a,0x1001800])
    | 5 => (limbs [0xa02a00c00008b018,0x200601])
    | 6 => (limbs [0xe05002004e01e091,0xa500a05])
    | 7 => (limbs [0x4000034159034038,0x217301])
    | 8 => (limbs [0x52000004070000,0x601e00])
    | 9 => (limbs [0xd18b016000002000,0x660041a])
    | 10 => (limbs [0x200801c00e032000,0x20500e00])
    | 11 => (limbs [0x402c04c00005c008,0x7a01])
    | 12 => (limbs [0x26d00001c01c000,0x1607800])
    | 13 => (limbs [0x60100042730100be,0x2e29504])
    | 14 => (limbs [0x1c2b32a302a,0x1633900])
    | 15 => (limbs [0xe002000000004030,0x4a05e01])
    | 16 => (limbs [0xf00c00c34334101c,0x43f35])
    | 17 => (limbs [0x806200402600008e,0xc809a01])
    | 18 => (limbs [0x804045f45700a004,0x48d47700])
    | 19 => (limbs [0x255501253b52d4f1,0x3000000])
    | 20 => (limbs [0x100c0000665850d8,0x1e59])
    | 21 => (limbs [0x63d63b63960b02a,0xe00])
    | 22 => (limbs [0xc00607600000c06e,0x800200])
    | 23 => (limbs [0xc012000000000004,0x1600000])
    | 24 => (limbs [0x800204c000,0x65303e01])
    | 25 => (limbs [0xe06c00665f6590ee,0xc04e00])
    | 26 => (limbs [0x300207800a675004,0x600069])
    | 27 => (limbs [0x26d7000012100000,0x1e02803])
    | 28 => (limbs [0xa05a05c002054030,0x1605200])
    | 29 => (limbs [0x400001a6ed088000,0x8c04205])
    | 30 => (limbs [0xc00003c0e4012012,0x71101808])
    | 31 => (limbs [0x406400808c0d071f,0x11001a00])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xb273d004104028,0x7cf79f01])
    | 1 => (limbs [0x2002088002000000,0x1000803])
    | 2 => (limbs [0xe0e200c0560f6008,0x201616])
    | 3 => 0x809a02000005a0a2
    | 4 => (limbs [0xe00085902c000374,0x4602e01])
    | 5 => (limbs [0x869002074000008,0x200])
    | 6 => (limbs [0x608a000000000154,0x3803604])
    | 7 => (limbs [0x21560328c78c5042,0xa02e04])
    | 8 => (limbs [0xa91500c00400000a,0x4000202])
    | 9 => (limbs [0xc00202200e05a0fa,0x813])
    | 10 => (limbs [0xa01200000e01200e,0x6601806])
    | 11 => (limbs [0x200c03601401e092,0x41be00])
    | 12 => (limbs [0xe06413601e0aa000,0xc0042e])
    | 13 => (limbs [0x800000800a02e08a,0xf200204])
    | 14 => (limbs [0x603c08a126006,0x803805])
    | 15 => (limbs [0xa00a046066006004,0xe14608])
    | 16 => (limbs [0x891f00005803601a,0x8c9ad04])
    | 17 => (limbs [0x400c0060021c2000,0x9e735600])
    | 18 => (limbs [0x1000002a0101000a,0x50016a1])
    | 19 => (limbs [0x202a16e000158a1b,0x1220ba02])
    | 20 => (limbs [0x44002000004000,0x2a00000])
    | 21 => (limbs [0x4456398a3fa2917e,0x3e02])
    | 22 => (limbs [0x8008a57a53000052,0x200025])
    | 23 => (limbs [0x802209e0080aa074,0x25a0a215])
    | 24 => (limbs [0x405e08aa6b01e000,0x1800000])
    | 25 => (limbs [0xa0fea754784644a4,0x48215])
    | 26 => (limbs [0x5028aa3094a7f2d6,0xad3000ac])
    | 27 => 0xb01
    | _ => 0
  | _, _ => 0
private def jumps5 (i : Nat) : Nat :=
  (jumps5Blocks (i / 256) (i / 8 % 32) >>> (12 * (i % 8))) &&& 0xfff
private def states6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x8652d40000008a6f,0xc000002987f000d9,0x47f00132933ab,0xb000001709fc0000,0xe8ec2f4002bd0449,0x14])
    | 1 => (limbs [0x159fc002d6538bb,0xc000001767f00000,0x4ca7f0010cc8fab,0xf00122d062f40000,0x20d1fc00000a167])
    | 2 => (limbs [0x82827c002aa350bb,0xc0012e1f6af0014e,0xa044dda75174e533,0xf00145d37a7e9d1c,0xa9022b8002b85649,0x11])
    | 3 => (limbs [0xcb4adeac45d4d6cf,0xc000002747f000df,0xac27f000000f41f,0xe0014a592a7c0000,0x81e727c0050a1fe9,0x14])
    | 4 => (limbs [0x51caf40045d570ae,0x40052c64a9f00117,0xd5f8af1941201133,0xfacf4ea2eb3c0045,0x1576aec003dd5fea,0xe])
    | 5 => (limbs [0x1e79fc002eb394bb,0xc000002de7f00000,0xaa67f001201152b,0xf000e1599adc0000,0x4db325c0043f37ea,0x14])
    | 6 => (limbs [0x9e2f40000030a7f,0xc000003627f00083,0x287f0013aa2eab,0xf0014e84e27c0000,0x4d21a74005295fe9,0x14])
    | 7 => (limbs [0x8dd2bc0053a8549f,0xc0052f0dc9f0009c,0xd07cbd0015522ea7,0xf0011751c2bc001d,0x3927bcc0045d44ca,0xadcf])
    | 8 => (limbs [0x4972f4005736d6b7,0xc000007587f0008e,0xd01a8f000000751f,0xf0011c9322bc0045,0xa1c2adc000005ba7,0xe])
    | 9 => (limbs [0x15ea6e403ce49ef3,0x40053a1429d00147,0xd090af0008e4a5af,0xf0014e9bfa5c0045,0x7460abc005540909,0x11])
    | 10 => (limbs [0x91527800433194ad,0xc0024f3fcbb0014e,0x2a27f000bbd27ab,0xf0000011c9fc0000,0xf96b2dc0053a5f89,0xd])
    | 11 => (limbs [0x49b2bc0025b454ae,0xc0031f5fe9f00117,0xa6709f000000f29f,0xf000d982429c0053,0x2381fc0000084e7])
    | 12 => (limbs [0x95ea7c00228374be,0xc0038b358b70014e,0xa752d7001468a5a7,0xf0008a8cf2fa9d4c,0x95062f40000022c7,0xc])
    | 13 => (limbs [0x171fc004b38baaf,0xc0053a1fc9f00000,0xa428be000002021b,0xf000d99b22dc004c,0xa575adc003f14b6a,0xe])
    | 14 => (limbs [0x27f1fc00243068ae,0xc00239340bd00000,0x625cbb000c555eae,0xb000000991dc002a,0xcc1cabc00331554b,0x10])
    | 15 => (limbs [0x1e49fc003855deaf,0x62ea63486ee00000,0x549ef30015b9062f,0xf0014de2ea3de732,0x3c9e27c00433374a,0x14])
    | 16 => (limbs [0x177abc002ff1889f,0xc003d2554bb00159,0xa225f000d304a27,0xf000b592b2ec0000,0xa8372ec000003147,0xa])
    | 17 => (limbs [0x1901fc005816fc97,0xc0051c1289f00000,0x15a7f000001779b,0xf000000831fc0000,0x3d25bcc0040703ea,0x79c9])
    | 18 => (limbs [0x69fc002ff428be,0xc00480384af00000,0xb38eaf95496c243a,0xf0014e825a7c0025,0xa9792ec0043f7d4a,0xf])
    | 19 => (limbs [0xe2eabc0000083a7f,0xc005756f29f00145,0xd04caf000f39d42d,0xf0000021e1fc0045,0x1e69fc000009b27])
    | 20 => (limbs [0xca12bc0000023e7f,0xc0021b26cbd000bb,0xa6f29fadd30d98b3,0xf0000003e1fc004c,0x25c1bc00375374a])
    | 21 => (limbs [0x3c9fc00366278b7,0xc005350908f00000,0x33c7f0010e41c2b,0xf000002b99fc0000,0xfcf3af6bb3a9720c,0xb])
    | 22 => (limbs [0x432aec000002047f,0x40045d170af000a2,0x3f07f0008e4372f,0xf90117521bb80000,0x4c4a27c0046a394a,0x14])
    | 23 => (limbs [0x1ce1fc0000038c7f,0xc003a9086b700000,0xa0ca9f000000481f,0x3000000af1fc0053,0xacb2b6c4a06e044d,0x5a29])
    | 24 => (limbs [0x6a1fde724f128f3,0xc0045d05aaf00000,0x487f000002869f,0xf0014e8b4a7c0000,0x8d5eaec00523a169,0x14])
    | 25 => (limbs [0x4097c0045d6fcb7,0xc005232e8be00000,0x51949f0014ea4b27,0xf00085ca3af40053,0x1261fc005172789])
    | 26 => (limbs [0x89735c00239144bd,0xc0045d390afa74d9,0x979c9f000000261f,0xf0000023f1fc0056,0xba97a7c0000001c7,0x15])
    | 27 => (limbs [0x89739c000001467f,0xc0053a2c69f866d9,0xf1889e000bd0cf2e,0xf0014e8b5a7c000f,0x1c79fc00000af45])
    | 28 => (limbs [0xcca27c004c31feaf,0xc0046633aaf00065,0x4127f00126924ab,0xfa7490c243340000,0x1509fc0053a8ba8])
    | 29 => (limbs [0xfe1fc005172729f,0x40051349e9f00000,0xb374b7a7490d1bb7,0xf000d787dabc0038,0x461fc000004cc7])
    | 30 => (limbs [0x90daf4001ac1f6af,0x40045d20caf00132,0xd752cf0011ed21af,0xf000e2c372de9d45,0xe9f527c0052359a9,0x14])
    | 31 => (limbs [0x521bb8004145feaf,0xc0037e194b795517,0xa77e9f000ba0d62e,0x600031060a7c0053,0x3521b79d4a14358f,0x5acb])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x89e27c0045d024af,0xc000005b67f0014e,0x8e4af000000c61f,0xf000000061fc0048,0x9797c0025b1f6a])
    | 1 => (limbs [0x9fcabc002b3496be,0xc0053a38e9f0015b,0xf1889f0014e8eea7,0xe000002c09fc0024,0x20a1be4022a374e])
    | 2 => (limbs [0xdd4abc0051c0269f,0xe9d0ff1cadd00130,0x1007f0015392da7,0x60012a9cfadc0000,0x14c9bc0037e1feb])
    | 3 => (limbs [0x4b2b3c0043f486af,0x4004ba8a6af986cc,0xe374b700090c0c2f,0xf0000025c1fc0037,0x1f8b3c000006627,0xa752])
    | 4 => (limbs [0xce13b29d2d6486dd,0xc00453472bd8ba90,0xe948af000001439f,0xf001381dfabc0056,0x1979fc0053a9529])
    | 5 => (limbs [0xc69fc005355e89f,0x400569954af00000,0xe408be000df91cad,0xf000001601fc0056,0xf4a4abc0053a79c9,0x10])
    | 6 => (limbs [0xcd4a7c004dd78aaf,0xc002cd0dc9f0014b,0xa2589f000d98652d,0xf0014e9bea7c0053,0x9b9fc000009867])
    | 7 => (limbs [0x8113540000022e7b,0xc002ef128ab1941b,0xf436af000000b21f,0xfb035625533c0043,0x4dd2bc000000fa7,0x16])
    | 8 => (limbs [0xa91fc0036b340b7,0xe9d2392d2dd00000,0xb0909f000000189f,0xf0011d4da2bc0017,0x291caf4003dd79ca,0x13])
    | 9 => (limbs [0xcb2af40053a8669f,0xde73855acf300086,0xd2969f000ed5c82b,0xf0005606227c002c,0xd0dd3ac000004367,0x64ab])
    | 10 => (limbs [0xa082bc000003fc7f,0xc002d12b0bb0012a,0x5767b000f39b32d,0xd8a69acb2b3c0000,0x355fa7c0020c1feb,0xb])
    | 11 => (limbs [0x991aec0000070a7f,0xc000000dc77000f3,0x8044c7000001eb9f,0xf000efcdd2bc3704,0xe47faf4000007467,0x8])
    | 12 => (limbs [0xe2eb3de724f25cf3,0xc002eb428bea7548,0xd340cf6fcde4b2b5,0xf00149d27a7e9d45,0x5966b6c0045d39ca,0x79cb])
    | 13 => (limbs [0xc242f40040b0dcaf,0xc0047570aaf00086,0x5574bb000001269f,0xf000000c79fc0032,0x997faf4004aa8e4a,0xe])
    | 14 => (limbs [0x4242bec0d6e374cf,0xc004c08baaf0010e,0x13fc9f0000000697,0xb000001fc9fc0054,0xa9152f80026b034b,0xf])
    | 15 => (limbs [0x192abc00000a187f,0x2cd1029f00138,0x8408bea7490c7fb7,0xf00093d062f40048,0x4ce727c0056e6669,0x14])
    | 16 => (limbs [0x8373d0000001c67f,0xc000007167f1fe32,0x2767f000dac652d,0xf000000e81fc0000,0xa84a2ac000006127,0x11])
    | 17 => (limbs [0x1709f5d4a43358f5,0xc0058c8baaf00000,0x34a7f000000909f,0xf000002719fc0000,0xfc000005027])
    | 18 => (limbs [0xd98adc005170909f,0x80039a486bd000e7,0x8b46f001174bfab,0xf000000cb1fc0000,0x9177a3c000004447,0x15])
    | 19 => (limbs [0x64d2bc0053a45c9d,0xc0045d84aaf00160,0x16abeb134ea2eb3,0xc0003103725c001a,0x6a2eabc7f8ca090e,0x12])
    | 20 => (limbs [0x956a7c000008405f,0xc0000081a7f0014e,0x77eeaf0003485d2e,0xf0014d691a7c0056,0xf99fc0053a6e69])
    | 21 => (limbs [0x29a9fc005814729d,0xc000006ca7700000,0x1b27f0015a6ac27,0x7000001f59fc0000,0xe89527c0037e044b,0x14])
    | 22 => (limbs [0x880a7c000003a27f,0xeb75238bacf0014e,0x27f000000231f,0xf000001059f40000,0xba2eabc000005247,0x15])
    | 23 => (limbs [0xc3729c0021b394bd,0xc004335acaf0010c,0x7c47f0013bc3725,0xf0011749e2bc0000,0xd52da7c0042a1f6a,0x14])
    | 24 => (limbs [0xea1fc002f44b6bb,0x40045d2caaf00000,0x44d69fa8e8309e37,0xf0012904babc0055,0xfcbda7c0046a408a,0x5])
    | 25 => (limbs [0x7dabc000006ec7f,0xc005373849f0007d,0x93748f0000009e97,0xf000b4527aec0056,0x1a51bc000008c87])
    | 26 => (limbs [0x8ac2bc000fb1c6af,0xc00000aea7f0011c,0xd486ee000ee121a7,0xf0011743b2be91c5,0x20c9fc0045d832a])
    | 27 => (limbs [0x9bca5c003ce4b2b7,0x40036b128b3000df,0x24c7f0014e872af,0xf000001e39fc0000,0x1a9bc000003567])
    | 28 => (limbs [0x925a7c0000014a7e,0xc004aa170bb0014e,0xf8baaf79c93c4e3c,0xf000000eb9fc0052,0xe11fc00436296a])
    | 29 => (limbs [0x95ea6c002432d2be,0xc00361278b70014e,0x6e7f00155531a7,0xf001175e22bc0000,0x189b2f40056e5f69,0x8])
    | 30 => (limbs [0xd6b2bc004532caaf,0xc00587a5e9f00114,0x6027f000001519e,0xe00160577abc0000,0x5a2eabc003ea450b,0x12])
    | 31 => (limbs [0x9c82bc004805a2bb,0xc000005147f0014e,0x418bd000c95152b,0xb000aa84a2ec0048,0x28517c002d657ab])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x162bc000007847f,0xc004aa454be00129,0x52b09f00158e97a7,0xb000bfd022e80053,0x2857bb29d3ce49ed,0x8ba3])
    | 1 => (limbs [0xcb4b780045d57abb,0xc0056e554bba7490,0x38ba8f001174232b,0xf000001ab9fc0051,0x3c282cc00000a9c7,0x9])
    | 2 => (limbs [0xd77abc000004f47f,0xc004c370aaf00159,0x9374af000000d19d,0xf000000469fc0043,0x24a9fc000005f07])
    | 3 => (limbs [0x2079fc00439194ad,0xc0000097c7f00000,0x5547f0014d1e727,0xb000001cd9fc0000,0xac9b2dc0037e5a2b,0xd])
    | 4 => (limbs [0x4b4abc0021425cbe,0xec0d588bacf00117,0xe2cae70000007f9f,0xf00144d2da7e29b7,0x449527c000004907,0x14])
    | 5 => (limbs [0x221fc004bb8baaf,0x4000006467f00000,0xd33eaf8babfd21bb,0xf00117521af80045,0xdf52bc00000a4a7,0x13])
    | 6 => (limbs [0x8cba7c0045d73eb7,0xc000004147f0014e,0xf194dc0014e803a7,0xe0014e966a7e9d0f,0x5107afa35204340e,0x8])
    | 7 => (limbs [0x198a7c000008f87f,0xc002ce2ca9f00155,0x3418bd000fa968ae,0xf0000012e1fc0024,0xea1fa3c003a5720a,0x14])
    | 8 => (limbs [0x9502ec005290909f,0xc003a96d6b7000aa,0x5752af00148d68a6,0xf00144d21a7c003b,0x5935b6e9d45d79cc,0xab0b])
    | 9 => (limbs [0x1e89fc000004dc7f,0xc000005967f00000,0x85f89f0014e9a0a7,0xf87eaf4a5bac0055,0x2a4b2bc005130909,0x13])
    | 10 => (limbs [0x2c61fe9d1d8044dd,0xc002ef0dca700000,0x5987f0014bce527,0x30014e93aa7c0000,0x1ba9fde724f486f])
    | 11 => (limbs [0x862274000002ca7f,0xc00433090af00032,0x3767f000000971f,0xf00142d98a7c0000,0xfd5eabc0045d36aa,0x10])
    | 12 => (limbs [0x521fc0056ea389f,0xc0056e6ccb700000,0x2c07f000000e91f,0xf000001351fc0000,0x74a32bc0045d654a,0x11])
    | 13 => (limbs [0xba9fe9d45d0dcc7,0xc000009547f00000,0xb1e2bb000000649f,0xb0000003d1fc0014,0xd9cabe392eb358e,0x13])
    | 14 => (limbs [0xcd62dc001021f8af,0xc001d81949d000da,0x6994af000001121f,0x3a46594113780058,0x1fc9bc003ce49eb])
    | 15 => (limbs [0x57fabe9d3f164acf,0x800581a749f0010e,0x91cabd000880daaf,0xf000594782ec003a,0xe9e527c0041d15ea,0x14])
    | 16 => (limbs [0x8242bc004ca77eaf,0xc000003647f0011a,0x549e9f000001f61f,0xd001080652740053,0xf4112ee9d24325cd,0xa])
    | 17 => (limbs [0xc7dabc004958baaf,0x4004332b0af0003f,0x159abba9b4e921b7,0xf0014be5527c002d,0xe8b7a7c0032544ca,0x14])
    | 18 => (limbs [0x51baf40000036a7f,0xc0024f402be0008e,0xa654af001604b5a7,0xf0000029b97c004c,0x999fc001d83768])
    | 19 => (limbs [0xf91fc001581f6af,0xc0053a8f69f00000,0x5887f0000021e9b,0xf000e15be27c0000,0x34e527c000008047,0xb])
    | 20 => (limbs [0x4d027c004d5986af,0xc0051c0dc9f0015a,0x59009f000001069f,0xf8a68e4b2bb40053,0x4ce0abc000004be7,0x11])
    | 21 => (limbs [0xf01dc004331feae,0xc000006867f00000,0xa6e7f000000e41f,0xf0000009a9fc0000,0xd31fc0053a20c9])
    | 22 => (limbs [0xec17e2e8ca188cd,0xc00588ace9f00000,0x5118b700160685a7,0x70010fc7fabc0038,0x2511fc003662cab])
    | 23 => (limbs [0x921b74000006747f,0xc000003727fa7532,0x9340af000000a29f,0x700117537abc0043,0x509fc0037e2d8b])
    | 24 => (limbs [0xcdd2bc003660bab7,0xc0053573eb700114,0x4527f0010101123,0xd0011757fabc0000,0x20a1fc00523418b])
    | 25 => (limbs [0x1152ec00000b127f,0xc000002627f000bd,0x157abb0014e99527,0x7000002899fc0033,0x168ba7c003a936ab,0x16])
    | 26 => (limbs [0x8e12bc002c8278bb,0xc000002f87f00161,0xd120af000000c91f,0xd0010946227c0045,0x74472bc00239258b,0x11])
    | 27 => (limbs [0x2669fc0000089c7f,0xc000001387f00000,0x3486dd0015616727,0xf000001379fe9d32,0x1669fc004ca6e6a])
    | 28 => (limbs [0x47fa7e9d45d486fc,0xc00239090bd000b3,0x767f9b134a2eb3,0xf000e2d022dc0000,0x1d06274004c35fea,0x15])
    | 29 => (limbs [0xa402bc000000947f,0x4005675acbb0012a,0xd0449fa743283735,0xf0000008d9fc002c,0x591fc0045d204a])
    | 30 => (limbs [0x4a3e80022a0dcb6,0xc0000024e7f5ac4f,0xe044d6000e146227,0xb0014d4a5a7c7f86,0x1ca9fc0053a5549])
    | 31 => (limbs [0x661abc000cd1889f,0x37c7f00160,0x14d69ba7517521b3,0xb001110a82bc002d,0xea4d27c002ff3fcb,0x14])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x82423c0038b4d6b7,0xc000006be7f0014e,0xd77eaf0013b831a7,0xf000000d09fc0045,0x75cfa9c0028950aa,0x11])
    | 1 => (limbs [0x90daf40053a65c9f,0xc000008467f0014e,0xd486de0000029d17,0xf000000c01fe9d45,0xd5f527c000002c67,0x14])
    | 2 => (limbs [0xe01fc0043379caf,0xc004ef0ca9f00000,0x36fca70014e90627,0xf0010fca5abc0045,0xb8a5abc0012e23c9,0x10])
    | 3 => (limbs [0x5f9fc0056e4d69f,0xc0045d3baaf00000,0x4388af000001e61f,0xe0010fd0dab4004a,0xa97faee850ff1f6c,0x11])
    | 4 => (limbs [0x1e19fc0000076a6f,0xc003ce138b300000,0x9267f000e74dd2d,0xd0000019e1fc0000,0x2819fc0053a45cb])
    | 5 => (limbs [0xd7a2ce9d2432cadd,0xc0053a5549f000e7,0x98baaf000002519f,0xf000002bd1fc0047,0x1a09fc0000035a7])
    | 6 => (limbs [0x9f9fc00000a987f,0xc003ea1889f00000,0xa665f000001921f,0xf0012d62eabc0000,0x2109fc000000527])
    | 7 => (limbs [0x4c52bc0048073eb7,0xc0000090a7f00117,0x32b0dd000000c19f,0xb0010cd552ee9d24,0x1279fc004aa57ab])
    | 8 => (limbs [0x4a5a7c000002a67f,0xc0058173eaf000de,0x9128ab0011743a2b,0xf00126a402bc0043,0xed2dabc0052f2b09,0x12])
    | 9 => (limbs [0x8ff2dc0043979caf,0xc00523454be000eb,0xe366b7acf4e96b36,0xf000f217faec0037,0xcff3e4000009207,0x5fe9])
    | 10 => (limbs [0x6702bc0053a33e9f,0x2a325cbb00160,0xb3f4bd5feb5921be,0x7716bfcd03cc0021,0x74b4b3c0014b1eab,0xa751])
    | 11 => (limbs [0x23b9bc000002687f,0xe91c5d2cacf00000,0xa2949f001605bf2d,0xf0006e86227c0053,0x2c21fc000001c87])
    | 12 => (limbs [0x5d4b9c00000afa7f,0xc00249374af99517,0xb194ec000df9b92d,0xf000001f99fc7f8f,0xa50a2dc0050b8baa,0xe])
    | 13 => (limbs [0x927bcc00453258af,0xc005132d29fafaf3,0x44d6cf000000641f,0xda2f0e49e33eb74a,0x98952ee9d1d801ad,0xa])
    | 14 => (limbs [0x281fc000004027e,0x80053a5c8bd00000,0xae27f0003fc1a2b,0xb000ba8e52ec0000,0x6817c004a05feb])
    | 15 => (limbs [0x1741fc004ca820af,0xc0046a374af00000,0x4fc7f00160624a7,0xf001174652b40000,0x2521bb8003e57baa,0x8bb1])
    | 16 => (limbs [0x12e17ec09ba2cacf,0xc0042e24eaf00000,0x6687f000000fd9f,0x3000001689ec0000,0x4cab2bde72ff5b8f,0x11])
    | 17 => (limbs [0xcfaf80016508c9f,0xc005586f69f00081,0x80e7f0000020e9b,0xf000002629bc0000,0x7624b3c000009fa7,0xb0d1])
    | 18 => (limbs [0x4d62dc005540449f,0xc005130908f000ea,0x4867f000000959f,0xf000df82429c0000,0x6131abc0000012a7,0x13])
    | 19 => (limbs [0x921b74002aa486b9,0xc002ef1feafa74f3,0xb354bb000001991f,0xf0014e9ee27c002e,0x17f1fc000002167])
    | 20 => (limbs [0xcb2b3c0053a1829f,0xc001d81fe9ea4714,0x45b2bb0014287da3,0xf0000024f9fc002f,0xa43725c000000b07,0x14])
    | 21 => (limbs [0x4f0abc650c4090cd,0x8000007667f00117,0xb872af0008a0e52f,0xb0000016f1bc0048,0x7cd02dc002aa044b,0xe])
    | 22 => (limbs [0xc89a7c0038733cb7,0xc0000066e7f00145,0xa89a9f000dac242d,0xe000830ac2f40053,0x6c6227ec0a2a374e,0x9])
    | 23 => (limbs [0x2781fc0038517ab7,0xc0053a7e89f00000,0xd36eb7000002269f,0xfa74b44b2b6c0039,0x16e1fc000002867])
    | 24 => (limbs [0x8aba7c002d10dcb3,0xc002f4352bb0014e,0x5486af0015625223,0xf001534b4a7c0048,0x75a12bc005232ca9,0x11])
    | 25 => (limbs [0x84a2ac003ce1eab7,0x40045e8baaf000d2,0xf278f30008e4dd2f,0xf000e1d2dadde724,0xf69bc000008c07])
    | 26 => (limbs [0x4cfa7c003e5486bd,0xc0000000c5f0014a,0x5567f000d984a2c,0xe0000010b9fc0000,0x829fc003a9428b])
    | 27 => (limbs [0x8e727c005819b0af,0xc0023038abe0014e,0x6554b3000001ec9f,0xf8baea4d639c0036,0x4b1fc005283749])
    | 28 => (limbs [0xc9733c0000014c7f,0x40058da749fa270c,0xc0449d00096d062f,0x7000ba0dd2ec0020,0x18e9fc00303486b])
    | 29 => (limbs [0x921bf0005152789f,0x80036b5acb3752b5,0x3227f8ba90d153b,0xf0010e4972bc0000,0x629abc0045d038a,0x16])
    | 30 => (limbs [0x151fc0053a1949d,0xc005137d49f00000,0x3707f000000f31f,0xf000c94e12bc0000,0xfc6227c0000067e7,0x3])
    | 31 => (limbs [0xd152f8000000967f,0x40036b374b700090,0x40dcb38ba3283739,0xf001175152f80009,0x444a2ec0000070c7,0xb])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x97a2ec0045d55aaf,0xc003e570ab70012a,0x34beaf000001f09f,0xf8badac9e39c0043,0x2239fc0043f278a])
    | 1 => (limbs [0xa8ba7c0045d7b8af,0xc001e10c6bd0014e,0x5c07f000af521ae,0xf0011ee2eabc0000,0x6d0aaf40000087e7,0x8])
    | 2 => (limbs [0xce53cc0048087eaf,0xc005132969f79c93,0x3194af000000131f,0xf000840dd2f80045,0x7521b70004ca64aa,0xa751])
    | 3 => (limbs [0x1c5adc0046a25caf,0xc0053a26c9f00156,0x7a469f000aa935ae,0xf000eed1caf40056,0x98d62dc00439194a,0xd])
    | 4 => (limbs [0x5972bc00000b007f,0xc002b8486be00117,0x31889f79ce157fbc,0x3000bf121af40052,0x5d92a7de724f194f,0x14])
    | 5 => (limbs [0xe21fc000005487f,0xc00523570be00000,0x3387f000002659f,0xea7490c653740000,0xec9fc0045d15ea])
    | 6 => (limbs [0xe2ea7c002d1472bd,0xc0000045a7d0014b,0x15e7f0015ba392b,0xf0015b9bc2dc0000,0xbe19abc005690dc9,0x12])
    | 7 => (limbs [0x1db1fc0053a4869f,0xc0000002c7f00000,0xd892af0011c998ab,0x70015611eaf40045,0x2b1fc004ca55ab])
    | 8 => (limbs [0x1739fc0000093a7f,0xc0036b6d2b700000,0x40dcd30014721fa3,0xf0011c8a5abe9d09,0x921fc00000a447])
    | 9 => (limbs [0xaaa7c0000060677,0xc000000cc7f00148,0xe49ef30014e85c27,0xb0014e82d27e4d3c,0xf4e52ec002eb25cb,0xa])
    | 10 => (limbs [0x8d62ec002bd24ebb,0xc000007f67f000ba,0xd672af000000871f,0xf0014e8b2a7c0045,0x51fc0053a41c9])
    | 11 => (limbs [0x24d1fc000001aa6f,0xc000001987f00000,0x4752b700161a2eab,0xf000e7dc82bc003c,0x1651fc0053a49e9])
    | 12 => (limbs [0x1fc1fc000008367f,0xeb73856f2d700000,0xe752e7000001421f,0xf79c93c243ce2ebc,0x15b1fc000003ea7])
    | 13 => (limbs [0x1aa27c000006d677,0xc005132b09f000d6,0xc87f000000139f,0xf00031057a7c0000,0x741b2bc000009287,0x11])
    | 14 => (limbs [0x1b19fc0050a1f6af,0xc000008547f00000,0x8087f000000809f,0x7000650652740000,0x2849fc004ca716b])
    | 15 => (limbs [0x16d1fc0037e194b5,0xec345d486ee00000,0x7b67f0000003d9e,0xf000001871fc0000,0xfc1123c000005ee7,0x10])
    | 16 => (limbs [0xdbaf800453472ad,0xc005811269f0008a,0x9752af001175c2ab,0xf000002b217c0043,0x8e24a7c0056ea269,0x14])
    | 17 => (limbs [0x1459fc000006567f,0xc0053a9009f00000,0xd32eaf79ce1527bc,0xf000c95022f80045,0xa8e12f80000049c7,0x8])
    | 18 => (limbs [0xd01af8005585acbb,0xc0053a9d49f0009a,0x15deaf000002801f,0xfa6b174dd33c0033,0x91c2abc0000048e7,0x12])
    | 19 => (limbs [0x4a3a7c005812d29f,0xde724f2caf30015a,0x6d07f000000839f,0xf000001e71fc0000,0x622eb3c0053a6489,0xb0d5])
    | 20 => (limbs [0x2c51fc0045d15eaf,0xc000004627f00000,0xa2a5f0010cd92ab,0xf000001c21fc0000,0xfd77b3c000007b47,0xa74b])
    | 21 => (limbs [0x968aec0057974a9f,0xc00586374af0012e,0x2a87f0000021e9f,0xd00114ca5abc0000,0xad2daec000ca068a,0xb])
    | 22 => (limbs [0x5c5a5c000000de7f,0xc000000167f0014a,0xc28cbd00130c3729,0x5000cc566a7c0020,0xa82327dbf2392caf,0xf])
    | 23 => (limbs [0x1749fc0000051a7f,0xdcfaf4374f300000,0xc57a9f0014de2ea7,0xf000df8b2adc0051,0x44dd27c00423194a,0x14])
    | 24 => (limbs [0x87da7c000003047f,0xc004c32b0af0014e,0x8030bd000000289f,0xf00132924abc001d,0x1391fc000005607])
    | 25 => (limbs [0xc7db3c005693589f,0xc0053a25c9fa143f,0xa0ec9f00117575ae,0xd0000012b9fc0053,0x3927b4c001f41cab,0xa74f])
    | 26 => (limbs [0x26b9fc000000a87f,0x69d36b278d700000,0xd494afb034e921b7,0x70014d5f8a7c0045,0x1f9fc0000017c7])
    | 27 => (limbs [0x2049fc00558aa89f,0xc000009b47f00000,0x40908f000000511f,0xf00148e89a7c000c,0x98952dc0025b1309,0xd])
    | 28 => (limbs [0x21ade9d2432d2fc,0xc002b14b6be000d1,0x72b0b7000002c39f,0xe0000021d9fc0037,0x449e2ee94a04340d,0xb])
    | 29 => (limbs [0x97fabc000002366f,0xc002eb0dcbb0011a,0x62c7f001561c82b,0xf000000da1fc0000,0x29fc000002e07])
    | 30 => (limbs [0xde72bc0056925c9f,0xc000001847f00114,0x4a749f000001719f,0xf00145c9b27c0055,0x23d1fc005693749])
    | 31 => (limbs [0xc8527c005179949f,0x9f53ce49ef300052,0x33e8bd0008a87faf,0xf000000129fc0024,0xa6652bc0000001e5,0x15])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0x125abe9d45d486dd,0xc00000a487f00126,0x7307f0011c8aeab,0xf0000022e9fc0000,0x3c1fc000000ce7])
    | 1 => (limbs [0xe392bc0057d8baaf,0xc000003ec7f0014b,0x3384ee000001a99f,0xfa74ea4d635e2ea4,0x75f533c0043f216a,0xa751])
    | 2 => (limbs [0xc652b400325428be,0xc0000092e7f00114,0x1994af0010100b2b,0xb000001df9fc0058,0x6c652f4002eb1b0b,0x8])
    | 3 => (limbs [0x47faec005542789f,0x80053a4de9f000af,0x53a7f00130c7fab,0xf001175fa2bc0000,0xa8dbaf8000001287,0x8])
    | 4 => (limbs [0x5132bc00214340be,0xc002393fabd00160,0x94b4bb0000029a97,0xf0014e80b27c003a,0x6e61abc000480448,0x13])
    | 5 => (limbs [0x41a2bc004df986af,0xc003902a0af00117,0xa2caaf0000002a9f,0xf000002429bc0046,0xd9fc00000a685])
    | 6 => (limbs [0xe59fc004e90909f,0xc0053a0909f00000,0x5486dc0000000b9f,0xf000001d51fe9d38,0x4c972bc004c349ea,0x11])
    | 7 => (limbs [0x1d4abc000009b87f,0xc0017f1f6af00111,0xa08c9f000001b01f,0xe0006e86827c0053,0xf19fc00529408b])
    | 8 => (limbs [0xa5a7c0051125c9f,0xe2ea433fcee00155,0x3866af0000007e1f,0x70011c87fabc0051,0x10e1fc0012e234b])
    | 9 => (limbs [0x2ae1fc0056e986af,0xc000005bc7f00000,0x25e7fa751759533,0xf000001f71fc0000,0x1449fc000009927])
    | 10 => (limbs [0x50dae4001651fa9f,0xc0053a8baaf000af,0xec7f000000f89f,0xe000f9577abc0000,0xe9552ec00202340b,0x14])
    | 11 => (limbs [0x831a7c005071fe9e,0xe2e8ca044cd0014e,0x1947d0000008d1f,0x7001290b12bc0000,0x74652bc003ce672b,0x10])
    | 12 => (limbs [0x51527c001bb0448f,0xc0000015c7f0014d,0xd194cd0000029497,0xf000ea5b32de9d45,0xc6227c000009de5,0x9])
    | 13 => (limbs [0x1a71fc000005e47b,0x80036625cb700000,0x6a47f000f39102f,0xba7525a2eb3c0000,0xf8ab2dc002a8394b,0xd])
    | 14 => (limbs [0x1ee1fc00433254af,0xc005162b09f00000,0xe87eaf001175d12d,0xf000c550daf40056,0xaf9fc005351a49])
    | 15 => (limbs [0x4102bc000006aa7f,0xc0056b8ba8f00117,0xf4c0af000dac2429,0xf000002809fc0043,0x75062bc0000011e6,0x11])
    | 16 => (limbs [0xe522bc0026b0d89f,0xc000005747b00148,0x9027f0014e80e27,0xf000002ad1fc0000,0xa892aec0000077a7,0xa])
    | 17 => (limbs [0x6152bc00214128ba,0xc0000011c7f00117,0xa8989f00130927ad,0xfb114e8dd33c0053,0x25a9fc000006527])
    | 18 => (limbs [0xcac3b8000003547f,0xc00000ace7f8ba90,0x41fe9f000000d117,0xf00156219abc0055,0x755eabc004472aaa,0x11])
    | 19 => (limbs [0x3daec0053a8d4af,0x8003900dcaf000bd,0x13e7f000804d02f,0xf000002b21fc0000,0xfc9fc005359549])
    | 20 => (limbs [0x862274005164b69f,0xe2ea43194ee0014e,0xf486ee0000002e9d,0xe000f39a7ade2ea4,0xd69d27c0046a1fea,0x15])
    | 21 => (limbs [0x1152f80021b0dcb5,0xc0053a73e9700120,0xf374af0003ec7aab,0xf00151d0627c002e,0x2191fc000006e27])
    | 22 => (limbs [0x927aec0039f2b0b7,0xc005811889f000aa,0xa64acf0011a8652b,0xf00156297a7e9d4a,0x74bfabc00439358a,0x11])
    | 23 => (limbs [0x81123c002ff454be,0xdd4b9070ae70011c,0x66a7f000000ab1f,0xfb0d4ea2eb3c0000,0x1c19fc000000445])
    | 24 => (limbs [0x1909fc000007ba6f,0xc004d470aaf00000,0xd64acf0000005b1f,0xf000001611fe9d45,0xbd97c004b45ac9])
    | 25 => (limbs [0x566a7c0056e9829f,0xc005212ca9f000e1,0x2607f0010fc4a2b,0xf000002549bc0000,0xe90a2f8000008ee7,0x14])
    | 26 => (limbs [0x1b31dc0046a752af,0xc000007327f00000,0xf26cf300130d21ab,0xf000000269fde724,0xe84727c0046a79ca,0x14])
    | 27 => (limbs [0xc4a3b80036b5feb7,0xc0053a4709f8ba90,0xe6729f001606352b,0xf0014e8e8a7c0056,0x607dabc000009ec7,0x15])
    | 28 => (limbs [0x2f9fc0053a1429f,0xc0032a374af00000,0x53a29f0000007b9f,0x7000ca8e12bc0053,0xe4d627c0039f296b,0xd])
    | 29 => (limbs [0x2479bc000002067f,0xc005816d6b700000,0x3296ee0011747dab,0xb0014d535a7e2ea4,0xa9d1adc0010b1e2b,0x12])
    | 30 => (limbs [0xcb5a7c0054ca6a9f,0xc002d6470be00145,0xc4b4bb000000369f,0xf000f39722cc003b,0xcc9733c0045d496a,0xa750])
    | 31 => (limbs [0xc21fc004bb4c6af,0xc002ff5acbb00000,0x1f47f000000b09f,0xf000000021fc0000,0x1f81fc0053a9769])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0x10d9f40053a9488f,0xc000002ce7f00000,0xd892cf0014d4e527,0xb000e157a2ee9d45,0xd25abc003315e8b,0x13])
    | 1 => (limbs [0x97fadc0053a8fc9f,0xe2ea2a374ee000d9,0x7827f000002731f,0xf0010cc972bc0000,0x1dd1fc0045d6e6a])
    | 2 => (limbs [0x97a2ec000001787f,0xc0053a28c9f0015b,0xf454be001174e8ab,0xda7532a2eb3c0024,0x441fc0039a5feb])
    | 3 => (limbs [0x1479fc0057da749f,0xc004100d0af00000,0x13c7f0015562ea7,0xf00130cdd2bc0000,0xfa2eabc0053a6f69,0x11])
    | 4 => (limbs [0x2389fc005544b69f,0xc000002807f00000,0x44e7f000000291f,0xf0006506527c0000,0xaca0aec0045d64aa,0xb])
    | 5 => (limbs [0x4a2f8004e0752b7,0xc0046a716b700081,0xf2d2d70013287dab,0xf000f712b2ee9d37,0xb81125c0000052e7,0x1])
    | 6 => (limbs [0xe99fc000001067f,0xe2ead64c6eb00000,0x907f0000018f97,0xa194250373c40000,0x710daf575a14358f,0x14])
    | 7 => (limbs [0x992abc0000068c7f,0xc0052f33a9f0011c,0xa486ee0014e8bfa7,0xf000001289fe2ebe,0x7c8d2dc00517872a,0x4])
    | 8 => (limbs [0x5f8abc0043626caf,0xc0053a44c9f00117,0xa6b09f000000d71f,0xf00132975aec0053,0xb51fc0045d3b2a])
    | 9 => (limbs [0xc9cabc003225a2bb,0xc000000265f00114,0x2547f001176272b,0xf0000012a1fc0000,0x746223c005547e89,0x11])
    | 10 => (limbs [0xd75aec000001f67f,0x4002ff486bd00158,0x1aa7f00042c74af,0xf000000de1fc0000,0x2149fc0000065a7])
    | 11 => (limbs [0x9fba7c000000127f,0xc003ce1889f0014e,0x70aafa7515cb4b3,0xf0008109e2f80039,0xe521af4000004d07,0x15])
    | 12 => (limbs [0x41133c0014b1f6af,0xc005540dc9fa7517,0x4c27f0014ea29a7,0xb000c8cff2ec0000,0x1891ec003315a29])
    | 13 => (limbs [0x2c19fc000005867f,0xc000008cc7f00000,0xe01a97000000701f,0xe000a707dabc0006,0xfd21be40014b0c0b,0x954b])
    | 14 => (limbs [0x59533c0053a5c89f,0xc0000044c7fad717,0x9e7f000df8972d,0x7000000141fc0000,0x7527b3c0037e258b,0xa751])
    | 15 => (limbs [0x1291fc0039f4b6b7,0xdb32aa25cf300000,0x849eafb035b9c2b5,0xf000d747fab80049,0xd79fc000002126])
    | 16 => (limbs [0x921abc000004b47f,0xc0000077c7f0011c,0x9587f000001f79f,0xfa74b5921bf00000,0x1b39fc0045d078a])
    | 17 => (limbs [0x8d02dc005350449f,0xc000000787f000df,0x4027f000002b59f,0xe00132860abc0000,0xe81327c0022a44eb,0x14])
    | 18 => (limbs [0x629abe9d45d486cf,0x80053a3949f00117,0xd486ce000e15152f,0xf0003ec242be9d45,0x75942bc000007a47,0x11])
    | 19 => (limbs [0x1ea9fc003250d0af,0xc000008fa7f00000,0x34c4af001258dd2b,0xf0012692dabc0045,0x1321fc0046833ea])
    | 20 => (limbs [0xba1fc004c32ca9f,0xc004b48ba9f00000,0x67c7f000001301f,0xf00117400abc0000,0x4e9fc0053a36a9])
    | 21 => (limbs [0xe8ba7c000002b47f,0xc000004467f0015c,0x49948fa751743733,0xf0014a5c5adc0055,0x2199bc0043d296a])
    | 22 => (limbs [0x1ee9fc00312486bb,0xe2ea6b2cacf00000,0xc7d49fa751741a33,0x7000002619bc0051,0xc4a365c2b7e6f2d,0xa749])
    | 23 => (limbs [0x2b79fe9d24301add,0xe9d46a340cf00000,0xa5de8f0004f0882b,0x70014e991a7c0053,0x1521bf0001d80dc9,0x752e])
    | 24 => (limbs [0xe9fe9d45d25ccf,0xc004c3900af00000,0x6374bb000dad2b2d,0xf0010cd7fabc002a,0xa521b74000004247,0xa74e])
    | 25 => (limbs [0xd21bb8000002507f,0xe9d214358de8ba96,0x52d8b7000000b91f,0xf0014e889a7c0038,0x50d63b80053a8ae9,0x8ba8])
    | 26 => (limbs [0x112ec000002967f,0xc000003ee7f000bd,0x58ba9f000000d81f,0xf000dac652d40053,0x2491fc000002887])
    | 27 => (limbs [0xd8fa7c000005287f,0xc003ce716b7000c8,0x5907f000dad6b2d,0xf0014d44a27c0000,0xc4a2ac0053a2729,0x13])
    | 28 => (limbs [0xc242b4005542b09f,0xc000003d67e00086,0x95fedd0015522eab,0xb000000bf9fe9d3a,0xce52f80045d57aa,0x8])
    | 29 => (limbs [0x1151f80045d292af,0xc004928baaf00000,0xc47f00117619ab,0xf0010e592abc0000,0x9a2eabc002ef4d6a,0x13])
    | 30 => (limbs [0xc113740053a4729f,0xc004531feaea7490,0x96fcb7001174192b,0xf000000659fc003a,0xb07fabc00453044a,0xf])
    | 31 => (limbs [0xa4f27c002ef194ad,0xc000000927f0015b,0xa0dcb50011742d2b,0xf00144e19a3c000c,0xe906274000001f07,0x14])
    | _ => 0
  | 7, j =>
    match j with
    | 0 => (limbs [0x1b32dc0049644caf,0x4000000807f00120,0xd194af000864a4af,0x7000810552f80045,0x5b9fc0036b0b8b])
    | 1 => (limbs [0x17b9ec000001885f,0xc000002b07f00000,0xb2aab70000019e9f,0x7000000489fc0036,0x1037354004530dca,0x1943])
    | 2 => (limbs [0xc1a2b8000005367f,0xc0036b64ab70005f,0x91e7f000f39bf2d,0xb000000ea9fc0000,0xce182bc00256340b,0x10])
    | 3 => (limbs [0xcd02f400214090be,0xc000000847f00086,0x5296d7000001ad1f,0xe000002939fe8e38,0xd13374000ff0449,0xa749])
    | 4 => (limbs [0x927abc00472354af,0xc000004587f0011c,0x3188af000002259f,0xe0000028b97c0042,0x1361fc004391fea])
    | 5 => (limbs [0xc283cc000001d47d,0x8000004747f79c93,0xa8ceaf000001599f,0xf0014bd9a27c0046,0x5e9fc0053a0169])
    | 6 => (limbs [0xa2eb3c000002f86f,0xc002aa394bbb034e,0xf044ce0000002e1d,0xfa74b9127b762e8f,0xb99fc0045d24aa])
    | 7 => (limbs [0x50a2f9ee3ce49ef3,0xc000ca0449d00160,0xe5f89f000002689f,0xf000f390a2f80056,0xe9d427c00578a749,0x14])
    | 8 => (limbs [0xd152fa9d22a374de,0xc0053a0249f00096,0xa66a9f000bacd62e,0xe00144c93a7c0053,0x309fc00213358b])
    | 9 => (limbs [0x6a3c00000b047f,0x8000003987f00012,0x1347f000cc5152f,0xe000001629fc0000,0x24b1fc00480454a])
    | 10 => (limbs [0x81fc000004847f,0x8000007947f00000,0xa8e48f0008a81127,0xf000000429fc0053,0x50652f00052f39e9,0x8])
    | 11 => (limbs [0x5152f8000006c47f,0xe2eb31486ee00160,0xa6f09f000001c09d,0xf00161aac27c0053,0xe4812f4000002fc7,0x8])
    | 12 => (limbs [0x9fba3dd4b90358e7,0xc000004167f0014e,0x51ccbd000000ee1f,0xe0012917e2bc0016,0x29c82be2ea38394e,0x13])
    | 13 => (limbs [0x1029fc005564ce9f,0xc0000030e7f00000,0xb272b7000bbc112b,0xb001561bca7c0036,0x1f49feac5235acd])
    | 14 => (limbs [0x2061fc000000467f,0xc0045d2acaf00000,0x5467f000e3cd42d,0xb0014e87dabc0000,0x506c2fa9d2ff5acd,0x8])
    | 15 => (limbs [0x1441fc00418128af,0xc000ff194bc00000,0x1167f000001f51f,0xf0003847027c0000,0x106027c0050b7d8a,0x3])
    | 16 => (limbs [0x591f8005133409f,0xc003cb49eb700000,0xe5b8b7001618b2a7,0xf00148e1fabc003c,0x74fa2b8002ef0448,0x11])
    | 17 => (limbs [0x555a7c000002cc7f,0xc000003827f000b3,0x441cbe0005fc1123,0xf0014ea6127c0021,0xc243740053aa5e9,0xa749])
    | 18 => (limbs [0xcb2abc005585e8bb,0xc002931949f0010c,0xc24abd001175bf2b,0xd000de49727c0020,0x2c59fc00239044b])
    | 19 => (limbs [0xca4abc000008627f,0xc0053a866af00130,0xa4e5f0012a99cab,0xfa53174d033c0000,0xe1c2a7c0037e4d69,0xe])
    | 20 => (limbs [0x2d9fc000005a07f,0xc0000005e7f00000,0xe044c70009acb2a7,0xf000dac7fada2e86,0xd62eabc0000066c7,0x15])
    | 21 => (limbs [0x4e52bc0022a194bc,0xc0024f0cabb00117,0xaac7f0014ea3ca7,0xf001621f8abc0000,0xe8ab27c0053a07c9,0x14])
    | 22 => (limbs [0x86527c005235a29f,0xc0051c9009f0014e,0x34e7f000001e31f,0xf0015a47fa780000,0xa42423c0053a6fc9,0x15])
    | 23 => (limbs [0x2ad9fde73a9486f5,0x40053a2049f00000,0xd796af0008e41127,0xf000002b41fc0045,0x7489abc000004607,0x11])
    | 24 => (limbs [0x969fc0046a64aaf,0xe2ead12caeb00000,0x5587fa751746533,0xf000000619fc0000,0x399badc000005a27,0xf])
    | 25 => (limbs [0x127af400589a749f,0xc0000063c7f000b8,0xa67f0014e84a27,0xf000000801fc0000,0xa95eaec000001827,0xf])
    | 26 => (limbs [0x50a2f000000b107f,0x8002142cabe000ea,0x3648af00117521ab,0xf0016061cabc004c,0x3b9fc0045d0c6a])
    | 27 => (limbs [0x51ca7c0039f64aaf,0xc000001ce7f00160,0xf1f6cf0000005d9e,0xf0001c4352be9d0f,0x762633c000007c87,0xa751])
    | 28 => (limbs [0x219abe9d243296dd,0xc0053a0789f00161,0xf486af000b4521ae,0xf000002391fc002e,0x2031fc0011f23c9])
    | 29 => (limbs [0xd382ec005816ccb7,0xc005112b09f000bf,0x4b6bd000b44812e,0xf0000028817c002e,0xfd98abc004ca8a6a,0x10])
    | 30 => (limbs [0xae9fc00579a9a9f,0xc0045d066af00000,0x224eaf0000010b1f,0xf0013d04027c0047,0x1e9fc000000267])
    | 31 => (limbs [0x209fde72e449ef3,0xc000009d07f00000,0xd418ad0014a5d4a7,0xd000fd0dd2bc0045,0x75e02bc001021ccb,0x11])
    | _ => 0
  | 8, j =>
    match j with
    | 0 => (limbs [0xf1fc003812d6b7,0xc000000e07f00000,0xe5c8bb000aa921ae,0xf0014e81a27c003c,0xf8b2b5c0045d472a,0xa46d])
    | 1 => (limbs [0x1132bc000004f07f,0xc005472789f00120,0x4827f000000c31f,0xb0012a80fabc0000,0x75a0abc002eb5d2b,0x11])
    | 2 => (limbs [0xd7fabc005584f8bb,0xc003df5deaf00114,0x747f000000ac9f,0xf0000010b9f40000,0x8cb5a7c0045d2c6a,0x14])
    | 3 => (limbs [0xc653c40057da469f,0xc000000fe7f79c93,0x7f0012022eab,0x300130d34abc0000,0x3927bcec0bce49ef,0xa74f])
    | 4 => (limbs [0x9c1fc005131949f,0xc004801889f00000,0x3dc7e0015029d27,0xe0000011f9f40000,0xa9022f92da2a374e,0xf])
    | 5 => (limbs [0x2f1fc0056ea749f,0xc004d56f6af00000,0x6a87f000000631f,0xf000000b11fc0000,0x99552dc000002da7,0xd])
    | 6 => (limbs [0x5b32dc002ef2caaf,0xc0043f49eaf0015c,0x124ab7000000a41f,0x3000810372f80036,0x5968aede724f090e,0xb])
    | 7 => (limbs [0x1152f80039f194b7,0xc0022a2b0be00153,0xa8329f000becb2a7,0xf00130dbdabc0053,0x1789fc0000008e7])
    | 8 => (limbs [0x624b3e2ea43142ee,0xc0043f878afb0317,0x84d6af0014f69d27,0xf000000479fc004b,0x5d7fa7c000005c87,0x14])
    | 9 => (limbs [0x5152b8000004407e,0xc00586a749f00117,0xa749f000d988fad,0xf000002799fc0058,0x39c2adc001651889,0xf])
    | 10 => (limbs [0xd77abc0045d3b08f,0xc003ce472bd00148,0x5374cf000000409f,0xf000aa893aeec0d3,0x7c7aadc004ca8fca,0xd])
    | 11 => (limbs [0x601fc000009427f,0xc0000038e7f00000,0xd6b0af0011c89e2b,0xf000000491fc0045,0xe4b2abc0000002a7,0x10])
    | 12 => (limbs [0x460abc0038933eb7,0xc004a4662af00109,0x10449b000001401f,0xf000001259fc002d,0xcd552bc000006e87,0x10])
    | 13 => (limbs [0x89fc000002447f,0xc0000014e7e00000,0xf49ef3000000109f,0xf0015b93827de73b,0x342bc00000a325,0x12])
    | 14 => (limbs [0x88fa7c0045d59aaf,0xe9d45d2cacf0014e,0xe752d70015b64027,0xb001175722be9d3c,0xb857af8003db5a2b,0x4])
    | 15 => (limbs [0x1e5abc002cd4d69f,0xc000003bc7f00129,0x407f000bbce52b,0xf0016067527c0000,0x5527a7c000004707,0x14])
    | 16 => (limbs [0x199fc000004fe7f,0xc00000a767f00000,0xd486ee0003ec7a2b,0xf000002c71fe6c45,0x15eaec0000027c7,0x12])
    | 17 => (limbs [0x2611fc0046a194ad,0xc0010b2149f00000,0xb2ca9f000fa9b32d,0xf0005940b2f8004f,0x95082f8000001b47,0xc])
    | 18 => (limbs [0xc9fde724f36af3,0xc0000085a7f00000,0xd49ebb000f396e2c,0xb000000319fc002b,0x1231fc00417128a])
    | 19 => (limbs [0x857a7c0046a0dca7,0xc0000074e7f0014e,0x3487f000000181f,0x700090c31af40000,0x280c2f4003ce49eb,0x7])
    | 20 => (limbs [0xc372bec0d6e954cf,0xc000006247f0003e,0xf2ca9f0014e80227,0xf0010cc962bc0026,0x161fc000000285])
    | 21 => (limbs [0x949fc0000032a7f,0xc000009306f00000,0xf5deaf000000db1f,0xf0014e9a7a7c002f,0xcdd3740052f6629,0xa749])
    | 22 => (limbs [0x1609fc003794ac9f,0xc005645de9f00000,0xc272bd0000028c9f,0xd000000cb9fc0020,0x222eabc003a9436b,0x12])
    | 23 => (limbs [0x9e27c002de49eaf,0xc0048f8e4af00147,0x93409f000000019f,0x70000023f9fc0037,0x409727c0000071e7,0x14])
    | 24 => (limbs [0xc7fab8003bc6f29f,0xc0057a79c9f000bb,0xba7f000002341b,0xf000f3977abc0000,0x1f19fc001f01f6a])
    | 25 => (limbs [0x40727c000008927f,0xc00000ae87f0014d,0x1047f000001169f,0xfb02e7cdd39c0000,0x1931fc000fb044a])
    | 26 => (limbs [0x2821fc005139009f,0x8000008987f00000,0xa374be5feb5921be,0xd00144c7fa7c0022,0x8525af69d496486d,0xb])
    | 27 => (limbs [0x27717c0053a7349f,0x4002ff350bb00000,0xa467f0008e4ac2f,0xb0009acb5a7c0000,0x9b1fe1cad6278e])
    | 28 => (limbs [0x62ea3c000002b67f,0xc002ff436bd0014d,0xa64a9f0013612dab,0xf000bd0372ec0053,0xba2d2bc0051c5fe9,0x15])
    | 29 => (limbs [0xc41fc002b149ebe,0xc000008007f00000,0x1866af000000f69f,0xf001175caabc0058,0x29c1fc000004b07])
    | 30 => (limbs [0x5d12beaa45d4b6cf,0xc002cd1009f00117,0xa0dc97000bc577ab,0xb0000016b9fc0053,0x2be1feac3315acd])
    | 31 => (limbs [0x9d4a9c000006f85f,0xc0053938e9f0011c,0xa5deaf000000e19f,0xf0010fc93abc003e,0xd521a7ec0d3a374c,0x14])
    | _ => 0
  | _, _ => 0
private def states6 (i : Nat) : Nat :=
  (states6Blocks (i / 256) (i / 8 % 32) >>> (42 * (i % 8))) &&& 0x3ffffffffff
private def jumps6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x60040030008000,0x8008060])
    | 1 => (limbs [0x48000000004,0xb0050])
    | 2 => (limbs [0x340078008054008,0x10038])
    | 3 => (limbs [0x2017009801801f,0x140000014])
    | 4 => (limbs [0x560640084014000,0x1c817805e])
    | 5 => (limbs [0x200000080000c4,0xe02e4142])
    | 6 => (limbs [0x6018006001c01e,0x5e8000080])
    | 7 => (limbs [0x60050018236000,0x110078008])
    | 8 => (limbs [0x4e002050402c098,0x28])
    | 9 => (limbs [0xe000000008c15d,0x100b809c])
    | 10 => (limbs [0x412481d0124034,0x17092c038])
    | 11 => (limbs [0x20700208000018,0x80a04000])
    | 12 => (limbs [0x8023001803c00c,0x30238008])
    | 13 => (limbs [0x3014d801000000a,0xc01a0020])
    | 14 => (limbs [0x14158800803c0c4,0x10028000])
    | 15 => (limbs [0xd0008028006,0x18])
    | 16 => (limbs [0x1215b808001c000,0xa0030048])
    | 17 => (limbs [0x30f0010c040302f3,0x80020000])
    | 18 => (limbs [0x1e003001073a38b,0x3400f8004])
    | 19 => (limbs [0x3c5002001000002a,0x170118018])
    | 20 => (limbs [0x3e11e88110020014,0x1a0010024])
    | 21 => (limbs [0x401901407ee00c,0x10008000])
    | 22 => (limbs [0x2e00e0168048002,0x10030856])
    | 23 => (limbs [0xd8936481,0x2678098000])
    | 24 => (limbs [0x503007021801c4ff,0x50178000])
    | 25 => (limbs [0x2ae8050a1e00a,0x9163cac6])
    | 26 => (limbs [0x3400a,0x6001002c])
    | 27 => (limbs [0x3e001001802401c,0x16000001c])
    | 28 => (limbs [0xc0070038140595,0x58])
    | 29 => (limbs [0x5e04602a001400c,0x1000802c])
    | 30 => (limbs [0x2038000000c000,0x90010098])
    | 31 => (limbs [0x1e01f169c04c008,0x4001980e0])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x16004025004c00a,0x1b8060])
    | 1 => (limbs [0x5b302d0110000008,0x10058068])
    | 2 => (limbs [0x9e00d17f40105eb,0x30d8058000])
    | 3 => (limbs [0x200120060000018,0xb0068000])
    | 4 => (limbs [0x1b0120c3a0aa,0x20008020])
    | 5 => (limbs [0x1d8000000,0x50078008])
    | 6 => (limbs [0x62103c0000000010,0x70018018])
    | 7 => (limbs [0x6c931c8000078629,0xd0218034])
    | 8 => (limbs [0x14a01600580b86d1,0x140000000])
    | 9 => (limbs [0x3016800405c,0x60000])
    | 10 => (limbs [0x804b1c2c2e4078,0x3f0048000])
    | 11 => (limbs [0x402a000800c006,0x2b0000000])
    | 12 => (limbs [0x20000018004004,0x3008801c])
    | 13 => (limbs [0x7693ae82a0e8a012,0x320000014])
    | 14 => (limbs [0x8042018008c01a,0xcb1dec000])
    | 15 => (limbs [0x2200b0f5e036,0x102a9026])
    | 16 => (limbs [0x5e00f0018008040,0x3c029000c])
    | 17 => (limbs [0x86f4218180040817,0x45381c0000])
    | 18 => (limbs [0x2e47e8000000000,0x230210])
    | 19 => (limbs [0x1a02607212560fa,0x480044])
    | 20 => (limbs [0xc49980c02c40de,0xe015936e])
    | 21 => (limbs [0xa310010000074a11,0x129cc06c])
    | 22 => (limbs [0x1205e0010380006,0x4800b801c])
    | 23 => (limbs [0xa75102001001c008,0x3d0010014])
    | 24 => (limbs [0x40160180018006,0x20010004])
    | 25 => (limbs [0xa7d003000002c066,0x262a9c000])
    | 26 => (limbs [0xce02300000100c6,0x642bf4048])
    | 27 => (limbs [0xd600701f4b49,0x5708f8000])
    | 28 => (limbs [0xc030722f5d6b2004,0x50008094])
    | 29 => (limbs [0x220840020000094,0x32020837c])
    | 30 => (limbs [0x1880010000094c0d,0xf00100a0])
    | 31 => (limbs [0xd4003000006803c,0x41016002c])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x30027012800803e,0x6118130008])
    | 1 => (limbs [0xc49084006000cc37,0x1b0020000])
    | 2 => (limbs [0xc00000b0018002,0x500298ee])
    | 3 => (limbs [0x400403000140d2,0x70578000])
    | 4 => (limbs [0xcc057003194eca1,0xa1336c0e8])
    | 5 => (limbs [0xe071004001c02a,0x103180fc])
    | 6 => (limbs [0x1120040189a0e000,0x30068148])
    | 7 => (limbs [0x606001904c8014,0x17203380bc])
    | 8 => (limbs [0x380280058008006,0x2600c8044])
    | 9 => (limbs [0x140190388004002,0x940361a8e])
    | 10 => (limbs [0xd5b02c0080014000,0x6ba8690048])
    | 11 => (limbs [0x5e6c487784cc13e,0x64000004c])
    | 12 => (limbs [0x2a6deb6ac028004,0x300582ac])
    | 13 => (limbs [0x8e0120058104088,0xac0048248])
    | 14 => (limbs [0x2306e0802000c008,0x7498001c1a])
    | 15 => (limbs [0xeab000000000011a,0x3200d1e3e])
    | 16 => (limbs [0x18010005804c084,0x540658000])
    | 17 => (limbs [0x1c27a280000b4202,0x1a0010000])
    | 18 => (limbs [0xf9502802a8008000,0x30298304])
    | 19 => (limbs [0x201a00880ec4ca,0x807bec5f32])
    | 20 => (limbs [0x3500003c8160068,0x832867a0b3])
    | 21 => (limbs [0x420200000284020,0x242ce11a])
    | 22 => (limbs [0x24025700405941d8,0x1e434c30c])
    | 23 => (limbs [0x20000006,0x2001c])
    | 24 => (limbs [0x28c003000081c030,0x15004004c])
    | 25 => (limbs [0x700003f4118,0x9e12ca27e])
    | 26 => (limbs [0x80340088360034,0x220118004])
    | 27 => (limbs [0x19c0590490010004,0x8cb800004c])
    | 28 => (limbs [0x5000f00e800519d,0x12904d8018])
    | 29 => (limbs [0x480f8047808c018,0x261be01bc])
    | 30 => (limbs [0x205f016815428c,0xdd026a3b6])
    | 31 => (limbs [0x36e12c478401c000,0x36003877c])
    | _ => 0
  | _, _ => 0
private def jumps6 (i : Nat) : Nat :=
  (jumps6Blocks (i / 256) (i / 8 % 32) >>> (13 * (i % 8))) &&& 0x1fff
private def states7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xd98b245f80024e7f,0xf8ba90d5c594962f,0xfc000c42fae449eb,0x9946817f5b927a])
    | 1 => (limbs [0xe2e965578000827f,0xf000b90fee142d2f,0xfc001603f92e0dcb,0x8bb1255e001c59])
    | 2 => (limbs [0xe9d2434fd3a194bf,0xfa7548d7f622c0af,0x3eac2d65f8000ec7,0x3586a57f4ea2ea])
    | 3 => (limbs [0xc4a06e5bb25486bf,0xf2b01215e0016e1f,0xbec086e5bd810dcb,0x8664b97f25a2ea])
    | 4 => (limbs [0xd6b1ca5fbea2acbf,0xf00142cfe001551f,0xf96b13c5fa43278b,0xab06817f4e87fa])
    | 5 => (limbs [0xc000ff3f8009347f,0xfadc90d7f4e82427,0xfe2e8225f8006be7,0x1940897ae14b2a])
    | 6 => (limbs [0xe2996557d3a752bf,0xf9001217e000a59f,0xfde706e5fd3a0dcb,0x8ba3297ef39c2a])
    | 7 => (limbs [0xcac0485fc96486bf,0xf1fe3957c4b88faf,0xfcdd14b5fd7570ab,0xbc4ff4e9e72])
    | 8 => (limbs [0xc650c45fabd296bf,0xf3e83fd7cfa9c2af,0xfc7f8fb57a432cab,0x752e957e52ca3a])
    | 9 => (limbs [0xcac0945fbea296bf,0xf49e5617e5d0112f,0xfdcf9ba5fd2364ab,0x8ba1217e8b8ac2])
    | 10 => (limbs [0xdf525b5f9ca36ebf,0xfab03fd7d56135af,0xf4650225fbce25cb,0x8baca97e93c652])
    | 11 => (limbs [0xc003413fa5b090bf,0xf1281b96717592af,0x7e919ba5fbdc70ab,0x4407d3e0880b2])
    | 12 => (limbs [0xc001973faeb358bb,0xf8664b95e000471f,0x5ce50cd5fa6b272b,0x3744b97e1b8112])
    | 13 => (limbs [0xc2402257b85374bf,0xf4d63297e93c1127,0xfd2d84857cca954b,0x70a1b96eb58112])
    | 14 => (limbs [0xe9d1a05fcc27d4bf,0xd70a4f17e728dd2f,0x7dbf1655b8ca188b,0x7d41217e000069])
    | 15 => (limbs [0xc971275fcca79cbf,0xb9007297eea598af,0xfc001363fcaa128b,0x128239770a87fa])
    | 16 => (limbs [0xc005353f92e0449f,0x7add2017f17535af,0xfc002d13d8006cc7,0x9b0e157f4e921a])
    | 17 => (limbs [0xde706e5b92e044bf,0xfab05ad7e0880c27,0x7ec44805f80020c7,0x1fe3297e000111])
    | 18 => (limbs [0xe4004857cca044bf,0xf4d61215f32992ab,0xfdf50ff5f8ca090b,0x8ba5617ccc57fa])
    | 19 => (limbs [0xc0022a3f0003a27f,0xfa163fd7c90d132f,0x7e919654fd81296b,0x49e4d97e0028b9])
    | 20 => (limbs [0xde71655fa5b194bf,0xf0dc1b17e001fc1f,0xcd929ca5f8005907,0x3745957ef3927a])
    | 21 => (limbs [0xd98ad65fbce1febf,0xf7d412d7ebfd6b2e,0xfe038225fbea2cab,0x70ade57e6e8d62])
    | 22 => (limbs [0xd359ac5f80004c7f,0x70440597f1749e2b,0xbec08045f8ff0dcb,0x79c90d7f61a2ea])
    | 23 => (limbs [0xe2e84857800a525f,0xf0900891ed98972d,0xbc003c13f958278b,0x5fe3fd7f606652])
    | 24 => (limbs [0xc650c44eaff296bf,0xf49e90d7f604e52f,0xbc0017f3fb855acb,0xb1b5b97e52c242])
    | 25 => (limbs [0xe9d0ca4e8002ca7f,0xfb02fa97f2a992af,0xddf506e5bd58090a,0x130cdf3c4372])
    | 26 => (limbs [0xdd486e5fbea128bf,0xfa74fa93f48d37af,0xfd929585f8008fc7,0x34febfd6e2])
    | 27 => (limbs [0xe9d3254f800a745f,0xf00086cff45c9e27,0xfcac1475f9580449,0x34052d7f5e6b72])
    | 28 => (limbs [0x6c08225f800afa7f,0xf7526b16e0010d9f,0x3c000503fbea648b,0xab0ea57f4e8242])
    | 29 => (limbs [0xc110185fa4f138bf,0xf3583617ea24372d,0xfd2792e5fb8525cb,0xb027457e0022e9])
    | 30 => (limbs [0xc6506e5f8220389f,0xf3945957f382652f,0xf57f8224f80087e7,0xa752013ef38652])
    | 31 => (limbs [0xe299655fbea0449f,0xf5544b97efa8ac2f,0xfd2793c5fd3a49e9,0xa751757e000021])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xc9e1255fd587e8bf,0xf001124ff174372d,0xbe6504857ad64d6b,0x662c957f174652])
    | 1 => (limbs [0xc004963fa5b278bf,0xf0006a8ff560e52f,0x7dc29585fba970ab,0xb00fe9acb2a])
    | 2 => (limbs [0xc240415fc804b6bf,0xf001064ff200a5af,0xfe2ec495fd81486b,0x3581b97f48c9e2])
    | 3 => (limbs [0xeb753a4f965044bf,0xd000cdcff62ec0af,0xfe2e8ca56d81194b,0x9bcfe002551])
    | 4 => (limbs [0xc005352f8004707f,0xf4862857e000da9f,0xf9e225b5fbce4d6b,0x9d41215f17521a])
    | 5 => (limbs [0xec0d3a5f8008547f,0xf4b62517f605f52b,0xfe9d3ce4fd4da74b,0xa745a53f200b02])
    | 6 => (limbs [0xec0d585f8003b05f,0xf3746a57e728ac2f,0xf8bf8485fa432b0b,0xa043297b48c7fa])
    | 7 => (limbs [0xc00433378001387f,0xfadcfa97e6e8112f,0xfe5506e5ba6b496b,0x1941b96b5d691a])
    | 8 => (limbs [0xc002433f8003687f,0xf3943297e5941127,0xfc4a08c5da43128b,0x5febbd5f1741a2])
    | 9 => (limbs [0xc0018a3f8002e87f,0xf000fa8ff48c972f,0xfe2eb2a57c8005eb,0xabb5617eef1c2a])
    | 10 => (limbs [0xd6b06e5f9ca194bd,0xf70a3fd7d174e52f,0xfce50ff5f4802b0b,0xa74b597f4e927a])
    | 11 => (limbs [0xce512c5fd585acbb,0xf1fe3f57f605392f,0x7a5548057800b107,0xa742513e3fc112])
    | 12 => (limbs [0xd218485fc7e394bf,0xfb0293d7e000811f,0xf80024b3fd812cab,0x6eac957e52c7fa])
    | 13 => (limbs [0xe9d1ca5fcaa752bf,0xf3944b97e1b832af,0xf80012e3fc6a340b,0x284fe90c972])
    | 14 => (limbs [0xd2d9a05fb85486bf,0xf8ba7295e52c4a2e,0xfc002893fa2a374b,0x9011e57ec9535a])
    | 15 => (limbs [0xc4a06e5fd58954bf,0xf00112cfecc44a2e,0x7dc294b5f0ff0449,0x49e3297f5512da])
    | 16 => (limbs [0xc9712a5fa43194bf,0xfb024b97e0000b1f,0xfc0002f3fa4f2cab,0x3586817e002039])
    | 17 => (limbs [0xc003233fb254b6bf,0xd64a93d7f6069d27,0xfc0024f3f92e194b,0x1942f57e250422])
    | 18 => (limbs [0xe949a05f94b128bf,0xd79c7297ef38d62f,0xfcb286e5b94b194b,0xadc52d7f200652])
    | 19 => (limbs [0xe9d048578000c67f,0xf3743fd7e002c59f,0xf4000ca3ed6e4b6b,0x1942bd7f4e8652])
    | 20 => (limbs [0xe919655f8007b87f,0xf25c3fd7e93c372d,0xf6ac1ba5f800ace7,0xa463297afa8652])
    | 21 => (limbs [0xe9d1695fc5d70aaf,0xf000560fe90d072f,0xfec0bce5fd6e4d69,0xa753297e002611])
    | 22 => (limbs [0xdee3ce5fa4f090bf,0xfab03297e001c29f,0xdd0613c5e8000003,0x8ba6817e52c372])
    | 23 => (limbs [0xdd49505fd81a46bf,0xf7d493d7e000371d,0xfea6d235f8006487,0xa74fa97e000e11])
    | 24 => (limbs [0xdc2aff5fc5d068af,0xf3941217ef3927ad,0xfeb745d578009867,0x314251769f0112])
    | 25 => (limbs [0xc002cd3f8008e47f,0xf1943057a93c4a2f,0xfcc50945f9ba1a4b,0xa741b92f26927a])
    | 26 => (limbs [0xe9d12e5fc3f296af,0xf9c0f397e680ceaf,0xfd2d9ac5fd3a8baa,0xdc1215f48e402])
    | 27 => (limbs [0xe9d13c4fb85194bd,0xf4d61b97f560d62f,0xed989aa5fb851feb,0x75252d7ee144a2])
    | 28 => (limbs [0xe5dc5d578007e07f,0xfb020893f61a2eaf,0xfe9d12e4f8006687,0x8f6fa97e001689])
    | 29 => (limbs [0xe653315f800a467f,0xfa462517e0004a1f,0xfe91bce5fbea486b,0x4d61217eea4112])
    | 30 => (limbs [0xda20485780008c7f,0xf954b597e120112f,0xfc000bd3f8006ea7,0xab00217e9ac4ba])
    | 31 => (limbs [0xd3592e5f8ff044be,0xf0000f0ff1757fab,0xfca58225fbce49eb,0xb02e157e000461])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xdc28224f8ff194bc,0xf000120fe680ac2f,0xfe2eb25578002c67,0x304ff6047fa])
    | 1 => (limbs [0xde70224f800aea7f,0xf4d65957e000579f,0x7c005133fd3a2ca9,0x4d63297b4e8652])
    | 2 => (limbs [0x40010b3f9ba0449f,0xf79c0897ebfd21af,0x7c002263f9a025cb,0x71cff200112])
    | 3 => (limbs [0xc240465f894044bb,0xf9541217e594ab2f,0xfec0a6b5f8004727,0x84a3297e000ab1])
    | 4 => (limbs [0xd4e0ff5f53a900bf,0xf000200fe560652f,0x7c003bf3fc801feb,0xadc5617e4f0112])
    | 5 => (limbs [0xc7f84857a4325cbf,0xf9946e97f2022eab,0xfe6506e5f80079c7,0x954cb97f5b87fa])
    | 6 => (limbs [0xcb286e5fd230dcb7,0x7a461217f48df52f,0xf8650bd5ecca64ab,0x4863297a8a8dd2])
    | 7 => (limbs [0xde71555f9ca128bb,0xf4184f17ecc4372d,0xfd27a4b5f8002547,0x1941b97b5ba91a])
    | 8 => (limbs [0xd4e0ff5f894090bf,0xf0003ecfe7d07faf,0x76c09ba578005de6,0x1604fe328112])
    | 9 => (limbs [0xcb28ff5f3ea25cbf,0xfaa896d7eea0e52f,0xf49706e5bbce78ab,0xdacef200dd2])
    | 10 => (limbs [0xe403855f8003fc7f,0xf4d63fd7c001391f,0xfdc2a4f5f80033c7,0xab13297f0644a2])
    | 11 => (limbs [0xc0004b3fd235acbf,0xf69e2517e0008f9f,0xbeb70945fa6b374b,0x79ce156e5fc242])
    | 12 => (limbs [0xcee84857d3a3949f,0x7a745957f59e9d2f,0xfe551635f86e0c6b,0xa746e97f20127a])
    | 13 => (limbs [0xca58485f8ff194bd,0xf2783fd7e90c1127,0xf8b28ca5ec80486b,0x7d4f397f3287fa])
    | 14 => (limbs [0xeac53a5fcca25cbf,0xf000cc4fe6b0a5af,0xfd2186e5bbce0a0b,0x2963297ec8d21a])
    | 15 => 0x16726b5f9651febf
    | _ => 0
  | _, _ => 0
private def states7 (i : Nat) : Nat :=
  (states7Blocks (i / 256) (i / 8 % 32) >>> (31 * (i % 8))) &&& 0x7fffffff
private def jumps7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x404e0280880c,0x48078])
    | 1 => (limbs [0x150100be0100104b,0x2c098])
    | 2 => (limbs [0x3c00c0fa0f803069,0x20020])
    | 3 => (limbs [0x400200c27000006,0x150000])
    | 4 => (limbs [0x200016003804000,0x140000])
    | 5 => (limbs [0x6501611603818008,0x8c1b8])
    | 6 => (limbs [0x4d80200000000000,0x18274])
    | 7 => (limbs [0x100440303b0ee,0x80b8])
    | 8 => (limbs [0x280020301d80001c,0x34090])
    | 9 => (limbs [0x8080001c1485792a,0x68068])
    | 10 => (limbs [0x3a20e0380901c,0x148])
    | 11 => (limbs [0x90022d60200000c,0x1c168])
    | 12 => (limbs [0x2001c5d4b8814,0x2fa028])
    | 13 => (limbs [0x4505231600003050,0x332000])
    | 14 => (limbs [0x1d02635e0a817008,0x520])
    | 15 => (limbs [0x122b0ac0a0f797c,0x28030])
    | 16 => (limbs [0x1d81403c0e80f0e2,0x4f28fd])
    | 17 => (limbs [0x1f00a1242c0682dd,0x4000])
    | 18 => (limbs [0x5b0005ee24178800,0x4000])
    | 19 => (limbs [0x2c0f003334,0xa4df4])
    | 20 => (limbs [0x1607c0746d0920c8,0xe40d0])
    | 21 => (limbs [0xc06e02827807030,0x190eb4])
    | 22 => (limbs [0x3706e78a000323c3,0x398011])
    | 23 => (limbs [0x1208e2e000877074,0x7e2270])
    | 24 => (limbs [0x5505800c25007024,0x87f08c])
    | 25 => (limbs [0x542140001f24cc7b,0xe4010])
    | 26 => 0x1252ac0832c
    | _ => 0
  | _, _ => 0
private def jumps7 (i : Nat) : Nat :=
  (jumps7Blocks (i / 256) (i / 8 % 32) >>> (11 * (i % 8))) &&& 0x7ff
private def states8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xfa467f0dc77a745f,0x7f4867f79c7f1287,0x49e7f090])
    | 1 => (limbs [0xf9547f70a7f6627f,0x7f2967fb027f2b07,0x25c7f7d4])
    | 2 => (limbs [0xf1947d0003f8ba7f,0x445f1fe7f2ca7])
    | _ => 0
  | _, _ => 0
private def states8 (i : Nat) : Nat :=
  (states8Blocks (i / 256) (i / 8 % 32) >>> (20 * (i % 8))) &&& 0xfffff
private def jumps8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x95e8b090c854
    | _ => 0
  | _, _ => 0
private def jumps8 (i : Nat) : Nat :=
  (jumps8Blocks (i / 256) (i / 8 % 32) >>> (6 * (i % 8))) &&& 0x3f
private def states9Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x3f
    | _ => 0
  | _, _ => 0
private def states9 (i : Nat) : Nat :=
  (states9Blocks (i / 256) (i / 8 % 32) >>> (6 * (i % 8))) &&& 0x3f
private def jumps9Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | _ => 0
  | _, _ => 0
private def jumps9 (i : Nat) : Nat :=
  (jumps9Blocks (i / 256) (i / 8 % 32) >>> (1 * (i % 8))) &&& 0x1
private def dataAt : Nat → Nat → Nat
  | 3 => states3
  | 4 => states4
  | 5 => states5
  | 6 => states6
  | 7 => states7
  | 8 => states8
  | 9 => states9
  | _ => fun _ => 0
private def jumpAt : Nat → Nat → Nat
  | 3 => jumps3
  | 4 => jumps4
  | 5 => jumps5
  | 6 => jumps6
  | 7 => jumps7
  | 8 => jumps8
  | 9 => jumps9
  | _ => fun _ => 0
private def N : Nat → Nat
  | 3 => 3
  | 4 => 116
  | 5 => 1417
  | 6 => 2304
  | 7 => 634
  | 8 => 22
  | 9 => 1
  | _ => 0
private def buckets : Nat → Nat
  | 3 => 1
  | 4 => 39
  | 5 => 473
  | 6 => 768
  | 7 => 212
  | 8 => 8
  | 9 => 1
  | _ => 1

private def essPairs : List (Nat × Nat) := [(2, 3), (1, 3), (1, 5), (1, 9), (2, 18), (1, 33)]

private def pairs : List (Nat × Nat) := [(52, 6), (34, 10), (56, 44), (17, 33), (20, 5), (12, 28), (17, 25), (2, 3), (1, 5), (34, 50), (12, 44), (40, 42), (56, 57), (52, 60), (34, 38), (17, 19), (24, 28), (12, 9), (34, 33), (17, 49), (12, 6), (1, 9), (52, 21), (52, 50), (34, 18), (56, 49), (52, 54), (52, 44), (56, 18), (34, 6), (1, 3), (12, 13), (17, 21), (2, 10), (17, 18), (56, 9), (52, 28), (12, 14), (52, 33), (56, 60), (1, 33), (24, 10), (36, 37), (2, 18), (12, 10), (12, 5), (17, 5), (34, 42), (56, 28), (34, 35), (17, 9), (36, 44), (56, 26), (20, 21), (2, 6), (40, 44), (56, 58), (34, 3), (48, 18), (20, 28), (52, 38), (24, 9), (1, 13), (17, 3), (36, 6), (17, 28), (34, 44), (0, 5), (4, 6), (0, 10), (0, 18), (24, 18), (0, 33), (1, 35), (1, 41), (1, 49), (0, 3), (2, 5), (8, 9), (40, 9), (1, 10), (56, 10), (16, 18), (2, 19), (1, 21), (1, 25), (48, 33)]

private def hWord (w : Nat) : Nat :=
  let x := ((w ^^^ (w >>> 30)) * 13787848793156543929) &&& dom_63
  let y := ((x ^^^ (x >>> 27)) * 10723151780598845931) &&& dom_63
  y ^^^ (y >>> 31)

private def hState (ws : List Nat) : Nat :=
  (ws.foldl (fun a w => a + hWord w) 0) &&& dom_63

private def decodeWords : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => wireAt (w &&& wordMask) :: decodeWords n (w >>> wordWidth)

private def S (s i : Nat) : List Nat :=
  let w := dataAt s i
  let ir := List.range 6 |>.filter (fun j => w.testBit j)
  (ir.map fun j => roots_63.getD j 0) ++ decodeWords ((w >>> 6) &&& 7) (w >>> 9)

private def idx (s : Nat) (ws : List Nat) : Nat :=
  let h := hState ws
  let u := jumpAt s (h % buckets s)
  if u.testBit 0 then u >>> 1 else
    (((((h ^^^ ((u >>> 1) * 2654435761)) * 7640891576956012809) &&& dom_63) >>> 32) % N s)

private def symmetryA : List (Nat × Nat) := [(67555025218437360, 4)]

private def symmetryB : List (Nat × Nat) := [(2459565876494606882, 1), (4294901760, 16)]

private def prefer (ws zs : List Nat) : List Nat :=
  if hState zs < hState ws then zs else ws

private def canonical (ws : List Nat) : List Nat :=
  let b := ws.map (applyMoves symmetryB)
  prefer (prefer ws (ws.map (applyMoves symmetryA)))
    (prefer b (b.map (applyMoves symmetryA)))

private theorem prefer_run {s ws zs} (hw : RunD dom_63 goal s ws)
    (hz : RunD dom_63 goal s zs) : RunD dom_63 goal s (prefer ws zs) := by
  by_cases h : hState zs < hState ws <;> simp [prefer, h, hw, hz]

private theorem canonical_run {s ws} (h : RunD dom_63 goal s ws) :
    RunD dom_63 goal s (canonical ws) := by
  have ha := applyMoves_runD symmetryA (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  have hb := applyMoves_runD symmetryB (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  have hc := applyMoves_runD symmetryA (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  exact prefer_run (prefer_run h ha) (prefer_run hb hc)
private def firstRows : List Nat := pairs.map Prod.fst
private def secondRows : List Nat := pairs.map Prod.snd
private def coverMask : Nat := maskP pairs.length

private def groupBySource (rs : List Nat) : List (Nat × Nat) :=
  rs.eraseDups.map fun j => (j, projBit rs (2 ^ j))

private def groupProj (g : List (Nat × Nat)) (w : Nat) : Nat :=
  g.foldl (fun a p => a ||| (if w.testBit p.1 then p.2 else 0)) 0

private theorem groupProj_eq (rs : List Nat) (w : Nat) :
    groupProj (groupBySource rs) w = projBit rs w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [groupProj, foldl_or_testBit, Nat.zero_testBit, Bool.false_or, projBit_testBit]
  by_cases hi : i < rs.length
  · simp only [hi, dite_true]
    apply Bool.eq_iff_iff.2
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨q, b⟩, hmem, hb⟩
      obtain ⟨z, _, hz⟩ := List.mem_map.1 hmem
      cases hz
      by_cases hq : w.testBit q = true
      · simp only [hq, ite_true, projBit_testBit, hi, dite_true, Nat.testBit_two_pow,
          decide_eq_true_eq] at hb
        rwa [← hb]
      · simp [hq] at hb
    · intro hb
      refine ⟨(rs[i], projBit rs (2 ^ rs[i])), ?_, ?_⟩
      · exact List.mem_map.2 ⟨rs[i], List.mem_eraseDups.2 (List.getElem_mem hi), rfl⟩
      · simp [hb, projBit_testBit, hi, Nat.testBit_two_pow]
  · simp only [hi, dite_false]
    rw [List.any_eq_false]
    intro p hp
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hp
    cases hz : w.testBit z <;> simp [hz, projBit_testBit, hi]

private def firstGroups : List (Nat × Nat) := [
  (52, 0x100000500cc02001),
  (34, (0x202800021044202 + (0x4 <<< 64))),
  (56, (0x111008812001004 + (0x20000 <<< 64))),
  (17, (0x8004400500088048 + (0x2 <<< 64))),
  (20, 0x820000000000010),
  (12, 0x302080120420),
  (2, (0x40080200000080 + (0x82000 <<< 64))),
  (1, (0x4000010040200100 + (0x310e00 <<< 64))),
  (40, (0x80000000000800 + (0x8000 <<< 64))),
  (24, (0x2000020000010000 + (0x80 <<< 64))),
  (36, (0x8040000000000 + (0x1 <<< 64))),
  (48, (0x400000000000000 + (0x400000 <<< 64))),
  (0, (0x0 + (0x1168 <<< 64))),
  (4, (0x0 + (0x10 <<< 64))),
  (8, (0x0 + (0x4000 <<< 64))),
  (16, (0x0 + (0x40000 <<< 64))),
]
private theorem firstGroupsOk : groupBySource firstRows = firstGroups := by decide +kernel
private def secondGroups : List (Nat × Nat) := [
  (6, (0x40000020100001 + (0x11 <<< 64))),
  (10, (0x120200000002 + (0x30020 <<< 64))),
  (44, (0x88000008000404 + (0x4 <<< 64))),
  (33, (0x14000040008 + (0x400100 <<< 64))),
  (5, (0x600000000110 + (0x2008 <<< 64))),
  (28, (0x801001000010020 + (0x2 <<< 64))),
  (25, (0x40 + (0x200000 <<< 64))),
  (3, (0x8200000040000080 + (0x1000 <<< 64))),
  (50, 0x800200),
  (42, 0x800000000800),
  (57, 0x1000),
  (60, 0x8000002000),
  (38, 0x1000000000004000),
  (19, (0x8000 + (0x80000 <<< 64))),
  (9, (0x2004000800220000 + (0xc000 <<< 64))),
  (49, (0x2080000 + (0x800 <<< 64))),
  (21, (0x20000100400000 + (0x100000 <<< 64))),
  (18, (0x400080411000000 + (0x400c0 <<< 64))),
  (54, 0x4000000),
  (13, 0x4000000080000000),
  (14, 0x2000000000),
  (37, 0x40000000000),
  (35, (0x2000000000000 + (0x200 <<< 64))),
  (26, 0x10000000000000),
  (58, 0x100000000000000),
  (41, (0x0 + (0x400 <<< 64))),
]
private theorem secondGroupsOk : groupBySource secondRows = secondGroups := by decide +kernel

private def decorate (w : Nat) : Nat × Nat × Nat :=
  (w, groupProj firstGroups w, groupProj secondGroups w)

private theorem decorate_spec (w : Nat) : decorate w =
    (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w) := by
  unfold decorate
  rw [← firstGroupsOk, ← secondGroupsOk, groupProj_eq, groupProj_eq]
  rfl

private def unresolved (s : Nat) (zs : List Nat) : Bool :=
  if s = 0 then zs == [goal] else !(found S N idx s (canonical zs))

private def checkState : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(nextD_cov dom_63 coverMask s (s + 2 - ws.length) (ws.map decorate)
      (fun zs => unresolved s (zs.map Prod.fst)))

private theorem goal_mask : goal &&& dom_63 = goal := by decide +kernel

private theorem statesSound {cap : Nat} (checked : ∀ s ≤ cap, ∀ i < N s, checkState s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dom_63 goal s (S s i) := by
  have hD : dom_63 &&& mask256 = dom_63 := by decide +kernel
  have hpairs : pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
      !(goal &&& dom_63).testBit p.1 && (goal &&& dom_63).testBit p.2) = true := by
    decide +kernel
  have h1 : ∀ r ∈ firstRows, dom_63.testBit r = true := List.all_eq_true.1 (by decide +kernel)
  have h2 : ∀ r ∈ secondRows, dom_63.testBit r = true := List.all_eq_true.1 (by decide +kernel)
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi h
    have hb := checked s hs i hi
    cases s with
    | zero => simp [checkState, zero_done h rfl] at hb
    | succ s =>
      let F : List Nat → Bool := fun zs => coversP pairs s zs && unresolved s zs
      have hfun (zs : List Nat) (hz : RunD dom_63 goal s zs) : F zs = true := by
        have hcov : coversP pairs s zs = true := coversP_ok hD pairs hpairs (by rwa [goal_mask])
        have hur : unresolved s zs = true := by
          by_cases h0 : s = 0
          · subst s; simp [unresolved, zero_done hz rfl]
          · have hf : found S N idx s (canonical zs) = false := by
              cases he : found S N idx s (canonical zs) with
              | false => rfl
              | true =>
                simp only [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at he
                exact absurd (Run.perm he.2 (canonical_run hz)) (ih s (by omega) (by omega) _ he.1)
            simp [unresolved, h0, hf]
        simp [F, hcov, hur]
      have hh := nextD_complete h s rfl _ (List.Perm.refl _) F hfun
      have hb' : Bool.not (nextD_cov dom_63 (maskP pairs.length) s
          (s + 2 - (S (s + 1) i).length) ((S (s + 1) i).map
            (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)))
          (fun zs => unresolved s (zs.map Prod.fst))) = true := by
        have eqDecor : decorate = (fun w => (w, projBit (pairs.map Prod.fst) w,
            projBit (pairs.map Prod.snd) w)) := funext decorate_spec
        simpa only [checkState, coverMask, eqDecor] using hb
      rw [nextD_cov_eq, nextD_decor_eq hD pairs h1 h2] at hb'
      have hh' : (fun (zs : List Nat) =>
          coversD (maskP pairs.length) s (zs.map (fun w =>
            (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          unresolved s ((zs.map (fun w => (w, projBit (pairs.map Prod.fst) w,
            projBit (pairs.map Prod.snd) w))).map Prod.fst)) = F := by
        funext zs
        rw [coversD_eq]
        simp [F, List.map_map, Function.comp_def]
      simp only [hh', hh, Bool.not_true, Bool.false_eq_true] at hb'
private theorem initialFull {s ws} (hsub : ws.Sublist roots_63) (h : RunD dom_63 goal s ws) :
    ws = roots_63 := by
  have hf : (roots_63.sublists.filter (fun zs => zs != roots_63)).all
      (fun zs => !(unorientedCov essPairs zs)) = true := by decide +kernel
  have hpc : essPairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
      !(goal &&& dom_63).testBit p.1 && (goal &&& dom_63).testBit p.2) = true := by decide +kernel
  by_contra! hn
  have hm : ws ∈ roots_63.sublists.filter (fun zs => zs != roots_63) :=
    List.mem_filter.2 ⟨List.mem_sublists.2 hsub, bne_iff_ne.2 hn⟩
  have hs := List.all_eq_true.1 hf ws hm
  have ht := unorientedCov_ok (by decide +kernel) essPairs hpc (by rwa [goal_mask])
  simp [ht] at hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_0 : span (checkState 3) 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_0 : span (checkState 4) 64 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_64 : span (checkState 4) 52 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_0 : span (checkState 5) 64 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_64 : span (checkState 5) 64 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_128 : span (checkState 5) 64 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_192 : span (checkState 5) 64 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_256 : span (checkState 5) 64 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_320 : span (checkState 5) 64 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_384 : span (checkState 5) 64 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_448 : span (checkState 5) 64 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_512 : span (checkState 5) 64 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_576 : span (checkState 5) 64 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_640 : span (checkState 5) 64 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_704 : span (checkState 5) 64 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_768 : span (checkState 5) 64 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_832 : span (checkState 5) 64 832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_896 : span (checkState 5) 64 896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_960 : span (checkState 5) 64 960 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1024 : span (checkState 5) 64 1024 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1088 : span (checkState 5) 64 1088 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1152 : span (checkState 5) 64 1152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1216 : span (checkState 5) 64 1216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1280 : span (checkState 5) 64 1280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1344 : span (checkState 5) 64 1344 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1408 : span (checkState 5) 9 1408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_0 : span (checkState 6) 64 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_64 : span (checkState 6) 64 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_128 : span (checkState 6) 64 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_192 : span (checkState 6) 64 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_256 : span (checkState 6) 64 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_320 : span (checkState 6) 64 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_384 : span (checkState 6) 64 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_448 : span (checkState 6) 64 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_512 : span (checkState 6) 64 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_576 : span (checkState 6) 64 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_640 : span (checkState 6) 64 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_704 : span (checkState 6) 64 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_768 : span (checkState 6) 64 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_832 : span (checkState 6) 64 832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_896 : span (checkState 6) 64 896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_960 : span (checkState 6) 64 960 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1024 : span (checkState 6) 64 1024 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1088 : span (checkState 6) 64 1088 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1152 : span (checkState 6) 64 1152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1216 : span (checkState 6) 64 1216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1280 : span (checkState 6) 64 1280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1344 : span (checkState 6) 64 1344 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1408 : span (checkState 6) 64 1408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1472 : span (checkState 6) 64 1472 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1536 : span (checkState 6) 64 1536 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1600 : span (checkState 6) 64 1600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1664 : span (checkState 6) 64 1664 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1728 : span (checkState 6) 64 1728 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1792 : span (checkState 6) 64 1792 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1856 : span (checkState 6) 64 1856 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1920 : span (checkState 6) 64 1920 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1984 : span (checkState 6) 64 1984 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2048 : span (checkState 6) 64 2048 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2112 : span (checkState 6) 64 2112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2176 : span (checkState 6) 64 2176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2240 : span (checkState 6) 64 2240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_0 : span (checkState 7) 64 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_64 : span (checkState 7) 64 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_128 : span (checkState 7) 64 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_192 : span (checkState 7) 64 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_256 : span (checkState 7) 64 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_320 : span (checkState 7) 64 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_384 : span (checkState 7) 64 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_448 : span (checkState 7) 64 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_512 : span (checkState 7) 64 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_576 : span (checkState 7) 58 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_0 : span (checkState 8) 22 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_9_0 : span (checkState 9) 1 0 = true := by decide +kernel
private theorem band_3 (i : Nat) (hi : i < N 3) : checkState 3 i = true :=
  (fun i hlo hhi => span_ok check_3_0 i hlo hhi) i (Nat.zero_le _) hi
private theorem block_4_0_0 : ∀ i, 0 ≤ i → i < 116 → checkState 4 i = true :=
  range_split (mid := 64) (fun i hlo hhi => span_ok check_4_0 i hlo hhi) (fun i hlo hhi => span_ok check_4_64 i hlo hhi)
private theorem band_4 (i : Nat) (hi : i < N 4) : checkState 4 i = true :=
  block_4_0_0 i (Nat.zero_le _) hi
private theorem block_5_0_0 : ∀ i, 0 ≤ i → i < 128 → checkState 5 i = true :=
  range_split (mid := 64) (fun i hlo hhi => span_ok check_5_0 i hlo hhi) (fun i hlo hhi => span_ok check_5_64 i hlo hhi)
private theorem block_5_0_1 : ∀ i, 128 ≤ i → i < 256 → checkState 5 i = true :=
  range_split (mid := 192) (fun i hlo hhi => span_ok check_5_128 i hlo hhi) (fun i hlo hhi => span_ok check_5_192 i hlo hhi)
private theorem block_5_0_2 : ∀ i, 256 ≤ i → i < 384 → checkState 5 i = true :=
  range_split (mid := 320) (fun i hlo hhi => span_ok check_5_256 i hlo hhi) (fun i hlo hhi => span_ok check_5_320 i hlo hhi)
private theorem block_5_0_3 : ∀ i, 384 ≤ i → i < 512 → checkState 5 i = true :=
  range_split (mid := 448) (fun i hlo hhi => span_ok check_5_384 i hlo hhi) (fun i hlo hhi => span_ok check_5_448 i hlo hhi)
private theorem block_5_0_4 : ∀ i, 512 ≤ i → i < 640 → checkState 5 i = true :=
  range_split (mid := 576) (fun i hlo hhi => span_ok check_5_512 i hlo hhi) (fun i hlo hhi => span_ok check_5_576 i hlo hhi)
private theorem block_5_0_5 : ∀ i, 640 ≤ i → i < 768 → checkState 5 i = true :=
  range_split (mid := 704) (fun i hlo hhi => span_ok check_5_640 i hlo hhi) (fun i hlo hhi => span_ok check_5_704 i hlo hhi)
private theorem block_5_0_6 : ∀ i, 768 ≤ i → i < 896 → checkState 5 i = true :=
  range_split (mid := 832) (fun i hlo hhi => span_ok check_5_768 i hlo hhi) (fun i hlo hhi => span_ok check_5_832 i hlo hhi)
private theorem block_5_0_7 : ∀ i, 896 ≤ i → i < 1024 → checkState 5 i = true :=
  range_split (mid := 960) (fun i hlo hhi => span_ok check_5_896 i hlo hhi) (fun i hlo hhi => span_ok check_5_960 i hlo hhi)
private theorem block_5_0_8 : ∀ i, 1024 ≤ i → i < 1152 → checkState 5 i = true :=
  range_split (mid := 1088) (fun i hlo hhi => span_ok check_5_1024 i hlo hhi) (fun i hlo hhi => span_ok check_5_1088 i hlo hhi)
private theorem block_5_0_9 : ∀ i, 1152 ≤ i → i < 1280 → checkState 5 i = true :=
  range_split (mid := 1216) (fun i hlo hhi => span_ok check_5_1152 i hlo hhi) (fun i hlo hhi => span_ok check_5_1216 i hlo hhi)
private theorem block_5_0_10 : ∀ i, 1280 ≤ i → i < 1408 → checkState 5 i = true :=
  range_split (mid := 1344) (fun i hlo hhi => span_ok check_5_1280 i hlo hhi) (fun i hlo hhi => span_ok check_5_1344 i hlo hhi)
private theorem block_5_1_0 : ∀ i, 0 ≤ i → i < 256 → checkState 5 i = true :=
  range_split (mid := 128) block_5_0_0 block_5_0_1
private theorem block_5_1_1 : ∀ i, 256 ≤ i → i < 512 → checkState 5 i = true :=
  range_split (mid := 384) block_5_0_2 block_5_0_3
private theorem block_5_1_2 : ∀ i, 512 ≤ i → i < 768 → checkState 5 i = true :=
  range_split (mid := 640) block_5_0_4 block_5_0_5
private theorem block_5_1_3 : ∀ i, 768 ≤ i → i < 1024 → checkState 5 i = true :=
  range_split (mid := 896) block_5_0_6 block_5_0_7
private theorem block_5_1_4 : ∀ i, 1024 ≤ i → i < 1280 → checkState 5 i = true :=
  range_split (mid := 1152) block_5_0_8 block_5_0_9
private theorem block_5_1_5 : ∀ i, 1280 ≤ i → i < 1417 → checkState 5 i = true :=
  range_split (mid := 1408) block_5_0_10 (fun i hlo hhi => span_ok check_5_1408 i hlo hhi)
private theorem block_5_2_0 : ∀ i, 0 ≤ i → i < 512 → checkState 5 i = true :=
  range_split (mid := 256) block_5_1_0 block_5_1_1
private theorem block_5_2_1 : ∀ i, 512 ≤ i → i < 1024 → checkState 5 i = true :=
  range_split (mid := 768) block_5_1_2 block_5_1_3
private theorem block_5_2_2 : ∀ i, 1024 ≤ i → i < 1417 → checkState 5 i = true :=
  range_split (mid := 1280) block_5_1_4 block_5_1_5
private theorem block_5_3_0 : ∀ i, 0 ≤ i → i < 1024 → checkState 5 i = true :=
  range_split (mid := 512) block_5_2_0 block_5_2_1
private theorem block_5_4_0 : ∀ i, 0 ≤ i → i < 1417 → checkState 5 i = true :=
  range_split (mid := 1024) block_5_3_0 block_5_2_2
private theorem band_5 (i : Nat) (hi : i < N 5) : checkState 5 i = true :=
  block_5_4_0 i (Nat.zero_le _) hi
private theorem block_6_0_0 : ∀ i, 0 ≤ i → i < 128 → checkState 6 i = true :=
  range_split (mid := 64) (fun i hlo hhi => span_ok check_6_0 i hlo hhi) (fun i hlo hhi => span_ok check_6_64 i hlo hhi)
private theorem block_6_0_1 : ∀ i, 128 ≤ i → i < 256 → checkState 6 i = true :=
  range_split (mid := 192) (fun i hlo hhi => span_ok check_6_128 i hlo hhi) (fun i hlo hhi => span_ok check_6_192 i hlo hhi)
private theorem block_6_0_2 : ∀ i, 256 ≤ i → i < 384 → checkState 6 i = true :=
  range_split (mid := 320) (fun i hlo hhi => span_ok check_6_256 i hlo hhi) (fun i hlo hhi => span_ok check_6_320 i hlo hhi)
private theorem block_6_0_3 : ∀ i, 384 ≤ i → i < 512 → checkState 6 i = true :=
  range_split (mid := 448) (fun i hlo hhi => span_ok check_6_384 i hlo hhi) (fun i hlo hhi => span_ok check_6_448 i hlo hhi)
private theorem block_6_0_4 : ∀ i, 512 ≤ i → i < 640 → checkState 6 i = true :=
  range_split (mid := 576) (fun i hlo hhi => span_ok check_6_512 i hlo hhi) (fun i hlo hhi => span_ok check_6_576 i hlo hhi)
private theorem block_6_0_5 : ∀ i, 640 ≤ i → i < 768 → checkState 6 i = true :=
  range_split (mid := 704) (fun i hlo hhi => span_ok check_6_640 i hlo hhi) (fun i hlo hhi => span_ok check_6_704 i hlo hhi)
private theorem block_6_0_6 : ∀ i, 768 ≤ i → i < 896 → checkState 6 i = true :=
  range_split (mid := 832) (fun i hlo hhi => span_ok check_6_768 i hlo hhi) (fun i hlo hhi => span_ok check_6_832 i hlo hhi)
private theorem block_6_0_7 : ∀ i, 896 ≤ i → i < 1024 → checkState 6 i = true :=
  range_split (mid := 960) (fun i hlo hhi => span_ok check_6_896 i hlo hhi) (fun i hlo hhi => span_ok check_6_960 i hlo hhi)
private theorem block_6_0_8 : ∀ i, 1024 ≤ i → i < 1152 → checkState 6 i = true :=
  range_split (mid := 1088) (fun i hlo hhi => span_ok check_6_1024 i hlo hhi) (fun i hlo hhi => span_ok check_6_1088 i hlo hhi)
private theorem block_6_0_9 : ∀ i, 1152 ≤ i → i < 1280 → checkState 6 i = true :=
  range_split (mid := 1216) (fun i hlo hhi => span_ok check_6_1152 i hlo hhi) (fun i hlo hhi => span_ok check_6_1216 i hlo hhi)
private theorem block_6_0_10 : ∀ i, 1280 ≤ i → i < 1408 → checkState 6 i = true :=
  range_split (mid := 1344) (fun i hlo hhi => span_ok check_6_1280 i hlo hhi) (fun i hlo hhi => span_ok check_6_1344 i hlo hhi)
private theorem block_6_0_11 : ∀ i, 1408 ≤ i → i < 1536 → checkState 6 i = true :=
  range_split (mid := 1472) (fun i hlo hhi => span_ok check_6_1408 i hlo hhi) (fun i hlo hhi => span_ok check_6_1472 i hlo hhi)
private theorem block_6_0_12 : ∀ i, 1536 ≤ i → i < 1664 → checkState 6 i = true :=
  range_split (mid := 1600) (fun i hlo hhi => span_ok check_6_1536 i hlo hhi) (fun i hlo hhi => span_ok check_6_1600 i hlo hhi)
private theorem block_6_0_13 : ∀ i, 1664 ≤ i → i < 1792 → checkState 6 i = true :=
  range_split (mid := 1728) (fun i hlo hhi => span_ok check_6_1664 i hlo hhi) (fun i hlo hhi => span_ok check_6_1728 i hlo hhi)
private theorem block_6_0_14 : ∀ i, 1792 ≤ i → i < 1920 → checkState 6 i = true :=
  range_split (mid := 1856) (fun i hlo hhi => span_ok check_6_1792 i hlo hhi) (fun i hlo hhi => span_ok check_6_1856 i hlo hhi)
private theorem block_6_0_15 : ∀ i, 1920 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1984) (fun i hlo hhi => span_ok check_6_1920 i hlo hhi) (fun i hlo hhi => span_ok check_6_1984 i hlo hhi)
private theorem block_6_0_16 : ∀ i, 2048 ≤ i → i < 2176 → checkState 6 i = true :=
  range_split (mid := 2112) (fun i hlo hhi => span_ok check_6_2048 i hlo hhi) (fun i hlo hhi => span_ok check_6_2112 i hlo hhi)
private theorem block_6_0_17 : ∀ i, 2176 ≤ i → i < 2304 → checkState 6 i = true :=
  range_split (mid := 2240) (fun i hlo hhi => span_ok check_6_2176 i hlo hhi) (fun i hlo hhi => span_ok check_6_2240 i hlo hhi)
private theorem block_6_1_0 : ∀ i, 0 ≤ i → i < 256 → checkState 6 i = true :=
  range_split (mid := 128) block_6_0_0 block_6_0_1
private theorem block_6_1_1 : ∀ i, 256 ≤ i → i < 512 → checkState 6 i = true :=
  range_split (mid := 384) block_6_0_2 block_6_0_3
private theorem block_6_1_2 : ∀ i, 512 ≤ i → i < 768 → checkState 6 i = true :=
  range_split (mid := 640) block_6_0_4 block_6_0_5
private theorem block_6_1_3 : ∀ i, 768 ≤ i → i < 1024 → checkState 6 i = true :=
  range_split (mid := 896) block_6_0_6 block_6_0_7
private theorem block_6_1_4 : ∀ i, 1024 ≤ i → i < 1280 → checkState 6 i = true :=
  range_split (mid := 1152) block_6_0_8 block_6_0_9
private theorem block_6_1_5 : ∀ i, 1280 ≤ i → i < 1536 → checkState 6 i = true :=
  range_split (mid := 1408) block_6_0_10 block_6_0_11
private theorem block_6_1_6 : ∀ i, 1536 ≤ i → i < 1792 → checkState 6 i = true :=
  range_split (mid := 1664) block_6_0_12 block_6_0_13
private theorem block_6_1_7 : ∀ i, 1792 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1920) block_6_0_14 block_6_0_15
private theorem block_6_1_8 : ∀ i, 2048 ≤ i → i < 2304 → checkState 6 i = true :=
  range_split (mid := 2176) block_6_0_16 block_6_0_17
private theorem block_6_2_0 : ∀ i, 0 ≤ i → i < 512 → checkState 6 i = true :=
  range_split (mid := 256) block_6_1_0 block_6_1_1
private theorem block_6_2_1 : ∀ i, 512 ≤ i → i < 1024 → checkState 6 i = true :=
  range_split (mid := 768) block_6_1_2 block_6_1_3
private theorem block_6_2_2 : ∀ i, 1024 ≤ i → i < 1536 → checkState 6 i = true :=
  range_split (mid := 1280) block_6_1_4 block_6_1_5
private theorem block_6_2_3 : ∀ i, 1536 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1792) block_6_1_6 block_6_1_7
private theorem block_6_3_0 : ∀ i, 0 ≤ i → i < 1024 → checkState 6 i = true :=
  range_split (mid := 512) block_6_2_0 block_6_2_1
private theorem block_6_3_1 : ∀ i, 1024 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1536) block_6_2_2 block_6_2_3
private theorem block_6_4_0 : ∀ i, 0 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1024) block_6_3_0 block_6_3_1
private theorem block_6_5_0 : ∀ i, 0 ≤ i → i < 2304 → checkState 6 i = true :=
  range_split (mid := 2048) block_6_4_0 block_6_1_8
private theorem band_6 (i : Nat) (hi : i < N 6) : checkState 6 i = true :=
  block_6_5_0 i (Nat.zero_le _) hi
private theorem block_7_0_0 : ∀ i, 0 ≤ i → i < 128 → checkState 7 i = true :=
  range_split (mid := 64) (fun i hlo hhi => span_ok check_7_0 i hlo hhi) (fun i hlo hhi => span_ok check_7_64 i hlo hhi)
private theorem block_7_0_1 : ∀ i, 128 ≤ i → i < 256 → checkState 7 i = true :=
  range_split (mid := 192) (fun i hlo hhi => span_ok check_7_128 i hlo hhi) (fun i hlo hhi => span_ok check_7_192 i hlo hhi)
private theorem block_7_0_2 : ∀ i, 256 ≤ i → i < 384 → checkState 7 i = true :=
  range_split (mid := 320) (fun i hlo hhi => span_ok check_7_256 i hlo hhi) (fun i hlo hhi => span_ok check_7_320 i hlo hhi)
private theorem block_7_0_3 : ∀ i, 384 ≤ i → i < 512 → checkState 7 i = true :=
  range_split (mid := 448) (fun i hlo hhi => span_ok check_7_384 i hlo hhi) (fun i hlo hhi => span_ok check_7_448 i hlo hhi)
private theorem block_7_0_4 : ∀ i, 512 ≤ i → i < 634 → checkState 7 i = true :=
  range_split (mid := 576) (fun i hlo hhi => span_ok check_7_512 i hlo hhi) (fun i hlo hhi => span_ok check_7_576 i hlo hhi)
private theorem block_7_1_0 : ∀ i, 0 ≤ i → i < 256 → checkState 7 i = true :=
  range_split (mid := 128) block_7_0_0 block_7_0_1
private theorem block_7_1_1 : ∀ i, 256 ≤ i → i < 512 → checkState 7 i = true :=
  range_split (mid := 384) block_7_0_2 block_7_0_3
private theorem block_7_2_0 : ∀ i, 0 ≤ i → i < 512 → checkState 7 i = true :=
  range_split (mid := 256) block_7_1_0 block_7_1_1
private theorem block_7_3_0 : ∀ i, 0 ≤ i → i < 634 → checkState 7 i = true :=
  range_split (mid := 512) block_7_2_0 block_7_0_4
private theorem band_7 (i : Nat) (hi : i < N 7) : checkState 7 i = true :=
  block_7_3_0 i (Nat.zero_le _) hi
private theorem band_8 (i : Nat) (hi : i < N 8) : checkState 8 i = true :=
  (fun i hlo hhi => span_ok check_8_0 i hlo hhi) i (Nat.zero_le _) hi
private theorem band_9 (i : Nat) (hi : i < N 9) : checkState 9 i = true :=
  (fun i hlo hhi => span_ok check_9_0 i hlo hhi) i (Nat.zero_le _) hi

private theorem checked : ∀ s ≤ 9, ∀ i < N s, checkState s i = true := by
  intro s hs i hi
  interval_cases s
  · simp [N] at hi
  · simp [N] at hi
  · simp [N] at hi
  · exact band_3 i hi
  · exact band_4 i hi
  · exact band_5 i hi
  · exact band_6 i hi
  · exact band_7 i hi
  · exact band_8 i hi
  · exact band_9 i hi
private theorem low_63 : Lower dom_63 roots_63 goal 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal := by
    have hb : isConstB dom_63 goal = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at hb; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  let zs := roots_63.filter (fun x => decide (x ∈ ws))
  have hsub : zs.Sublist roots_63 := List.filter_sublist
  have hpz : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : roots_63.Nodup))).2 ?_
    intro x; simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  rw [goal_mask] at hrun
  have hzs := Run.perm hpz hrun
  have he := initialFull hsub hzs
  rw [he] at hzs
  have hmin : 5 ≤ s := by have := run_len hzs; change 6 ≤ s + 1 at this; omega
  have hs : s ≤ 9 := by omega
  have hf : found S N idx s roots_63 = true := by
    interval_cases s <;> decide +kernel
  simp only [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
  exact statesSound checked s hs _ hf.1 (Run.perm hf.2 hzs)

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def fn (x : Fin 6 → Bool) : Bool := goal.testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem lower : ∀ t : ℕ, HasCircuitSize 6 fn t → 10 ≤ t :=
  lower_to_circuit6 fn goal 10 (by decide +kernel) (by unfold IsConst; decide +kernel) low_63

set_option maxHeartbeats 2500000 in
theorem upper : HasCircuitSize 6 fn 10 := by
  let C : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [13, 14]⟩], 15⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · simp [FanInTwo, C]
  · decide +kernel

end PEqualNP.Outside.V_meta_78168__k10_aux

theorem PEqualNP.Outside.V_meta_78168__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18369900215343574760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18369900215343574760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78168__k10_aux.upper, PEqualNP.Outside.V_meta_78168__k10_aux.lower⟩

