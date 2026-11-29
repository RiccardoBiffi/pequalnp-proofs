import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77128__k10_aux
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

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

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

private def goal : Nat := 4278746647363583
private def dom_63 : Nat := 18446744073709551615
private def roots_63 : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
private def pairs : List (Nat × Nat) := [(39, 38), (31, 15), (46, 44), (56, 24), (29, 21), (52, 48), (46, 38), (25, 24), (39, 35), (39, 7), (52, 36), (39, 37), (56, 48), (43, 41), (54, 38), (25, 9), (53, 21), (43, 11), (31, 30), (27, 19), (56, 40), (54, 22), (42, 26), (43, 35), (55, 51), (25, 11), (52, 28), (46, 14), (53, 37), (42, 40), (54, 51), (39, 45), (39, 51), (42, 38), (53, 51), (42, 11), (42, 41), (42, 50), (42, 35), (52, 37), (42, 14), (52, 22), (25, 49), (52, 38), (25, 41), (27, 11), (27, 26), (29, 28), (54, 50), (42, 44), (52, 21), (53, 49), (31, 23), (52, 44), (59, 51), (61, 45), (25, 1), (25, 8), (25, 16), (25, 21), (27, 9), (27, 17), (27, 24), (29, 9), (29, 17), (29, 24), (39, 3), (39, 5), (39, 6), (39, 11), (39, 21), (39, 33), (42, 2), (52, 4), (56, 26), (56, 28), (58, 26), (60, 28), (25, 13), (25, 17), (25, 19), (25, 26), (25, 28), (42, 10), (42, 34), (43, 15), (47, 15), (47, 45), (52, 20), (53, 23), (55, 23)]
private def wireAtPacked : Nat → Nat → Nat
  | 0, 0 => (0xffff + ((0xff00ff + ((0xf0f0f0f + ((0x33333333 + ((0x55555555 + ((0xaaaaaaaa + ((0xcccccccc + (0xf0f0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xff00ff00 + ((0xfff0fff0 + ((0xffff0000 + ((0xffffcccc + ((0xffffffff + ((0xff000000ff + ((0xf0f00000f0f + (0x333300000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x333300003333 + ((0x33330000ffff + ((0x333333333333 + ((0x3333ffffffff + ((0x555500005555 + ((0x555555555555 + ((0xaaaa0000aaaa + (0xaaaaaaaaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0xcccc00000000 + ((0xcccc0000cccc + ((0xcccccccccccc + ((0xf0f00000f0f0 + ((0xff000000ff00 + ((0xfff00000fff0 + ((0xffff00000000 + (0xffff0000aaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xffff0000ff00 + ((0xffff0000ffff + ((0xffff00ffffff + ((0xffff5555ffff + ((0xffffffffffff + ((0xf000f00000000 + ((0xf000f000f000f + (0xf000f00ff00ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xf000f0f0f0f0f + ((0xf000fffffffff + ((0xf0f0f000f0f0f + ((0xf333f000f333f + ((0xf333fffffffff + ((0xfffff000fffff + ((0x33003300330033 + (0x33333300333333 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x55005500550055 + ((0x55005555555555 + ((0xaa00aa00aa00aa + ((0xaa00aaaaaaaaaa + ((0xcc00cc00cc00cc + ((0xcccccc00cccccc + ((0xf000f000000000 + (0xf000f000f000f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0xf000f0f0f0f0f0 + ((0xf0f0f000f0f0f0 + ((0xff000000ff0000 + ((0xff00cc00ff00cc + ((0xff00ff00000000 + ((0xff00ff00aa00aa + ((0xff00ff00ff0000 + (0xff00ff00ff00ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0xff00ff00ffffff + ((0xff00ff55ff55ff + ((0xff00ffffffffff + ((0xff33ff00ff33ff + ((0xffffff00ffffff + ((0x303030303030303 + ((0x303333303033333 + (0x30f030f030f030f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x505050505050505 + ((0x50f050f050f050f + ((0xa0a0a0a0a0a0a0a + ((0xc0c0c0c0c0c0c0c + ((0xc0ccccc0c0ccccc + ((0xf000f000f000f00 + ((0xf0f00000f0f0000 + (0xf0f0a0a0f0f0a0a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0xf0f0c0c00000000 + ((0xf0f0c0c0f0f0c0c + ((0xf0f0f0f00000000 + ((0xf0f0f0f0a0a0a0a + ((0xf0f0f0f0c0c0c0c + ((0xf0f0f0f0f000f00 + ((0xf0f0f0f0f0f0000 + (0xf0f0f0f0f0f0f0f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0xf0f0f0f0f0fffff + ((0xf0f0f0f0fff0fff + ((0xf0f0f0f3f3f3f3f + ((0xf0f0f0f5f5f5f5f + ((0xf0f0f0fffffffff + ((0xf0f3f3f0f0f3f3f + ((0xf0f3f3fffffffff + (0xf0f5f5f0f0f5f5f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0xf0fffff0f0fffff + ((0xfff0fff0fff0fff + ((0x1111111111111111 + ((0x1111333311113333 + ((0x2222222222222222 + ((0x3030303030303030 + ((0x30f030f030f030f0 + (0x3300330033003300 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x3322332233223322 + ((0x3330333000000000 + ((0x3330333033303330 + ((0x3333000033330000 + ((0x3333333300000000 + ((0x3333333322222222 + ((0x3333333330303030 + (0x3333333333003300 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x3333333333330000 + ((0x3333333333333333 + ((0x333333333333ffff + ((0x3333333333ff33ff + ((0x333333333f3f3f3f + ((0x3333333377777777 + ((0x33333333ffffffff + (0x3333ffff3333ffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x333f333f333f333f + ((0x333f333fffffffff + ((0x3377337733773377 + ((0x33ff33ff33ff33ff + ((0x3f3f3f3f3f3f3f3f + ((0x4444444444444444 + ((0x4444cccc4444cccc + (0x5050505050505050 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x50f050f050f050f0 + ((0x5500550055005500 + ((0x5544554455445544 + ((0x5550555055505550 + ((0x5555000055550000 + ((0x5555444455554444 + ((0x5555505055555050 + (0x5555555500000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x5555555555005500 + ((0x5555555555550000 + ((0x5555555555555555 + ((0x555555555555ffff + ((0x5555555555ff55ff + ((0x55555555ffffffff + ((0x55555f5f55555f5f + (0x5555777755557777 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x5555ffff5555ffff + ((0x555f555f555f555f + ((0x5577557755775577 + ((0x55ff55ff55ff55ff + ((0x5f5f5f5f5f5f5f5f + ((0x7777777777777777 + ((0x8080808080808080 + (0x8800880088008800 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x8888000088880000 + ((0x8888888800000000 + ((0x8888888888888888 + ((0x88888888aaaaaaaa + ((0x8888cccc8888cccc + ((0xa000a000a000a000 + ((0xa0a00000a0a00000 + (0xa0a0a0a000000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0xa0a0a0a0a0a0a0a0 + ((0xa0a0a0a0aaaaaaaa + ((0xa0f0a0f0a0f0a0f0 + ((0xa8a8a8a8a8a8a8a8 + ((0xaa000000aa000000 + ((0xaa00aa0000000000 + ((0xaa00aa00aa00aa00 + (0xaa00aaaaaa00aaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0xaa80aa80aa80aa80 + ((0xaa888888aa888888 + ((0xaa88aa88aa00aa00 + ((0xaa88aa88aa88aa88 + ((0xaaa08880aaa08880 + ((0xaaa0a0a0aaa0a0a0 + ((0xaaa0aaa000000000 + (0xaaa0aaa0aa00aa00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0xaaa0aaa0aaa0aaa0 + ((0xaaa8aaa8aaa8aaa8 + ((0xaaaa000000000000 + ((0xaaaa0000aaaa0000 + ((0xaaaa00aaaaaa00aa + ((0xaaaa8080aaaa8080 + ((0xaaaa888800000000 + (0xaaaa8888aaaa0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0xaaaa8888aaaa8888 + ((0xaaaaa0a0aaaa0000 + ((0xaaaaa0a0aaaaa0a0 + ((0xaaaaa8a8aaaaa8a8 + ((0xaaaaaa00aaaaaa00 + ((0xaaaaaa88aa00aa00 + ((0xaaaaaa88aaaaaa88 + (0xaaaaaaa0aaaa0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0xaaaaaaa0aaaaaaa0 + ((0xaaaaaaaa00000000 + ((0xaaaaaaaa88888888 + ((0xaaaaaaaaa0a0a0a0 + ((0xaaaaaaaaaa000000 + ((0xaaaaaaaaaa00aa00 + ((0xaaaaaaaaaa88aa88 + (0xaaaaaaaaaaa0aaa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0xaaaaaaaaaaaa0000 + ((0xaaaaaaaaaaaa8888 + ((0xaaaaaaaaaaaaa0a0 + ((0xaaaaaaaaaaaaaa00 + ((0xaaaaaaaaaaaaaaaa + ((0xaaaaaaaaaaaaffff + ((0xaaaaaaaaaaffaaff + (0xaaaaaaaaffffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0xaaaaafafaaaaafaf + ((0xaaaabbbbaaaabbbb + ((0xaaaaffaaaaaaffaa + ((0xaaaaffffaaaaffff + ((0xaaafaaafaaafaaaf + ((0xaabbaabbaabbaabb + ((0xaaffaaaaaaffaaaa + (0xaaffaaffaaffaaff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0xaf0faf0faf0faf0f + ((0xafafafafaaaaaaaa + ((0xafafafafafafafaf + ((0xbbbb3333bbbb3333 + ((0xbbbbbbbbaaaaaaaa + ((0xbbbbbbbbbbbbbbbb + ((0xc000c000c000c000 + (0xc0c00000c0c00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0xc0c0c0c000000000 + ((0xc0c0c0c0c0c0c0c0 + ((0xc0c0ccccc0c0cccc + ((0xc0f0c0f0c0f0c0f0 + ((0xc8c8c8c8c8c8c8c8 + ((0xcc000000cc000000 + ((0xcc00cc0000000000 + (0xcc00cc00cc00cc00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0xcc00cccccc00cccc + ((0xcc80cc80cc80cc80 + ((0xcc88cc8800000000 + ((0xcc88cc8888888888 + ((0xcc88cc88cc00cc00 + ((0xcc88cc88cc88cc88 + ((0xccc0ccc000000000 + (0xccc0ccc0c0c0c0c0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0xccc0ccc0cc00cc00 + ((0xccc0ccc0ccc0ccc0 + ((0xccc8ccc888888888 + ((0xccc8ccc8ccc8ccc8 + ((0xcccc000000000000 + ((0xcccc0000cccc0000 + ((0xcccc8888cccc8888 + (0xccccc0c0ccccc0c0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0xcccccc00cccccc00 + ((0xcccccc88cccccc88 + ((0xccccccc0cccc0000 + ((0xccccccc0ccccccc0 + ((0xcccccccc00000000 + ((0xcccccccc0000cccc + ((0xcccccccc00cc00cc + (0xcccccccc0c0c0c0c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0xcccccccc44444444 + ((0xcccccccc80808080 + ((0xcccccccc88008800 + ((0xcccccccc88880000 + ((0xcccccccc88888888 + ((0xccccccccc000c000 + ((0xccccccccc0c00000 + (0xccccccccc0c0c0c0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0xccccccccc8c8c8c8 + ((0xcccccccccc000000 + ((0xcccccccccc00cc00 + ((0xcccccccccc88cc88 + ((0xccccccccccc0ccc0 + ((0xcccccccccccc0000 + ((0xcccccccccccc8888 + (0xccccccccccccc0c0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0xcccccccccccccc00 + ((0xcccccccccccccccc + ((0xccccccccccccffff + ((0xccccccccccffccff + ((0xcccccccccfcfcfcf + ((0xccccccccdddddddd + ((0xcccccccceeeeeeee + (0xccccccccfcfcfcfc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0xccccccccffccffcc + ((0xccccccccffffcccc + ((0xccccccccffffffff + ((0xccccffffccccffff + ((0xcccfcccfcccfcccf + ((0xcccfcccfffffffff + ((0xccddccddccddccdd + (0xccffccccccffcccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0xccffccffccffccff + ((0xcf0fcf0fcf0fcf0f + ((0xcfcfcccccfcfcccc + ((0xcfcfcfcfcfcfcfcf + ((0xddddccccddddcccc + ((0xdddddddddddddddd + ((0xe0e0e0e0e0e0e0e0 + (0xeaeaeaeaeaeaeaea <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0xececccccececcccc + ((0xecececececececec + ((0xee00ee00ee00ee00 + ((0xeeaaeeaaaaaaaaaa + ((0xeeaaeeaaeeaaeeaa + ((0xeecccccceecccccc + ((0xeecceecceecceecc + (0xeeee0000eeee0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0xeeeeaaaaaaaaaaaa + ((0xeeeeaaaaeeeeaaaa + ((0xeeeecccc00000000 + ((0xeeeeccccaaaa0000 + ((0xeeeecccccccccccc + ((0xeeeecccceeeecccc + ((0xeeeeeeee00000000 + (0xeeeeeeeeaaaaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xeeeeeeeecccccccc + ((0xeeeeeeeeeeeeeeee + ((0xf0000000f0000000 + ((0xf000f00000000000 + ((0xf000f000f000f000 + ((0xf0a0f0a0f0a0f0a0 + ((0xf0c0f0c0f0c0f0c0 + (0xf0f0000000000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xf0f00000f0f00000 + ((0xf0f000f0f0f000f0 + ((0xf0f08080f0f08080 + ((0xf0f0a0a000000000 + ((0xf0f0a0a0a0a0a0a0 + ((0xf0f0a0a0f0f00000 + ((0xf0f0a0a0f0f0a0a0 + (0xf0f0c0c000000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xf0f0c0c0c0c0c0c0 + ((0xf0f0c0c0f0f00000 + ((0xf0f0c0c0f0f0c0c0 + ((0xf0f0e0e0a0a0a0a0 + ((0xf0f0e0e0f0f0e0e0 + ((0xf0f0f000f0f0f000 + ((0xf0f0f0a0f0f0f0a0 + (0xf0f0f0c0f000f000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xf0f0f0c0f0f0f0c0 + ((0xf0f0f0f000000000 + ((0xf0f0f0f00000f0f0 + ((0xf0f0f0f000f000f0 + ((0xf0f0f0f030303030 + ((0xf0f0f0f050505050 + ((0xf0f0f0f080808080 + (0xf0f0f0f0a000a000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xf0f0f0f0a0a00000 + ((0xf0f0f0f0a0a0a0a0 + ((0xf0f0f0f0c000c000 + ((0xf0f0f0f0c0c00000 + ((0xf0f0f0f0c0c0c0c0 + ((0xf0f0f0f0e0e0e0e0 + ((0xf0f0f0f0f0000000 + (0xf0f0f0f0f000f000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0xf0f0f0f0f0a0f0a0 + ((0xf0f0f0f0f0c0f0c0 + ((0xf0f0f0f0f0f00000 + ((0xf0f0f0f0f0f0a0a0 + ((0xf0f0f0f0f0f0c0c0 + ((0xf0f0f0f0f0f0f000 + ((0xf0f0f0f0f0f0f0f0 + (0xf0f0f0f0f0f0ffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0xf0f0f0f0f0fff0ff + ((0xf0f0f0f0f3f3f3f3 + ((0xf0f0f0f0f5f5f5f5 + ((0xf0f0f0f0fafafafa + ((0xf0f0f0f0fcfcfcfc + ((0xf0f0f0f0fff0fff0 + ((0xf0f0f0f0fffff0f0 + (0xf0f0f0f0ffffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xf0f0f3f3f0f0f3f3 + ((0xf0f0f3f3ffffffff + ((0xf0f0f5f5f0f0f5f5 + ((0xf0f0fff0f0f0fff0 + ((0xf0f0fffff0f0ffff + ((0xf0fff0fff0fff0ff + ((0xf3f0f3f0f3f0f3f0 + (0xf3f33333f3f33333 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xf3f3f3f3f3f3f3f3 + ((0xf5f0f5f0f5f0f5f0 + ((0xf5f5f5f5f5f5f5f5 + ((0xf8f0f8f0f8f0f8f0 + ((0xf8f8f8f8f8f8f8f8 + ((0xfa00fa00fa00fa00 + ((0xfaaafaaaaaaaaaaa + (0xfaaafaaafaaafaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xfaf0f0f0faf0f0f0 + ((0xfaf0faf000000000 + ((0xfaf0faf0aa00aa00 + ((0xfaf0faf0f0f0f0f0 + ((0xfaf0faf0faf0faf0 + ((0xfafa0000fafa0000 + ((0xfafaaaaaaaaaaaaa + (0xfafaaaaafafaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xfafaf0f0fafaf0f0 + ((0xfafafafa00000000 + ((0xfafafafaaaaaaaaa + ((0xfafafafaf0f0f0f0 + ((0xfafafafafafafafa + ((0xfc00fc00fc00fc00 + ((0xfcccccccfccccccc + (0xfcccfcccfcccfccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xfcf0ccc0fcf0ccc0 + ((0xfcf0f0f0fcf0f0f0 + ((0xfcf0fcf000000000 + ((0xfcf0fcf0cc00cc00 + ((0xfcf0fcf0f0f0f0f0 + ((0xfcf0fcf0fcf0fcf0 + ((0xfcfc0000fcfc0000 + (0xfcfccccc00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0xfcfccccccccccccc + ((0xfcfcccccf0f00000 + ((0xfcfcccccfcfccccc + ((0xfcfcf0f0fcfcf0f0 + ((0xfcfcfcfc00000000 + ((0xfcfcfcfccccccccc + ((0xfcfcfcfcf0f0f0f0 + (0xfcfcfcfcfcfcfcfc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xfef0fef0fef0fef0 + ((0xfefeccccfefecccc + ((0xfefefefefefefefe + ((0xff00000000000000 + ((0xff000000ff000000 + ((0xff00aa00ff00aa00 + ((0xff00cc0000000000 + (0xff00cc00ff000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xff00cc00ff00cc00 + ((0xff00ee00aa00aa00 + ((0xff00ee00ff00ee00 + ((0xff00f000ff00f000 + ((0xff00fc00ff00fc00 + ((0xff00ff0000000000 + ((0xff00ff00aa000000 + (0xff00ff00aa00aa00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xff00ff00cc00cc00 + ((0xff00ff00ee00ee00 + ((0xff00ff00f000f000 + ((0xff00ff00fa00fa00 + ((0xff00ff00ff000000 + ((0xff00ff00ff00aa00 + ((0xff00ff00ff00cc00 + (0xff00ff00ff00f000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xff00ff00ff00ff00 + ((0xff00ff00ff00ffff + ((0xff00ff00ff55ff55 + ((0xff00ff00ffffffff + ((0xff00ff33ff00ff33 + ((0xff00ffffff00ffff + ((0xff0f0f0fff0f0f0f + (0xff0fff0f00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xff0fff0f0f0f0f0f + ((0xff0fff0fff00ff00 + ((0xff0fff0fff0fff0f + ((0xff0fff0fffffffff + ((0xff333333ff333333 + ((0xff33ff33ff33ff33 + ((0xff55ff5555555555 + (0xff55ff55ff55ff55 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xff88ff88ff88ff88 + ((0xffa0ffa0ff00ff00 + ((0xffa0ffa0ffa0ffa0 + ((0xffaa0000ffaa0000 + ((0xffaaaaaaaaaaaaaa + ((0xffaaaaaaffaaaaaa + ((0xffaacc88aaaa8888 + (0xffaacc88ffaacc88 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xffaaeeaaaaaaaaaa + ((0xffaaff00ffaaff00 + ((0xffaaffaa00000000 + ((0xffaaffaaaaaaaaaa + ((0xffaaffaaff00ff00 + ((0xffaaffaaffaaffaa + ((0xffc0ffc0ffc0ffc0 + (0xffcc0000ffcc0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0xffcccccc00000000 + ((0xffcccccccccccccc + ((0xffccccccff000000 + ((0xffccccccffcccccc + ((0xffccff00ffccff00 + ((0xffccffcc00000000 + ((0xffccffcccccccccc + (0xffccffccff00ff00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0xffccffccffccffcc + ((0xffeeccccffeecccc + ((0xffeeffeeffeeffee + ((0xfff0000000000000 + ((0xfff00000ff000000 + ((0xfff00000fff00000 + ((0xfff0aaa0aaa0aaa0 + (0xfff0aaa0fff0aaa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0xfff0ccc000000000 + ((0xfff0ccc0ccc0ccc0 + ((0xfff0ccc0f0f0c0c0 + ((0xfff0ccc0ff00cc00 + ((0xfff0ccc0fff00000 + ((0xfff0ccc0fff0ccc0 + ((0xfff0f0f000000000 + (0xfff0f0f0f0f0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0xfff0f0f0ff000000 + ((0xfff0f0f0fff0f0f0 + ((0xfff0faf0fff0faf0 + ((0xfff0fcf000000000 + ((0xfff0fcf0f0f0f0f0 + ((0xfff0fcf0fff0fcf0 + ((0xfff0ff00ff00ff00 + (0xfff0ff00fff0ff00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0xfff0ffa000000000 + ((0xfff0ffa0ff00ff00 + ((0xfff0ffa0fff0ffa0 + ((0xfff0ffc000000000 + ((0xfff0ffc0ff00ff00 + ((0xfff0ffc0fff0ffc0 + ((0xfff0fff000000000 + (0xfff0fff0aaa0aaa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0xfff0fff0ccc0ccc0 + ((0xfff0fff0f0f0f0f0 + ((0xfff0fff0faf0faf0 + ((0xfff0fff0fcf0fcf0 + ((0xfff0fff0ff00ff00 + ((0xfff0fff0ffa0ffa0 + ((0xfff0fff0ffc0ffc0 + (0xfff0fff0fff00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0xfff0fff0fff0f0f0 + ((0xfff0fff0fff0ff00 + ((0xfff0fff0fff0fff0 + ((0xfff0fff0ffffffff + ((0xfffa0000aaaa0000 + ((0xfffa0000fffa0000 + ((0xfffaaaaaaaaaaaaa + (0xfffafffa00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0xfffafffaaaaaaaaa + ((0xfffafffafffafffa + ((0xfffc0000fffc0000 + ((0xfffccccc00000000 + ((0xfffccccccccccccc + ((0xfffcccccfffccccc + ((0xfffcfffc00000000 + (0xfffcfffccccccccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0xfffcfffcfffcfffc + ((0xffff000000000000 + ((0xffff0000aa000000 + ((0xffff0000aaaa0000 + ((0xffff0000cccc0000 + ((0xffff0000eeee0000 + ((0xffff0000f0f00000 + (0xffff0000fafa0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0xffff0000ff000000 + ((0xffff0000ffaa0000 + ((0xffff0000ffcc0000 + ((0xffff0000fff00000 + ((0xffff0000ffff0000 + ((0xffff0000ffff00ff + ((0xffff0000ffff5555 + (0xffff0000ffffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0xffff000fffff000f + ((0xffff00ffffff00ff + ((0xffff0f0fffff0f0f + ((0xffff333300000000 + ((0xffff333333333333 + ((0xffff3333ffff0000 + ((0xffff3333ffff3333 + (0xffff3333ffffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0xffff555555555555 + ((0xffff5555ffff5555 + ((0xffff8888ffff0000 + ((0xffff8888ffff8888 + ((0xffffa0a0ffffa0a0 + ((0xffffaa00ffffaa00 + ((0xffffaaaa00000000 + (0xffffaaaaaaaaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 7 => (0xffffaaaaffff0000 + ((0xffffaaaaffffaaaa + ((0xffffc0c0ffffc0c0 + ((0xffffcc00ffff0000 + ((0xffffcc00ffffcc00 + ((0xffffcc8800000000 + ((0xffffcc88ffff0000 + (0xffffcc88ffffcc88 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 0 => (0xffffccc000000000 + ((0xffffccc0ffff0000 + ((0xffffccc0ffffccc0 + ((0xffffcccc00000000 + ((0xffffccccaaaa8888 + ((0xffffcccccccccccc + ((0xffffcccceeeecccc + (0xffffccccf0f0c0c0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 1 => (0xffffccccfcfccccc + ((0xffffccccff00cc00 + ((0xffffccccffcccccc + ((0xffffccccffff0000 + ((0xffffccccffff8888 + ((0xffffccccffffc0c0 + ((0xffffccccffffcc00 + (0xffffccccffffcccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 2 => (0xffffccccffffffff + ((0xffffeeee00000000 + ((0xffffeeeeaaaaaaaa + ((0xffffeeeeffffeeee + ((0xfffff000fffff000 + ((0xfffff0f000000000 + ((0xfffff0f0f0f0f0f0 + (0xfffff0f0ffff0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 3 => (0xfffff0f0fffff0f0 + ((0xfffffafafffffafa + ((0xfffffcfc00000000 + ((0xfffffcfcf0f0f0f0 + ((0xfffffcfcfffffcfc + ((0xffffff0000000000 + ((0xffffff00ff00ff00 + (0xffffff00ffff0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 4 => (0xffffff00ffffff00 + ((0xffffffaa00000000 + ((0xffffffaaaaaaaaaa + ((0xffffffaaffffffaa + ((0xffffffcc00000000 + ((0xffffffccff00ff00 + ((0xffffffccffffffcc + (0xfffffff000000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 5 => (0xfffffff0ffff0000 + ((0xfffffff0fffffff0 + ((0xffffffff00000000 + ((0xffffffff00003333 + ((0xffffffff0000ffff + ((0xffffffff000f000f + ((0xffffffff00ff00ff + (0xffffffff0f0f0f0f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 6 => (0xffffffff33333333 + ((0xffffffff55555555 + ((0xffffffff88888888 + ((0xffffffffa0a0a0a0 + ((0xffffffffaa000000 + ((0xffffffffaa00aa00 + ((0xffffffffaaaa0000 + (0xffffffffaaaaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 7 => (0xffffffffc0c0c0c0 + ((0xffffffffcc00cc00 + ((0xffffffffcccc0000 + ((0xffffffffcccccccc + ((0xffffffffeeeeeeee + ((0xfffffffff000f000 + ((0xfffffffff0f00000 + (0xfffffffff0f0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 0 => (0xfffffffffafafafa + ((0xfffffffffcfcfcfc + ((0xffffffffff000000 + ((0xffffffffff00ff00 + ((0xffffffffffaaffaa + ((0xffffffffffccffcc + ((0xfffffffffff0fff0 + (0xffffffffffff0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 1 => (0xffffffffffffaaaa + ((0xffffffffffffcccc + ((0xfffffffffffff0f0 + (0xffffffffffffff00 <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def wireAt (i : Nat) : Nat :=
  (wireAtPacked (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states4Packed : Nat → Nat → Nat
  | 0, 0 => (0x891e86e0b04 + ((0x23d6e1662cd000 + ((0x891e86e0cc400000 + ((0x7a0cc0fd00000000 + ((0x6a0cc40000000224 + ((0x2e100000000891e8 + ((0x400000002247cda8 + ((0x891b83302c + (0x1e86e0cc08500 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x891e86e08a4 + ((0x2247a1b82e1000 + ((0x7a1e56e0cc400000 + ((0x7f9a82e100000000 + ((0x444a640000000224 + ((0x2c100000000891f8 + ((0x40000000213795b8 + ((0x891fe3b4a6 + (0x2247a1b82b100 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x90db8518b34 + (0x243795b82c1000 <<< 64))
  | _, _ => 0
private def states4 (i : Nat) : Nat :=
  (states4Packed (i / 64) (i / 8 % 8) >>> (74 * (i % 8))) &&& (0xffffffffffffffff + (0x3ff <<< 64))
private def keys4Packed : Nat → Nat → Nat
  | 0, 0 => (0x105bf95b8fd0d942 + ((0x28050182d57ec851 + ((0x42d9cf41bb140cbe + ((0x47eeb465431040f5 + ((0x4fb5631ddc1ffe52 + ((0x5a4a7d3b8e2e305a + ((0x7a2205c1e0a45d3d + (0x7bc6104562270e39 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x7e1182cf632a6d5a + ((0x812f31a2f799e287 + ((0x98f81ac22be966a7 + ((0xab4c12e16ee273e4 + ((0xad62a20f23a08833 + ((0xb285972c85af4dc9 + ((0xb570270fcb8ba074 + (0xc311e1447602228e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0xf9c279f5b2db80e3 + (0xffa38fba32a27480 <<< 64))
  | _, _ => 0
private def keys4 (i : Nat) : Nat :=
  (keys4Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states5Packed : Nat → Nat → Nat
  | 0, 0 => (0x24f891f36a0cc5 + ((0x90e246a166229400 + ((0x891b822857500000 + ((0x6e0f122940000243 + ((0x544cc5000009a9e5 + ((0x33140000224761b8 + ((0x50000090e246a566 + ((0x243891a8598b8 + (0x90e246e0b815d40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x243891b8654cc5 + ((0x90e247f1b8331400 + ((0x8920a6e0cc500000 + ((0x528cc08540000240 + ((0x6e1665000009a9a8 + ((0x2294000026a891ce + ((0x5000009aa246a14a + ((0x243891d36e166 + (0x891fe6e11131d40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x26a891ed6e0cc5 + ((0x9aa246a14a2e1400 + ((0x795b8598cc500000 + ((0x7b4cc0fd40000243 + ((0x598bb5000009aa24 + ((0x33140000243891b8 + ((0x500000891f36e111 + ((0x24f891fe6e0b0 + (0x9aa2469d662dd40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x2247f9b8330105 + ((0x90e24709b8331400 + ((0x891b8590cc500000 + ((0x829a82e140000243 + ((0x528cc5000009aa24 + ((0x2c140000243891b8 + ((0x500000891fe6e0f1 + ((0x243891f46e0cc + (0x9aa247b5a833140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x2247f9b8444915 + ((0x90e24528cc0fd400 + ((0x891b857ccc500000 + ((0x3302104d40000243 + ((0x3305c5000006e166 + ((0x10d40000243891b8 + ((0x5000009aa24598b8 + ((0x2438920a6e0cc + (0x891b85988a04d40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x2247cda8444cc5 + ((0x9aa24828ed299400 + ((0x7f9b8668cc500000 + ((0x6e16633140000224 + ((0x598cc500000891e8 + ((0x9940000243891b4 + ((0x50000090e246e0cc + ((0x2247f9b83306a + (0x891b8598b804d40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x2247f9b8444bf5 + ((0x90e246a14a331400 + ((0x6e0fc33021500000 + ((0x828cc0fd400001fe + ((0x3307650000090e24 + ((0x229400002247f9b8 + ((0x500000891fe6e0fc + ((0x243891b8598bd + (0x90e246e16632540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x24f891e86e0cc5 + ((0x84e0a795b8331400 + ((0x7f9b8444cc500000 + ((0x6f16633140000228 + ((0x6a0cc50000090e24 + ((0x331400002438920a + ((0x500000891fe6e0f3 + ((0x243891b8598b7 + (0x90db85988a08540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x243891b853ccc5 + ((0x9aa247adb8331400 + ((0x7f9b833079500000 + ((0x598b808540000224 + ((0x444b050000090db8 + ((0xa5400002247f9b8 + ((0x500000891b8444b0 + ((0x2247f9b8444c5 + (0x90e246e1662e940 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x2247f9b8444c85 + ((0x90e24598cc10d400 + ((0x891b833050500000 + ((0x6e16634540000243 + ((0x544fc50000090e24 + ((0xfd4000022474db8 + ((0x500000891fe444b0 + ((0x26a795b83f0b0 + (0x8ba247f9b833140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x2207f9b8444cc5 + ((0x90e246e0cc175400 + ((0x7f9b8434cc500000 + ((0x76db833140000224 + ((0x444cc500000891fe + ((0x3314000021b7f9b8 + ((0x500000849fe6e111 + ((0x26a8914a33043 + (0x7f9e56e0fc33140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x2246e14a330135 + ((0x891fe6e0ee2c1400 + ((0x7f9b83c0cc500000 + ((0x6e16f33140000224 + ((0x3305250000090e24 + ((0x33100000243891b8 + ((0x500000002247a1b8 + ((0x224855fe6e0cc + (0x90e246e16623d40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x26a8920474d115 + ((0x9a9ed6e0cc085400 + ((0x891fe6e0cc500000 + ((0x6e0cc0a54000024f + ((0x3e8cc50000093e24 + ((0x331400002247f9b8 + ((0x500000891e86e111 + ((0x26a891ed6e08a + (0x9a9b8444b00b540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x224829b8330135 + ((0x891fe6e0f1331400 + ((0x891ed6e0b8500000 + ((0x3c4cc0a54000026a + ((0x3303f500000891b8 + ((0x4454000024f891fe + ((0x5000008920e7f9b8 + ((0x1fe791b8444cc + (0x9aa1b6e1663b540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x243892016e0cc5 + ((0x90e247a1b8331400 + ((0x891b85c0cc500000 + ((0x3c4cc0fd40000243 + ((0x444cc500000891fe + ((0x85400002247f9c9 + ((0x50000090db8528cc + ((0x243891fd6e0cc + (0x9a9e46e0f033140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x243891663303b5 + ((0x93e247f9a8331400 + ((0x891b85288a500000 + ((0x444cc0b540000243 + ((0x6e1665000007f9b8 + ((0x2e140000243891d0 + ((0x5000009aa247d5a8 + ((0x243891b8528b8 + (0x90e0a6e0cc08540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x2438920a6e08a5 + ((0x9aa246a1512e1400 + ((0x891f56e0cc500000 + ((0x829b82e140000243 + ((0x6e0cc50000090e24 + ((0xb540000243891ed + ((0x5000009a9b83c4cc + ((0x26a891a7524cc + (0x9a9ed795b833140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x2247f9b8444cc5 + ((0x891fe6e0b01c5400 + ((0x6e11133029500000 + ((0x6e15133140000224 + ((0x444ab50000090e24 + ((0x331400002247f9b8 + ((0x50000090a247f9b8 + ((0x2247b9b83f0cc + (0x892147f9b833140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x2247f92a444cc5 + ((0x891fe444cc0fd400 + ((0x444cc0fc29500000 + ((0x544cc0fd40000224 + ((0x2c02150000090e24 + ((0x331400001fe6e111 + ((0x50000090e247d5a8 + ((0x243891b8530cc + (0x90e246e15c33140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x243891fe6e0cc5 + ((0x892136e166331400 + ((0x891b8598be500000 + ((0x6a11133140000243 + ((0x544cc500000891fe + ((0x33140000243891a8 + ((0x500000791ad54511 + ((0x26a891fa444a6 + (0x9aa4b6e14633140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x2247f9b83b8cc5 + ((0x90e247c5b8331400 + ((0x6e0ee33029500000 + ((0x795b833140000224 + ((0x444cc50000090e0a + ((0x331400002247f9af + ((0x50000092e247f9b8 + ((0x2237f9b8444cc + (0x916247f9b833140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x2247f8ee3303f5 + ((0x9aa3e6e166331400 + ((0x891a851ccc500000 + ((0x6a1662a54000026a + ((0x524cc5000009aa24 + ((0x44540000243891b8 + ((0x5000009aa24799b8 + ((0x237891fe6e111 + (0x93dfe6e0cc08540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x26a795b8330785 + ((0x9aa247a5b8331400 + ((0x69d663f0cc500000 + ((0x7f9b822940000219 + ((0x598cc50000093e24 + ((0x33140000243891ac + ((0x500000891fe6e104 + ((0x1fe6e0f133021 + (0x795b8444b003140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x24f891fe6e0b85 + ((0x891fe6e0f1229400 + ((0x6a1662e00c500000 + ((0x7a1b833140000224 + ((0x598ed5000008920a + ((0x3314000026a891af + ((0x500000891fe6e0f2 + ((0x26a892043b4cc + (0x90e246e1662c140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x1fe795b8444b05 + ((0x9aa1b6e146445400 + ((0x7f9b844483500000 + ((0x6e16631540000224 + ((0x598c850000090e24 + ((0x33140000243891b8 + ((0x50000090e246e146 + ((0x26a93db8518b3 + (0x9aa247b5b82b140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x26a855e56e0b05 + ((0x891b8544cc04d400 + ((0x881b8598cc500000 + ((0x795b82c140000243 + ((0x3f0cc5000009aa4f + ((0x3314000021a6e166 + ((0x50000090e1b6e166 + ((0x2436e185598cc + (0x90e3b6e16633140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x243891b8520cc5 + ((0x90e246e166215400 + ((0x7f9b833019500000 + ((0x6e0f12c140000224 + ((0x330715000009a9e5 + ((0x331400002247f9b8 + ((0x5000009aa246e190 + ((0x2246e0cc1c429 + (0x891b86994733140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x243891b852ccc5 + ((0x9a9e56e111245400 + ((0x7f9e56e0cc500000 + ((0x330710fd40000215 + ((0x6e0cc500000891fe + ((0x314000024f7f9e5 + ((0x500000795b83c4cc + ((0x243891b833051 + (0x7f9b8444cc08540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x1b8444cc0a4215 + ((0x90db8544cc085400 + ((0x891fb6e0cc500000 + ((0x6e1112294000024f + ((0x22829500000891fe + ((0x331400002246e111 + ((0x5000007f9e56e0f1 + ((0x243891b85448a + (0x9aa1b6e14444540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x240891b8598cc5 + ((0x7f9113303f085400 + ((0x7f9b8444b8500000 + ((0x6e1512e140000224 + ((0x598cc50000090e24 + ((0x331400002438c9b8 + ((0x50000090e246e162 + ((0x1fe6e1113301d + (0x891a8528cc03140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x2247f9112283f5 + ((0x891fe6e135331400 + ((0x795b8444ad500000 + ((0x6e1113514000026a + ((0x6e0cc500000891fe + ((0x8540000241891fe + ((0x5000007f9b83b8cc + ((0x2247f9b8444c0 + (0x891fe6e0ee22940 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x26a795b8444b05 + ((0x9aa246a1662e1400 + ((0x892046e0cc500000 + ((0x6e11133140000243 + ((0x2c03f500000831fe + ((0x4454000026a79511 + ((0x500000891fe74db8 + ((0x23d891b8598cc + (0x891fe6e0fc2c140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x243891b8598cc5 + ((0x7f9e56e111331400 + ((0x6e1663f0b7500000 + ((0x444cc0a540000219 + ((0x598ab500000795b8 + ((0x33140000243891b8 + ((0x50000086db8544fc + ((0x2247edb8444cc + (0x9aa4b8ddb859940 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x26a891a82e0575 + ((0x90e246e150331400 + ((0x891663303f500000 + ((0x444cc0fd40000243 + ((0x51ccc5000007f9e5 + ((0x33140000243891b8 + ((0x5000009aa247a9b8 + ((0x26a891af51911 + (0x90e246e17133140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x213795b8598cc5 + ((0x891fe6e11d331400 + ((0x7f9b83bccc500000 + ((0x6e1662cd40000224 + ((0x3302950000090e39 + ((0xfd400002246e11d + ((0x50000090e2451ccc + ((0x26a8fdb8598b3 + (0x891fe7d91133140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x243891a8598cc5 + ((0x891ed7a1b8331400 + ((0x891b833057500000 + ((0x6e0f133140000243 + ((0x610cc5000009a9e5 + ((0x33140000243891b8 + ((0x50000090e246a966 + ((0x1fe795b83b8cc + (0x891fe6d11133140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x243891b6598cc5 + ((0x90e246bd66331400 + ((0x890cc15c3f500000 + ((0x3c4cc0fd40000243 + ((0x51ccc5000009a9e5 + ((0x6540000243891a8 + ((0x5000007f9b833021 + ((0x1fe6e0cc1c421 + (0x9aa246a14a33140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x2247f9b8228715 + ((0x89213829b8331400 + ((0x7f9e86e0cc500000 + ((0x6e10a33140000224 + ((0x3eccc500000891fe + ((0x599400002247f9b8 + ((0x50000090e37891b8 + ((0x243891a833057 + (0x891fe6e1112bd40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x243891b8330375 + ((0x7f9b84448a085400 + ((0x78db83b8cc500000 + ((0x7b5b82c140000224 + ((0xfc375000009aa24 + ((0x33140000243890cc + ((0x5000009aa247e511 + ((0x2247f9b8444ba + (0x9aa247b1b833140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x2247b5b83300c5 + ((0x9aa246e0cc0ad400 + ((0x795b82c071500000 + ((0x6bd663ad4000026a + ((0x6e0cc5000009aa24 + ((0x4d400002247f9ed + ((0x500000891b8598cc + ((0x26a791b8444af + (0x90e246e0cc17940 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x224598cc0fc135 + ((0x9a9a8598b8085400 + ((0x6e14733013500000 + ((0x6e0fc33140000224 + ((0x41ccc500000891fe + ((0xa5400002247f9b8 + ((0x500000891b83f0cc + ((0x2246e17133013 + (0x7f9e56e0cc1c540 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x2438920a6e0b05 + ((0x891fe6e10c331400 + ((0x7f9b8470cc500000 + ((0x3f0cc0fd40000224 + ((0x444cc500000891fe + ((0x4d400002247e1b8 + ((0x500000891a8598cc + ((0x2246e0cc15c13 + (0x9a9e56e0ee33140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x2436e166330215 + ((0x835fe6e111331400 + ((0x7f9b8468cc500000 + ((0x5451133140000224 + ((0x598cc500000891ae + ((0x17540000243891a7 + ((0x5000009aa246a0cc + ((0x24f891f36e0cc + (0x90e246e16622940 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x1fe795b84448a5 + ((0x891af544fc331400 + ((0x7f9b83306c500000 + ((0x3303f08540000224 + ((0x444a650000090d66 + ((0x2c5400002247f9d5 + ((0x500000891fe6e111 + ((0x243891b8598b8 + (0x891fe6e0ed33140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x2436e147330215 + ((0x90e246e159331400 + ((0x891662283f500000 + ((0x7a1b833140000243 + ((0x51c8a5000009aa24 + ((0x23d40000243891b8 + ((0x5000009aa246a166 + ((0x2246b551444af + (0x90e24598b80fd40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x237891b8544fc5 + ((0x891fe6e0cc1a5400 + ((0x891b851cb8500000 + ((0x598cc08540000243 + ((0x15c2150000090da8 + ((0x1e1400002436e0cc + (0x891fe6e0cc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states5 (i : Nat) : Nat :=
  (states5Packed (i / 64) (i / 8 % 8) >>> (74 * (i % 8))) &&& (0xffffffffffffffff + (0x3ff <<< 64))
private def keys5Packed : Nat → Nat → Nat
  | 0, 0 => (0xc3fa6afde681b9 + ((0x17a2b4a83fee471 + ((0x1c1e6aeed4a35dc + ((0x297d040f48aaee0 + ((0x2dd7d47a9b87cfd + ((0x4213b9663b87217 + ((0x497da1e186e599e + (0x4df958281b9ab09 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x5254f720e8de1b8 + ((0x5ec635237eb2322 + ((0x6586e99cf8cf92d + ((0x89f1ccbb49e2f52 + ((0x91ead5a6b362528 + ((0xaea8f55b5a18e73 + ((0xb6cd44d78f4a089 + (0xb6d9a4a0e0635b7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0xb9d345c15f45182 + ((0xe083e294a1103a0 + ((0xf852f612bb1ec2a + ((0x10b2197f9df085b9 + ((0x11fc63374c633b53 + ((0x125d2abbb1eacbaf + ((0x126c264e924ba033 + (0x131953fb9f28bc32 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x13b04a187568bfe7 + ((0x145c52cbf81a4379 + ((0x15418a93dd6a4205 + ((0x15f590d4af6fcceb + ((0x16bc10f21057a80b + ((0x16c0c6d6f8748b1b + ((0x186fa883659a262b + (0x1878c83837004316 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x1a93f281a8d55ea9 + ((0x1bd0f6159853dc42 + ((0x1c70dff82cbec399 + ((0x1ca2dd8f6323f492 + ((0x1ce0b3f5b0bd8328 + ((0x1dd0553aaeea5699 + ((0x1ea9639d75b67156 + (0x1eee5019642753b3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x1f38be97d2f6bd43 + ((0x2019a5030c18f97b + ((0x2026c34a7f0f1ddf + ((0x203d990288e050ec + ((0x20cee09519b39287 + ((0x2198a6e995fab4be + ((0x21e184ccc9b17586 + (0x220bfeecf896c8e0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x2229cbdfa1d0b4ff + ((0x2397a4ce3163999f + ((0x23aa884e7586c8a5 + ((0x23be48c0fdb2a58d + ((0x25e8cb3f8c27cbe0 + ((0x25f5fad8768a27c6 + ((0x260ccebebdbff502 + (0x26132cd06bcb2e5a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x27a8aed2675233e6 + ((0x27a9b6903998a488 + ((0x288f6002b0a12137 + ((0x2acd4b24c9c5531f + ((0x2b84f77996c262ea + ((0x2d6ed61a0099ecf1 + ((0x2d7f6c8a070ccc8d + (0x2d8ad8720a05f458 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x2f5410a5e13cb9ae + ((0x2f94764939d44982 + ((0x3068e4a0e9be78bd + ((0x30a887459e756985 + ((0x30e0ea7b675bdbbd + ((0x3197da4d3ee2e8d9 + ((0x326a47a85eb6aece + (0x329db2f6f60fe870 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x32dc60e0897db888 + ((0x335fbbdf963cec98 + ((0x347071ae42beb589 + ((0x357644c1f60cbc87 + ((0x35b437da1205f60d + ((0x35f5cf9eef580ff4 + ((0x3661f15acbed235b + (0x3866d0a6c718b835 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x39a2c4bb63ee7951 + ((0x3a3dfc41c6fa07b1 + ((0x3aaeba02070a88e6 + ((0x3bc751bf611df490 + ((0x3be2c0533a4e496d + ((0x3c2ca63df91e4702 + ((0x3cd01feac7df969a + (0x40dc92cb3f492113 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x410bc99d118c08e1 + ((0x4119488a889397e0 + ((0x4136a2ff51d7eb8a + ((0x41744041da1c58da + ((0x42143c2d4f6c6931 + ((0x42d9cf41bb140cbe + ((0x42ddb84ce5878319 + (0x431953f5d18b73f5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x4455213f4cde3b90 + ((0x4489755fbd0752fd + ((0x44e9fc34bd8ed3af + ((0x45a0ec069515e0cb + ((0x45a682bfb1dbc841 + ((0x461d72ff3c626f70 + ((0x46d4e7e9be0ab21e + (0x479f3e9b2b086940 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x48f91c4876ead22c + ((0x493e9cbd23b7be97 + ((0x49f296bd527a274b + ((0x49f58c8efb3ecbb3 + ((0x49fee158458b07e6 + ((0x4ac48c8275720641 + ((0x4b06dd301b45c5d1 + (0x4c3e2d0e98f01548 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x4cf580353965233d + ((0x4e00a1770297fe39 + ((0x4e43621b067ac3fb + ((0x4e5381e0abb3f2ce + ((0x4f938b5f20fe8ce6 + ((0x4fa851f5b76aa986 + ((0x501127d1523300e5 + (0x50e1f4439265d7e6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x5179a4d8fc8fad04 + ((0x51c59010de9ac543 + ((0x51f3c47fb86e08a7 + ((0x5219e00b9e6466f8 + ((0x53f8397054cfe775 + ((0x54428a12c0b0081f + ((0x551173534cdd7dd4 + (0x5795a4a11cc972d1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x59e1172b1dccd1f2 + ((0x5b7e1c3318081a32 + ((0x5cf65cdb86f6ac8a + ((0x5cfec5feb23c471f + ((0x5f81fd6239ccbd4a + ((0x5ffcf0dce7644c1a + ((0x61b191f56612f788 + (0x61bb7fdc86c9ab6b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x635ec061929f0f39 + ((0x63661b91761563f9 + ((0x6415b0336a261c55 + ((0x6431eefbde4ebe9d + ((0x646367d447337a59 + ((0x660714200fd160d5 + ((0x66e511b112e41f17 + (0x670168fe88d72489 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x675167572d629b5a + ((0x6873a5851a9b4370 + ((0x692a9556f222508c + ((0x6946d41f664af2d4 + ((0x69cd2b7f0e6edd38 + ((0x69d1f0b7a8029e1e + ((0x6a3a9d69b34789ad + (0x6a9f1121bf891e8f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x6b41eed958d49e02 + ((0x6c48eb530de96b8a + ((0x6ed586e3fbec9559 + ((0x703a543db3ab00cd + ((0x710d82d7ff5ab031 + ((0x72ce254f6a5e6e18 + ((0x7323f377a9d94283 + (0x7343c2b7668e077f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x73971e70b3d6cb5c + ((0x73bb23c7af7699b8 + ((0x744e0e428b5dd878 + ((0x74c7af1de68bcb3f + ((0x755fe660c74dcce5 + ((0x759c88f07f52fecf + ((0x76407094a1a6dc54 + (0x78326368775b6c58 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x78ac03943bd2ff93 + ((0x78d7659c37174960 + ((0x792b769ba0115dad + ((0x79d90ca856f6122b + ((0x7c17aa83cdf707e3 + ((0x7ce76e56452d15f4 + ((0x7d1b6bf195d2b2c6 + (0x7dd63d3864a1d52a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x7dfda72f6321d2bd + ((0x7e6e6930f9a9a4de + ((0x7f3425bc2f213e81 + ((0x8021afc265a5344b + ((0x80c821e4feb71f8f + ((0x81332855fd816e40 + ((0x822addc0cacac012 + (0x82f3254b552faf33 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x833f5e95fa14a978 + ((0x8476504acbce1f33 + ((0x84a3cbf1b9ad319f + ((0x858018bf43ba3001 + ((0x85bb531c25ef98c0 + ((0x8662411694a548f9 + ((0x86d4383a1787bdf8 + (0x86e90dfa8f995ec5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x86ff35fbd83135a6 + ((0x87a0280adfc5b512 + ((0x87de4570baadd5f7 + ((0x88726b2786f431d6 + ((0x88e4845fb1bb3b90 + ((0x894de6448a73c2bb + ((0x8aac90803b413c43 + (0x8bd5465ed0e26752 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x8e81625ce300df4a + ((0x8e81a7a6df831f73 + ((0x8faae83a8c2bfc59 + ((0x908da644bb082fe0 + ((0x91befade887cf193 + ((0x91eae3d2628bcc75 + ((0x92a385a9b4680690 + (0x92c2098f90f6e0cc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x93ae7125623b7aff + ((0x93c948a00135ddc2 + ((0x94920fd875756cc7 + ((0x94e246cd21311ac8 + ((0x95e3f177a1589775 + ((0x960c3695298e4e49 + ((0x969ae14978dfa491 + (0x97445eaa4eb0f0d3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x98a6ae45208d3ed1 + ((0x98b57277d191ee56 + ((0x98fc03cd565cdd02 + ((0x9af8d69b2954cbac + ((0x9b0847b52e642d98 + ((0x9b50d78d118b920d + ((0x9bb1c2768c5b5a43 + (0x9c4b016539b210b4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x9d01f13711391dd0 + ((0x9d1e2fff8561c018 + ((0x9dced2ae2325e79e + ((0x9e9673ef3ab56fd5 + ((0x9f4d63c1123c7cf1 + ((0x9f5ce83d948d1880 + ((0x9f69a28986651f39 + (0xa0e008d0d779a18b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0xa115eedd14b31a18 + ((0xa15fe688c1ae44eb + ((0xa1b422c2cf24e502 + ((0xa287515d1ad49466 + ((0xa28881d4dc719c2d + ((0xa3606e921ff208ce + ((0xa3895fdfd3a16aef + (0xa3a396a1d2a271a0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0xa3ab5912c2b1a40c + ((0xa4c1a79f042b6593 + ((0xa4f16e67980ac592 + ((0xa50b6384ddfe675e + ((0xaa326c7b95f2d330 + ((0xac835f745ae9ccd7 + ((0xad1dfc798b3a8200 + (0xaeced1fe5bed2bf8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0xaf026a7190186b6a + ((0xb0b31117f495edd6 + ((0xb2953e4fb8f9b273 + ((0xb2d014ec2d5f4283 + ((0xb4174f9518149fa1 + ((0xb564b0ce50b71d81 + ((0xb7906dd1ad170a29 + (0xb8407164a33093ae <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0xb966e3e0badc9241 + ((0xb97d0be203746922 + ((0xb9cdfdedbf5d1d60 + ((0xba33fbb3dafb763e + ((0xba6b8b536f70fd61 + ((0xbc32475efb9d21f9 + ((0xbc4396daf8362328 + (0xbd196be39a2a7a92 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0xbdd660587eed30d5 + ((0xbe272d7e8a0e89cd + ((0xbe7bc90442d8c678 + ((0xbe91f1058b709d59 + ((0xc034abc5a2ddd7e1 + ((0xc0da7663e59f5ef4 + ((0xc11d4e186cc5388a + (0xc12d5e568552c098 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0xc26736d37ebec573 + ((0xc3fc850590526097 + ((0xc46789ef5b1ffe0e + ((0xc4879eb98adf97e7 + ((0xc4b374d767d96db3 + ((0xc54990e92ada0c18 + ((0xc5685d63cfd1375a + (0xc5a04e01eb5a6777 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0xc64277bcdbe883d5 + ((0xc658b28407d07bf5 + ((0xc68a33214533d540 + ((0xc7601cb34c744e44 + ((0xc85ca9ed026ea563 + ((0xc8a3fbb8c04102ac + ((0xc9b569f124ac2545 + (0xcac6bd15f1760f7f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0xcadae05a4ab225b2 + ((0xcb6809dfef8b4fed + ((0xcb9f1844cd300977 + ((0xcc7501d6d470827b + ((0xcd103fa1c3e9c975 + ((0xcd7e50dc1c886e42 + ((0xced0327b486b98f0 + (0xcfb2dbc80d8b2dd7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0xd11ba505496ef811 + ((0xd18b6b0fc8c34a9f + ((0xd218a3fb26d85cad + ((0xd25d671398b5d64f + ((0xd26492bb21eb81de + ((0xd3238f70be1035ce + ((0xd365c6fd663fc6d4 + (0xd465ebf40a4b3253 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0xd46cdd00f9e17192 + ((0xd782b4f2e1c87150 + ((0xd7b26cd0c7a21de4 + ((0xd91f5e75eab11e06 + ((0xd981c22481dda5c9 + ((0xdc9069a3eb22e253 + ((0xdc958f77cdd26568 + (0xde3a33a1b0023b5c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xdf8def35db0b954b + ((0xe0a4de2876d14178 + ((0xe1879b879ed1f3a6 + ((0xe189fa4e82de9554 + ((0xe399ffe65e0d1bbe + ((0xe3b69c8bbc10f317 + ((0xe4113d384ad91eaf + (0xe413c20b9e1796e4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xe8cb81af440d274e + ((0xe99f521b9ba8ef51 + ((0xea846470a41238b7 + ((0xeabe474ace73c72a + ((0xeb0a36d8aaba28c2 + ((0xeb75371ca5fad446 + ((0xeb7d17018687216e + (0xec023cf8122df15e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xec2b8db74a733dda + ((0xed880d7a9d42b035 + ((0xee129ccaf17377e9 + ((0xefd32c6e566ffb61 + ((0xefd642c8737587a8 + ((0xf0923067dd1ce4ab + ((0xf0d9ebcc46683616 + (0xf1b89e66dc935b09 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xf25324e461ef93bc + ((0xf28286bb88951314 + ((0xf29860ba2e7370dc + ((0xf2c65d01281cbde8 + ((0xf2e5945876d0edae + ((0xf334c717c42d8d7d + ((0xf3e8668edcda9025 + (0xf49e976e62f2f2dd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xf4b4bf6fab8ac9be + ((0xf5af6d6c889ca571 + ((0xf5d505fcd2bb2dcf + ((0xf7680a07e9ebc7f3 + ((0xf776b4fa90b8c20c + ((0xf7aa4303d7af330c + ((0xf7bc4641f762680a + (0xf7e3c7c91b609fe9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0xf920ecc949f0d95c + ((0xf96d858d7adde5d2 + ((0xf9b37c91eaef2714 + ((0xfa1bd870debf9271 + ((0xfb6c5f534af4387d + ((0xfc101ecbcebef9c1 + ((0xfc2d34135963da9a + (0xfcd12b657f5e9c41 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0xfd6af2fd57218b52 + ((0xfe82ac6e2f21454c + ((0xfe8a0e26df63adaa + ((0xff2eb8c082fb8550 + ((0xff767424ec46d6bb + (0xffdc27393a654310 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys5 (i : Nat) : Nat :=
  (keys5Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states6Packed : Nat → Nat → Nat
  | 0, 0 => (0x9aa24598cc1b03f6 + ((0x891fe6e0f1331800 + ((0x6e1663307360026a + ((0x6e0cc1c58009aa24 + ((0x444cc60026a8920a + ((0xed800892177f9b8 + ((0x60026a89166444cc + ((0x9aa246e1663306f + ((0xa891b85291122980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x9aa24805113303f6 + ((0x891b8598cc271800 + ((0x6e1ad444cc60026a + ((0x6a151331800891fe + ((0x3f0cc60026a93e24 + ((0xfd8009aa246bd66 + ((0x60026a890fc33057 + ((0x9aa24598ed3303f + ((0xa8b2246e16633180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x90e246e166384cc6 + ((0x891b4598cc1c5800 + ((0x6e1663300f60026a + ((0x6e1663318009aa24 + ((0x6e0cc60026a91a24 + ((0x9980093e438920a + ((0x60026a891b833071 + ((0x9aa15829e56e0cc + ((0x46e166460cc03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x9464f891b8598cc6 + ((0x891b8598cc061800 + ((0x6e14a444b860026a + ((0x7c5b83318009aa24 + ((0x3302160026a93e24 + ((0x3318009a9b857d11 + ((0x60026a9824b6e166 + ((0x6e166468cc0840c + ((0xa891b8468cc15d80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x9a9b8444cc170216 + ((0x891b8598cc1e1800 + ((0x828cc1c43f60026a + ((0x795b83318009aa24 + ((0x444cc60026a93e0a + ((0x3318009aa246fdb8 + ((0x60026a891b859916 + ((0x9aa246e1664d0cc + ((0xa829b8444cc08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x9aa246e15f4448a6 + ((0x841fe6e111331800 + ((0x5991a2280c600224 + ((0x4448a171800891b8 + ((0x1b05760026a891b8 + ((0x3318009aa246e0cc + ((0x600258891fe6e111 + ((0x9aa246e16633070 + ((0xa6d166444cc08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x9aa24829b84448a6 + ((0x6e166330761b1800 + ((0x891b8598fc600224 + ((0x330260858009aa37 + ((0x3c4cc60026a6e111 + ((0x3318009aa0a795b8 + ((0x60022485a0a6e111 + ((0x891b8599112c00c + ((0xa891b83b4cc15d80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x9aa246e160444cc6 + ((0x891b85992d331800 + ((0x598fc3300a60026a + ((0x3f0cc0dd800891b8 + ((0x3300c60026a891b8 + ((0x2298008920b6e111 + ((0x60026a891b459911 + ((0x9aa246e16644415 + (0x9aa247b5b833140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x891b8599113140c6 + ((0x829113303f085800 + ((0x6e1113302860026a + ((0x598e93318009aa24 + ((0x2282660026a891b8 + ((0x2698009aa246e111 + ((0x60026a86db859911 + ((0x891b8599113200c + ((0xa891f56e11133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x9aa24829b8444b86 + ((0x6e146444cc031800 + ((0x769b8598cc600224 + ((0x598cc2698009aa24 + ((0x444c5600243891b8 + ((0x658009aa206e166 + ((0x60026a6e16622821 + ((0x9aa0a6e1113301d + ((0x3891b8598e733180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x891fe6e166444b06 + ((0x8920a4448a0fd800 + ((0x6e166444a760026a + ((0x6e1113318009aa24 + ((0x598cc60026a891ed + ((0x3318009aa24761b8 + ((0x60026a8920a6e135 + ((0x9a9b85988a1c421 + ((0x483e0a6e11133180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x9aa246e166434c86 + ((0x8920a6e111351800 + ((0x6e1663a8cc60026a + ((0x3303f0dd8009aa24 + ((0x3302160026a890fc + ((0x31d8009a9b85990a + ((0x60026a891b859911 + ((0x9aa246e17633071 + ((0xa875b85991133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x9aa246e1664689b6 + ((0x891b858511331800 + ((0x891ac598cc60026a + ((0x598cc0318009aa4f + ((0x3306d60022e891b8 + ((0x998009aa246e166 + ((0x60026a891b8444d4 + ((0x881b8599113300c + ((0xa891b85990a22980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x9aa47891b8598cc6 + ((0x891b854511331800 + ((0x6e1663301a60026a + ((0x434cc0318009aa24 + ((0x599116002246e166 + ((0x3318009aa246e17e + ((0x60026a891b8598e8 + ((0x9aa246e1662e871 + ((0xa891b8545112ad80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x891db6e1663300c6 + ((0x6e166444cc031800 + ((0x891b8598cc60021b + ((0x501112c180094e43 + ((0x528cc50026a891b8 + ((0x2d180000243891b8 + ((0x60026a891b859911 + ((0x865b8598fc330b3 + ((0xa891b860d1133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x9aa246e166444d66 + ((0x891b8528e7331800 + ((0x829b8444c060026a + ((0x6e1662c18009aa24 + ((0x3303f60026a93e24 + ((0x418009aa2454511 + ((0x60026a891b8598cc + ((0x9aa247d5a8444cc + ((0xa93e246e16631580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x9aa246e14c444cc6 + ((0x891b859911331800 + ((0x6e1663301060026d + ((0x6e1663218009aa2e + ((0x444cc60026a93e24 + ((0x3318009aa246e15c + ((0x600243891b852911 + ((0x891b8544cc1c40c + ((0x47f9b8444cc29980 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x9aa4f891b8518cc6 + ((0x891b85990b331800 + ((0x7f9b8444cc60026a + ((0x6e1663318009aa24 + ((0x2e82160026090e24 + ((0x4458009a9b859911 + ((0x60026a891b861966 + ((0x9a9b8599113301f + ((0xa891b8444cc0a580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x9aa43891b8544cc6 + ((0x891b859933331800 + ((0x6e1663c4b060026a + ((0x559113318009aa24 + ((0x2d03f60026a891b8 + ((0xfd8009aa2459911 + ((0x60026a89166444d6 + ((0x9aa246e180444cc + ((0x4865b8598fc33180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x9aa246e166454cc6 + ((0x6e166444cc089800 + ((0x598cc0fc1060026a + ((0x6e1663318009aa24 + ((0x444be60026a97e4f + ((0x318009aa246e166 + ((0x60024f891b8598cc + ((0x9aa246e16633068 + ((0xa891b8444cc16980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x2438920a6e0cc5 + ((0x8915c444cc0fd800 + ((0x6e1663f8cc60026a + ((0x6e1663318009aa24 + ((0x3303f60026a93224 + ((0x2458009aa247f911 + ((0x60026a891b859911 + ((0x9aa24829d36e111 + ((0xa891b8444cc17d80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x9aa246e1a8598b86 + ((0x891a854511331800 + ((0x444cc0840c60026a + ((0x599112398006e151 + ((0x444cc60026a891b8 + ((0x331800891fe6e140 + ((0x60026a93e206e166 + ((0x9aa246e193444cc + ((0x38920a6e11133180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x9aa246e166444a16 + ((0x891b858911321800 + ((0x7f9b8598cc60026a + ((0x45ccc03180093e24 + ((0x3303f6002246e166 + ((0x3180089219598fc + ((0x6002246e1663c4cc + ((0x9de247f9b8444cc + ((0x46e1514448a03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x946246e166444cc6 + ((0x93e1b6e166331800 + ((0x829b83f0b060026a + ((0x6e1113318009aa24 + ((0xfc0c60026a891f1 + ((0x1c580093e24598cc + ((0x60026a891b85bccc + ((0x9aa4f6e185598cc + ((0xc90e246e16633180 + (0x25 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x9aa246e0cc1c4526 + ((0x829e56e111331800 + ((0x598fe3303f60026a + ((0x599113058009aa24 + ((0x5988560026a891af + ((0xe58009aa4f891b8 + ((0x60026a891b8444cc + ((0x9aa246e1663302f + ((0xa891b86696633180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x9aa246bd51444cc6 + ((0x891b8444cc199800 + ((0x891b8544cc60026a + ((0x598cc0418009aa4b + ((0x15c1060026a891a8 + ((0x3318009aa246e0cc + ((0x6002247f9b8598f1 + ((0x891b8589113300c + ((0xa795b8444cc09980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x9aa246e1663306a6 + ((0x891b85ed11331800 + ((0x6e1113308a60026a + ((0x444cc0fd800891fe + ((0x544cc60026a891f1 + ((0x11d8009aa45891b8 + ((0x60026a891b8444cc + ((0x9aa246e142444cc + ((0xa6e1663f0cc08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x9aa0a795113303f6 + ((0x829b83f0cc031800 + ((0x5990733021600224 + ((0x598fc3318009a9b8 + ((0x3305b60026a891a7 + ((0x858009aa246e111 + ((0x60026a6e16f444cc + ((0x9aa246e162434cc + ((0xa6e1113305208580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x9aa246e1663b4a66 + ((0x865b83f0cc15d800 + ((0x669663303f600224 + ((0x444e13318009aa24 + ((0x3b8cc60026a795b8 + ((0x3318009aa247f9b8 + ((0x60026a891b855511 + ((0x93e246a1663300c + ((0xa891b8598cc1d980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x9aa246e1663f08a6 + ((0x891b833057031800 + ((0x6e149444cc60024f + ((0x599072298009aa24 + ((0x4448a60026a891b8 + ((0x2b58009aa246e16f + ((0x60026a891b859911 + ((0x9a9b85491133021 + ((0xa891b86491133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x9aa4f891b8330516 + ((0x891b84448a149800 + ((0x6e1664443160026a + ((0x545112e58009aa24 + ((0x5451160026a891b8 + ((0x3318009aa37891b8 + ((0x60026a891b859908 + ((0x891b86b55133071 + ((0x4829fe6e0fc33180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x9ee43891b8598cc6 + ((0x891ca59911299800 + ((0x6e166444cc60026a + ((0x544cc0858009aa28 + ((0x3303f60026a93db8 + ((0x8580090e246e166 + ((0x60026a598fc3303f + ((0x9aa246e166408cc + ((0xa891b8500f133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x9aa246e1663f0b86 + ((0x892016e0cc1c5800 + ((0x6e177598cc60026a + ((0x599242298009aa24 + ((0x444cc60026a891b8 + ((0x331800891fe6e13c + ((0x60027f90e246e166 + ((0x9aa246e166460cc + ((0xa891ac5991133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x9aa246e1593f0cc6 + ((0x93e246e151229800 + ((0x598cc1d83f60026a + ((0x3f08a0fd8009aa24 + ((0x444b050026a89166 + ((0x85800002247f9b8 + ((0x60026a6e166468cc + ((0x8920a6e11a3300c + ((0xa891b85450433180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x9aa246e111330a26 + ((0x89166444cc0f9800 + ((0x6e19a3305760026a + ((0x599113318009aa24 + ((0x3cccc60026a889b8 + ((0x3b58009aa246e166 + ((0x6002779aa246e166 + ((0x9aa246e1664688a + ((0xa93e246e1512e180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x9aa24801b8444cc6 + ((0x6b551444cc085800 + ((0x598cc1b0216001b8 + ((0x6e1623318009a9b8 + ((0x444cc60026a93e24 + ((0x2cd800891fe6e139 + ((0x6002247f9b8444cc + ((0x9aa016e11133021 + ((0xa8920a6d11133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x892046e1113300c6 + ((0x891b86a166331800 + ((0x6e11138ccc600243 + ((0x545112298009aa24 + ((0x15c216002246e1ad + ((0x858009a9b83f0cc + ((0x60026a6e1663b4cc + ((0x9a9b85991133020 + ((0xa891b8599112c180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x9aa246e1662286c6 + ((0x6e166444d2085800 + ((0x6e1113302760026a + ((0x6e1663f18009aa24 + ((0x2883f60023789219 + ((0x3318009aa24444cc + ((0x60026a8920b6e111 + ((0x9aa24805b84448a + ((0xa891b85991131580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x9aa0a6e0cc084196 + ((0x891b859911321800 + ((0x6e0cc1d85760026a + ((0x3f08a15d8009aa24 + ((0x3b48a60026a891b8 + ((0x2c18009aa246e166 + ((0x60026a795b8444cc + ((0x9aa246e146444cc + ((0xa829b83307108580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x891fe755b8444cc6 + ((0x811fe6e111331800 + ((0x6a166330b8600224 + ((0x3309c0858009aa24 + ((0x428cc60026a6e166 + ((0xfd8009aa246e15f + ((0x60026a8911138ccc + ((0x9aa24599112c03f + ((0xa8920a6e08a1c580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x9aa246e1953f0cc6 + ((0x891b866166331800 + ((0x6e173444cc60026a + ((0x444cc0318009aa24 + ((0x444cc6002246e166 + ((0xfd8009aa266e166 + ((0x60026a89166444c5 + ((0x9aa24829b8428cc + ((0xa8920a6e0fb33180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x9a9b8598cc084186 + ((0x89166444c80fd800 + ((0x6e1943f0cc60026a + ((0x6e1493318009aa24 + ((0x2ac0c60026a92e24 + ((0xfd800891b859911 + ((0x60026a89146444cc + ((0x9aa2e891b8598cc + ((0x46e16b444cc03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x9aa246e166444d06 + ((0x92e396e166331800 + ((0x6e166444cc60026a + ((0x6a14a3318009aa20 + ((0x3c0cc60026a891b8 + ((0x3318009aa24811b8 + ((0x60026a891b85990d + ((0x9aa246e166440cc + ((0x47f9b85991133180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x9aa246e166444886 + ((0x891db6e166331800 + ((0x6e166444cc60026a + ((0x444cc0a58009aa1b + ((0x444cc6002246e166 + ((0x3318009aa126e166 + ((0x600243891b859951 + ((0x89166444cc0fc0c + ((0x46b551444cc29980 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x9aa3b6e166444cc6 + ((0x891d36e1663f1800 + ((0x6e1112282160026a + ((0x751113318009aa0a + ((0x3300b60026a8920a + ((0x2180093e246e166 + ((0x6002246e151444cc + ((0x9aa246e143444cc + ((0xa8ba24598cc0fd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x9aa246e148444cc6 + ((0x891b859900331800 + ((0x6e1664448560026a + ((0x444b015d8009aa24 + ((0x6e0cc60026a891b8 + ((0x3318009aa4f89204 + ((0x600243891b8598fc + ((0x9aa20599113303f + ((0x3891b8598cc03180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0x9aa246e169444cc6 + ((0x891b8544cc065800 + ((0x891fe6e0cc50026a + ((0x444c515d8000024f + ((0x444c860026a891b8 + ((0xfd8009aa196e166 + ((0x60026a89166434cc + ((0x9aa246e184444b0 + ((0xa891b8598ed2cd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0x9aa246e111320576 + ((0x891af59911269800 + ((0x599113303f60026a + ((0x544cc1c5800891fe + ((0x3303f60026a891b8 + ((0x3318009aa2476d66 + ((0x60026a795b8598fc + ((0x9aa1b599113303f + ((0xa891b8598f033180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0x9aa248111139ccc6 + ((0x8920a6e1112e9800 + ((0x5991129c2160026a + ((0x5991132d8009a9b8 + ((0x444cc60026a891b8 + ((0x331800892197f9b8 + ((0x60024f891fe6e111 + ((0xa0e247f9b8444cc + ((0xa892156e16633180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0x9aa2476db8598a96 + ((0x90e246e151331800 + ((0x6e1113304960024f + ((0x6b5113318009aa24 + ((0x3c4cc500224811b8 + ((0x31800002247f9b8 + ((0x6002246a166444cc + ((0x9aa04791b8444cc + ((0x46e1113305703180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xa1a247f9b8444cc6 + ((0x891b85992b3f1800 + ((0x891b8598cc60026a + ((0x599133318009aa4f + ((0x598cc60026a891b8 + ((0x15d8009aa246e18e + ((0x60026a8ba246e0cc + ((0x9aa4f8b9b8598cc + ((0xa891b8444cc14580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x9aa24709b83f0cc6 + ((0x89151330710fd800 + ((0x6e154444cc60026a + ((0x6e1662ad8009aa24 + ((0x3300c60026a93e24 + ((0x331800891b861111 + ((0x60026a891b855d11 + ((0x891b85bcfc3300c + ((0xa881b8444cc15d80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0x9aa246e111330366 + ((0x6e151444cc085800 + ((0x6e1113c4cc60026a + ((0x570cc1c5800891fe + ((0x5451160026a891b8 + ((0x1c5800891d36e1ad + ((0x60026a891fe6e0cc + ((0x9aa246e10d33057 + ((0xa6e1663a0cc08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0x9aa246e14a3f0cc6 + ((0x7f9b8444cc15d800 + ((0x76da8598cc600224 + ((0x7b5b83318009aa24 + ((0x3305760026a8920a + ((0x4458009aa2476db8 + ((0x60026a8920174db8 + ((0x9aa1b6e11133057 + ((0xa891b85991733180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0x9aa246e1663307a6 + ((0x891b8598f1331800 + ((0x599113300c60026a + ((0x54511229800891af + ((0xfc0c60026a891b8 + ((0x318008911133057 + ((0x60024b891b8598cc + ((0x9aa4f891b8540cc + ((0xa93e24598cc0fd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0x9aa336e166444b36 + ((0x892026e111331800 + ((0x6e166444cc60026a + ((0x598ee3318009a9e4 + ((0x444cc6002247f9b8 + ((0x33180099e24829b8 + ((0x60026a93e246e147 + ((0x9aa246e1a0444cc + ((0xa891113303f0d980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0x9aa246e166444926 + ((0x891b8598cc031800 + ((0x444cc0fc21600245 + ((0x6e1113318009a951 + ((0x598cc60026a891ff + ((0x2e18009aa44891b8 + ((0x60026a891b854511 + ((0x9aa326e166444cc + ((0xa891b85111133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0x9a9b8598cc084106 + ((0x891b859911311800 + ((0x86db85991160026a + ((0x444cc2818009aa39 + ((0x330096002247f9b8 + ((0x331800891b859911 + ((0x60026a891b858911 + ((0x9a9b85711133021 + ((0xa891b857cfc33180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0x9aa1b6bd66444cc6 + ((0x7f9b8444cc085800 + ((0x6e0fc3305c60026a + ((0x3c4cc0fd8009aa24 + ((0x444cc60026a89166 + ((0x3318009aa6089204 + ((0x60026a891b859906 + ((0x9aa246e11133038 + ((0xa891514448a0fd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0x891b85bd1a3300c6 + ((0x8e6246e166331800 + ((0x6e16622810600243 + ((0x5990f3318009aa24 + ((0x3308060026a891b8 + ((0x3318009aa246e111 + ((0x60026a891b854535 + ((0x9aa3f891b8598cc + ((0xa891c95991133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0x9aa246e15c4448a6 + ((0x8920a6e0fc331800 + ((0x8e5b8598b360026a + ((0x6e0cc1c58009aa4f + ((0x41ccc60026a891f1 + ((0x2298009aa24829b8 + ((0x60026a891fe6e111 + ((0x9aa24785b8598cc + ((0x46e1664449b03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0x865b8598fc330216 + ((0x891b859911031800 + ((0x795b833071600237 + ((0x6e1113318009aa0a + ((0x330376002247f9e3 + ((0x3318009aa2482911 + ((0x60026a93e246a166 + ((0x93db8598cc0840c + ((0xa891b8598b804180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0x9aa4f891b8330576 + ((0x6e166444cc0b5800 + ((0x6d1663f0cc60026a + ((0x330370318009aa24 + ((0x3303f6002246e111 + ((0x3318009aa2458911 + ((0x60026a916246e148 + ((0x90e246e1ad598cc + ((0xa892086d11133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0x9aa24825b8444cc6 + ((0x8920a6e10c331800 + ((0x6e0fc3302660026a + ((0x598cc1d98009aa24 + ((0x3f08a600224865b8 + ((0x331800892196e166 + ((0x60026a8920a6e11c + ((0x9aa246e1663accc + ((0xa93e246e18433180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0x93e246e1662280c6 + ((0x93e246a966331800 + ((0x6e1664448260026a + ((0x3f0cc0fd8009aa24 + ((0x3300c60026a8920a + ((0x445800891b859904 + ((0x60026a8de1b6e166 + ((0x92e196e1663f0cc + ((0xa891b8470cc09980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0x9aa4f891b6598cc6 + ((0x891b83c4cc15d800 + ((0x6e1113302160026a + ((0x6e1663318009a9f1 + ((0x598cc60026a8b624 + ((0x3318009aa4f891af + ((0x60026a891b8598e2 + ((0x9aa4f890cc15c3f + ((0xf891b8598b803180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0x891113303f0dc0c6 + ((0x8360a6e111331800 + ((0x829b8468cc60026a + ((0x6e0ef3318009aa24 + ((0x4448a60026a89201 + ((0x858009aa247c5b8 + ((0x60026a6e19a598cc + ((0x96243891b8598cc + ((0xa922246e16633180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0x9aa1b6e166410cc6 + ((0x829e56e111229800 + ((0x6e111360cc60026a + ((0x6e0cc1b18009aa24 + ((0x500cc60026a8920a + ((0x2d8009aa4b6e166 + ((0x6002246e166444cc + ((0x9aa246e19a5988a + ((0xa891b8599112a980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0x892046b551444cc6 + ((0x892046e111331800 + ((0x829d5444a660026a + ((0x6bd113318009aa24 + ((0x444b160026a89202 + ((0x3318009aa24829b8 + ((0x50026a8920a6e0ed + ((0x2247f9b8444cc + ((0xa93e37891b859980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0x9aa246e1663307e6 + ((0x891b8444cc0a5400 + ((0x891b8544cc500000 + ((0x5451133180000243 + ((0x1d821600224749b8 + ((0x2dd8009a9b8598cc + ((0x60026a891b8598fc + ((0x9a9b8598fc22821 + ((0xa93e246a0cc15d80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0x865b8691663f0cc6 + ((0x891b859922331800 + ((0x891b83303760026a + ((0x6e1514458009aa4f + ((0x444cc60026a891d3 + ((0x2998009aa24815b8 + ((0x60026a891b851911 + ((0x9aa246e166444d9 + ((0xa891b85551122980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 7 => (0x9aa246e166444dc6 + ((0x891b85988a1d9800 + ((0x6b566444c560026a + ((0x444cc0fd8009aa24 + ((0x448cc60026a89204 + ((0x3318009aa246e166 + ((0x600268891fe6e111 + ((0x90e246e151444cc + (0x891fe444cc0fd40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 0 => (0x9aa246e15b444cc6 + ((0x891b859911331800 + ((0x6e1662c07160026a + ((0x598fc2e98009aa24 + ((0x3305860026a891b8 + ((0x1558009aa246e111 + ((0x60026a891b8444cc + ((0x9a9e56e151444cc + ((0xa891b8599112ad80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 1 => (0x9aa246e16b444cc6 + ((0x891b8598c51c5800 + ((0x890cc0fc3760026a + ((0x6e0cc1e18009aa4f + ((0x3207160026a8920a + ((0x1c58009aa246e166 + ((0x60026a891b8518cc + ((0x9aa42891b8598cc + ((0xa8de246e14444580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 2 => (0x9aa246e166444c66 + ((0x891d96e166331800 + ((0x6e1663301160026a + ((0x598cc0418009aa24 + ((0x444cc600243891b8 + ((0x331800891fe6e19f + ((0x600224865b85990d + ((0x9aa246e16640ccc + ((0xa891b85411133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 3 => (0x9aa24599113303f6 + ((0x881ad59911331800 + ((0x598cc0640c60026a + ((0x6e146445800891b8 + ((0x2ac3f6002779aa24 + ((0x318009aa2459911 + ((0x6002246e1513f0cc + ((0x9a9b8599112c021 + ((0x46e1663307103180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 4 => (0x8920a6e1112c00c6 + ((0x891b851d11331800 + ((0x6e166330a660026a + ((0x599112a580090e24 + ((0x598cc60026a891b8 + ((0x858009aa43891b8 + ((0x60026a6e166444c5 + ((0x9a9fe795b8444cc + ((0xa6e166444c808580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 5 => (0x9aa206e166330716 + ((0x6e146444cc085800 + ((0x6e1223305760026a + ((0x599143318009aa24 + ((0x444cc60026a891b8 + ((0x15d8009aa246e15a + ((0x60026a891b8444d9 + ((0x891fe6e16633071 + ((0x4829fe6e1112c180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 6 => (0x2247f9b83b8cc5 + ((0x86db8598cc1c5800 + ((0x6e1464448a60026a + ((0x444cc0858009aa24 + ((0xfc0c6002247f9b8 + ((0x3318008916633071 + ((0x600274891b859911 + ((0x9aa246e121444cc + ((0xa891b85611133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 7 => (0x9aa246e1663e4cc6 + ((0x6e173444cc085800 + ((0x6a166444cc60026a + ((0x330210318009aa24 + ((0x3303f6001b859911 + ((0x3318009aa4389166 + ((0x60026a891f654511 + ((0x9aa246e11133057 + ((0xa8920a6e11131d80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 0 => (0xa2643891b8598cc6 + ((0x891b8599303f1800 + ((0x6e14a3301060026a + ((0x599403318009aa24 + ((0x33021600243891b8 + ((0x318009aa2e6e166 + ((0x6002246e151468cc + ((0x891fe6e1113b8cc + ((0xa891b8444ab15d80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 1 => (0x9aa43891b851ccc6 + ((0x891b861111331800 + ((0x599112280c60026a + ((0x59911331800891b8 + ((0x3304f60026a891aa + ((0x3318009aa246e111 + ((0x60026a891b85bcfc + ((0x9aa246e16647ccc + ((0x790e246e16633180 + (0x27 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 2 => (0x9aa246e0fc330526 + ((0x891b8598ee331800 + ((0x5990d3302160026a + ((0x6e1662298009a9b8 + ((0x444cc60026a8ba24 + ((0x858009a9f1795b8 + ((0x6001fe6e166444cc + ((0x9a9db6e16633021 + ((0xa891b65991133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 3 => (0x9aa206e1664448a6 + ((0x444cc0fc21031800 + ((0x6bd66444cc600166 + ((0x545113318009aa24 + ((0x15c3f60026a891b4 + ((0x3318009aa24444cc + ((0x60026a92e246e166 + ((0x891b8599112e00c + ((0x46e1113305c14980 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 4 => (0x9aa246e1664348a6 + ((0x891b8528cc031800 + ((0x6e166444cc60024f + ((0x444cc0318009aa23 + ((0x4448a6002246e16c + ((0x31800891fe6e166 + ((0x6002246e0cc1c457 + ((0x9aa2476db85988a + ((0xa86db85991122980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 5 => (0x891b8565113300c6 + ((0x89184444cc0fd800 + ((0x4448a0fc0c60026a + ((0x829b82c180089166 + ((0x598cc60026a93e24 + ((0x3318009aa43891a8 + ((0x60026a916246e166 + ((0x9aa245991f3303f + ((0xa6e1513302106580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 6 => (0x9aa246e154330716 + ((0x90e246e0cc15d800 + ((0x6e168444cc60026a + ((0x4d4cc0318009aa24 + ((0x3308a6002246e166 + ((0x3180090e246e166 + ((0x6002246e16f444a1 + ((0x9aa246e1664008a + ((0xa891b8598cc04980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 7 => (0x9aa24829b8330106 + ((0x8920a6e111331800 + ((0x544cc1c42160026d + ((0x5bd1a3318009a9b8 + ((0x3303f60026a891b8 + ((0x2cd8009aa4b89166 + ((0x60026a891b851911 + ((0x942246e1663300c + ((0x3891b8598cc2e180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 0 => (0x9aa246e151228716 + ((0x86db856511331800 + ((0x829b83c4b060026a + ((0x599113398009aa24 + ((0x3302660026a891b8 + ((0x26d8009b6246e111 + ((0x60026a891b859911 + ((0x891fe6e1a4444cc + ((0x46e1ad544fc33180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 1 => (0x9aa246e166444b96 + ((0x8de246e166445800 + ((0x6e151428cc60026a + ((0x6e0fc3318009aa24 + ((0x598cc6002248660a + ((0xfd80096a4f891b8 + ((0x60026a91624598cc + ((0x9aa246a11133057 + ((0x8444cc15c2103180 + (0x1b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 2 => (0x9aa246e19a528cc6 + ((0x93db8598cc085800 + ((0x6e15e444cc60026a + ((0x6e1113318009aa24 + ((0x3300c60026a891ef + ((0x33180093e24829b8 + ((0x60026a892016e0fc + ((0x9aa246e11133037 + ((0xa891b8545112bd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 3 => (0x9aa246e1663f4cc6 + ((0x895b859911331800 + ((0x4448a15c0c60026a + ((0x6e111245800891b8 + ((0x3307160026a8920a + ((0x2298009aa246e162 + ((0x60026a93e246e166 + ((0x9aa2480db8444cc + ((0x3891b85993c33180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 4 => (0x9924f891b8598cc6 + ((0x891b859904331800 + ((0x795b8444b060026a + ((0x599013318009aa24 + ((0x6e0cc60026a891b8 + ((0x8580093e24829fe + ((0x60026a6e1663c4cc + ((0x9aa37891664443f + ((0xa891b35991133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 5 => (0x9a9b854511228216 + ((0x891b8598cc041800 + ((0x865b8598cc60026b + ((0x3c4cc0318009aa4b + ((0x33057600224829b8 + ((0x15d8009aa246bd11 + ((0x60026a92e246e0cc + ((0x9aa4f598cc0fc21 + ((0x46e195444cc03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 6 => (0x9aa4f891b8598b86 + ((0x891113303f0dd800 + ((0x6e179444cc60026a + ((0x598f12298009aa24 + ((0x564cc60026a891b8 + ((0x418009aa4f891b8 + ((0x60026a891bc598cc + ((0x9aa4f891662283f + ((0x3891b85993933180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 7 => (0x9aa45891b8330576 + ((0x8920a6e19a331800 + ((0x6e166330b360026a + ((0x444cc08580090e24 + ((0x3303f60026a6e162 + ((0x2258009aa2459904 + ((0x60026a891b859911 + ((0x9aa39891af59911 + ((0x4829fe6e0f133180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 0 => (0x9a9e56e166444b06 + ((0x8920a6e0cc1a9800 + ((0x6e151444ba60026a + ((0x5991120d8009aa24 + ((0x2e03f60026a891b8 + ((0x3318009aa4f89166 + ((0x60026a891b865d66 + ((0x9aa246e1624448a + ((0xa891cf6e16633180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 1 => (0x9aa1b755b8599116 + ((0x829b83f0cc085800 + ((0x6e1664440c60026a + ((0x6e11115d800891d3 + ((0x598cc60026a8de24 + ((0x8580090e24755b8 + ((0x60026a93da8598cc + ((0x892117f9b8444cc + ((0xa93db83305708580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 2 => (0x9aa24829b8330766 + ((0x8920a6e0fc229800 + ((0x731b85991160026a + ((0x6b5113318009aa24 + ((0x4448c60026a89204 + ((0x3318009aa246e166 + ((0x6002247f9e06e111 + ((0x891fe795b8444cc + ((0x47f9b86311133180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 3 => (0x891fe6e111330ae6 + ((0x93e246a166229800 + ((0x891b82285760026a + ((0x444cc0318009aa4f + ((0x444cc6001e56e166 + ((0x15d8009aa28829b8 + ((0x60026a891b8410cc + ((0x9aa246e1664448b + ((0xa891b86051133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 4 => (0x9aa24811b8330716 + ((0x891b8598d1041800 + ((0x598e23302160026a + ((0x6a1662e18009a9b8 + ((0x2e05760026a93e24 + ((0x1c54009aa4f891b8 + ((0x600000891fe6e0cc + ((0x9aa4f891b8654cc + ((0xa8a1b8444cc09980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 5 => (0x891b85b5113300c6 + ((0x7f9b8444cc305800 + ((0x829c2444cc600224 + ((0x6e1113318009aa24 + ((0x444cc60026a891ee + ((0x3318007f9e56e166 + ((0x600287891fe6e111 + ((0x9aa458de246e166 + ((0xa891b8598ff33180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 6 => (0x891c26e1113300c6 + ((0x8920a6e0f3331800 + ((0x6bd66410cc60026a + ((0x575113318009aa24 + ((0x3707160026a891b8 + ((0x1c58009aa246e166 + ((0x6002247f9b8444cc + ((0x9aa247091133026 + ((0xa891b8598cc06580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 7 => (0x891b8529113300c6 + ((0x891b8654f1331800 + ((0x599113302360026a + ((0x57d113158009a9b8 + ((0x3302160026a891b8 + ((0x3318009aa046e111 + ((0x60026a891b8544fc + ((0x9aa246e16633013 + ((0xa891b85450733180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 0 => (0x9aa246e166330716 + ((0x8920a6e1112c1800 + ((0x6e1a6598cc60026a + ((0x464cc03180090e24 + ((0x444cc6002246e166 + ((0x854009aa24705b8 + ((0x6000007f9b8444cc + ((0x9aa246e1662ac71 + ((0xa93e2474db859980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 1 => (0x9aa246e166330636 + ((0x8920a6e111315800 + ((0x811b84448a60026a + ((0x6e1113218009aa24 + ((0x51ccc60026a8920a + ((0x33180090e246e166 + ((0x600243892196e166 + ((0x93e43891b8598cc + ((0x390e246e16633180 + (0x28 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 2 => (0x9aa15795b8598cc6 + ((0x891b8444b0099800 + ((0x7f9b84448a50026a + ((0x5991e33180000224 + ((0x3c4cc60026a891b8 + ((0x658009aa24795b8 + ((0x60026a891663303f + ((0x9aa246d166444c8 + ((0x46e15f444cc03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 3 => (0x9aa24544fc3303f6 + ((0x6e1113305c031800 + ((0x598cc1c43f600224 + ((0x6e1663318009aa24 + ((0x2c03f60026a93de5 + ((0x3318009aa2482911 + ((0x60026a891b866566 + ((0x96a246e166444cc + ((0xa891b8570fc33180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 4 => (0x9aa246e166444a86 + ((0x6e166444cc085800 + ((0x6e1113300c60026a + ((0x6e0fc3318008920a + ((0x444cc60026a891fe + ((0x3318009aa206e15f + ((0x60026a891a759911 + ((0x892187f9b8444cc + ((0xa6e166444ab08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 5 => (0x9aa246e151468cc6 + ((0x891b85990e331800 + ((0x891b8598bb60026a + ((0x544fc3318009aa4f + ((0x6e0cc600277891b8 + ((0xfd8009aa2e8920a + ((0x60024f90e24598cc + ((0x9aa246f9b8444cc + ((0xc891b8598fc33180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 6 => (0x90e246e166330576 + ((0x891b859911229800 + ((0x599113300c60026a + ((0x59911331800891b4 + ((0x444cc600264891b8 + ((0x3318009aa20829b8 + ((0x600275891b8598fc + ((0x9aa246e0ff33057 + ((0xa795b8598f133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 7 => (0x892166e166444cc6 + ((0x6e11133026031800 + ((0x891b851ccc600224 + ((0x709b833180093e43 + ((0x434cc60026a93e24 + ((0x3318009aa24829b8 + ((0x600224829fe6e111 + ((0x9aa246e16633074 + ((0xa891b8544cc1b180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 0 => (0x9aa4f891b8590cc6 + ((0x891b85bccc031800 + ((0x829db6e0cc60024f + ((0x6e1113318009aa24 + ((0x3302960026a86e0a + ((0x858008920a6e111 + ((0x60026a599113303f + ((0x9aa1b6e166444a0 + ((0xa891b85990a31580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 1 => (0x6e166330210640c6 + ((0x84a0a6e111331800 + ((0x444cc0fc0c60026a + ((0x599112e18008920a + ((0x15c1960026a891b8 + ((0x658009aa246e0cc + ((0x60026a93db8598cc + ((0x9aa246d166434cc + ((0xa93e246e14a33180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 2 => (0x9aa246e16c444cc6 + ((0x92a206e166331800 + ((0x6e1513b4cc60026a + ((0x444f53318009aa24 + ((0x330716002247f9b8 + ((0x318009aa246a166 + ((0x6001b8598cc1c421 + ((0x92e24865b8598cc + ((0xa87db85991133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 3 => (0x9aa246e0cc1c4576 + ((0x891b8598cc281800 + ((0x711b8598cc600243 + ((0x565113318009aa24 + ((0x3301d60026a891b8 + ((0x998009a9b859911 + ((0x6002247f9b8444cc + ((0x9aa24599112283f + ((0xa90db8598cc08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 4 => (0x9aa246e166444336 + ((0x891b868566331800 + ((0x69151444cc60026a + ((0x59935331800891ad + ((0x444cc60026a891b8 + ((0x2858008920f6e166 + ((0x60026a891b85bd11 + ((0x9aa246e18433071 + ((0xa891b854d1133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 5 => (0x9aa24819b8444cc6 + ((0x891b859911351800 + ((0x5988a1c40c60026a + ((0x6e0fc331800891b8 + ((0x424cc60026a891f1 + ((0x3318009aa246e166 + ((0x60024f90e246a166 + ((0x8920a7f9113303f + ((0xa891d36e1663ad80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 6 => (0x93e43891b8330576 + ((0x891b850511331800 + ((0x795b83f0cc60026a + ((0x428cc0318009aa0a + ((0x5988a6002246e166 + ((0xfd8009aa43891b8 + ((0x60026a89166444b8 + ((0x891fe6e111384cc + ((0xa93e24528cc0fd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 7 => (0x9aa50891b8598cc6 + ((0x891a85994a331800 + ((0x6bd663307160026a + ((0x6e15f3318009aa24 + ((0x15c3f60026a93e24 + ((0x3318009aa2433071 + ((0x60026a89215829b8 + ((0x9aa4f891b83305c + ((0xa89159444cc0fd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 0 => (0x9aa246e170330106 + ((0x881b85990a331800 + ((0x599113302160026a + ((0x330570858009a9a8 + ((0x598b860026a6e111 + ((0x2c14009aa43891b8 + ((0x6000009a9e56e111 + ((0x9aa24599353303f + ((0xa89153444cc0fd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 1 => (0x9aa216e166444cc6 + ((0x93e24829b8331800 + ((0x6e1663307560026a + ((0x444cc0fd8009aa24 + ((0x598cc60026a89141 + ((0x3318009aa49891b8 + ((0x60026a892076e111 + ((0x9a9b86111133021 + (0x9aa246a1662e140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 2 => (0x9aa246a1664448a6 + ((0x5991122821031800 + ((0x6e111228576001b8 + ((0x6d1663318009aa24 + ((0x3302660026a93e24 + ((0x3018009aa4f891b8 + ((0x60026a891b859911 + ((0x9aa246e1493f0cc + ((0xa891b86111122980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 3 => (0x891b86b55f444cc6 + ((0x6e1ad444cc171800 + ((0x5b9113300c600224 + ((0x444cc085800891b8 + ((0x3c4cc60026a6bd66 + ((0x858009aa24829b8 + ((0x60026a444cc15c3f + ((0x9aa4b6e16633021 + ((0xa891a8599112e180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 4 => (0x9aa246e145444cc6 + ((0x891b8444b815d800 + ((0x891a8528cc60026a + ((0x69d663318009aa4f + ((0x444cc60026a92e24 + ((0xfd8009aa246e195 + ((0x60026a93e24828cc + ((0x9aa37891b859871 + ((0xa891fa6e11133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 5 => (0x9aa246e1113302a6 + ((0x6e166444ba031800 + ((0x6bd664448a600224 + ((0x651113318009aa24 + ((0x15c3f60026a891b8 + ((0x2298009aa244448a + ((0x60026a92e246e166 + ((0x8920a7f9b83b8cc + ((0xa891b8330710dd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 6 => (0x9aa456e166330216 + ((0x891c66e166445800 + ((0x6e0f13302660026a + ((0x6e1663258009aa24 + ((0x3305760026a93e24 + ((0x2698009aa246e135 + ((0x6002247f9b8444cc + ((0x8920a6e11133009 + ((0x47f9b8444e733180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 7 => (0x9aa45891b85988a6 + ((0x8920a3c4cc0fd800 + ((0x891b8598cc60026a + ((0x6e1663314009ae4f + ((0x444cc50000090e24 + ((0xfd800001fe795b8 + ((0x60026a89195444cc + ((0x891b8598fc33024 + ((0xa891b45891133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 0 => (0x9aa246e111330596 + ((0x7f9b8444cc2c1800 + ((0x74db859911600224 + ((0x565113318009aa24 + ((0x444cc60026a891af + ((0x2ad8009da246e151 + ((0x60026a891b8598e7 + ((0x9aa24330710fc37 + ((0xa8ddb85991108580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 1 => (0x9aa246a166384cc6 + ((0x93e246f166331800 + ((0x8920a6a0cc60026a + ((0x599113318009aa4f + ((0xdc21600243891b8 + ((0xb58009a9b8444cc + ((0x60026a829b8444cc + ((0x9aa2b891b8598cc + ((0xa6e1663f4cc08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 2 => (0x9aa246e1663f0b06 + ((0x93db85988a085800 + ((0x891663303f50026a + ((0x5991133180000243 + ((0x2283760026a795b8 + ((0x4458009aa246e111 + ((0x60026a891b85f951 + ((0x9aa246e1663f0c5 + ((0xa6e166410cc08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 3 => (0x9aa246e1663f0c86 + ((0x891d3599110fd800 + ((0x6e1463f0cc60026a + ((0x6e1473314009aa24 + ((0x444cc60000090e24 + ((0x2ed8009a6247f9b8 + ((0x60026a891b859911 + ((0x9aa4f6e1662e021 + ((0xa869b85991133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 4 => (0x90e24599113303f6 + ((0x6e16f54511331800 + ((0x3303f0dc21600224 + ((0x501112e98009a911 + ((0x4108a60026a891b8 + ((0x1498009aa246e166 + ((0x6002246e151444cc + ((0x9aa246e16d444cc + ((0xa891b85992b44580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 5 => (0x9aa246e1663304c6 + ((0x89166444cc0f5800 + ((0x6e1113305360026a + ((0x67d663318009aa24 + ((0x444cc600243891b8 + ((0x2e980090e246e147 + ((0x60026a93e246e166 + ((0x9aa24709b8444cc + ((0xa891b8544cc04180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 6 => (0x9a9e5599113303f6 + ((0x6e1663f0cc031800 + ((0x4448a0fc37600224 + ((0x598cc10d8009aa24 + ((0x3300c60026a93e24 + ((0x331800891b859907 + ((0x60026a97a2482911 + ((0x9aa246e164444cc + ((0xa891b85e51122980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 7 => (0x891b85bd113300c6 + ((0x891fe6e111331800 + ((0x444cc1480c600260 + ((0x59911331800891b8 + ((0x5451160026a891b5 + ((0x3318009aa246e186 + ((0x50026a891b852911 + ((0x243891a8598cc + ((0xa93e246e16634580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 0 => (0x9aa206e1663f0cc6 + ((0x90e246e0cc15d400 + ((0x6e1663f0cc600000 + ((0x5650433180095624 + ((0x3309a60026a891b8 + ((0x3314009aa246a166 + ((0x6000009a9e56e0f1 + ((0x9aa24755af59911 + ((0xa891b85991933180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 1 => (0x9aa2474db8444576 + ((0x7f9b8598fc331800 + ((0x6e1513f0cc600224 + ((0x598cc04d80089219 + ((0x3f0cc60024f891b8 + ((0xfd8009aa1b6e166 + ((0x60026a891c2444cc + ((0x9aa24811d5444cc + ((0xf891b8544cc03180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 2 => (0x9aa246e111330546 + ((0x598fc3303f031800 + ((0x6e182444cc600224 + ((0x598fc3318009aa24 + ((0x444cc60026a8edb8 + ((0x33180090e246a166 + ((0x60026a891b859511 + ((0x90e246e11133057 + ((0xa891b8598ef33180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 3 => (0x8916f444cc0fc0c6 + ((0x891b8598cc085800 + ((0x6e11133025600243 + ((0x444f13318009aa24 + ((0x444cc60026a795b8 + ((0x1758009aa247d966 + ((0x60026a93e246e0cc + ((0x9aa24529113303f + ((0x46e166468fc33180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 4 => (0x9aa246e1664c8cc6 + ((0x891b857d11331800 + ((0x5991a3300c60026a + ((0x598cc119800891b8 + ((0x3305760026a891b8 + ((0x1718009a9e56e111 + ((0x60026a891b8444cc + ((0x9aa246e16644417 + ((0xa891d36bd6644580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 5 => (0x9aa43891b8528cc6 + ((0x8920a6e111331800 + ((0x829b82c07160026a + ((0x599113318009aa24 + ((0x3306c60026a891ba + ((0x331800891b8598fc + ((0x60024b90e246e166 + ((0x9aa24829b8444ab + ((0x46e1663306c03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 6 => (0x26a891a8528cc5 + ((0x891b8598fc331800 + ((0x6d166444cc60025d + ((0x444cc0318009aa24 + ((0x544cc600224805b8 + ((0x2818009aa246e19a + ((0x60026a795b8444cc + ((0x9aa428920a6e0cc + ((0x6891b8598fc33180 + (0x23 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 7 => (0x9aa2457d113303f6 + ((0x891b759911331800 + ((0x6e1113302660026a + ((0x3303f0318009aa24 + ((0x15c0c6002245991a + ((0x31800891b83f0cc + ((0x6002246e1663b4cc + ((0x9aa24444cc1703f + ((0x590e246e16633180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 0 => (0x9aa246e191444cc6 + ((0x8c2246e166445800 + ((0x891b8598cc60026a + ((0x4a9113318009aa4a + ((0x444cc60026a8920a + ((0x331800891dd6e151 + ((0x60026a93e246e16f + ((0x9aa246e566444cc + ((0xa6e1663302106580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 1 => (0x9aa246a14a444cc6 + ((0x892046e1112bd800 + ((0x891b83305260026a + ((0x444cc0fd8009aa4f + ((0x330b660026a8920a + ((0x8580090e246e166 + ((0x60026a6e1513f0cc + ((0x99a43891b8598cc + ((0xa93e246e16623d80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 2 => (0x9a9b8598cc1c4216 + ((0x805fe6e111331800 + ((0x6e1112c021600224 + ((0x330710318009aa0a + ((0x22819600224829b8 + ((0x3258009aa246e166 + ((0x60026a891b859911 + ((0x891b85451133042 + ((0xa90e24829b833180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 3 => (0x9aa24444cc0fc266 + ((0x891b8544cc1d9800 + ((0x6e1513f08a60026a + ((0x5988a1c58009aa24 + ((0x444cc60026a891b8 + ((0x2d58009aa2470db8 + ((0x60026a891b859911 + ((0x93e436e16633021 + ((0xb891fe6e11133180 + (0x27 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 4 => (0x9ae246e166444cc6 + ((0x891b159911331800 + ((0x6e166428cc60026a + ((0x598fb3318009aa24 + ((0x841960026a891b8 + ((0x3318009a9663303f + ((0x600243891b869166 + ((0x891fe6e1113303f + ((0x4829fe6e0cc1c580 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 5 => (0x9aa246e172444cc6 + ((0x6e11a33057031800 + ((0x6e1663f0cc600224 + ((0x1c43f0858009aa32 + ((0x5988a60026a598cc + ((0x1c580093e43891b8 + ((0x60026a891b8598b8 + ((0x9fe247f9b8444cc + ((0xa891b8599112bd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 6 => (0x9aa2f891b8598cc6 + ((0x891b8588fc331800 + ((0x6f166444cc60026a + ((0x458cc0318009aa24 + ((0x444cc6002246e166 + ((0x318009aa24829a8 + ((0x60020a6e11133021 + ((0x9aa246e11133056 + ((0xa891b85991135580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 7 => (0x9aa246e159330716 + ((0x91a1b6e166331800 + ((0x5988a1c43f60026a + ((0x6b5513318009aa24 + ((0x598b860024f891b8 + ((0x8580093e43891b8 + ((0x60026c6e1663f0cc + ((0x9aa245990a3303f + ((0xa891b8599112dd80 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 0 => (0x9a9b859911228216 + ((0x865b459911331800 + ((0x6e1112280c60026a + ((0x444cc15d8008920a + ((0x6e0cc60026a891b4 + ((0x3318009aa4f89201 + ((0x60026a8920a6e0ee + ((0x9aa246e176444cc + ((0xa93e386e16633180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 1 => (0x829fe6e111330216 + ((0x93e246e170331800 + ((0x6e1664a0cc60026a + ((0x5b9113318009aa24 + ((0x2e02160026a891b8 + ((0x658009a9b859911 + ((0x60026a6e0cc15c21 + ((0x9aa24829af444cc + ((0xa93a246e16633180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 2 => (0x9aa4b8920a6e0cc6 + ((0x891af59911281800 + ((0x6e14a3302160026a + ((0x6e1113318009aa4f + ((0x6e0cc60026a88e0a + ((0x2c18009aa4f891fd + ((0x60026a891b854511 + ((0x8920a7f9b84448a + ((0xa6e0cc1c45708580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 3 => (0x9a9b856511330216 + ((0x891b8599112e9800 + ((0x4448a0fc2160026a + ((0x598cc0ed8009a966 + ((0x444c560026a93e24 + ((0x10d8009aa246e151 + ((0x60026a89166444cc + ((0x9aa458920a6e0cc + ((0xa93e246e14a22980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 4 => (0x9aa246e151444c86 + ((0x6e1664d4cc085800 + ((0x6e1664448660026a + ((0x5a9113318009aa24 + ((0x3304160026a891b8 + ((0x15d8009aa2459911 + ((0x50026a891b822871 + ((0x2246e16633013 + ((0xa891f26e11133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 5 => (0x9aa246e1594448a6 + ((0x891b859911345800 + ((0x6e10a3305760026a + ((0x4689b0318009aa24 + ((0x4d48a6002246e166 + ((0x2e18009aa246e166 + ((0x60026a93e246e14a + ((0x9aa246e1663306e + ((0xa891f16e1112b580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 6 => (0x90e24781b8598cc6 + ((0x6e166444cc04d800 + ((0x6e19533071600224 + ((0x444ba0fd8009aa24 + ((0x598cc60026a89166 + ((0x33180094a43891b8 + ((0x60026a891b866151 + ((0x90e246e18c598cc + ((0x46e151444cc03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 7 => (0x9aa378920a6e1116 + ((0x89166444cc101800 + ((0x7f9b8444b060026a + ((0x598fc2a98009aa24 + ((0x598cc60026a891b8 + ((0x2e180099643891b8 + ((0x60026a891b859935 + ((0x9aa4f829b833021 + ((0xa8ba246e15133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 0 => (0x9aa247b5b8598cc6 + ((0x892046e0fc331800 + ((0x6e1113305d60026a + ((0x545113318009aa24 + ((0x15c2160026a881b8 + ((0x3318009a9b84448a + ((0x60026a891b8598db + ((0x9aa246e166444cd + (0x891fe6e0fc33140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 1 => (0x9aa4f8920a6e08a6 + ((0x891b85450d331800 + ((0x6e166444c160026a + ((0x545113318009aa1b + ((0x444cc6002247f9b8 + ((0x33180099e246e166 + ((0x60026a8920a6e104 + ((0x9aa2476db8544cc + ((0xa86db85451133180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 2 => (0x89151444cc0fc0c6 + ((0x891b8598cc305800 + ((0x6e0f133021600243 + ((0x330100318009aa0a + ((0x598cc6002246e166 + ((0x1c5800a1e43891b8 + ((0x60026a891d36e166 + ((0x9aa2479db8444cc + ((0xa6e195444cc08580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 3 => (0x9aa4f891f56e0cc6 + ((0x93e24829b82e1800 + ((0x571113300c60026a + ((0x444fc331800891b8 + ((0x444cc6002247f9b8 + ((0x318009ba246e151 + ((0x6002247f9b8444cc + ((0x9aa246e11136452 + ((0x3891b8598cc04d80 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 4 => (0x9aa246e1664c1116 + ((0x92e246e1662dd800 + ((0x829b83c48a60026a + ((0x444ba15d8009aa24 + ((0x3307160026a891b8 + ((0x22980090e246e166 + ((0x60026a891b865511 + ((0x9aa246e1663f0cc + ((0xa93e247b5b833180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 5 => (0x9aa246e16641ccc6 + ((0x892086e111331800 + ((0x891b8598cc60026a + ((0x5bd1133180096e43 + ((0x3f0ab60026a891b8 + ((0x3318009aa246e166 + ((0x60026a891b8544f0 + ((0x9a9e56e16633071 + ((0xa891b8444cc14980 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 6 => (0x9aa0a795b8444b06 + ((0x90db8598cc085400 + ((0x6e166444ca600000 + ((0x5991123d8009aa24 + ((0x4448360026a891b8 + ((0x3318009aa24829b8 + ((0x60026a891b85990c + ((0x891fe6e11133029 + ((0xd891b85451133180 + (0x25 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 7 => (0x9aa246e152444cc6 + ((0x891b85991c331800 + ((0x545113303f60026a + ((0x599110858009ba24 + ((0x528cc60026a74db8 + ((0x33180090e246e166 + ((0x60026a891b859924 + ((0x9aa246e14e444cc + (0x90e246e16622940 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 0 => (0x9aa4f891b8544cc6 + ((0x891663f0cc0fd800 + ((0x6e1663303560026a + ((0x41ccc0fd8009aa24 + ((0x3302160026a89166 + ((0x33180090db859911 + ((0x60026a936246e166 + ((0x9aa245bd113303f + ((0x46e166444a103180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 1 => (0x9aa24709b8330716 + ((0x891c06e111331800 + ((0x444cc1483f60026a + ((0x444cc0318009aa24 + ((0x444cc6002247c5b8 + ((0x318009aa246e167 + ((0x5002246e16f33071 + ((0x243891b8598b8 + ((0x3891b85991122980 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 2 => (0x9aa0d6e166444cc6 + ((0x891b85991a331800 + ((0x6e1113300c60026a + ((0x528cc1c5800829e5 + ((0x39cb860026a891b8 + ((0x1b18009aa246e166 + ((0x60026a891b8598dc + ((0x9aa246e1513c4cc + ((0x46e19a598cc03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 3 => (0x9aa62891b8599116 + ((0x795b859911229800 + ((0x891513303f60026a + ((0x58d113318009aa4f + ((0x444cc60026a891b8 + ((0x331800986246e166 + ((0x60026a93e247d5a8 + ((0x891b86b551444cc + ((0x3891b8599112e180 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 4 => (0x9aa4f891b8530cc6 + ((0x791b854511331800 + ((0x6e1663306c60026a + ((0x76db83318009aa24 + ((0x570cc60026a891f1 + ((0x3318009aa4f891b8 + ((0x60024f90e246e14a + ((0x9aa246e1663b0cc + ((0xa891b85990533180 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 5 => (0x90e24829b8598cc6 + ((0x7f9e56e111331800 + ((0x891fe6e0cc60020a + ((0x6e1113318009aa4f + ((0x3302160026a89201 + ((0x3318009a9c26e111 + ((0x60026a891a8598fc + ((0x6e1663f0cc0840c + ((0xa891b8599112c580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 6 => (0x9aa245991a3303f6 + ((0x891b83f0cc15d800 + ((0x6e1663b4cc60026a + ((0x6e1113318009aa24 + ((0x3305760026a891f0 + ((0x3498009aa246e107 + ((0x60026a891b859911 + ((0x9aa246e170444cc + ((0x85bd113302103180 + (0x1b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 7 => (0x8e6247f9b8444cc6 + ((0x891b8598f5331800 + ((0x6e15f33071600243 + ((0x330711718009aa24 + ((0x4448a60026a891b8 + ((0x858009aa24709b8 + ((0x60026a6e14a444cc + ((0x9aa246e1843f0cc + ((0xa8920a6e0cc06580 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 22, 0 => (0x9aa246b966444cc6 + ((0x6e16633076031800 + ((0x598fc2280c600224 + ((0x6e111331800891b8 + ((0x3307260026a891fd + ((0x2f98009aa246e166 + ((0x60026a93e246e166 + ((0x9aa2472551444cc + ((0x46b551444cc0fd80 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 22, 1 => 0x891b85bd112280c6
  | _, _ => 0
private def states6 (i : Nat) : Nat :=
  (states6Packed (i / 64) (i / 8 % 8) >>> (74 * (i % 8))) &&& (0xffffffffffffffff + (0x3ff <<< 64))
private def keys6Packed : Nat → Nat → Nat
  | 0, 0 => (0x50e956e06adbf8 + ((0x80a5ec4763444a + ((0x88e32ac2b7e5ad + ((0x8d6f6ae1e5f07c + ((0xc077783508b69c + ((0xd87f905a05a3ee + ((0xf290c06c6d38bd + (0x1529f3715e3ff91 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x16940101ed74e5e + ((0x1aba690ebca492e + ((0x1daf092e3e712fa + ((0x1f7996287c06b91 + ((0x2266b8088d5fec8 + ((0x25d79e5667ab852 + ((0x25fab2329104e12 + (0x261ffe960e0b1a5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x2a4cc7cdf297779 + ((0x2b2ec6285e311ad + ((0x2d0eb00cd13113e + ((0x2e51c9b35a47e45 + ((0x378432e21f4987e + ((0x37cb2b7022a33e4 + ((0x3a581c096ea3609 + (0x3c34071e141b3f8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x447bbc3287215ff + ((0x45deeedfc1d0c9f + ((0x4704e0aaa5374be + ((0x4a53a5237dc5518 + ((0x4bbfbb33147bbfe + ((0x4cd94ac3a64abae + ((0x4dc5ace20513012 + (0x522ae313e7e2dcd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x52bcfb0b5467b8d + ((0x543256fc018bd02 + ((0x5a2548e69e224b3 + ((0x5b1c5a86ef1869f + ((0x5ca0766d4e29784 + ((0x67241ae19ea9c41 + ((0x69d61136db5472d + (0x6f47f587a3f69bb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x7076e3d324b1b1f + ((0x7236ad952fcbd91 + ((0x727cd5821548f33 + ((0x777423ab649daae + ((0x85f5373e2c5eac0 + ((0x87c9f59200ea5f6 + ((0x8936bd58df88c9c + (0x919fc501e3c8aec <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x93ff1e27b42c8dc + ((0x9c7a99faf9a4167 + ((0x9e1f111575ae4a9 + ((0x9e3c2a49a83ad23 + ((0xa066630d51a7187 + ((0xa2700bf395ca53c + ((0xa38a38bb2269978 + (0xa6e15402b6b5cda <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0xab1441ef405d936 + ((0xb034020d000c205 + ((0xb23faed8a1422cb + ((0xb2b3ea1932c206d + ((0xb6003ecac415a16 + ((0xb656eda1f3fea0d + ((0xb871d56f2dfd6d4 + (0xb9d345c15f45182 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0xbc200b8a9816c89 + ((0xc09647c023b9df2 + ((0xc0ca4c5803b045c + ((0xc1471a2ce54ab44 + ((0xc2f352e9b870c44 + ((0xc30d08559684b3d + ((0xc3419f0d4487643 + (0xc553792e46ca374 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0xc5da0b60fb23e09 + ((0xc9d7bd5ad00fd6e + ((0xce2c6dd2bcf62e8 + ((0xdde8ebf041658e6 + ((0xe154a38b5b992d8 + ((0xe1d02a04a5248d0 + ((0xe32ddd3142ec3f6 + (0xe35646fb931a6ac <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0xe44b43c35281feb + ((0xe54d706033efd13 + ((0xe71c12c4eef9e04 + ((0xee0d8199742b434 + ((0xf547b5ba9f1d654 + ((0xf6b259244b8be9a + ((0xf6ee43f7635737e + (0xf7d1c0c00a2919b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0xf9358b7839cac27 + ((0xfb4e1781e8bc065 + ((0xfca7e05f68cd276 + ((0x104023c51b2854a4 + ((0x10b0a64dc57c51bc + ((0x10d4988093b9afa9 + ((0x10de2f19bb8d9a79 + (0x10fe81792e05bbc8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x11275c8858dc5f1d + ((0x11784a315798eaf7 + ((0x11b2386f871cdaef + ((0x11be89b711e375f0 + ((0x11e9c30c0d7aae6c + ((0x12a424c43ed003cd + ((0x12fa7dcbaeb9370c + (0x12fc18d7c67fb0dd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x136aa05e25ef0705 + ((0x1390c9b33bc4b587 + ((0x13a24479e24cd708 + ((0x1406731251d546a1 + ((0x1452dc6829291e00 + ((0x14636b0032931ce7 + ((0x1481bec4623f6796 + (0x14957125f05920a7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x151f0acfabe8b24b + ((0x153a796385190728 + ((0x15910d203dc6eab5 + ((0x161963cb132a66f1 + ((0x16bc10f21057a80b + ((0x173c600d3e6c256d + ((0x176168abb97781bf + (0x176ab237a57ff305 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x178273fa780ef81f + ((0x17a5c87aead450ae + ((0x17c77a6ccbc7db07 + ((0x17d3248517ff1a25 + ((0x18a5aed6c3c0e9be + ((0x1917484efb1c39d9 + ((0x1930cb6f05789508 + (0x195c81b20f59ed36 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x1999782110bd8097 + ((0x199d826f7db1f357 + ((0x19bc357e42d4a3cb + ((0x19ce9aea3a20f6f0 + ((0x19fdebd91cff1579 + ((0x19ffb4af91a60abd + ((0x1a06b5a30f95818c + (0x1a20a0bf7a46caa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x1a37fccf12d97e1b + ((0x1a9280501d180fd7 + ((0x1aa0c990b64a94ec + ((0x1ad7b8395e4a66ea + ((0x1ae8ceb1fa98e0d5 + ((0x1b008cc39a2c8abc + ((0x1b27ea8e26049fad + (0x1b57b9628dd1a208 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x1b73f82b01fa4450 + ((0x1bf5977bba26f462 + ((0x1c27c50d7e28050d + ((0x1c3c078e083c6572 + ((0x1c514530c66859a4 + ((0x1c97591e000b2c56 + ((0x1cb4d6d3673ccc05 + (0x1d5c3c17e13c84d0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x1d8f4a00fc6981d6 + ((0x1dbc2d511e9f8685 + ((0x1e2c2d7283186e10 + ((0x1e2c4781d235b480 + ((0x1e34619b59628c43 + ((0x1e41b5450859916a + ((0x1e79c98f8c2c934e + (0x1ea0bc15e93a837f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x1ea9639d75b67156 + ((0x1f12d0fca4fb49b0 + ((0x1f297a2eee4d9ecc + ((0x1f5901d6ca9598ad + ((0x1fb5aeb43e46c923 + ((0x1ffaf0b82e88d89b + ((0x200e2ec191447688 + (0x203de7f860c42220 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x2057f94c7c3f69eb + ((0x206c5d8f5cd0a71b + ((0x206dc590a7eefacb + ((0x208d7c2916225ac5 + ((0x2094053b868664a9 + ((0x2094fec51491b7b9 + ((0x214492ae72786619 + (0x21ed075af704d408 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x2231b5941fe52a76 + ((0x223ce9c87446a907 + ((0x224dc5f58b5b17dd + ((0x22678c97a0168461 + ((0x2271213b6938b907 + ((0x229655cd6e827c52 + ((0x22a34bec9f8597a8 + (0x22b9381aa8f259ec <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x22bc7feffd825189 + ((0x22d4fa5ceaf187d5 + ((0x22e9ef57e3bdecb5 + ((0x2319fe7f0cec90a2 + ((0x23569a689055c5a1 + ((0x23584c0f464bd800 + ((0x238d9c343ccdc1f0 + (0x23d316f28ce01f9f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x23f847fabb9be857 + ((0x242689d54401c229 + ((0x243e5f527649d303 + ((0x249286ee834e60a2 + ((0x24b35f2a899b9922 + ((0x25599a2fa876d0e5 + ((0x25873cd48099b6c5 + (0x258dc18104c297d1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x2591efb270737333 + ((0x25b5ad9e8f1301a2 + ((0x25ce92422878a51d + ((0x25f2dc2b1c282b6d + ((0x263a978f85737cd8 + ((0x26a2667df18402c5 + ((0x26b00423427f4381 + (0x2715cd2164460591 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x274883034f64ef78 + ((0x27cefe4036edcb16 + ((0x28270cd1ea88ae9c + ((0x282ee3a294e8c4d9 + ((0x28646cba208112a6 + ((0x286b26ae3e49a82b + ((0x289e59c0306c4c64 + (0x29118684fb3a4297 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x293b6ef8cbfdf660 + ((0x29588017d41863fa + ((0x295d7612d780a42f + ((0x29a3f5f9101b9c89 + ((0x29a8b0956b2d2e97 + ((0x29bf5bfcdea5513f + ((0x2a0f42e9f1d37965 + (0x2a5f57e853f56196 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x2a7c0d7ad8e8967b + ((0x2a7f8b586b93c7cf + ((0x2aa2a6a48cbecc08 + ((0x2abe28f3dfa8841e + ((0x2ad9279fd782510f + ((0x2b020208e4daac39 + ((0x2b1d4921296582fe + (0x2b4fc97611db45d2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x2b5cf90efc3da1b8 + ((0x2b65048592b0d469 + ((0x2b76853b2b6cfecd + ((0x2ba8e89cd8840350 + ((0x2c0ace86dfa8b060 + ((0x2c36eca7f501afd7 + ((0x2c61457c5e6c7304 + (0x2c85d483181428ab <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x2c9bd90114c115a3 + ((0x2caaca7254f8c0b7 + ((0x2d241ec3dabc9473 + ((0x2d3f826cf3ee60df + ((0x2d4d75433ef85914 + ((0x2d4e4508b3b4ee33 + ((0x2d5021cb781abbd1 + (0x2d6490c85719ea6d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x2d74c2050bdf2b86 + ((0x2dd442b546bad0c6 + ((0x2df65e3936549b29 + ((0x2e08468a0dc77b78 + ((0x2e20b138ca82428d + ((0x2e266ba8833676ce + ((0x2e6e83bed9433405 + (0x2e77160ccf8649cb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x2e7aa7e290ad16e5 + ((0x2ed98c02a594a263 + ((0x2f3653bd12544cee + ((0x2f78cbaaa798f4a5 + ((0x2fb1e312590e89b0 + ((0x2fbe8db19f330b0a + ((0x2fd285981c2a702f + (0x3026fc9c5c2d1679 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x302be72e142894ad + ((0x3053b9140ecada99 + ((0x3064ae9999d77a09 + ((0x3071de328439d5ef + ((0x30e0ea7b675bdbbd + ((0x30eb9ff45b39ec49 + ((0x3132998734180dac + (0x316531a7a6a7148e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x3244715847525105 + ((0x324ad37598e0d69b + ((0x32b110c18f19dad0 + ((0x32c5ca448d06636e + ((0x32d5d450864d66e3 + ((0x32feb8a7fe276383 + ((0x3337127e5c3d4b6a + (0x337167e7a33a4fc6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x3386fda2571003d5 + ((0x33b731b910743510 + ((0x34284536ff81a93c + ((0x344a851ca857c42e + ((0x349a7d3becd5aa74 + ((0x350ab3c8d8e9ade4 + ((0x35409bf03dee1ba2 + (0x35703b0932036886 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x35e4d3e0db86ed26 + ((0x35e75ff16391ffea + ((0x3601ad7a0ad7486e + ((0x3602a44311779431 + ((0x3634d5c585918596 + ((0x3637070348271b56 + ((0x3641e56f481c018e + (0x3647e8b1ed0f55af <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x3673b7c10085085d + ((0x3687184ae5e1e64f + ((0x369722fdadd6daef + ((0x3718e7a7e470285d + ((0x3759567bcf4e853c + ((0x376f4912e72a164d + ((0x378c0e7a3ef17ac3 + (0x37d145dee46a28c0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x3827cecf5d15c749 + ((0x38435f170f31327a + ((0x387318b69c3288d1 + ((0x3880484f8694e4b7 + ((0x3882798d492a7a77 + ((0x389303543febaa31 + ((0x38acc0fbe7e9b9a5 + (0x3979b06e88f8f1f7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x39ea55b3e08dc181 + ((0x39f0e4915e887399 + ((0x3a43a9faa4692c9d + ((0x3a97e79492dd4aa9 + ((0x3ace6161904b8199 + ((0x3b16929d92d37ca5 + ((0x3b5ccdd5750b89e6 + (0x3bc522f889fc5118 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x3be3b112a7d89093 + ((0x3c9c067507d0dd9c + ((0x3c9e910b080a8855 + ((0x3cb67971dd69ccf4 + ((0x3cc2ea12eb417d1f + ((0x3ce62b026c665cf7 + ((0x3d06e506d9432f56 + (0x3d0e10ae6278dae5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x3d4a2ff1a3300e1a + ((0x3d58443a972d66b1 + ((0x3d7998818516bbbf + ((0x3db44dca1820ee63 + ((0x3dbb20e491fe3814 + ((0x3dc1a61f6fe5eddc + ((0x3dcdcedd4ccc3227 + (0x3dde15573ed2c6b3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x3de6da97dccacd2f + ((0x3e08e77b3e921e83 + ((0x3f09c2f1e9a1f343 + ((0x3f57c3fc9534a9ec + ((0x3fcbfba4d5a885ae + ((0x4015b8388cbe02d8 + ((0x407fccb9186fc057 + (0x40c28a22606b5367 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x411b10ed009a5ae0 + ((0x412e4ff5e6d16e82 + ((0x4149be89c001c35f + ((0x417979f437f26083 + ((0x4193a4747ed1c0f4 + ((0x4195b8bcac1b02cb + ((0x41cb5e956566012b + (0x41e7e8dec95f72e7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x4220e446ee6cd7b6 + ((0x422b35ee123f4f64 + ((0x422c32e62255ca57 + ((0x423280e881c6e466 + ((0x4241a3edfd921c53 + ((0x426e210074f7e2a7 + ((0x42b254c8b04c02af + (0x42e2b400d4c8665e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x430d4bdcbfb171e9 + ((0x431be255c1b0edf7 + ((0x432823575eabd4ac + ((0x436b37f2776698ae + ((0x437f54da415f6dd3 + ((0x440a0e8777fface4 + ((0x441ea815719e277a + (0x4499a7e9a39f5bbd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0x44bec25a9a2de8f2 + ((0x44c4192a1e9b1315 + ((0x44e9fc34bd8ed3af + ((0x44f4951f6ec16bbf + ((0x4515980951e25a25 + ((0x452a9d5c14ba370f + ((0x453daebe34a168d1 + (0x45662084378b79bf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0x4566ae5799887579 + ((0x45adf692e667ceb5 + ((0x45d76f45e867879e + ((0x4615fac94a7e3dc3 + ((0x464335196ecda2b9 + ((0x46439101c4fc9b05 + ((0x465ea3ad47fdf796 + (0x469da135d78b657c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0x471db1618d1b41b3 + ((0x473f0d6b0e5fbe6f + ((0x475e022ff6029f7f + ((0x4777d3211a5b3a66 + ((0x47d7c027435fd8a0 + ((0x482d9ff23edd3661 + ((0x483e25054cbadd11 + (0x4844b6836b3afd0b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0x48a9ade785b768a0 + ((0x4900ce8c8a8ce5c5 + ((0x491e3b44ba906f8e + ((0x492e4009440c276b + ((0x493e9cbd23b7be97 + ((0x49920d4dfe75be88 + ((0x499c35d59f165ff5 + (0x49d9c8b267c10ff3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0x49e6dc8676a968f4 + ((0x49e9f19a03d76db2 + ((0x4a50fa6b43424da1 + ((0x4a87a55973c8336c + ((0x4ace8a3a1ccf68d8 + ((0x4af11e1dd7237526 + ((0x4af5e79a8afab793 + (0x4b109d2de9d1512d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x4b1ab46c9164f254 + ((0x4b2adfecd27a71fa + ((0x4b41e5a279958941 + ((0x4b55a1ddf7d6b8c1 + ((0x4bac3f7e24fbe016 + ((0x4badb095d3d16c17 + ((0x4c235cbc387e4b7e + (0x4c2d123273f93642 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0x4c518dcbf1eb4191 + ((0x4c7d0ab6e2d7b702 + ((0x4c82407aa5062149 + ((0x4c831cef2bb89db5 + ((0x4cd0e122277941dd + ((0x4d25faa6c5041d28 + ((0x4d390779171545d7 + (0x4d4fac03d9a61e62 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0x4d7a7292a9a256e6 + ((0x4de5d962eac29666 + ((0x4e09e3d207dd6016 + ((0x4e437dd99e9a74c5 + ((0x4e519f367128b181 + ((0x4e5a4b5954f3286f + ((0x4e6d0dca4a59065e + (0x4e76d1bddaff4098 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0x4e90f7ab66019981 + ((0x4ea59af3a96b3889 + ((0x4eb79f7112188aa0 + ((0x4ec87d40e3db1623 + ((0x4eeeadd5efbd442a + ((0x4ef44200ca1dbc8a + ((0x4f1144091274452d + (0x4f65df8ecb3e81d8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0x4f83be4b83a632d5 + ((0x50266a6a62f7347a + ((0x506ddb66a0f93fc3 + ((0x50fae83181a30f8a + ((0x51094159bd07232d + ((0x511ec2502b439341 + ((0x514d7164b07ee23e + (0x516672ef79e775c8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0x51784cd4aad23554 + ((0x518a1c78c2262a13 + ((0x5191efda6ad3eb39 + ((0x51a7d3847f5a4fae + ((0x51b1279c1e5100ab + ((0x51e62c14784a8b50 + ((0x51e75c8c39e79317 + (0x51eca1c1df9da61e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0x52038952a22f3b54 + ((0x525c732928325f4d + ((0x52654cceb7c9cc16 + ((0x52736d497a5d2c1d + ((0x52a9e04fc2371d14 + ((0x52bf49497d67ffb8 + ((0x52ea2cdcc41216f4 + (0x532f4198c6097274 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0x534ae488f4b0810b + ((0x538d0a945d5d9667 + ((0x539f15964a083203 + ((0x53ba801731676cc0 + ((0x53c0052b323401f1 + ((0x53cc585600503735 + ((0x53d4aa579c6159c9 + (0x53dd62646bd74a5a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0x53fd762b987df530 + ((0x54130b086277d9bf + ((0x544efbdca3329a75 + ((0x54c9eeac4da42e2f + ((0x54dbc001b931ac4a + ((0x54f3b0f0ad510be1 + ((0x54f3c9b2a7697932 + (0x54fa8995a6b206d8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0x55359f66c5157615 + ((0x5567c53e0f012031 + ((0x5571b54413455347 + ((0x559f2f951ba618de + ((0x55b3b4cbeb4781c9 + ((0x55d87d1e5e60f588 + ((0x55dd41d107049106 + (0x55de7709821f4143 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0x56487d1b884f864b + ((0x56732501e09d7081 + ((0x56abbaeb52bb4a65 + ((0x56b8e37b122eb1b0 + ((0x56cd190158540faa + ((0x572c8e47644e3f35 + ((0x572df648af6c92e5 + (0x576caab037a20fa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0x577449abcd9990a0 + ((0x5780de422417e0ea + ((0x578d4235b2fe4162 + ((0x57bc72921c6eac45 + ((0x57d42e6d056433ef + ((0x57e0eee3a46dcf08 + ((0x57e314120c249602 + (0x57f5806d2e6d2c03 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0x581de4a93d9dc50e + ((0x58318b6dddd0093c + ((0x5857088a2f456399 + ((0x5886c00c9ef08986 + ((0x5893efa58952e56c + ((0x58bc1abe3200d0f0 + ((0x59196d31fe03166f + (0x5946c0778ad460c3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0x597968d2b06ff206 + ((0x598e124348a6be0c + ((0x5a17a101c34a478f + ((0x5a7caa6196fd5468 + ((0x5a8ae166484c2bfb + ((0x5b066a19c33566ec + ((0x5b36e190e12f355c + (0x5bab5e0a52451458 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0x5bc4f6e4d317e112 + ((0x5bc8ea3433c27b88 + ((0x5c063f82b3ff921d + ((0x5c1b88b53251bd1e + ((0x5c52206a77f10b4d + ((0x5c7520427d94ef63 + ((0x5c892ecf5595c4d7 + (0x5c9717a644df6733 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0x5cd157b5a46ae07c + ((0x5d2c04aec9226c1b + ((0x5d41dead6f00c9e3 + ((0x5d5d247a5f5c08fc + ((0x5e51b20cb502f13e + ((0x5e7a0284abd5994c + ((0x5e84c2d8484c28fe + (0x5eecfc223e3deaf6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0x5f1e267e2ae42266 + ((0x5f5e3d62ec1822c5 + ((0x5f8fd3a3e95c72fd + ((0x607e83f0134886d6 + ((0x6092052d8ade2c75 + ((0x60b6681ad2a257dd + ((0x60c5750eacd8f86d + (0x60cd1e3b32f72f1e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0x61b82cb0ada11be0 + ((0x61f41907166fa95d + ((0x622032edd1461b13 + ((0x6227906997a5f226 + ((0x6253c0f7183c8c13 + ((0x628d45bc5bedf8f0 + ((0x635ec061929f0f39 + (0x640da5fb4675f12e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0x640e7b286cddfc1d + ((0x6415b0336a261c55 + ((0x6431eefbde4ebe9d + ((0x643b9858e25ef6fb + ((0x643c0a79b8ee474d + ((0x643dce2aa0577b68 + ((0x64493a12a350a333 + (0x644fdd87eea58234 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0x645832f38d89a1eb + ((0x6507a6ce4f8faabc + ((0x6556f38b82472cf2 + ((0x6596ba1ff9dcc3cf + ((0x65b4d83aff66949a + ((0x65de08771fbe3645 + ((0x662309b48894e80f + (0x6639b5968cf10cd5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 7 => (0x6670e5f8f2fc4859 + ((0x66877d03b9f1a66e + ((0x66a88ddbae08b06c + ((0x6708fe2a9e6bdd94 + ((0x6709cb37f9bdc767 + ((0x67700c126d5d1f11 + ((0x677592b95f9d214f + (0x6873a5851a9b4370 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 0 => (0x687f3031c401db50 + ((0x68c5be981852892b + ((0x68cd19c7fbc8ddeb + ((0x695c14978f5a974b + ((0x69727e89567351b8 + ((0x698139db3ef2b22b + ((0x69af1533ac9a0f70 + (0x69ca660acce6f44b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 1 => (0x69ed5a7d79bb82ea + ((0x6a5676f4f323b0fc + ((0x6a6bd8af0a436129 + ((0x6a85a52c7af29c17 + ((0x6ac8902d1deabab6 + ((0x6b31f211f6a341e1 + ((0x6b6e12569584dac7 + (0x6ba94d51e2d149ab <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 2 => (0x6bce7ac207727d4c + ((0x6c66f044de9d7af0 + ((0x6cf9252232daee58 + ((0x6cfc11551ef4a5a1 + ((0x6d1194f800666dde + ((0x6d4caecf19d3468c + ((0x6d6ab0698bc27909 + (0x6d860835e78480b7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 3 => (0x6ddaa3bba04ebd62 + ((0x6de10aeeb3407aef + ((0x6de9c8e8c0402a82 + ((0x6e60b3a444fd034d + ((0x6edf4b2e54e32882 + ((0x6ee10b763cb0b141 + ((0x6f3429b59422572a + (0x6f3baa87ec235530 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 4 => (0x6f7b23486d00788d + ((0x6f93867d0053cecb + ((0x7028c43ea2844da8 + ((0x70411c89b7388349 + ((0x70a8ed0fde8817f4 + ((0x70bd86e28b7d2a3b + ((0x70bf1511271feed5 + (0x712fa01ab64433f5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 5 => (0x718ef407f85b7b7f + ((0x719901ff8efcbb20 + ((0x722af60ed9e6edbb + ((0x72430f03694cfd3e + ((0x72deba781948f636 + ((0x734658f512ec2b0e + ((0x7347bb386f24dba3 + (0x738733f8f001ff00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 6 => (0x73971e70b3d6cb5c + ((0x73ceef9fcebb4b9b + ((0x73e4748990001a41 + ((0x73f1c838a7c1b270 + ((0x74508fab741f8967 + ((0x745409ceca886f91 + ((0x7479c0064df4e1f1 + (0x7492d0c3b5d69836 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 7 => (0x7558cd717ba39d65 + ((0x758ad20eaf1d89d0 + ((0x75a15274395e7abf + ((0x75a2ba75847cce6f + ((0x75bdd23366844c2b + ((0x75d2575394800dc5 + ((0x75e90dd8a2a9cc2a + (0x7617183d4e938ebe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 0 => (0x76489494b84d7496 + ((0x765490cc4259925c + ((0x766c756050974fa3 + ((0x769c28baaec3e7b1 + ((0x76ba0fe0f3df33a2 + ((0x76bb24e59cb05af3 + ((0x76dac22e35252e0e + (0x76edb54b573e374a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 1 => (0x7776b4f4c6895d94 + ((0x77bb84a45fe49c4d + ((0x77ee2cff85802d90 + ((0x7802d6701db6f996 + ((0x780a2ca8dc684340 + ((0x7832a1e2736707b5 + ((0x788cb19c4921a67a + (0x78ab6f6bc7c31ab0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 2 => (0x78d29dcde8b7180c + ((0x78fe1ca7398a454e + ((0x7901f93c33d10453 + ((0x7905826af4e292c3 + ((0x793849ff7dc1ea8b + ((0x79aecb26077e54e2 + ((0x7a1a90f98de46ffd + (0x7a39bb11a8281c9c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 3 => (0x7a41767f91b853df + ((0x7ab79f990c7902a6 + ((0x7ac6e4974d0146d7 + ((0x7af8c6679a9bb5cd + ((0x7afdf2fc2aa60061 + ((0x7b038727050678c1 + ((0x7b0bdbd319efa2bd + (0x7b0ea78b4ce40f7d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 4 => (0x7b4d6bc634d46374 + ((0x7b96e2565dd4a734 + ((0x7ba76ecb275a5646 + ((0x7baf3a9f8b8f61c7 + ((0x7bfa3db00881b403 + ((0x7c5ef9c8767a982f + ((0x7c6603838ee7cf1e + (0x7c817217681823fb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 5 => (0x7cbd1b1e9d6b2085 + ((0x7cd069c7e7e0d084 + ((0x7d0312230d7c61c7 + ((0x7d15a441d2d8f93a + ((0x7d8480ebff940988 + ((0x7d99619efd0ee64a + ((0x7da196bfd11ddab1 + (0x7db05a2dc5ae1490 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 6 => (0x7dc716b8884f117d + ((0x7dcc3c5068df5af3 + ((0x7ddb4c5764a750a6 + ((0x7e1960af4ef6234e + ((0x7e2f305112c631a4 + ((0x7e2fcccf043c34d8 + ((0x7e5395e369c74e93 + (0x7e59b933715e05e1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 7 => (0x7e59c80bb5f618ee + ((0x7ee0022c388bd26c + ((0x7f023bccf1913f3e + ((0x800cbb51d366b167 + ((0x80186c4a8d02acf8 + ((0x80c81b807e611989 + ((0x80e8a7d8cc743384 + (0x814cdf24a735a6d1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 0 => (0x814dae56f2949e5f + ((0x81506036800316f0 + ((0x816a44ca3901e422 + ((0x81cf3a253d77afb3 + ((0x81cf457858d015d4 + ((0x81edbc2fbd07fd7a + ((0x82017e10acfbce10 + (0x822a779ea535eb86 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 1 => (0x82747751d07c3483 + ((0x82826a281b862cb8 + ((0x828f706541db7c9d + ((0x829ebbd49c1663e5 + ((0x82a104accdf07156 + ((0x82ae46c2850b1a81 + ((0x82c4a1b4c3b5bdbe + (0x82c609b60ed4116e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 2 => (0x82e2ee925a3dad9b + ((0x833d3b6eea554f1c + ((0x836019aac2eaf687 + ((0x836db871ba713add + ((0x83843501c333707f + ((0x83b3e1d5d2afd218 + ((0x83cbb7b85757687c + (0x8497f545b370d8a1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 3 => (0x84b17ae3d34ba1f1 + ((0x850e15b51303949a + ((0x85117c400fd7708f + ((0x853d7074e962b7b0 + ((0x85447a5f8c2187f4 + ((0x8588adf8eb58ae3d + ((0x858adcff51f7fc00 + (0x85ba0691814c0cb8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 4 => (0x85c1a9a06756ce19 + ((0x869a268c8334e832 + ((0x86a93144fe280d26 + ((0x8719b3dc27f1f381 + ((0x879045b24634f6f2 + ((0x8791dbf7507e3a04 + ((0x87974f4ba38260ef + (0x87a2b1e984e3d633 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 5 => (0x87b4be448aee179e + ((0x87d1b43c2b6f24e2 + ((0x87d5c01947b7a06c + ((0x87d8d58a295c5b67 + ((0x87ea33d7d75889d6 + ((0x8826d6678f5dbbc0 + ((0x8852209272518353 + (0x8874e503311b1c6b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 6 => (0x88a65ccc7fc8236a + ((0x88e09cdbdf539cb3 + ((0x89837b3c15258813 + ((0x89dd4e8151819925 + ((0x8a579c180343a132 + ((0x8a7daf930a04fab7 + ((0x8a9d931c7354e274 + (0x8aa2a0bb15132d7c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 7 => (0x8abcb0df87662949 + ((0x8ad0413dbf9c76e6 + ((0x8b12d748012730ec + ((0x8bab8a4d247b0133 + ((0x8baf0bb00b311c69 + ((0x8bbc42673bd83e6f + ((0x8be272dc44c94f8e + (0x8be4e63aac5de1da <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 0 => (0x8c6634325de4af98 + ((0x8c8b02c00a3ece8d + ((0x8cc798c976f80bb6 + ((0x8d4543a740614fe9 + ((0x8dbb41f007c457a1 + ((0x8dd343f777fffe87 + ((0x8df6fcd7257e6054 + (0x8e00114b92d6e069 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 1 => (0x8e44baf95e1d36e0 + ((0x8e540641b61421ac + ((0x8ebc69de9b81db3c + ((0x8fa5b968a5dd6fb7 + ((0x8ff2793308cb4489 + ((0x9018cf4b0b6140b0 + ((0x902f074f425fbdf8 + (0x90608aaf74ac921b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 2 => (0x90924932ccb524e7 + ((0x909f78cbb71780cd + ((0x90c15ce72e25e457 + ((0x90cb6103e00e3109 + ((0x90cc0ab996a55de9 + ((0x90e085dd500b1804 + ((0x9123d2b571840ade + (0x91671216583f2236 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 3 => (0x91fdbebb2cf5af12 + ((0x926441d50c649fd1 + ((0x92abfd3975aff13c + ((0x92d4c4f24e3f26dd + ((0x9338ddf5f12e7a3e + ((0x93bd75cd0d8c2b31 + ((0x93c229d892dfa474 + (0x94551be57c3e01ea <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 4 => (0x94794a1d25293199 + ((0x9526a930364c641f + ((0x9561614624a7f0de + ((0x9581f0a8a0d414fe + ((0x95c9ac0d0a1f6669 + ((0x95e3f177a1589775 + ((0x960f65fc96f39d18 + (0x962821421172bda6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 5 => (0x96611eea8e6dea31 + ((0x96bafb9b78bf67cb + ((0x96bc8ecc568ce191 + ((0x96c793f6fabaecd9 + ((0x96e0d5a2d140ad50 + ((0x9723e8863517cddc + ((0x97560d2f004289d7 + (0x97a013a16e0ab157 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 6 => (0x97abe85d1aa77e2c + ((0x9818540d412745f8 + ((0x989b4c8bb7e3a5de + ((0x98efb7eebc9e41a6 + ((0x98f6170f01b5d095 + ((0x9927953522a6fa27 + ((0x99abd21876d124f9 + (0x99f90e0efb28e6b9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 7 => (0x9a0ba68332e4e2be + ((0x9a640684fd1c8800 + ((0x9ad03136d14d478b + ((0x9adb41f6564c5a18 + ((0x9ae05a0abd82aad8 + ((0x9af0509c77996d78 + ((0x9af8a5badfbc78ca + (0x9b3c402a53dfcf10 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 0 => (0x9b4aefae270c1167 + ((0x9b8a686ea7e934c4 + ((0x9b9d68faae339cae + ((0x9bc20673b57d535c + ((0x9bea8c46c00daf43 + ((0x9c4b016539b210b4 + ((0x9c4f9720dba07c87 + (0x9c56ead8015a5be9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 1 => (0x9cde078cb4b5f995 + ((0x9d13c59b9f4407d5 + ((0x9d2bcc94be8609f9 + ((0x9d85ded3ca0b118f + ((0x9d98758670aa1c0f + ((0x9ddfe3a66b9d5ba8 + ((0x9e35c371671ab969 + (0x9e46488474f86019 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 2 => (0x9e630203dc1056f4 + ((0x9e79abbac82d782c + ((0x9e9673ef3ab56fd5 + ((0x9eb21b03245689e8 + ((0x9f06e386ba83f000 + ((0x9f0df33283251af0 + ((0x9fab5bcb6e0832c0 + (0x9fc075894f4bfe4c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 3 => (0xa00535bfff95a1af + ((0xa0304986d34abddb + ((0xa05fd4d1af08459e + ((0xa06f45ebb417a78a + ((0xa09f4d922fe568fb + ((0xa0b78e9549e0cf43 + ((0xa115c8d9a300ace0 + (0xa15d72c258d3cd6a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 4 => (0xa18dd71a4712a226 + ((0xa1b1ff9bbf658aa6 + ((0xa1f8f92e9843ac09 + ((0xa2005079f21f4cdd + ((0xa213bf095b84249b + ((0xa2446f0fd446e498 + ((0xa282e9d407338aae + (0xa2b6a70e73f9f5c6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 5 => (0xa2ca6a0bd799172a + ((0xa2d8359129339810 + ((0xa2e679c1d4c8f6b3 + ((0xa2f2d2f860d47034 + ((0xa3104e9a07a6113c + ((0xa34aa894ef16eda0 + ((0xa388a9679d96c0f7 + (0xa3d9e4052dbc451c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 6 => (0xa3edfce21300196e + ((0xa3fd7225c068e9c7 + ((0xa41e76263c40cd3a + ((0xa4366dcd3c6709a3 + ((0xa44c42aea47bd258 + ((0xa4bd7d8a90566e09 + ((0xa4c362e1f861f456 + (0xa4c3e6741a409272 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 7 => (0xa4e481027e82c627 + ((0xa4e83c7ab887ef71 + ((0xa5038b564f1bff09 + ((0xa5466956807ffed9 + ((0xa55837f54797e1ed + ((0xa60509df1b45327c + ((0xa606c081e2e23818 + (0xa6070f4e7be0d41d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 0 => (0xa62ba11e65cffd65 + ((0xa64f11a627995803 + ((0xa670cfb2a1ab4d97 + ((0xa68c3e467adba274 + ((0xa6bbf9b0f2cc3f98 + ((0xa6c6e4bf4761bedd + ((0xa6cdd28ef7eca17c + (0xa6cfec90ea80efd6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 1 => (0xa6d609ec67532bfd + ((0xa6d6243139aba009 + ((0xa70dde52203fe040 + ((0xa71b20f954d85ef4 + ((0xa71c5d4f858029b8 + ((0xa72126cc39576c25 + ((0xa77db4eceb95031e + (0xa7a6277c98bd636b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 2 => (0xa7be7fc5c6781dfe + ((0xa805ab53fe76825d + ((0xa815d11ac4864637 + ((0xa81bc74f57a6ba67 + ((0xa826838a481802fb + ((0xa827eb8b933656ab + ((0xa83a7dbd921bbc75 + (0xa84f9acc82a6f233 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 3 => (0xa86e3eeeb1635466 + ((0xa87b90c8a29aaf25 + ((0xa87f06d2bbc67830 + ((0xa8cc6044d853dcbc + ((0xa8f05e165954e4e1 + ((0xa8f44d2b3b8975e4 + ((0xa912574948651dfe + (0xa9952e13859b196f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 4 => (0xa9c1242edc64c962 + ((0xa9c745a588677136 + ((0xa9c8c62ffc147657 + ((0xaa28a5d589dedf85 + ((0xaa3a9c4f45c8b286 + ((0xaa3f11f53f24f10f + ((0xaa40b5ba6e9e2489 + (0xaa4716173788cb12 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 5 => (0xaa5468bbef8d06cd + ((0xaa7261bb63b1e150 + ((0xaa735e159439b5cc + ((0xaa79856848c14893 + ((0xaaf22e370957339d + ((0xab11574d8826aafd + ((0xab19ef02a34166b3 + (0xab1f5d9ebc1b24b7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 6 => (0xab5912b1f171fc68 + ((0xab7825a8bb4e916f + ((0xab8610be7fd67a1a + ((0xabb52023e380940a + ((0xabe0a09d869e7890 + ((0xac30061cdcd4932b + ((0xac9ca8fdb6ebf471 + (0xacbb0ca020b997a2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 7 => (0xacf7ecff075cefbb + ((0xad16a588db577205 + ((0xad4c15ad5bbacf13 + ((0xad5af682b5247ef9 + ((0xad832412395f889d + ((0xad8736402614dc20 + ((0xadcaca8039233e88 + (0xade14568605010f3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 0 => (0xadf3c68946ba6b93 + ((0xae0869a3efb8ba59 + ((0xae8d9377e0717c3a + ((0xaed54edc49bccda5 + ((0xaefe4f711b0dedbd + ((0xaf026a7190186b6a + ((0xaf3d8af911db13bc + (0xaf5bfb3abf84ff49 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 1 => (0xaf76a13c46661755 + ((0xaf937a27fe1c2cb6 + ((0xafde17e75e9f94bb + ((0xb08d0acc434ac5a6 + ((0xb094ab996ff904f8 + ((0xb09b5bea598e8694 + ((0xb0a7c5a806f79dc8 + (0xb0b31117f495edd6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 2 => (0xb0d90601e174db5b + ((0xb0da6e032c932f0b + ((0xb120c1664ac02cc6 + ((0xb1b8f71fa2194de7 + ((0xb282bd741e60701e + ((0xb284fab010edfbf2 + ((0xb2d60c246741b6be + (0xb2f3383207fafce9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 3 => (0xb309e1b1b7d13891 + ((0xb379b5af3bcff820 + ((0xb3917fd92933c045 + ((0xb3b3259af4144852 + ((0xb3e81ab06445179e + ((0xb3ea33ffd1b901dc + ((0xb3efc82aac197a3c + (0xb3f6b4d575e45088 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 4 => (0xb4273d040ca757ea + ((0xb43e7039df2fa1f3 + ((0xb481bb58b9c954ff + ((0xb482379ec0fad42e + ((0xb4842a296c03d8a2 + ((0xb4a85f4b861860ed + ((0xb5079b3e2a3fb4f4 + (0xb5979430f9ae41f8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 5 => (0xb5dc4d58fd6a0268 + ((0xb5ed4888189d2323 + ((0xb5fe9824f517a773 + ((0xb61a1198494203ce + ((0xb635a689d2bc60fd + ((0xb63b3ab4ad1cd95d + ((0xb63d67ee3c7cee9f + (0xb650e8ce6610f0b8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 6 => (0xb685a2a2a421e7c5 + ((0xb6b240e92eaf674f + ((0xb6d75dfc84895b06 + ((0xb6fd435af430e9ba + ((0xb74bf51614362284 + ((0xb7d66b3fdbd8d5de + ((0xb7ec600c7d10fc29 + (0xb82d40f090f423a4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 15, 7 => (0xb8d1152ca52546e6 + ((0xb8fcffd3ec414bd5 + ((0xb90b6658739538aa + ((0xb966e3e0badc9241 + ((0xb97d0be203746922 + ((0xb9990f4cf4000cd9 + ((0xba0648b6088e1113 + (0xba2745fddc3efffe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 0 => (0xba4357eee0c83895 + ((0xba71835e172f1a84 + ((0xbacbaf04d66a9773 + ((0xbacd86440d029a68 + ((0xbb2b3b1fd1476c95 + ((0xbb5542dc49eda604 + ((0xbb65cdf1ee0d24ef + (0xbb6eab2bc2992e33 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 1 => (0xbb9b9752dc5cfd45 + ((0xbbb761af522b0e7f + ((0xbc6f0e041f281e4a + ((0xbcaa879e3c2af4f3 + ((0xbcb7f8bbfe6a69f7 + ((0xbcc35dfedef1bfff + ((0xbd5fecbb214a974b + (0xbd9dbbe77a5ea36c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 2 => (0xbda76f9b28e40da0 + ((0xbe74eefc926bafb8 + ((0xbe7bc90442d8c678 + ((0xbee40a188927e314 + ((0xbf036b45ff6dc918 + ((0xbf1de7834c9b4a5c + ((0xbf30ccc8203ee0b1 + (0xbf8667902a47e9ad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 3 => (0xbfa2e6004b05ea6b + ((0xbfe094285e66cbaa + ((0xc00c47e523be7196 + ((0xc034abc5a2ddd7e1 + ((0xc09c2812f484487b + ((0xc15b3deea9d9323d + ((0xc1929dd026db24e5 + (0xc1a17d247053bf55 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 4 => (0xc1bf6cc1c427292a + ((0xc1bfe6a605253a9b + ((0xc1ccdddf86669e2e + ((0xc1ce08c779a0f09c + ((0xc1d1da1a2b4b48ce + ((0xc25fe2917a754af2 + ((0xc2706410c956a668 + (0xc28a6ab0c802b5c1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 5 => (0xc2bcd79c6a4dca29 + ((0xc2c3479e18831a43 + ((0xc2f32da7dc626c3b + ((0xc319b87728a3f0e6 + ((0xc3784f83242c3a93 + ((0xc387c9817e75a3d0 + ((0xc3bb2d8355903a63 + (0xc3e2536a1e8e6635 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 6 => (0xc3f8ef3c1124174b + ((0xc416005b193e84e5 + ((0xc41850698769fd4f + ((0xc449d26a1ea2a7f8 + ((0xc461efe8f584e67d + ((0xc463be3fa703f1ba + ((0xc4a0654b3ae038ef + (0xc4bb2ec9bd3be8af <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 16, 7 => (0xc4c3d5d2fca9938d + ((0xc4cf94ba360ce3e2 + ((0xc563d1be71f9a3e4 + ((0xc56eda49ddf1586d + ((0xc5cb97debd9eb718 + ((0xc61aeba96dcd9ef5 + ((0xc64277bcdbe883d5 + (0xc6605b4c7e7277e7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 0 => (0xc66949db2576ab34 + ((0xc68a33214533d540 + ((0xc69cdc92dcc13ff8 + ((0xc6a0c83943363bc3 + ((0xc6d559950149deb2 + ((0xc7601cb34c744e44 + ((0xc7c1e106eb1cba58 + (0xc7d14b99f0660f93 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 1 => (0xc7eefe4560c1da72 + ((0xc822110b9c400b58 + ((0xc827473304aeb12c + ((0xc8857c1c684f1a3f + ((0xc8a94572fbd67b50 + ((0xc8d012a6dd8c6e9a + ((0xc8dac624dcb4df90 + (0xc90cc0602bcbbdc6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 2 => (0xc913a54205de55a1 + ((0xc92ae57ea13ab91c + ((0xc93a2fb6de3db38d + ((0xc9806b302a418fa7 + ((0xc9861b7a5d36e687 + ((0xc9bbde25d0bc4e96 + ((0xc9cdd6dec68237f2 + (0xc9ce8825e0d37800 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 3 => (0xc9d8baf684a5c7c4 + ((0xc9f9ebb7cfff3578 + ((0xca59737f660a31f2 + ((0xcaa3c070cdc2b0f6 + ((0xcb074c38710de169 + ((0xcb2812cc4f5fc311 + ((0xcb2fd0ccf5c9d32c + (0xcb6080684d9e7fbe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 4 => (0xcb9276aedf4b6cac + ((0xcbcfbaaf8a34ba83 + ((0xcbf019ca793e2e97 + ((0xcbf13484b36cc53b + ((0xcc075959137f2613 + ((0xcc3f8ead0e337a12 + ((0xcca95eb4cadef410 + (0xccccd5040b19551f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 5 => (0xcdfe1a2134032dbe + ((0xce083e54d32c6840 + ((0xce0f9984b6a2bd00 + ((0xce7dd0ab8b2f416d + ((0xce9d25aaf1e63cb1 + ((0xcee8502d28dee489 + ((0xcf0ce5c787c0d360 + (0xcf2cbf0d1d85eb8a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 6 => (0xcfb2dbc80d8b2dd7 + ((0xcfe9fe34f6a80891 + ((0xd02dbb4c77298971 + ((0xd04515c65bf25df0 + ((0xd058cc9c2834c42d + ((0xd094ed3fa319bbca + ((0xd0b09213505eb9dc + (0xd0b6f977ac586e10 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 17, 7 => (0xd0e49fd31230eeba + ((0xd0f549b4292910c6 + ((0xd0f781a0f370aba8 + ((0xd104feee013a62ce + ((0xd1394f9ba395c7e4 + ((0xd13b80d9662b5da4 + ((0xd15473d0962fae49 + (0xd17e2aa520e75212 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 0 => (0xd1aac5937df318ab + ((0xd1ad360e39de3ac7 + ((0xd1c1a6fa2d271845 + ((0xd1fae54a6deff461 + ((0xd2397cb017a98230 + ((0xd25e56cc6282143a + ((0xd2759f1c0651db68 + (0xd2e54f12a23be834 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 1 => (0xd2f67f858ed99089 + ((0xd2fb44998e1bcc77 + ((0xd2fe52b7d7d22491 + ((0xd31d23785b289c77 + ((0xd3c6ef74a4bd4709 + ((0xd3dc91a01eac6ef3 + ((0xd3fb8f52d40f412f + (0xd4036a8059f12f55 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 2 => (0xd43730b1ce1f12e2 + ((0xd4512676def3e463 + ((0xd476a9724efc363f + ((0xd47e2a44a6fd3445 + ((0xd530c19ca33f4755 + ((0xd5720787c9412544 + ((0xd5a8cd3ce6d42b25 + (0xd5eb6ccc9961f709 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 3 => (0xd60c66c47b6cdfdf + ((0xd61ad491354d722e + ((0xd628042a1fafce14 + ((0xd682a33bcf227203 + ((0xd6933198988e487a + ((0xd6d7252def244e3b + ((0xd72204750e2dbae4 + (0xd76c9e85e3a1a87e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 4 => (0xd7802a8548a57434 + ((0xd7a7b6858da48a7b + ((0xd7c4654a1e695041 + ((0xd7cb90f1a79efbd0 + ((0xd7fa34362a381c6b + ((0xd809a18fd5395118 + ((0xd8188db9a244bf85 + (0xd88a3af529febab8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 5 => (0xd8df84a89e3e2dbd + ((0xd913690b03957196 + ((0xd946e37575bc4b08 + ((0xd94c15d5561b4719 + ((0xd96d76ff0f311a05 + ((0xd9a0520f6391e730 + ((0xd9b66a3276f58802 + (0xd9ccea2a8ffeac45 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 6 => (0xda048a07003ba554 + ((0xda1ed032b93cb7a9 + ((0xda2c25dc273b4a09 + ((0xda62fc87df01e00a + ((0xdae3d230f43859d4 + ((0xdae53a323f56ad84 + ((0xdb0eade6669bde1d + (0xdb1f41346003d030 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 18, 7 => (0xdb51915ae70d64f8 + ((0xdb691c8cdd53b879 + ((0xdb97885f571ea63a + ((0xdc562c889450f80b + ((0xdc8b25d2a3a08f32 + ((0xdcc62508d4cf4697 + ((0xdcd94a6da6658478 + (0xdcde47416482c377 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 0 => (0xdce9b329677beb42 + ((0xdcfff43eb9dab11c + ((0xdd30acbc405a0ca5 + ((0xdd510a8d0180cc70 + ((0xdddf96bfc1cade9d + ((0xde409c63f4642463 + ((0xde58fe03acd4123d + (0xdee9584a92b6c788 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 1 => (0xdef14ae2c25833f7 + ((0xdf2d78a58ee07f5b + ((0xdf78fad3d27c520e + ((0xdfa0c4ff641c7c7c + ((0xe00761fcfbeb606f + ((0xe0089e532c932b33 + ((0xe009645407db25ec + (0xe026c82fbd3f3783 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 2 => (0xe04606e3bfe057d6 + ((0xe04af89c84ec24f4 + ((0xe09268803fd064e6 + ((0xe0e9ee87e234355b + ((0xe0fb3e5bda98bc45 + ((0xe112f3cd1081820b + ((0xe13cbd6cc35b9318 + (0xe15a7ff2587655e1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 3 => (0xe1b8a1487f66de37 + ((0xe1fc8dae5385df5a + ((0xe1fe984cef781f79 + ((0xe263bb6384f56864 + ((0xe29c50fa07dc551c + ((0xe2be9696f3b2e382 + ((0xe2dbe15bb7e8c55f + (0xe2dddb0a40d3c407 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 4 => (0xe30e6a3232a35ed6 + ((0xe314e6d930f1e100 + ((0xe31f962452fe8eb7 + ((0xe393950e7ae5e96d + ((0xe3a2e7fd5470ac2a + ((0xe3a5f27c5979b502 + ((0xe3b69c8bbc10f317 + (0xe3f02cad55a82666 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 5 => (0xe40413d2806a3d58 + ((0xe4d51f795382b371 + ((0xe4e7b48aa8c09340 + ((0xe51817621df3a2e6 + ((0xe560596331f54021 + ((0xe5fb89ddd5433934 + ((0xe66cf0de6bdcd68a + (0xe68b2c8ee99bb74e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 6 => (0xe6e8a95c78489b0c + ((0xe6fa40493d5f55c9 + ((0xe7095b3f7abd60de + ((0xe71172d1db821391 + ((0xe74d803c54fd9af6 + ((0xe76711902b4309f8 + ((0xe76f3595807ca53e + (0xe781848d00dbf950 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 19, 7 => (0xe7c4e9e4d6600bcd + ((0xe81789129cc4606a + ((0xe822f3aa8b076170 + ((0xe82ca5246ecbe70f + ((0xe82e5b24702dc3c5 + ((0xe87e0836c664b54e + ((0xe87fbb2ba52f2e31 + (0xe898d9f8703e5e83 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 0 => (0xe900fe1ce3c095b0 + ((0xe9539ff05244614e + ((0xe99cd6f9246ffe9b + ((0xe9d4ce0d0d141f9f + ((0xea0d0269f1d32e41 + ((0xea512315bb091e41 + ((0xeabdcde265342d17 + (0xeabe474ace73c72a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 1 => (0xeacb2db5a6328d52 + ((0xeae0c353b0302f34 + ((0xeb1560e0f64edd2a + ((0xeb8d953d83dd7fc3 + ((0xebc6c19d022d4418 + ((0xebdca6493e0ec747 + ((0xebf95b110a439ade + (0xec14c9a4e373efbb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 2 => (0xec9669b088d82d87 + ((0xecc31f1aa0fcead3 + ((0xecd45bb40b581919 + ((0xed080328c0337da2 + ((0xed2c0c055d5550e4 + ((0xed50e01ae5241faf + ((0xed633834e659061e + (0xed706b2d1316da1d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 3 => (0xede073660f5c67ea + ((0xede8dc893aa2027f + ((0xedeea6b2e2165942 + ((0xee01eb084fc229dc + ((0xee7b4ef7b6bd0421 + ((0xee91846a7b61d8b5 + ((0xeed062011d24beff + (0xeedd6ec10394e492 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 4 => (0xeef509e30684da6b + ((0xef1c0fd05136b30d + ((0xef1fce3e0c5b783a + ((0xef1fdceedddd2259 + ((0xef2fb8b44ae47d2f + ((0xefbbddb7141a393e + ((0xf02545815427411c + (0xf06c13ecc23278aa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 5 => (0xf071350f306da2b4 + ((0xf08d83b8cf962bbd + ((0xf0ca5c44cbbe3244 + ((0xf0d31af937924fc4 + ((0xf129ecf408bbac3c + ((0xf168ac50fafd91d8 + ((0xf1693b2e97e16b50 + (0xf17316e4ace2601b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 6 => (0xf1a8b3ef18be8ead + ((0xf25324e461ef93bc + ((0xf25f35b54b5dbb7b + ((0xf2782ead2f016adf + ((0xf287c363fb3b2efe + ((0xf2ef0bb122f62a27 + ((0xf35484ecd5ea6c44 + (0xf3558266de457cfc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 20, 7 => (0xf3750478b7597189 + ((0xf3799b017726f1db + ((0xf390341b3eb93858 + ((0xf3b7f0087d7d98ee + ((0xf41fdab2de23ec39 + ((0xf441181cff829409 + ((0xf48bd6565105727b + (0xf49e976e62f2f2dd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 0 => (0xf51c058666b479fd + ((0xf53a2aa4dc237553 + ((0xf55973916a53ea22 + ((0xf5861a32b869d6eb + ((0xf596c8a1e33df66e + ((0xf5e34207b1334970 + ((0xf5e8001cbf8e83fb + (0xf622706de4fc6e3f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 1 => (0xf6405e996449c29f + ((0xf658b712357b7c38 + ((0xf687fc0834de9452 + ((0xf70ab958d203d46b + ((0xf739980a01e9d9d8 + ((0xf74906e90b631bc9 + ((0xf7bc4641f762680a + (0xf7e23b2be441558f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 2 => (0xf7e984f20e488d06 + ((0xf7ff5ef0b426eace + ((0xf81744af091905f2 + ((0xf8a01cbf7c872731 + ((0xf8a5fdcad1df10ad + ((0xf8e72b94331866ef + ((0xf970a60eccdd64e5 + (0xf97e7c5ac9d9db9a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 3 => (0xfa050bd177a368ef + ((0xfa1bbda6313e43b0 + ((0xfa30eaa9eeb0ae34 + ((0xfa3116fa84e9ec49 + ((0xfa67d53a68c462c4 + ((0xfabc07423068597e + ((0xfacaf0b569613395 + (0xfaffe9ff78b0cabc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 4 => (0xfb24b3f43bad450d + ((0xfb38e681c46b6c1f + ((0xfb3c0433586ea7c1 + ((0xfb828fdcdb6b75f9 + ((0xfb8927ac47eed9ef + ((0xfb8af082bc95cf33 + ((0xfbd8d319c0b5a5de + (0xfbf20b5e113e6232 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 5 => (0xfc0d2d5e4382b584 + ((0xfc23555f8c1a8c65 + ((0xfc2c0563e13a5962 + ((0xfc545aec96db1a27 + ((0xfca76e86fca33bde + ((0xfd00d95d753332b0 + ((0xfd02415ec0518660 + (0xfd11413a5d62acfe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 6 => (0xfd1444143c231f05 + ((0xfd4894c1de7e841b + ((0xfd4ac5ffa11419db + ((0xfd4feaefc5d5afee + ((0xfd94844fbac4e5b3 + ((0xfd9ad7473ecee4d4 + ((0xfda23cd263f0bae5 + (0xfdb016d6a3bc9508 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 21, 7 => (0xfe0ae7893a3a56b7 + ((0xfe23eace7fe43d6f + ((0xfe54ebc598ee42bf + ((0xfec4bfc31ced024e + ((0xfef2e110fda69aff + ((0xff072cad14e0a070 + ((0xff1b0b8d9bb9543e + (0xff3b8dcbb602c5ce <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 22, 0 => (0xff3d5b152856173f + ((0xff40844fd6f2899b + ((0xff4db3e8c154e581 + ((0xff700288afa8f7cf + ((0xff8dc7013d5d67a1 + ((0xffbf9d6e845250b9 + ((0xffc594b0ca243334 + (0xffdfd5d8f15d67cc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 22, 1 => 0xfffb8960a4bff429
  | _, _ => 0
private def keys6 (i : Nat) : Nat :=
  (keys6Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states7Packed : Nat → Nat → Nat
  | 0, 0 => (0x9aa24599113303f7 + ((0x6e166444cc079e6e + ((0x6e166444cc79aa24 + ((0x3f0cc15de6a891f1 + ((0x3307169aa246e111 + ((0x331c009aa24829b8 + ((0x79de6a86db859911 + ((0xa891b8599113b4cc + ((0x6891b859911331e6 + (0x9aa3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x891b8598fc330217 + ((0x735b859911331e6a + ((0x6e166330a679aa24 + ((0x33057031e6a93e24 + ((0x3306179aa246e111 + ((0x305e6a891b859911 + ((0x79aa24829b8444cc + ((0x46e166444cc2280c + ((0xa795b859911331e2 + (0x9aa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x9aa24829b8444cc7 + ((0x6e151444cc281e87 + ((0x599113302179aa24 + ((0x59911331e6a981b8 + ((0x384cc79aa39891b8 + ((0x19de6a891b8598e7 + ((0x79aa246e166444cc + ((0xa8920a6e11133071 + ((0xa891b459911331e6 + (0xa1e6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x891b8599394449a7 + ((0x6e166444b3269e6a + ((0x6e1664448a79aa24 + ((0x598fc331e6a98224 + ((0x4448a79aa4b891b8 + ((0x331e6a891b85e966 + ((0x69aa246e166444cf + ((0x9aa0a6e11133021 + ((0xa93e246e166331c0 + (0xa266 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x891b86b566444cc7 + ((0x891b859940331e6a + ((0x5993c444cc79aa4f + ((0x444cc0fde6a8920a + ((0x3300c79aa3989166 + ((0x229a246e1664f111 + ((0x70026a8920a6e111 + ((0xa891b86551139ccc + ((0xa93e246e166331e6 + (0x9de6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x9aa246e166444cc7 + ((0x891b859911331e72 + ((0x599113303f79aa37 + ((0x4b911331e6a891ad + ((0x3302179aa246e166 + ((0x331e6c9a9b859911 + ((0x79aa246e166444e6 + ((0xa89218829b8444cc + ((0x46e1b059911331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x891b8599113d8cc7 + ((0x891b859911331e6a + ((0x4e5113300c79aa58 + ((0x444e0331e246e166 + ((0x2cc0c79aa246e151 + ((0x331e246e166444cc + ((0x79aa246e1a4598fc + ((0xa891b8598e73309a + ((0x8599113300c029e6 + (0x891b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x93e246e1663308a7 + ((0x5991b444cc085e6a + ((0x6e1663307179a9b8 + ((0x330710fde7b9aa24 + ((0x444cc79aa246e166 + ((0x15de819aa246e166 + ((0x79aa39891b8444cc + ((0xa981b869166444cc + ((0xa891b8598cc1c5e6 + (0x9fe6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x891b859926444cc7 + ((0x891b8598cc2e1e6a + ((0x5991137ccc79aa4f + ((0x444f5331e6a891b8 + ((0x3304d79aa24829b8 + ((0xfde6a891b859911 + ((0x79aa5889166444cc + ((0x4755b8599113300c + ((0xa891b854511331a2 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x8920a6e111330267 + ((0x891b859911331e6a + ((0x6b5113305779aa5f + ((0x59911331e6a891b8 + ((0x3307179aa246e18b + ((0x85e709aa246e166 + ((0x79ee6a6e166444cc + ((0xa891b859946444cc + ((0xd6e166444cc085e6 + (0x9a9b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x6e166444cc0fc217 + ((0x891b85993c331e6a + ((0x6e166444cc79aa4f + ((0x444cc241e6a89220 + ((0x384cc79aa246e166 + ((0x85e6a8920a6e111 + ((0x79fe6a6e166444cc + ((0xb9aa246e1664448a + ((0x85d166444cc085e7 + (0x9a9b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x891b85d566444cc7 + ((0x89151444cc0fda6a + ((0x599112283f70026a + ((0x59911331e6a891b8 + ((0x390cc79aa2486db8 + ((0x41a6a891b859911 + ((0x70026a891b8598cc + ((0xa891b861566444cc + ((0xa891b857111331a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x9aa246e1664448a7 + ((0x891fe6e111331a7f + ((0x6e1113305770026a + ((0x49511229e6a96224 + ((0x2287d79aa246e166 + ((0x1e6a891b859911 + ((0x79aa246e166444cc + ((0xa93e246e1664e4cc + ((0x46e166444cc06de6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x93e246e166330b37 + ((0x891b859911331e6a + ((0x599113301079c66a + ((0x59911315e6a891b8 + ((0x444cc7a0e6a891b8 + ((0x331a6a891b867d51 + ((0x700224865b8598fc + ((0xa891b862166444cc + ((0x45d566444cc0fde6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x891e06e1663f0cc7 + ((0x6e18c598fc331e6a + ((0x6e1663300c69aa24 + ((0x444cc299c0093e24 + ((0x444cc79aa246e166 + ((0x135e6a952246e166 + ((0x79aa246e11133057 + ((0x4865b8599113f0cc + ((0x46e166444cc00de2 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x93e24755b8598cc7 + ((0x6e166444cc031e6a + ((0x599113300c789219 + ((0x444cc031e4f891b8 + ((0x3309a7a0e246e166 + ((0x21e6a8920a6e111 + ((0x7891b8599113300c + ((0xa8920a6e11139ccc + ((0xa891f16e111331a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x89e246e166444cc7 + ((0x6e166544cc1c5e6a + ((0x598fc330c179aa24 + ((0x3f0f4331e6a891b8 + ((0x444cc79aa246e166 + ((0x331e839aa206e166 + ((0x7a1e6a891b8598fc + ((0xa891b85451133021 + ((0xa829e56e111331a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x89166444cc2983f7 + ((0x829b8444cc2c1e6a + ((0x6e19a598cc69aa24 + ((0x59911331c009aa24 + ((0x444cc7a266a891b8 + ((0x1c5e6a891b867966 + ((0x79aa246e1663f0cc + ((0xa891b859940444cc + ((0x46e16633071031e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x891c76e166444cc7 + ((0x5991133057031e6a + ((0x6e166444cc7891b8 + ((0x59911331e779aa24 + ((0x3302169aa246e19a + ((0x85c009a9b8598fc + ((0x79a9b859951444cc + ((0xa891b85453b444cc + ((0xa891b859911331e6 + (0x9f66 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x891b8545113309f7 + ((0x779b859911331e6a + ((0x501113303f79aa24 + ((0x6e111331e6a89166 + ((0x3307669aa698920a + ((0x2298009aa246e166 + ((0x70026a891b8598fc + ((0x46e166444cc2800c + ((0x477db8598fc331e2 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x891b8599514448a7 + ((0x599113f0cc085e6a + ((0x444cc2985779a9b8 + ((0x444cc24de6a891b8 + ((0x840c79aa246e166 + ((0xfde6a6e166444cc + ((0x79de6a89166444cc + ((0xa891b8599113308a + ((0x3891b859911331e6 + (0x9aa6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x891b86c966444cc7 + ((0x6e184444cc299e6a + ((0x599113307679aa24 + ((0x444fc229e6a891b8 + ((0x598cc79aa246e166 + ((0x331e6a93e24865b8 + ((0x79aa246e18d59911 + ((0xa891b8599112280c + ((0xa93e246e166331e6 + (0xa0e6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x98224829b8444cc7 + ((0x6e16658911331e6a + ((0x6e166444a679aa24 + ((0x444cc2e1e6a8e624 + ((0x1c46c79aa246e166 + ((0x31e6a891b8598cc + ((0x7891bb6e166444cc + ((0xa891b869151444cc + ((0x4599113308a0fde6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x8920a6e1663f0cc7 + ((0x6e1664f911331e6a + ((0x6e166444cc79aa24 + ((0x444cc15de7a9aa24 + ((0x444cc79aa246e140 + ((0x1de6a891d66e166 + ((0x7891b8599113300c + ((0xa93e246e16633057 + ((0x46e1ad59911331e6 + (0xa0e2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x891b8598fc3d4cc7 + ((0x6e1664f111331e6a + ((0x6e1113305779aa24 + ((0x598cc1c5e779aa24 + ((0x3304879aa39891b8 + ((0x19de6a891b859911 + ((0x69aa246e16633071 + ((0x9aa246e166444b0 + ((0x46e140444cc281c0 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x9aa246e166444c56 + ((0x891b859911321800 + ((0x6e146444cc60026a + ((0x6e166445c009aa24 + ((0x841e79de6a8e624 + ((0x331e6a6e166444cc + ((0x79aa246e1663f0e1 + ((0xa93e246e166330a0 + ((0x46e18a54511331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x891b86b566330717 + ((0x6e1664e511331e6a + ((0x6bd66444cc79aa24 + ((0x444cc0fde779aa24 + ((0x330b379aa245993c + ((0x15de6a891b859911 + ((0x79aa246e1113308a + ((0xa891b8599113300a + ((0x46e166444cc1f1e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x891b859911330977 + ((0x6e166444cc085e6a + ((0x6e166444cc79aa39 + ((0x444cc031a6a8d624 + ((0x444cc7002246e166 + ((0x331e6a8f2246e166 + ((0x6a2a6a891b859911 + ((0x9aa2e891b8598cc + ((0x7891b859911331c0 + (0x9aa5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x8e6246e1664448a7 + ((0x871b859911331e6a + ((0x59911368cc79aa24 + ((0x59911331a6a891b8 + ((0x3303f70026a881b8 + ((0x331e6a891664e511 + ((0x79aa24755b859911 + ((0xa892046e166444cc + ((0x459911330b30fde6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x891b86d166444cc7 + ((0x891b85990d331a6a + ((0x599113302170026a + ((0x598cc1c5e6a6e1ad + ((0x3309979aa58891b8 + ((0x331a6a891b8598fc + ((0x7002247f9b859911 + ((0xa891b859911330a5 + ((0xe891b859911331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x891e06e151444cc7 + ((0x891db6e166331a6a + ((0x6e166444cc60026a + ((0x444cc259c009aa1b + ((0x444cc79aa246e166 + ((0x331e6a891b863151 + ((0x69aa247c5b869111 + ((0x89166444cc0fc0c + ((0xa8920a6e111331c0 + (0x9ee6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x891b84f111330577 + ((0x6e1ad59911229e6a + ((0x6e1113303f79aa24 + ((0x4450d331e6a8920a + ((0x444cc79aa246e166 + ((0x331e6a891d36e166 + ((0x79fe6a8920a6e111 + ((0xa891d5599113303f + ((0x476db859911331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x9aa246e166444cc7 + ((0x6e1663f0cc269e7e + ((0x598fc39ccc79aa24 + ((0x444cc191e6a891b8 + ((0x410cc79aa246e166 + ((0x1c5a779aa246e166 + ((0x70026a891b8544cc + ((0x46e19f599113300c + ((0x86e166444cc085e2 + (0x9aa5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x891b854511330c17 + ((0x6e139444cc15de6a + ((0x59911330b379aa24 + ((0x59911331e6a865b8 + ((0x444cc79aa246e19d + ((0x15de879aa246e151 + ((0x79aa246e111330b3 + ((0xa8aa246e166444cc + ((0x8891b859911229e6 + (0x9aa5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x9aa246e166444cc7 + ((0x7ddb859911331e79 + ((0x545113307179aa24 + ((0x33057031a6a891b8 + ((0x444cc7002246e111 + ((0x331a6a891b859929 + ((0x70026a93e246e166 + ((0x49aa246e166444cc + ((0x9891b8599112cde8 + (0x9aa3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x891b8444da330577 + ((0x755b8444cc15de6a + ((0x545113302169aa24 + ((0x59911331c009a9b8 + ((0x444cc79aa24751b8 + ((0x331e6a891b862566 + ((0x79aa24865b859911 + ((0x46e166444cc0840c + ((0xf891b859911331e2 + (0x9aa4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x9aa246e166444cc7 + ((0x6b566444cc299e83 + ((0x6e1663c4cc69aa24 + ((0x545112298009aa24 + ((0x3300870026a891b8 + ((0x331e6a891b859911 + ((0x6a1a6a891b859911 + ((0x9aa4f891663303f + ((0x46e166444cc235c0 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x982246e1663f0cc7 + ((0x6e166444f1331e6a + ((0x598cc2987179aa24 + ((0x59911331e6a891b8 + ((0x3303f79aa31891b8 + ((0xfde6a8921959911 + ((0x79aa4f89166444cc + ((0x39aa24599113303f + ((0xa891b858911331a8 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x891b859911330577 + ((0x891b867d66331e6a + ((0x545113305c79aa4f + ((0x3302106de6a891b8 + ((0x444cc79a9b859911 + ((0x15de6a891b861166 + ((0x69aa2a891b8444cc + ((0x9aa24829b83f0cc + ((0xf90e246e166331c0 + (0x9aa4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x8920a6e151444cc7 + ((0x891b859911331e6a + ((0x599113306279aa59 + ((0x6a166331a6a891b8 + ((0x4448a70026a93e24 + ((0x15da719aa246e166 + ((0x70026a93e246e0cc + ((0xa891b85991133034 + ((0x46e166444cc281e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x891b8545113d4cc7 + ((0x59911330570fde6a + ((0x444cc2982179aa24 + ((0x500cc1c5e6a6e166 + ((0x3303079aa246e166 + ((0x331e6a891b859911 + ((0x79aa24829b8444fc + ((0xa8920a6e1113300c + ((0x474db86b566445e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x891b865966444cc7 + ((0x865b8444cc15de6a + ((0x6a166444cc79aa24 + ((0x598cc1c5e6a93e24 + ((0x3305779de6a891b8 + ((0x229e6a93e246e111 + ((0x79aa246e166444a6 + ((0x39aa246e11133057 + ((0xf891b8598cc085e8 + (0x9aa4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x6e1a4599113300c7 + ((0x6e1664dd11331e24 + ((0x54511384cc79aa24 + ((0x3303f0d1e6a891b8 + ((0x2803f79aa2459911 + ((0x331e6a89166444cc + ((0x79aa246e166444d3 + ((0xa891bb6e166444cc + ((0x4829fe6e111331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x891b859911330657 + ((0x59940444cc085e6a + ((0x6e1a4598cc79a9b8 + ((0x3308a1c5e6a891db + ((0x3300779aa246e166 + ((0x85e6a891b859911 + ((0x79de6a6e166444cc + ((0xa891b85991133037 + ((0x46e16650111229e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x9aa24811b8444cc6 + ((0x71db859911229c00 + ((0x865b8598cc79aa24 + ((0x59911229e6a91624 + ((0x380cc79de6a891b8 + ((0x33166a891b859911 + ((0x700000891fe6e111 + ((0xb9aa246e1663f0cc + ((0x46e166444cc059e7 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x891b8598fc3303f7 + ((0x93e246e166331e6a + ((0x444cc2805779aa66 + ((0x444cc0b9e6a891b8 + ((0xfc3779aa246e166 + ((0x85e6a89166444cc + ((0x79a9b8599113308a + ((0xf9aa246e1663f0cc + ((0xa891b859911331e7 + (0xa166 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0x9aa246e16641ccc7 + ((0x892196e166445e7f + ((0x5993c3307179aa37 + ((0x444cc28de6a891b8 + ((0x3309a79aa246e166 + ((0x331e6a891b854511 + ((0x79de6a891b856511 + ((0xa891b85451139ccc + ((0x98920a6e111331e6 + (0x9aa3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0x9aa246e166444cc6 + ((0x891b869166331c00 + ((0x66d66444cc79aa4f + ((0x444cc129e6a891b8 + ((0x444ab69aa246e166 + ((0x331c009aa246e166 + ((0x79aa246e16648111 + ((0x4781b8599113300c + ((0x863166444cc031e2 + (0x891b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0x891b859911330ba7 + ((0x891b859911321e6a + ((0x444cc030057a1e6a + ((0x59911299e246e166 + ((0x444cc79aa24755b8 + ((0x1c5e6a8920a6e1ad + ((0x79aa246e1664e4cc + ((0xa891a45991139ccc + ((0x46e166330b31c5e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0x6e1a459940444cc7 + ((0x89166444cc0fda6a + ((0x4f1113302170026a + ((0x444cc0fde6a6e166 + ((0x1c40c69aa2459920 + ((0x31c00891b8598cc + ((0x7891b859911330c1 + ((0xa891b85991133044 + ((0x4729b859911331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0x891b85993c4448a7 + ((0x6e166444cc031e6a + ((0x891b8598cc6a1e24 + ((0x59911331c009aa43 + ((0x444cc79aa24749b8 + ((0x331e6a891b85453f + ((0x79aa246e17c59911 + ((0xa891b861d66444cc + ((0x4755b8598cc1c5e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x891b867d66444cc7 + ((0x5991133071031e6a + ((0x4e511330217891b8 + ((0x6e111331e6a6e166 + ((0x2cc2179aa588920a + ((0x1c5e6a6e166444cc + ((0x79aa2e891b8598cc + ((0x79aa246e166434cc + ((0x3891b859911331e8 + (0x9aa4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0x6e166444cc030067 + ((0x891b854511331e24 + ((0x755b85991179aa60 + ((0x4e511229e779aa24 + ((0x444cc69aa246e166 + ((0x318009aa246a166 + ((0x7001b85991133021 + ((0xa891b8599112cc8a + ((0xa891b8444cc15da6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0x891b8444cc15c4a7 + ((0x75db859911331e6a + ((0x6e166444cc79aa24 + ((0x444cc0fde6a891cb + ((0x1c46479aa2467d66 + ((0x331a6a891b8598cc + ((0x70026a891b861111 + ((0xa93e24781b8598cc + ((0x46e1664448a031a6 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0x755b859911330217 + ((0x6e166544fc331e6a + ((0x6e18c598cc79aa24 + ((0x444dd331e6a93e24 + ((0x444b079aa246e166 + ((0x331e6a8920a6e166 + ((0x79aa60891a459911 + ((0xa891b85991133021 + ((0x4755b859911229e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0x9aa246bd66444cc6 + ((0x89111330570fd800 + ((0x891b8598cc60026a + ((0x3f0cc031c009aa4b + ((0x39ccc79aa246e166 + ((0x2cde6a891e059911 + ((0x79aa246e1664d4cc + ((0xa891b85bd113300c + ((0xa891ad59911331e6 + (0xa0e6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0x891b8599113306b7 + ((0x916246e166331a6a + ((0x6e166330c170026a + ((0x6e166331e6a93e24 + ((0x444cc7a1e6a93e24 + ((0x85e6a92e246e166 + ((0x79aa24599113303f + ((0x4829b8599113300c + ((0x46e1664ed11331e2 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0x891b867d11330577 + ((0x865b8598cc1c5e6a + ((0x599113309f79aa24 + ((0x598cc1c5e6a891b8 + ((0x3307179aa4f891b8 + ((0x331e839aa246e166 + ((0x79aa45891b859911 + ((0xa891b8599113301c + ((0x8599113d4cc031e6 + (0x891b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0x891b85992c444cc7 + ((0x8de246e166445a6a + ((0x6e166444cc70026a + ((0x48d11331e829aa24 + ((0x3300c79aa246e166 + ((0x85a6a891b85991a + ((0x70026a93db8598cc + ((0xa99a246e166444cc + ((0xa7f9b859911331e6 + (0x8920 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0x9aa246e111330376 + ((0x6e166444d7331c00 + ((0x599113308479aa24 + ((0x444cc299e6a891b8 + ((0x444cc79aa24829b8 + ((0x331e6a8a6246e166 + ((0x79aa4f891b85994a + ((0xa891b859911298a0 + ((0xa93e246e166229a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0x891b8598cc1c4577 + ((0x59911384cc031e6a + ((0x59911330217891b8 + ((0x56511331e6a865b8 + ((0x330a679aa246e166 + ((0x85e6a891d559911 + ((0x79aa246e11133057 + ((0xa93db85991133021 + ((0xa891b858911331e6 + (0xa1e6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0x9a9b859911330217 + ((0x891b859904331a83 + ((0x6e166444ba70026a + ((0x59911331e6a96224 + ((0x444b379aa246e1a4 + ((0x331e6a891d56e166 + ((0x79ee6a891b854511 + ((0xa891b868d66444cc + ((0x46e151444cc0fde6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0x892196e1664448a7 + ((0x93e246e1662e1a6a + ((0x6e1664448a70026a + ((0x59911229e6a93e24 + ((0xfc376a0e6a891b8 + ((0xfdc009aa24444cc + ((0x79aa245991135ccc + ((0xa891b859911410cc + ((0xa891b854511331e6 + (0x9fe6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0x8a624599113303f7 + ((0x6e166330a01c5e6a + ((0x6e1663f0cc79aa24 + ((0x4e4cc269e6a8e624 + ((0x444cc79aa246e166 + ((0x2e1e6a8920a6e140 + ((0x79aa4f891b859911 + ((0xa6e166444cc15c21 + ((0xa891b859911331e6 + (0xa2e6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0x891a4599113303f7 + ((0x8920a6e166331e6a + ((0x829b8444cc79aa4f + ((0x59911229e779aa24 + ((0x444cc79aa31891b8 + ((0x281e6a891b85f566 + ((0x79de6a891b859911 + ((0xb9aa246e15c444cc + ((0x46e166444cc309e7 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0x891b859911228577 + ((0x6e1ad598fc331e6a + ((0x62966444cc79aa24 + ((0x598f5331e6a891b8 + ((0x3304579aa4f891b8 + ((0x12de6a891b859911 + ((0x79aa246e166444cc + ((0xa891b8598cc1c465 + ((0x46e123444cc15de6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0x6e166444cc280217 + ((0x721b859911331e6a + ((0x444cc2680c79aa24 + ((0x598f1331e246e166 + ((0x3300c79aa24829b8 + ((0x331e246e166444e7 + ((0x79aa246e1ab59911 + ((0xa891b850111384cc + ((0x46e19559911331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0x8920a6e1113308a7 + ((0x6e166444f8331e6a + ((0x599112808a79aa24 + ((0x444cc1fde6a891b8 + ((0x384cc79aa246e166 + ((0x331e6a93e246e166 + ((0x7a226a891b859911 + ((0xa891b859911330b2 + ((0x96e1a459911331e6 + (0x9aa1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0x891b8598fc398cc7 + ((0x6e166444cc139e6a + ((0x59911330c379aa24 + ((0x444cc15de6a891b8 + ((0x3300d79aa246e1a4 + ((0x331e6a891b859911 + ((0x79aa58891b8598fc + ((0xa892116e166444cc + ((0x85991134ccc085e6 + (0x9a9b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0x891e06e166444cc7 + ((0x795b859911331e6a + ((0x63166444cc79aa24 + ((0x4e911331e6a891b8 + ((0x444ab79aa246e166 + ((0x331e6a891e06e166 + ((0x79aa246e1a559911 + ((0xa891b85991133005 + ((0xa891b8598cc065a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0x8920a6e13c444cc7 + ((0x805b86b511331e6a + ((0x6e1513f0cc69aa24 + ((0x59911331c009aa24 + ((0x330716a026a891b8 + ((0xfdc009aa246e166 + ((0x69aa2478166444cc + ((0x9aa24829b8444b0 + ((0x463166444cc0fdc0 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 7 => (0x891b859911330c17 + ((0x6e166444f4331e6a + ((0x6e166444cc79aa24 + ((0x3305712de879aa24 + ((0x3301979aa246e111 + ((0x59e6a891b859911 + ((0x79a9b85991133021 + ((0x891b8599113300c + ((0x46e151444fc331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 0 => (0x93e43891b8598cc6 + ((0x6e166444cc1c5c00 + ((0x545113300c79aa24 + ((0x598cc269e6a891b8 + ((0x39ccc79aa4f891b8 + ((0x291e6a93e246e166 + ((0x79aa246e166444cc + ((0xa8920a6e139444cc + ((0x4829b8444cc2cde6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 1 => (0x891b8599112cca07 + ((0x6e166444cc009e6a + ((0x598cc1c43f69aa24 + ((0x444cc019c009aa24 + ((0x444cc79aa246e166 + ((0xfde6a891c26e166 + ((0x79aa2459911330c1 + ((0xa891b8444cc15c4e + ((0x3891b859911331e6 + (0x93e4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 2 => (0x9aa24599113303f7 + ((0x6e166444cc085a87 + ((0x6e1113300c60026a + ((0x444cc031c008920a + ((0x330577891b85bd66 + ((0x331e6a891e06e111 + ((0x79aa246e16652911 + ((0xa89166444cc1c43f + ((0x46e18c444cc15de6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 3 => (0x9aa246e1664448a6 + ((0x6e166444cc305c00 + ((0x755b8444cc79de24 + ((0x59911331e6a8920a + ((0x444cc79aa2477db8 + ((0x1c5e6a891d16e166 + ((0x79aa246e19f598cc + ((0xa891b868966444cc + ((0x4829fe6e111331a6 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 4 => (0x94e4f891b8598cc7 + ((0x6e18f59911331e6a + ((0x444cc0fc2169aa24 + ((0x3f0cc299c009a966 + ((0x444b869aa246e166 + ((0x3318009aa246e166 + ((0x70026a93e246e14a + ((0xa892186e166444cc + ((0xa891b83307115da6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 5 => (0x891b863111330a07 + ((0x6e166444cc275e6a + ((0x6e159444cc69aa24 + ((0x4448a0fd8009aa24 + ((0x444cc70026a89166 + ((0x15de6a891b85995f + ((0x79aa246e111330c1 + ((0x79aa196e166444cc + ((0x46e166444cc171e8 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 6 => (0x9aa246e111330577 + ((0x891b859935331a87 + ((0x598cc0841970026a + ((0x52911331e6a891b8 + ((0x3307179aa4f891b8 + ((0x85e6a891b8598dd + ((0x79a9b867d66444cc + ((0xa8920a6e166444cc + ((0x46e1113307115de6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 7 => (0x9824f891b8598cc7 + ((0x6e16633071085e6a + ((0x679663f0cc79aa24 + ((0x500fc331e6a891b8 + ((0x444cc79aa246e166 + ((0x331e6a891b859935 + ((0x79aa246e166444f5 + ((0xa891b867d664448a + ((0x9891b854511331e6 + (0x9aa3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 0 => (0x891c26e111330577 + ((0x6e166444cc099e6a + ((0x59927444cc79aa24 + ((0x444cc181e6a891b8 + ((0x15c2169aa246e166 + ((0x1adc009a9b8444cc + ((0x79aa246e16633071 + ((0x79aa246e1663f0cc + ((0xa93e24829b8331a7 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 1 => (0x891b859951444cc7 + ((0x6e166444fc331e7f + ((0x599113303f79ee24 + ((0x57d11331e6a8920a + ((0x3300c7a0e6a891b8 + ((0x15da7b891b859911 + ((0x70026a891b84448a + ((0x46e166444cc0fc0c + ((0x46e166444e1331e2 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 2 => (0x891b86b551444cc7 + ((0x8660a6e111331e6a + ((0x444f53303f79aa24 + ((0x6e111331e6a89166 + ((0x444cc79aa4f8920a + ((0x31e839aa24829b8 + ((0x79fe246e166444cc + ((0xa891b85991133014 + ((0xa8920a6e0f1331a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 3 => (0x891b859911330947 + ((0x891b865511331a6a + ((0x829b8444cc70026a + ((0x4448a085e869aa24 + ((0x3309879aa246e166 + ((0x331e6a891b859911 + ((0x79aa5c93e246e166 + ((0xa891b8598fc3308a + ((0x46e1663f0cc1d9e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 4 => (0x891b859911330047 + ((0x6b5a459911331e6a + ((0x444e13303f79aa24 + ((0x444f1331e6a89166 + ((0x444cc79aa24829b8 + ((0x21de6a891b85993d + ((0x79aa246e166444cc + ((0xa891b867d66384cc + ((0x46e166444f7331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 5 => (0x8920a6e111330577 + ((0x891b854511331e6a + ((0x6e166444cc79aa58 + ((0x444cc265e6f9aa24 + ((0x598cc59aa246e166 + ((0x1c5c0000243891b8 + ((0x79aa246e1a4598cc + ((0xa6e166444cc0841c + ((0x46e1113d4cc15de6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 6 => (0x93db8599113d4cc7 + ((0x891d36e166445a6a + ((0x6e166444cc70026a + ((0x4f0fc331e6a891c5 + ((0x428cc79aa246e166 + ((0x331a839aa246e166 + ((0x700243891b859911 + ((0xa8920a6e111330a0 + ((0x46e166444cc269e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 7 => (0x891b85991139ccc7 + ((0x93e246e166331e6a + ((0x6e166444cc69ee6a + ((0x598cc0fdc009a9e5 + ((0x3305779aa4f891b8 + ((0x2c1e6a891b8444e1 + ((0x79aa246e166444cc + ((0xa891b85991122884 + ((0x869166444cc085e6 + (0x9a9b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 0 => (0x9aa4f891b8598cc7 + ((0x6e1664e4fc331e7f + ((0x59911330c579aa24 + ((0x59911331e6a891b8 + ((0x330b379aa24789b8 + ((0x321e6a891b8598fc + ((0x79aa246e166444cc + ((0xa89166444cc2683f + ((0x46e1a459911229e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 1 => (0x891b8599113300e7 + ((0x5991139ccc0fde6a + ((0x709b8444cc69aa24 + ((0x3f0cc0318009aa24 + ((0x330817002246e166 + ((0x31a6a891b859911 + ((0x7002246e16f444cc + ((0x46e166545113300c + ((0x3891b859911331e2 + (0x9aa5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 2 => (0x9aa246e166444cc7 + ((0x891b859911331e78 + ((0x5993f444cc79aa69 + ((0x52911331a6a891b8 + ((0x444cc70026a891b8 + ((0x331e6a891b859938 + ((0x79aa246e17859911 + ((0xf9aa246e11133057 + ((0x4755b8598fc331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 3 => (0x93e246e1a8598cc7 + ((0x599113f0cc031e6a + ((0x6e166444cc7891b8 + ((0x598cc1c5e769aa24 + ((0x3307b79aa24781b8 + ((0x299e6a891b859911 + ((0x79aa246e166444c1 + ((0xa891b86316633071 + ((0x4865b859911331e6 + (0xa1e2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 4 => (0x982246e166444cc7 + ((0x6e151444cc299e6a + ((0x444cc2685779aa24 + ((0x39ccc15de6a891b8 + ((0x444cc79aa246e111 + ((0x331e6a891b85e966 + ((0x69ce6a891b859911 + ((0x9aa246e15f444cc + ((0x46e166468cc03180 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 5 => (0x891b859911330777 + ((0x891b8444cc171a6a + ((0x599113309570026a + ((0x444cc005e6a891b8 + ((0x444cc69aa246e166 + ((0x331c009aa24829b8 + ((0x79aa246e16f59911 + ((0xa891b8599112287f + ((0x46e166330c11c5e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 6 => (0x97a246e166444cc7 + ((0x6e166444cc149e6a + ((0x6e1663307179aa24 + ((0x444cc031e879aa24 + ((0x330217891b85991a + ((0xfde6a781b859911 + ((0x79aa6089166444cc + ((0xa8d2246e166444cc + ((0x863166444cc085e6 + (0x9a9b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 7 => (0x9aa246e166444cc7 + ((0x891b459911331a7c + ((0x54540444cc70026a + ((0x444cc099a6a891b8 + ((0x4448a70026a891b8 + ((0x305e6a891e06e166 + ((0x79de6a891b859911 + ((0xa891b8631664448a + ((0xf891b859951331e6 + (0x9aa4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 0 => (0x9aa246e151444cc7 + ((0x6e16633021065a77 + ((0x829113303f60026a + ((0x59911331c009aa24 + ((0x444cc79aa5c891b8 + ((0x331e6a8e6246e146 + ((0x79b26a891b859911 + ((0xa891d56e1663b4cc + ((0xa6e16633071085a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 1 => (0x892196e1663f0cc7 + ((0x891b859911331e6a + ((0x6e1663f0cc79d66a + ((0x598fc331e6a93e24 + ((0x444cc7a0e6a891b8 + ((0x85e6a8e2246e166 + ((0x79a9b859911330c1 + ((0x79a9b85991133021 + ((0xf891b8598cc031e8 + (0x9aa4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 2 => (0x6e166444cc084197 + ((0x6e16646d11331e6a + ((0x6e1662287169aa24 + ((0x59911331c009aa24 + ((0x3048a79aa56891b8 + ((0x15de6a891b859911 + ((0x79aa60891b8444cc + ((0x9891b8599113300c + ((0x85991133071085e3 + (0x9a9b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 3 => (0x8ea246e166444cc7 + ((0x829b867d11331e6a + ((0x6e1664448a79aa24 + ((0x5990a331a879aa24 + ((0x444cc70026a891b8 + ((0x229e246e1ad59951 + ((0x79aa246e151444cc + ((0xa891b85992f444cc + ((0x4805b859911331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 4 => (0x891b859911228717 + ((0x771b859911331e6a + ((0x444cf3300c79aa24 + ((0x3f0cc15de246e166 + ((0x428cc79aa246e166 + ((0x31e6a891b859911 + ((0x7891b86b566444cc + ((0xa891b8444cc15c52 + ((0x46e1664a911331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 5 => (0x9aa246e166444cc7 + ((0x6e1664448a085a7b + ((0x6e166444cc70026a + ((0x59911331e6a891bd + ((0x3303f79aa246e17f + ((0x331e6a891b859911 + ((0x79aa246e19c59911 + ((0xa891b859911394cc + ((0x4829b8598cc1c5e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 6 => (0x8921e6e166444cc7 + ((0x6e19f444e1331e6a + ((0x6e1113302179aa24 + ((0x59911331e6a8920a + ((0x444cc79aa24775b8 + ((0x331e6a8ce246e166 + ((0x79fe6a891b859911 + ((0xa891b8598fc330a0 + ((0x46e17459911331e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 7 => (0x891b859925444cc7 + ((0x6e1514f111331e6a + ((0x599113307d79aa24 + ((0x3d4cc1c5e6a891b8 + ((0x3300c79aa246e166 + ((0xfde58891b859911 + ((0x69ee6a89166444cc + ((0x9aa246e166444ba + ((0x46e166444cc109c0 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 0 => (0x891b859911330327 + ((0x6e19a59940331e6a + ((0x6e166444cc79aa24 + ((0x4dcfc331e709aa24 + ((0x3303f79aa246e166 + ((0x2cde7f9aa2459911 + ((0x79aa246e166444c1 + ((0xa891b8599113303c + ((0xa6e166444cc085e6 + (0x9aa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 1 => (0x891b8598e1330717 + ((0x6e1514e511331e6a + ((0x891b8598cc79aa24 + ((0x444cc2cde6a93e39 + ((0x444cc79aa246e151 + ((0x85e6a891b86a166 + ((0x79a9b8599113d4cc + ((0xa8920a6e1664448a + ((0x4599113303f0c9e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 2 => (0x891b8545113300c6 + ((0x781b8598e7331c00 + ((0x599113d48a79aa24 + ((0x6b566331e6a891b8 + ((0xfc3c79aa4f891b8 + ((0x331e6a89166444cc + ((0x79aa57891b854511 + ((0xa891b85991133024 + ((0xa891b8444cc15de6 + (0x9ee6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 3 => (0x891d56e151444cc7 + ((0x811b854511331e6a + ((0x6bd66444cc79aa24 + ((0x444a6269e6a891b8 + ((0x15c3f79aa246e166 + ((0x331e6a891b8444cc + ((0x79aa246e1663f0e0 + ((0xa6e166444e133021 + ((0xa891b8444cc15de6 + (0x9fe6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 4 => (0x8920a6e1a4444cc7 + ((0x6e166444e1229e6a + ((0x6e140444cc79aa24 + ((0x598cc1c5e6a96224 + ((0x598cc79aa24715b8 + ((0x1c5e6a9624f891b8 + ((0x79aa246e1663309a + ((0xa891b8598e733071 + ((0xa891b8598fc331a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 5 => (0x9aa246e16641ccc6 + ((0x891b85bd11331800 + ((0x59951444cc70026a + ((0x444cc149a6a891b8 + ((0x444cc70026a891b8 + ((0x269e6a891b867551 + ((0x79de6a891b859911 + ((0xa891b85991122887 + ((0x46e166444cc2ade6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 6 => (0x891b8599113f0cc7 + ((0x6e16650111331e6a + ((0x444cc2980c79aa58 + ((0x44507331e246e166 + ((0x3309e79aa246e166 + ((0x331e6a891b859911 + ((0x79aa246e1664d911 + ((0xa891b8599113300c + ((0xa93e246e151331a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 7 => (0x9aa24598fc3303f6 + ((0x6e166444cc0e9c00 + ((0x545113303f79aa24 + ((0x3309a085e6a89166 + ((0x444cc79a9b859911 + ((0x85e6a956246e166 + ((0x79a9b85991139ccc + ((0x7891b8599113300c + ((0x46e16657111331e2 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 0 => (0x891b859911378cc7 + ((0x891b85991a331a6a + ((0x6e166444cc70026a + ((0x54511331e6a891fe + ((0x444cc79aa24865b8 + ((0x331e6a93e246e151 + ((0x7a0e6a891b854511 + ((0xa891b8599112688a + ((0x4599113f0cc0fde6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 1 => (0x891b8444cc0fc377 + ((0x6e166444e7229e6a + ((0x5e1663307179aa24 + ((0x3303f031e6a891b8 + ((0x3f0cc79aa2459911 + ((0x31e6a891b867d66 + ((0x7891b859940444cc + ((0xa89166444cc0fc3a + ((0x46e1ad54511331a6 + (0x22 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 2 => (0x89211829b8444cc7 + ((0x891b859911331e6a + ((0x6e1663306c69ba6a + ((0x46911331c009aa24 + ((0x444cc79aa246e166 + ((0x331e6a8920a781b8 + ((0x79aa24829e56e111 + ((0x7891b8599113300c + ((0x4829b863111331e7 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 3 => (0x891b863166444a07 + ((0x892016e111331a6a + ((0x6e1663307170026a + ((0x4c511331e6a98224 + ((0x3305769aa246e166 + ((0x3318009aa246e0fc + ((0x70026a891b8598ed + ((0xa8e5b859911330b3 + ((0x46e166444cc2f1e6 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 4 => (0x93e246e166330107 + ((0x6e151444cc15de6a + ((0x599113306c79aa24 + ((0x4448a205e6a891b8 + ((0x444cc79aa246e166 + ((0x331e6a891b85994d + (0x9aa5d891b859911 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states7 (i : Nat) : Nat :=
  (states7Packed (i / 64) (i / 8 % 8) >>> (74 * (i % 8))) &&& (0xffffffffffffffff + (0x3ff <<< 64))
private def keys7Packed : Nat → Nat → Nat
  | 0, 0 => (0x7322f3ef291af + ((0x3a22acf9ed6e8e + ((0x7dc83fdab8d4d0 + ((0x8c387f5fcce6cd + ((0x8d6f6ae1e5f07c + ((0x8e4a14cce84bce + ((0x8e69bd22627c8d + (0x997bbd942f3bd2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xb84d586949e453 + ((0xc77bad308a8e54 + ((0x112dac92aea0908 + ((0x11bd1e18b6c95a6 + ((0x1342dcf4e6bd524 + ((0x164798eb94cc0d2 + ((0x17ec5e235536c57 + (0x18a539611ce0657 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x1cd667975a526e3 + ((0x2a5769b2382d26b + ((0x322d3f462d35f4f + ((0x371e5bfbfedd0a9 + ((0x38e8405b9a6201c + ((0x3ba56b1be32bc74 + ((0x3d113286334532e + (0x3f2e37119a24814 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x4e88d6e0befac44 + ((0x558c3faf803afb4 + ((0x56e467e63d6be70 + ((0x5a6b1cdc2299364 + ((0x68838db6f04a489 + ((0x68c8ea780881c12 + ((0x6f47f587a3f69bb + (0x732ab1f40b32ff6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x741eec9699a8cec + ((0x7863f453729a311 + ((0x81a4291dfbeaad0 + ((0x886cae347ea04e0 + ((0x9099c22a3d9476b + ((0x93ff1e27b42c8dc + ((0x952aab86a58ed0d + (0x99585f65028d610 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xa738e39ba8e9bbe + ((0xc13030acb596b7f + ((0xc56d3ecf196c123 + ((0xc8b064e0757eb96 + ((0xca8a74ebca61459 + ((0xcdcab9e487ae018 + ((0xd2c67c747c0e3b5 + (0xd50f73ad7e4777d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0xda1d75a8beac372 + ((0xde39d8fa5c21fe8 + ((0xdf2364c37a0682f + ((0xe1bbafabebe55fe + ((0xe626cd923b46b9f + ((0xec803306e83fff3 + ((0xec84647de930189 + (0xef7380d37023456 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0xf1946db9b2bed04 + ((0xf423c9dd53af06a + ((0xf58cdd2780eaaac + ((0x1004bd0636b1c1b3 + ((0x106b1e6f2f4ff7dc + ((0x109535004a4513a8 + ((0x113289cc680d7aef + (0x11a2997f0b628a30 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x12312900fe414e9b + ((0x1236f5af2f9b6231 + ((0x1255040b3c9f2e45 + ((0x12c545429834136e + ((0x12c5f4e3b12b935a + ((0x12f882b32dbe541f + ((0x13420ec42b587f3c + (0x1390c9b33bc4b587 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x139dcb1e7c16ceeb + ((0x1447d282155591c6 + ((0x14653e09f3f1cfeb + ((0x1488a6f6d8159180 + ((0x158dc0c72212cdc7 + ((0x15bfddc0106823eb + ((0x16108abcb5b5fdd3 + (0x162378c05015dd47 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x166bccf3cf0b3af2 + ((0x16a41d1c09b1c818 + ((0x16b089c557b194ff + ((0x16d8df8d68f75839 + ((0x174626f0f7794d78 + ((0x1809a96ca3bc036f + ((0x180b504a116b830c + (0x1849fc1a54abb8d3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x18871e4e7b2d0b7f + ((0x18a5aed6c3c0e9be + ((0x18b73f7dd00e9a13 + ((0x18f0855d2e11651b + ((0x1913b6f4f9daf15e + ((0x1917484efb1c39d9 + ((0x19a927347fed9f36 + (0x19fdebd91cff1579 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x1a551bf6a4bf6290 + ((0x1aa0c990b64a94ec + ((0x1b06ecd0301962e7 + ((0x1b0c093a57741577 + ((0x1b2828e55f270eb9 + ((0x1b2a3ca6dea8fda0 + ((0x1b8cb7459d78e8dc + (0x1bf2c6ab3f7611d1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x1bfcedd2898cec4c + ((0x1c25b31614dc8bc3 + ((0x1c5aec0c7c6a9c8b + ((0x1cb0aa829e85f698 + ((0x1d439e49a98c142c + ((0x1d5c3c17e13c84d0 + ((0x1d7edf9c77c741b2 + (0x1d9c037203293fb6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x1da70afd119349e7 + ((0x1e2d973619c75419 + ((0x1e41b5450859916a + ((0x1f879ef5fffa4492 + ((0x1fa973d4526b4c66 + ((0x1fe944243b82d659 + ((0x209fdfd5628ae782 + (0x20c56a9d565292af <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x20dc8fbd9130ffe9 + ((0x212f79378e2a965b + ((0x2185590289a7f41c + ((0x2195de1597859acc + ((0x227fe9331c662ee5 + ((0x22d5d9ee3a487fc7 + ((0x22d6bee3d1817cab + (0x2319fe7f0cec90a2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x233ce44af42fd4da + ((0x2379c48a184a81f1 + ((0x238180bb3a4799ae + ((0x23d87ee933d6e04c + ((0x23e92795a3bdc11b + ((0x23ea6da5f69fffbf + ((0x2423d18a50e758be + (0x242689d54401c229 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x249c841987f678c9 + ((0x251b015157bc738b + ((0x258dc18104c297d1 + ((0x25a76f4c15c36b80 + ((0x25bb2767a680048b + ((0x25ee1a54e42f2c0a + ((0x25fb03720c39de9b + (0x267db3b70fcedae3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x26d4ca0449412eaf + ((0x273d9273358d5421 + ((0x280a4a232539119a + ((0x28d1653e8610fa83 + ((0x29118684fb3a4297 + ((0x29e0d477b0a3fb30 + ((0x2a36b90b13f022f5 + (0x2a4b66d86dd048c2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x2aae7975ff33892d + ((0x2ae91224d2d44c58 + ((0x2b0fe895943612d2 + ((0x2b45a6063511a182 + ((0x2b4fc97611db45d2 + ((0x2b5cf90efc3da1b8 + ((0x2bcb2659c527e9d8 + (0x2bf51a2d3cfc8f8a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x2c2c4701b1a75a51 + ((0x2c552a427c88a549 + ((0x2caaee368a518791 + ((0x2cb7582b2f816ca6 + ((0x2ce4c3a4a8285422 + ((0x2d1f2f46ad3545d1 + ((0x2d8e0b08703c288e + (0x2dffff403a55918b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x2e6ec6703c3e097c + ((0x2e7d6502478c57b4 + ((0x2e936d339329a884 + ((0x2ea09ccc7d8c046a + ((0x2ec9fa30f4031708 + ((0x2f1be617e8132a49 + ((0x2f30362ea92bb343 + (0x2f305f0efd5e1b79 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x2f7912ad769a3ce9 + ((0x3023130a4b3443e6 + ((0x30a32d3af7c24d49 + ((0x30abb9dc04ab9dbb + ((0x3104d906e87692af + ((0x3115c851611adbbb + ((0x323387625621745e + (0x32a2f02bf8385cc5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x32cb8efedccd645f + ((0x32f1ecafc9c34546 + ((0x33059d1e0856bd5c + ((0x331e52b29691219a + ((0x33323b9d64121560 + ((0x34d1da74413d8940 + ((0x34d8136c9b65d4ce + (0x34df4a3e000ad511 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x34e24c6f192eec4a + ((0x3518e148dec203a2 + ((0x352d9963af905499 + ((0x35f716d5cea758e5 + ((0x35fe73a866b17162 + ((0x363f87c7ccec44b0 + ((0x3647e8b1ed0f55af + (0x37abe699262bb751 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x37d145dee46a28c0 + ((0x38435f170f31327a + ((0x38acc0fbe7e9b9a5 + ((0x3925d8681d011a51 + ((0x392663b0a1007009 + ((0x39632e1d78742654 + ((0x3965a7532b006a85 + (0x39af6791d3c3ab28 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x39c71fdf78541528 + ((0x3a017b7272892466 + ((0x3a0b702259e7cf46 + ((0x3a2dc66c66be37d9 + ((0x3a71b1ff5e9d27d6 + ((0x3ab15a48fa936b8d + ((0x3b067d3371eaf08d + (0x3b0f11ea2060ce51 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x3c344f62e51c317f + ((0x3c5e26c36700d224 + ((0x3cb32805985d9bec + ((0x3cb67971dd69ccf4 + ((0x3cc843e936a68f16 + ((0x3ce77d2506aeddf1 + ((0x3dcdcedd4ccc3227 + (0x3ea3258ff2ec0937 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x3ea9994d68043145 + ((0x3ed68d5836deca6d + ((0x3f094dbb922dac7c + ((0x3f09c2f1e9a1f343 + ((0x3f166095fa85589d + ((0x3f5153ea66413b73 + ((0x3f57e2c7e43bed8b + (0x3f869722e6995c0d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x3fd2a380fed30586 + ((0x4015b8388cbe02d8 + ((0x402e2fcd10ad8e67 + ((0x4068cea5b47ba824 + ((0x40bad73e05e5254a + ((0x40c28a22606b5367 + ((0x40e908f3a76df0e6 + (0x4111729ace1a94d9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x41128f2ef930be52 + ((0x412e4ff5e6d16e82 + ((0x4149be89c001c35f + ((0x4161f144de136937 + ((0x41991b680164c884 + ((0x41bcbc2e27494f79 + ((0x41cb5e956566012b + (0x42161c79242f0185 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x423c3089691946a1 + ((0x4279a25711b0ed88 + ((0x42c20bace2d2188c + ((0x43595bf60e0c658a + ((0x445c47e7863dd63a + ((0x445fe825b782e109 + ((0x4466390dee3d6faa + (0x4471f3b3681fd134 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x448a60ea2b449f7b + ((0x449cf05f9d6107c1 + ((0x44f3c610527c5587 + ((0x45341f7d89dafefc + ((0x45deb217901b70a1 + ((0x4615fac94a7e3dc3 + ((0x46694e084b312b99 + (0x46cfde934cd52163 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x46ed04ed21e50e19 + ((0x4724cab2fce06765 + ((0x4743eaf1a14e4f81 + ((0x47514fa368bdfb73 + ((0x4755f1d7de3d742a + ((0x4795013fe8f46ad5 + ((0x48198365dbb168c5 + (0x491b511d4dd88084 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x493160743402cf57 + ((0x49423e7c34a17e98 + ((0x49599e86cbcca075 + ((0x49d9c8b267c10ff3 + ((0x49dc0f54cfadaf48 + ((0x4a50fa6b43424da1 + ((0x4a7fbfa8f1d90c5b + (0x4b8d40445665308d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x4c2c9cfc1c84ef7b + ((0x4c74a32af0987e72 + ((0x4c7d0ab6e2d7b702 + ((0x4c94e9604e968166 + ((0x4d1d896192ca5b74 + ((0x4d3ebe5dc9135292 + ((0x4d498148f28c702b + (0x4d949e28c490b053 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x4da5233bd26e5703 + ((0x4e5ee6f2c998cc3e + ((0x4ea59af3a96b3889 + ((0x4ec87d40e3db1623 + ((0x4ee51f1475313bfe + ((0x4f4ddabcfc5ce2e6 + ((0x4f65df8ecb3e81d8 + (0x518d7ab372c2a27f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x519619d9f79515c5 + ((0x51e93eb12ab99b3b + ((0x520cd00c0eb3ccce + ((0x52237fdbd8ebb08d + ((0x5253a381510f86c9 + ((0x52a9834c4c8ce48a + ((0x52ba085f5a6a8b3a + (0x52bf49497d67ffb8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x534cd79970761058 + ((0x5403cf01b109ac46 + ((0x546e6388ff71ea9c + ((0x54df07aee689134c + ((0x551f4e652db0e07b + ((0x553cd2a66608abc4 + ((0x5567c53e0f012031 + (0x5577cca08ac63f1c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x56371330c46ad8ca + ((0x56c086376ae7c5de + ((0x56fcef0bd116c413 + ((0x572c8e47644e3f35 + ((0x575d66a3bcf2ec5f + ((0x577449abcd9990a0 + ((0x57cd3f0cc0a1015c + (0x57da6b800010a60f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x584dd0a100cc60b5 + ((0x5861bcbcf872448f + ((0x5873dff9a70d460d + ((0x588034881af366d7 + ((0x58903042a9c50c64 + ((0x58ab68fb904f82e3 + ((0x593b025dbbef31bc + (0x5947df3627b29b34 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x59871428377d356f + ((0x5a620d9e536a9591 + ((0x5a703204e59ca1e7 + ((0x5a8f7b3933f299d6 + ((0x5ab7ed694ee7f352 + ((0x5abf5283a810a52e + ((0x5ac8727c5cc59a02 + (0x5ae402425864f0d8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x5b593720f7c68bcb + ((0x5c6a68af5da717b1 + ((0x5cceb24f60119abf + ((0x5ce22430489d3593 + ((0x5cef50a3880cda46 + ((0x5d04a50c2bc4f283 + ((0x5d250d779c0397f2 + (0x5d47130e3ef0b82f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x5d9d48f258e2630d + ((0x5ee74475b34ce016 + ((0x5fd10da5012e2d59 + ((0x60133c1e7ef5b0ca + ((0x60e11f9a7c264577 + ((0x60f68b26cc4c1315 + ((0x612f81792523acaa + (0x6132b6ffb4503f37 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x61f41907166fa95d + ((0x620c7d91f1578f4b + ((0x62126164adcfafb1 + ((0x6341fdb0cd4f7236 + ((0x6350afdf9b4c29a2 + ((0x635ec061929f0f39 + ((0x643323a5a529da61 + (0x64a1882eb88c9b73 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x64df12d963ccf168 + ((0x64e5a5dd5c74fc8f + ((0x64fdbac08a67e90e + ((0x65cafcef7b20ee3c + ((0x6644669cad1fe0e1 + ((0x667a4c0c174f2a09 + ((0x667cef52387db9e5 + (0x6691d2f23aa86a59 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0x66c8dee014c41b7d + ((0x66fb69edcc46f61f + ((0x679e125eed7b8bde + ((0x67fe8233bb379ffd + ((0x6808749184fe7c2c + ((0x6810ebcfe53a652b + ((0x685f4a423a19c9f2 + (0x68b4657c7ac7afbe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0x68c5be981852892b + ((0x68f3b81a5d9f0c78 + ((0x6939402c50955e5d + ((0x6959661bc1cad45a + ((0x69ca660acce6f44b + ((0x69f9c40e76e4e63f + ((0x6a383eed9ad5d5bf + (0x6abecb26a309dff1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0x6b8d269103591e21 + ((0x6c08873bb1a9f11d + ((0x6c41510245fb1fb5 + ((0x6c829b659e15b813 + ((0x6c846e8624746c01 + ((0x6c86ac888142aca2 + ((0x6c9214a1a95ae058 + (0x6cf6e3156d56b012 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0x6cf6fa4db886fbb6 + ((0x6ddaa3bba04ebd62 + ((0x6e05224c85d5051d + ((0x6f0ea931fee11a76 + ((0x6f3baa87ec235530 + ((0x7012b4abc38a2586 + ((0x701511e970f369d6 + (0x7047e36e968fd03b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0x705094d686d8643e + ((0x707ba1967fe28b97 + ((0x70a8ed0fde8817f4 + ((0x70b2966ce2985052 + ((0x70d012332a04e6e3 + ((0x712ecbc42c64811d + ((0x71309b665b3e53a2 + (0x71d6850074fac3af <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x7278932e8619e7d0 + ((0x727f4e456d71b7e2 + ((0x72edbc76199c25e1 + ((0x73261d4c609bfefd + ((0x735df30305b02951 + ((0x7396a3b0dcd41d15 + ((0x73dae05d2f36c17b + (0x73ec90cd5fd67aa6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0x74b681a29eba71a5 + ((0x75019e0bdf328a30 + ((0x75054692c354851b + ((0x75392f001a9f8502 + ((0x75a15274395e7abf + ((0x75a2ba75847cce6f + ((0x75a9658d06b38872 + (0x75e90dd8a2a9cc2a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0x767cb55c4c221759 + ((0x768e35acfe4cfcd0 + ((0x771f778345a17d91 + ((0x778d78520e161c07 + ((0x77b9509398948738 + ((0x77bb84a45fe49c4d + ((0x77d2bfe700ae566c + (0x77ee2cff85802d90 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0x783d94ee0d543cee + ((0x78541a5d4565b1a6 + ((0x78594c2008e2609e + ((0x78c5000f3e5b7b0d + ((0x78ee322f75b578f2 + ((0x7934686b4e73a096 + ((0x7958c66f2d752c62 + (0x7a8907780e579c0f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0x7ac6e4974d0146d7 + ((0x7afdf2fc2aa60061 + ((0x7b038727050678c1 + ((0x7b58098a3cea0a98 + ((0x7b711c6e4c6a2a4c + ((0x7bd4993cd0297e30 + ((0x7c05df0220551940 + (0x7c7c6b389c0cdeaf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0x7c9f2d38491d5d2c + ((0x7d99619efd0ee64a + ((0x7dad35a52962a633 + ((0x7e16228fe5bb0c44 + ((0x7e472ae48654db73 + ((0x7e6dab92b5716099 + ((0x7f5cc2ef660ff037 + (0x7f6badeff07df699 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0x7f9be26f10712acf + ((0x7fc3ef73d7ccdace + ((0x7fe36e5adbc15cd1 + ((0x8019cf3ed34a388f + ((0x802a5451e127df3f + ((0x80dd055c7e5d48fc + ((0x8167239598d5e22d + (0x8173805fa2717822 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0x8193fc7a0e672f4d + ((0x82826a281b862cb8 + ((0x82e5f60465dd896f + ((0x8331ef53d84037cd + ((0x833222f99ce9b44a + ((0x833d3b6eea554f1c + ((0x835a6a0a31853819 + (0x8368d39fe91176aa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0x83cbb7b85757687c + ((0x844ff8a817d6dc9b + ((0x84acd6fb5d931620 + ((0x84ca1eb2bad423a7 + ((0x84d5d45416669539 + ((0x8509f13d6689a799 + ((0x850bb2fb37e522af + (0x8588adf8eb58ae3d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0x85d208af7f2f9894 + ((0x85f4620e01b6b22c + ((0x862aff617026540d + ((0x86302a05a62020ea + ((0x866e4c13c63f7ac5 + ((0x867c15afb7cc6f61 + ((0x8680df2c6ba3b1ce + (0x8684716e1fe0be5b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0x8691643f7981587e + ((0x869a268c8334e832 + ((0x871a6ca5e0f57617 + ((0x87687c4732af4802 + ((0x876cae6efcb89b57 + ((0x879ea7d78cc74ecc + ((0x882bf761b6ae435d + (0x884a970b4b6a65d3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0x887671eb7129b32e + ((0x88a65ccc7fc8236a + ((0x88cc51b66ca710ef + ((0x88dcd6c97a84b79f + ((0x88e09cdbdf539cb3 + ((0x8964ddcb9fd310d2 + ((0x89ddca4a04834ae4 + (0x89e87384201b2e50 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0x89eab9779e62c970 + ((0x8a5f9c960eca2e4b + ((0x8ad16ca8fbc2889a + ((0x8b3582933a748859 + ((0x8b3d832ec713bdb0 + ((0x8bea008a0116861c + ((0x8c39189d178911d3 + (0x8c3f324234f4ece9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0x8c7d616abaab7c39 + ((0x8cf743e8cbe870e4 + ((0x8d4cc9dfe012f0af + ((0x8d5b336981021129 + ((0x8d68d73427773548 + ((0x8d8e5e285d23efb7 + ((0x8e0bc9fd6e01aebe + (0x8e1824ce8757f02f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0x8e848b27188c70f4 + ((0x8ea175b2a56f44dd + ((0x8ee45c76b0517ecc + ((0x8f0e01590849f8cf + ((0x8f8bc3fc2d6a8fec + ((0x8fe7f93aedf999cb + ((0x90227a08679beb49 + (0x90553e9462977acc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0x90c6ac83a723a78a + ((0x90f09cafde5d1c72 + ((0x912e245026a39399 + ((0x914be47132115bcc + ((0x9184fa00dbbee15f + ((0x918690bb1a644bc9 + ((0x91d5224d62ba7fa5 + (0x91e7f3ea39d01cd0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0x92d08ac52b1607a3 + ((0x92f192ea2aa96e40 + ((0x93121f0da82706ab + ((0x936133bb624fd1fd + ((0x938ee307678f32d9 + ((0x93a069e8792a19f5 + ((0x940817a30794046f + (0x943ab53975606fad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0x943c3287844f9809 + ((0x944334518eb8b44e + ((0x94726b81882f881f + ((0x948bcb87bd068b01 + ((0x94aafa42286816f8 + ((0x95432478e196d7d9 + ((0x95960585c81337ea + (0x95f0e60fd2d7f3fe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0x96478413d5be91f6 + ((0x968ad0ebf73784d0 + ((0x96ce104cddf29c28 + ((0x96f2f345a4b0b5ed + ((0x974c2b868a52fd16 + ((0x97b024aa08ce1bcb + ((0x9850962880e3dbec + (0x99f90e0efb28e6b9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0x9a5b6105999be2b7 + ((0x9ad08b1de8231de8 + ((0x9af0509c77996d78 + ((0x9b377a3e57aab90a + ((0x9b4aefae270c1167 + ((0x9b5c69375dbac62d + ((0x9b8a686ea7e934c4 + (0x9be2f57065eed05f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 7 => (0x9c21f9d1fe72e1bd + ((0x9c78f7fff802285b + ((0x9c8ae6bcbacb47ce + ((0x9d0b487b7850dcca + ((0x9d3cb1cc7c77496b + ((0x9d8dc9325f9f9cee + ((0x9e274dca80d7a19d + (0x9e33f459f8e7d02a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 0 => (0x9e35c371671ab969 + ((0x9e8e936ba85a7419 + ((0x9ec38dbc24877f03 + ((0x9ec8a5498c7c1446 + ((0x9f1f7afa4197620c + ((0x9f374d9d2b9af512 + ((0x9f43fb2f2d63037b + (0x9fb431bc197706eb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 1 => (0x9ff5c604968805f3 + ((0xa0404016064c2c3d + ((0xa05fd4d1af08459e + ((0xa0c5c6c8d9a32ddc + ((0xa11ef744235c7e91 + ((0xa136def5866f15f4 + ((0xa1668392190ff74d + (0xa179672ee8691c1b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 2 => (0xa19fcbe042c77c05 + ((0xa1b1ff9bbf658aa6 + ((0xa1f8f92e9843ac09 + ((0xa2279f93ca75d7bb + ((0xa36ad3546015d4f5 + ((0xa37eb56a3b99e323 + ((0xa3a3788f3056a850 + (0xa3f15f8d6849df27 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 3 => (0xa3fd7225c068e9c7 + ((0xa4247c2de7ade479 + ((0xa493d3a7211b1a88 + ((0xa49593440127d799 + ((0xa4ed1d68c9b7e6bf + ((0xa4fdc44494d3700c + ((0xa5b099cbf1def0bf + (0xa60509df1b45327c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 4 => (0xa67b23aac62ca615 + ((0xa687a6f3878571ad + ((0xa6c6e4bf4761bedd + ((0xa6e725df3bcefc83 + ((0xa71b20f954d85ef4 + ((0xa7a6277c98bd636b + ((0xa7e9e80a8ce704a0 + (0xa86e3eeeb1635466 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 5 => (0xa87ef373f7e474de + ((0xa8967758b19a479a + ((0xa8cc6044d853dcbc + ((0xa912574948651dfe + ((0xa93384705800feb1 + ((0xa945491288ca24bc + ((0xa95d1faefd7c6f79 + (0xa9a3586ddbffbe40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 6 => (0xa9ae35fd45228acd + ((0xaa28a5d589dedf85 + ((0xaa8c15e6104b89f0 + ((0xaae9cb3a1a0bc61d + ((0xab4a31254d150349 + ((0xab64d4322d2ce94b + ((0xab6c0815a0f8ac6e + (0xabb1e2ac32b1b718 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 7 => (0xabc1cec3e6b0224a + ((0xabddf7853c2eb49e + ((0xad1aae50e254bc7c + ((0xad5a8a5b480e968c + ((0xad6c49930b2d4237 + ((0xad82c585dd5a3459 + ((0xadb046bc2e30486c + (0xae3cf0dae35ffd05 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 0 => (0xae424684adb3c190 + ((0xae5b4b61c13cefd6 + ((0xae8bdb931744198a + ((0xaeb09dfacfc66cb0 + ((0xaed54edc49bccda5 + ((0xaf245e4e57d6e568 + ((0xaf69d10c610dc98b + (0xaf937a27fe1c2cb6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 1 => (0xb00a3415ca3beccb + ((0xb034be3402ccb760 + ((0xb080ed3928f4e0a5 + ((0xb0af1f534450885b + ((0xb0c457962e6c6639 + ((0xb120c1664ac02cc6 + ((0xb17046c9ed0f7d40 + (0xb203a7343c9f6e63 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 2 => (0xb20cf9e48d0cb948 + ((0xb2813e1a83ed31a7 + ((0xb297aaa965566890 + ((0xb2d71de57f6a8f68 + ((0xb2e7a2f88d483618 + ((0xb30e2342c1c045bd + ((0xb3a284b356d1d5af + (0xb3e81ab06445179e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 3 => (0xb440a26897aaba34 + ((0xb4842a296c03d8a2 + ((0xb4905a79b736c1fb + ((0xb49079fcd58b8cfe + ((0xb4a8116b7ed280aa + ((0xb4bd2d7d1545daff + ((0xb4ed91f1ac10e07f + (0xb5f2f41ccefe6075 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 4 => (0xb623058220e60159 + ((0xb63fc443fc4dcfae + ((0xb7188c57c49ba29a + ((0xb72bbe6de5937a50 + ((0xb796e116c1057cfe + ((0xb80bb757c08b0830 + ((0xb872d80d29186a56 + (0xb87b4aa82ffaf701 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 5 => (0xb88f57562b4fef6d + ((0xb8aea8aac9344c44 + ((0xb953cb241a5107fd + ((0xb95b5054ca106d59 + ((0xb966e3e0badc9241 + ((0xb9edad5d4168d03e + ((0xba5364993fe8e3a8 + (0xbaa614c667b17758 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 6 => (0xbaaade431b88b9c5 + ((0xbacbaf04d66a9773 + ((0xbc2cb66427ce4ced + ((0xbc7868321a96bb93 + ((0xbca3c9edd8851e19 + ((0xbcaa879e3c2af4f3 + ((0xbd1ceb3cbaea8524 + (0xbd3d6976618c4fd0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 7 => (0xbd943f2716a79d96 + ((0xbe5ed88f9444e6e6 + ((0xbee40a188927e314 + ((0xbf0ac7c352e7fded + ((0xbf26f674c6f6b162 + ((0xbfd881949ce29476 + ((0xbfe48a8905a976bc + (0xc054bd4ad9c2497d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 0 => (0xc0a8a43c2798c66a + ((0xc161025bae5ddc57 + ((0xc161dec1943d6787 + ((0xc1676dca792e2602 + ((0xc1d138e89a71dfc7 + ((0xc1d3f7f9bf047141 + ((0xc2524e99e9888407 + (0xc2a02fd4dac5a89e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 1 => (0xc2a1e41a67b00300 + ((0xc2a9244a9ea3d1cd + ((0xc3bb2d8355903a63 + ((0xc416005b193e84e5 + ((0xc426aec70c2666de + ((0xc4c3d5d2fca9938d + ((0xc4e54e4dcea83d7e + (0xc4efe7d79b3ce19f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 2 => (0xc4f15f331006c434 + ((0xc60326497a37c26d + ((0xc60507180692ba87 + ((0xc61aeba96dcd9ef5 + ((0xc63d0b5769511b26 + ((0xc65c8108c47970b0 + ((0xc6771a64a4a84afc + (0xc6b0dad3a215f364 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 3 => (0xc6d1767bebf7bb4a + ((0xc759a4189a8ce797 + ((0xc7a23933d180c5ec + ((0xc8ccb529e4781a32 + ((0xc936c402f87f624e + ((0xc953414d36475e5d + ((0xc9534162ecac2464 + (0xc9c1dd5347e08b82 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 4 => (0xca3692f0bbc05dd4 + ((0xca52aa11236c70ee + ((0xca60b8b6ebe392cf + ((0xcab78e67a0fee095 + ((0xcb50854dc6ee43ed + ((0xcb6622e8e91f84eb + ((0xcbcfbaaf8a34ba83 + (0xcbf019ca793e2e97 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 5 => (0xcc3c0ec710b66653 + ((0xcc3f8ead0e337a12 + ((0xcd74575f1a329c42 + ((0xcdc7566865dd40e8 + ((0xce083e54d32c6840 + ((0xce36e4ba055e93f2 + ((0xce98e7490a663299 + (0xcea72ae80d2c69f9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 6 => (0xcec626b773d38eba + ((0xced6e0a57aaea449 + ((0xcf1017d2c984d00a + ((0xcf33bd87fa8c9149 + ((0xcf33c5177cd19371 + ((0xcf4b781443bc920b + ((0xcf932fd6c5c61283 + (0xcfba515085059da3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 11, 7 => (0xd0112d7f8694d2a6 + ((0xd02dbb4c77298971 + ((0xd0c60e8d2fac0af7 + ((0xd0f781a0f370aba8 + ((0xd17f37a17dd4f292 + ((0xd1d5ec7a5b862b65 + ((0xd205c3da8608fcc4 + (0xd27fcf473480be2b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 0 => (0xd2d5553e48ab3df6 + ((0xd2e54f12a23be834 + ((0xd31d23785b289c77 + ((0xd331f1a9ea561689 + ((0xd358e8238f850123 + ((0xd3bc664b159312de + ((0xd3d65b51ef02cc23 + (0xd43730b1ce1f12e2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 1 => (0xd49e454704e80a83 + ((0xd49fffd0782d3bcb + ((0xd4f4251200656844 + ((0xd504aa250e430ef4 + ((0xd504e34ad5d6a4ce + ((0xd50e3ad5a585e338 + ((0xd57727c061de4949 + (0xd583be742c05171d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 2 => (0xd628f2d0238a4ae6 + ((0xd655fb9a2e27eeef + ((0xd682a33bcf227203 + ((0xd6c4c6ac1f4e4f5e + ((0xd759ad5fa6894259 + ((0xd759e2314617a0d3 + ((0xd762a09985051472 + (0xd77ad46f4f6d7594 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 3 => (0xd7a25e17da8e6a49 + ((0xd7bb12eb40f3c6e5 + ((0xd7c29a4a62e1a86a + ((0xd7c4654a1e695041 + ((0xd82eba76372d77c3 + ((0xd859162393ae54ea + ((0xd892842b0d7dc7c1 + (0xd9b824ad64a75e55 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 4 => (0xd9c646f95070d4b5 + ((0xd9caaf8cab7abd83 + ((0xda7d4981459f5fdb + ((0xdaac5e82ac4ac849 + ((0xdb0809079fb7b2f3 + ((0xdb32a9a32eb1d0b5 + ((0xdbfa2fe60505e748 + (0xdc5d4dc23abf9161 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 5 => (0xdcd39cbc69552270 + ((0xdce9b329677beb42 + ((0xdd3737bca902dbcc + ((0xdd68de55caa4f0b8 + ((0xdd7f8bf027f83977 + ((0xdd83a6e08f868bec + ((0xddc6263a01448b60 + (0xddf1392bafb234aa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 6 => (0xde473992409d7bbd + ((0xde52b209dc9a88da + ((0xde9b462be84f0b77 + ((0xdeb07ac417e2db87 + ((0xdf0f2a9a5b3e74ad + ((0xdf1d6868fca901f4 + ((0xdf39f2693be55e00 + (0xdf5dbb16ad98b758 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 12, 7 => (0xdfd455acaf5db4db + ((0xdfe3ec6402342ffe + ((0xdff07557b710ae1d + ((0xe007f69bec13bc95 + ((0xe1d458696ad963b1 + ((0xe1e881dff15156a7 + ((0xe1fc8dae5385df5a + (0xe21fcb50e70d847c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 0 => (0xe238648e877c145e + ((0xe2c3065af8a9ed41 + ((0xe3088fb11359458b + ((0xe3c9ef98997bcfa2 + ((0xe4324d8c84a5362b + ((0xe43d545694ea41a1 + ((0xe4494514dc85062e + (0xe4584919480bade9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 1 => (0xe488d84a4b58f69f + ((0xe4cc868d95fb50c2 + ((0xe4fd2192eadd951f + ((0xe53cbd1a820f5432 + ((0xe5463aa8c107f6d4 + ((0xe66f0689846d35d4 + ((0xe6a3bba3490f0d0a + (0xe74d49b20f784895 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 2 => (0xe781848d00dbf950 + ((0xe7d260e552c543af + ((0xe8ba7913857094f5 + ((0xe8cd2a9c948a5162 + ((0xe95e2a3864813a65 + ((0xe96e30ab165e3593 + ((0xe9e8cafbf064ded5 + (0xe9f6ebfcf3ac656f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 3 => (0xea1c5f0589b367cf + ((0xea22ede307ae19e7 + ((0xea6bcccbd4aac2ec + ((0xea6eb0f19960cc70 + ((0xeaa2db30b24f7c76 + ((0xeab036c8d720e193 + ((0xeaefe837e3b26fde + (0xec40b7a9870044f3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 4 => (0xecaafc03ed892717 + ((0xed3b5ac1e4b5ceff + ((0xedb518a8cbdd312a + ((0xeeb1e77a3687d529 + ((0xef6ed962d0b1e45e + ((0xefc29a8c7045d80c + ((0xf019703d256125d2 + (0xf02545815427411c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 5 => (0xf071350f306da2b4 + ((0xf0d31af937924fc4 + ((0xf0f493740990f9b5 + ((0xf17316e4ace2601b + ((0xf21c5abe8c3027cf + ((0xf2f15c1ebe9f9978 + ((0xf3436ae568a168cc + (0xf35afeed7cba3312 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 6 => (0xf368e93ed575a3ce + ((0xf3721b962b99d39c + ((0xf37859cfc511885b + ((0xf3b4d8ccb1bc0566 + ((0xf3bfd55f62e27185 + ((0xf3d3357131a7be72 + ((0xf3f882a1011552a7 + (0xf51c058666b479fd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 13, 7 => (0xf53a2aa4dc237553 + ((0xf53c5b94a2933cbd + ((0xf6097897918d2dec + ((0xf629aa7a089f514b + ((0xf67f5ed8c4980dba + ((0xf680802abdba9f11 + ((0xf72d9f24b94718a3 + (0xf761b599eacb59a7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 0 => (0xf774f59969a3be02 + ((0xf7ff5ef0b426eace + ((0xf80493518416d91a + ((0xf809c978ec857eee + ((0xf85fa943e802dcaf + ((0xf8702e56f5e0835f + ((0xf8751d0409a2b06c + (0xf87dce625d71d805 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 1 => (0xf885851066fd18c8 + ((0xf8cbf2b4bebdfe32 + ((0xf8e1b21ed332f8ec + ((0xf90d67c4891186de + ((0xf9d81a17c1ee9fc1 + ((0xf9ebbe4bd1512264 + ((0xfa5140b82a8f70f4 + (0xfacaf0b569613395 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 2 => (0xfad8854282ed16ff + ((0xfaf24d0bb6f65d78 + ((0xfb3c0433586ea7c1 + ((0xfb4302ae35754d80 + ((0xfb8a03d09098710b + ((0xfbcd50a8b21163e5 + ((0xfbfb04fcea505563 + (0xfc10900998cc7b3d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 3 => (0xfc52245215dd7a45 + ((0xfc545aec96db1a27 + ((0xfcbbc406ca79e610 + ((0xfcec2f1ecc63348e + ((0xfd4894c1de7e841b + ((0xfd4ac5ffa11419db + ((0xfd7712539828cd98 + (0xfdad8eea51b12deb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 14, 4 => (0xfde627dfa75a6101 + ((0xfe17e2b493e83cb4 + ((0xfe7fa7f0d9bd0a73 + ((0xff5e6254b43cc77a + ((0xffc8dd4bd9025483 + (0xffcc807ade7ed653 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys7 (i : Nat) : Nat :=
  (keys7Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states8Packed : Nat → Nat → Nat
  | 0, 0 => (0x8e6246e166444cc7 + ((0x6e1ad59911331e6a + ((0x6e166444cc79aa24 + ((0x54511331a6a96224 + ((0x330a670026a891b8 + ((0x331e6a891b859911 + ((0x79aa246e16650111 + ((0x79aa246e166444cc + ((0x46e166444cc229e7 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x891b85993c444cc7 + ((0x6e1664e511331e6a + ((0x59911330b379aa24 + ((0x444cc031a6a891b8 + ((0x444cc7002246e166 + ((0x331a6a891d56e166 + ((0x70026a93e246e166 + ((0xa892196e166444cc + ((0xf891b859911331e6 + (0x9aa4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x9aa246e166444cc7 + ((0x6e166444cc15de83 + ((0x59911330a079aa24 + ((0x59911331a6a891b8 + ((0x3303f60026a891b8 + ((0x331c009aa2459911 + ((0x69aa246e19f59911 + ((0x9aa246e11133057 + ((0x46e166444cc085c0 + (0x9aa2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x891b869166444cc7 + ((0x781b859911331e6a + ((0x63166444cc79aa24 + ((0x598cc1c5a6a891b8 + ((0x330c170026a891b8 + ((0x331e6a891b859911 + ((0x7a1e6a891b859911 + ((0xa891b85991133071 + ((0xa6e166444cc085a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x9aa246e1664448a6 + ((0x829b859911331c00 + ((0x599113d4cc79aa24 + ((0x444e1331e6a891b8 + ((0x3309a79aa246e166 + ((0x331e6a891b859911 + ((0x79aa246e166444e7 + ((0xa982246e166444cc + ((0xa8920a6e111331a6 + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x9aa246e166444cc7 + ((0x6e166444cc0fde7b + ((0x6e166444cc79aa24 + ((0x598fc331a7f9aa24 + ((0x444cc70026a891b8 + ((0x331e6a891b859951 + ((0x79aa246e166444fc + ((0xa891b8599113300c + (0x26 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states8 (i : Nat) : Nat :=
  (states8Packed (i / 64) (i / 8 % 8) >>> (74 * (i % 8))) &&& (0xffffffffffffffff + (0x3ff <<< 64))
private def keys8Packed : Nat → Nat → Nat
  | 0, 0 => (0x371e5bfbfedd0a9 + ((0x741eec9699a8cec + ((0xde39d8fa5c21fe8 + ((0x1390c9b33bc4b587 + ((0x1f879ef5fffa4492 + ((0x25fb03720c39de9b + ((0x280a4a232539119a + (0x2d8e0b08703c288e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x3518e148dec203a2 + ((0x3a017b7272892466 + ((0x3a71b1ff5e9d27d6 + ((0x3cb67971dd69ccf4 + ((0x3f5153ea66413b73 + ((0x4a50fa6b43424da1 + ((0x4d3ebe5dc9135292 + (0x4d949e28c490b053 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x4da5233bd26e5703 + ((0x534cd79970761058 + ((0x57da6b800010a60f + ((0x68c5be981852892b + ((0x6ddaa3bba04ebd62 + ((0x7278932e8619e7d0 + ((0x75e90dd8a2a9cc2a + (0x7958c66f2d752c62 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x87687c4732af4802 + ((0x96478413d5be91f6 + ((0x96ce104cddf29c28 + ((0x9b4aefae270c1167 + ((0x9c21f9d1fe72e1bd + ((0x9c8ae6bcbacb47ce + ((0x9e8e936ba85a7419 + (0xa1b1ff9bbf658aa6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xa3fd7225c068e9c7 + ((0xab6c0815a0f8ac6e + ((0xad82c585dd5a3459 + ((0xb203a7343c9f6e63 + ((0xbd3d6976618c4fd0 + ((0xbd943f2716a79d96 + ((0xca3692f0bbc05dd4 + (0xce083e54d32c6840 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xdcd39cbc69552270 + ((0xdd7f8bf027f83977 + ((0xdf1d6868fca901f4 + ((0xf02545815427411c + ((0xf0f493740990f9b5 + ((0xf368e93ed575a3ce + (0xf3f882a1011552a7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys8 (i : Nat) : Nat :=
  (keys8Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states9Packed : Nat → Nat → Nat
  | 0, 0 => 0x9aa246e166444cc6
  | _, _ => 0
private def states9 (i : Nat) : Nat :=
  (states9Packed (i / 64) (i / 8 % 8) >>> (74 * (i % 8))) &&& (0xffffffffffffffff + (0x3ff <<< 64))
private def keys9Packed : Nat → Nat → Nat
  | 0, 0 => 0x68c5be981852892b
  | _, _ => 0
private def keys9 (i : Nat) : Nat :=
  (keys9Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def dataAt : Nat → Nat → Nat
  | 4 => states4
  | 5 => states5
  | 6 => states6
  | 7 => states7
  | 8 => states8
  | 9 => states9
  | _ => fun _ => 0
private def keyAt : Nat → Nat → Nat
  | 4 => keys4
  | 5 => keys5
  | 6 => keys6
  | 7 => keys7
  | 8 => keys8
  | 9 => keys9
  | _ => fun _ => 0
private def N : Nat → Nat
  | 4 => 18
  | 5 => 366
  | 6 => 1417
  | 7 => 934
  | 8 => 47
  | 9 => 1
  | _ => 0

private def essPairs : List (Nat × Nat) := [(25, 24), (39, 37), (39, 35), (25, 17), (25, 9), (39, 7)]

private def hWord (w : Nat) : Nat :=
  let x := ((w ^^^ (w >>> 30)) * 13787848793156543929) &&& dom_63
  let y := ((x ^^^ (x >>> 27)) * 10723151780598845931) &&& dom_63
  y ^^^ (y >>> 31)

private def hState (ws : List Nat) : Nat :=
  (ws.foldl (fun a w => a + hWord w) 0) &&& dom_63

private def decodeWords : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => wireAt (w &&& 1023) :: decodeWords n (w >>> 10)

private def S (s i : Nat) : List Nat :=
  let w := dataAt s i
  decodeWords (w &&& 15) (w >>> 4)

private def idx (s : Nat) (ws : List Nat) : Nat :=
  bsr (fun i => keyAt s i) (hState ws) 12 0 (N s)

private def leftRows : List Nat := pairs.map Prod.fst
private def rightRows : List Nat := pairs.map Prod.snd
private def pMask : Nat := maskP pairs.length
private def decorate (w : Nat) : Nat × Nat × Nat :=
  (w, projBit leftRows w, projBit rightRows w)

private def leftAtPacked : Nat → Nat → Nat
  | 0, 0 => (0x0 + ((0x0 + ((0x2000000000000000 + ((0x1fc01d00008220 + ((0x28000401012001f0 + ((0xf80071e01 + ((0x0 + ((0x887a000106404900 + ((0x30000803e001ff + ((0x40000001c0418000 + (0x7002100000008002 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xff10f400020c8092 + ((0x1064049007c003 + ((0x24803e001ff887a0 + ((0xffc43d00008320 + ((0xe8000419012401f0 + ((0xc809200f8007fe21 + ((0x7c003ff10f400020 + ((0xc000058080 + ((0x8308800000007e00 + (0xe00400000805e8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x0 + ((0x0 + ((0x2400000000000000 + ((0xe3c02500008020 + ((0xe8000419012401f0 + ((0x4400f8007fe21 + ((0x801000002017a284 + ((0x100bd1420002201 + ((0x208ac040c008000 + ((0x638003f000000006 + ((0xffe21e803051d572 + (0x1cf81f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x2017ba8c22b45 + ((0xdd46115a28f801fc + ((0xd1c7c00fe000100b + ((0x7f1c04985eea338a + ((0x31000168a3e00 + ((0x2204418001f80000 + ((0x801000002017a28c + ((0x100bdd46115a28f + ((0xa308ad147c00fe00 + ((0xa3e007f0000805ee + ((0x8000402f75184568 + (0x1f003f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x2017ba8c22b45 + ((0xdd46115a28f801fc + ((0xd147c00fe000100b + ((0x7f0000805eea308a + ((0x2f75184568a3e00 + ((0xeabd71f003f80004 + ((0xfc1ffff12f57baac + (0xf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x7f00740002088080 + ((0x1064049007c000 + ((0x3e001ff887a0 + ((0x400000805e883088 + ((0xe00 + ((0xc809200000000000 + ((0x7c003ff10f400020 + ((0x100bdd46115a280 + ((0x500410807c00fe00 + ((0xc00080000b02a10 + ((0x5815082802084 + (0x600040 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x250a8044204420 + ((0x221022101000200 + ((0xc048001000012854 + ((0x3f00020001644042 + ((0xe80b261b17278000 + ((0x4b01c0f81fffe31 + ((0xfc00010001c12 + ((0x180bdf4f135a2c0 + ((0x54853c867c00fe00 + ((0x3c000bf000b42a17 + ((0x8005a150baa429e4 + (0xe0005f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x803d8a85d5254f33 + ((0x2ee90a7b2f0002ff + ((0x83e0017e0016854 + ((0x80000b42a1154851 + ((0x150baa429e43c000 + ((0x14f21e0005f8005a + ((0x2fc002d0a85d52 + ((0x168542ea90a790f0 + ((0x54853c8780017e00 + ((0x3c000bf000b42a17 + ((0x8005a150baa429e4 + (0xe0005f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x2d0a85d5214f21 + ((0x2ea90a790f0002fc + ((0xecf80017e0016854 + ((0xbfffcf7fa175cb73 + ((0x150baa429e43c1f0 + ((0x36f65e0005f8005a + ((0x803fc002f0bfffde + ((0x800a00010848447f + ((0x842422003e60007 + ((0x1f30003c005000 + ((0x1e0028000421211 + (0xf980 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x2017a20501008 + ((0xd102808040181d00 + ((0x2000c0e80000100b + ((0x1fd01d0000a2a8 + ((0xc2f44194400009f0 + ((0xa2b450702200e084 + ((0x811fc7042617ba8c + ((0xa13abd116d58440f + ((0x86242201fee803f + ((0x1f7001fd01d000 + ((0xfe80e8000535611 + (0x4fb80 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x42017a20d23008 + ((0xd116d58440381d00 + ((0x201fee803fa13ab + ((0x400010805e88348c + ((0xeaf445b561100e07 + ((0xa300807fba00fe84 + ((0x81d007042617a20d + ((0xa13abd116d584403 + ((0x8b6ac2201fee803f + ((0xff7401fd09d5e8 + ((0xfe84eaf445b5611 + (0x7fba0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x7f42757a22dab088 + ((0xd116d584403fdd00 + ((0x2601fee803fa13ab + ((0x40ffd0bd5e88b6ac + ((0xeaf445b561100ff7 + ((0xeb09a07fba00fe84 + ((0xfdd03ff52f57a22d + ((0xa13abd116d584403 + ((0x8b7ac2681fee803f + ((0x80ff740ffd4bd5e8 + ((0xfe84eaf455b5619 + (0x7fba0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x7f42757baadabbcd + ((0xffbfdffd48ffddfc + ((0xa39feffe3fb7bff + ((0x80000902a0010405 + ((0x150008202850400b + ((0x180902005c000048 + ((0x7c0038f889404120 + ((0x5645420a00821820 + ((0x54853cc5801101c0 + ((0x1c008bfe02b62a17 + ((0x71f0128000421213 + (0xfd80 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x8f88940412119098 + ((0x20a088a14207ec03 + ((0x2e18017000056054 + ((0x80e3eb27a1058465 + ((0x3d082c232970c1fb + ((0x1142860fdc071f59 + ((0x2e0000ac0a84141 + ((0xd64f420b08ca5c30 + ((0x504450e183f701c7 + ((0xc00b80e02b22a10 + ((0x71f593d082c23297 + (0x60fdc0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x8fac9e84161194b8 + ((0x20b08ca5c307ee03 + ((0x2e183f701c7d64f4 + ((0x80e3eb27a1058465 + ((0x3d082c232970c1fb + ((0x994b860fdc071f59 + ((0x7ee03ffacfe84161 + ((0xd64f420b08ca5c30 + ((0x587652e983f701c7 + ((0xac1fb80ffef3fa10 + ((0xf1f5d3fff7da77ff + (0x7ffdff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x8fac9e84161194b8 + ((0x20b0eca5d307ee03 + ((0x2e183f701ffde7f4 + ((0x80e3eb67a1158c75 + ((0x3d0bae63bf72c1fb + ((0xbb4b8e0fddff1f5b + ((0xfff03ffeefffe36d + ((0x180bd3430202233 + ((0xa389ad140c088000 + ((0x83e047f0000c05ef + ((0x4a1500984088c + (0x200440 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x2d0a85dd214f65 + ((0xd1428082670022fc + ((0x1300c1e80000100b + ((0x400000c05e9a1c14 + ((0x17f4d8e0a8d8060f + ((0x54282307e00004e + ((0x3e0000250a80443 + ((0x1385fd36382a3610 + ((0x30c151b08c1f8000 + ((0x8400f80000942a01 + ((0x4e17f4d8e0a8d + (0x2307e0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x270bfa6c70546c + ((0xd36382a361183f00 + ((0x1b08c1f80001385f + ((0xc00009c2fe9b1c15 + ((0x17f4d8e0a8d8460f + ((0x546c2307e00004e + ((0x83f0000270bfa6c7 + ((0x9bfffd373e6a7f11 + ((0xb3c9d1b08fff81ff + ((0x84e0fc00009c2fe9 + ((0x4e17f4d8e0a8d + (0x2307e0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x270bfbecf27f6d + ((0xd36382a361f83ffc + ((0x1b08c1f80001385f + ((0xc0000bc2ff9f1c55 + ((0x17fffae2bedac60f + ((0xaf4ece307ff8005e + ((0xfff007f677ffa6ef + ((0xd7cfff3f38ea7e13 + ((0x4102c0d8fff81c7 + ((0x530003f000400006 + ((0xe0a0c000011c400 + (0x1c0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x70506000010c0002 + ((0xc0c11580c000000 + ((0xc0e70007e0020000 + ((0x3f1c14180060638a + ((0xe803071d57273800 + ((0xe2b479cf81fffea1 + ((0x801fc7052617ba9c + ((0x484000000200094f + ((0x44140048600001c0 + ((0x3800000e02620010 + ((0x80110000b2202160 + (0xd8001f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x8098800591050b13 + ((0x2c986c5c9ec000ff + ((0xccf63e07fffcc7a0 + ((0xbfe02f62a1754953 + ((0xc00b231e5627f000 + ((0xc8092dc001ffe1b1 + ((0x7c003ffd0f400020 + ((0x6000000041100000 + ((0xa3a824870000000 + ((0x639f000fff43d000 + ((0xfffa1e803051d572 + (0x1cf81f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0xffd0f401838eab93 + ((0xc1c755c9ce7c0ff + ((0xe4e73e07fffe87a0 + ((0x3ffff43d0060e3aa + ((0xe803071d572739f0 + ((0xfab939cf81ffffa1 + ((0x7c0ffffd8f405938 + ((0xec7a02c986c5c9ee + ((0x460cac0763e07fff + ((0x7b8003f003200016 + ((0xfffb1e80b271f572 + (0xdcf81f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0xffd8f405938fab93 + ((0x2c9c7d5c9ee7c0ff + ((0x373e07fffec7a0 + ((0x320001044040 + ((0xe808261b01258000 + ((0xd8b93c0f8007ffb1 + ((0x7c0ffffd8f405930 + ((0xec7a02c986c5c9e0 + ((0x460cac0763e07fff + ((0x7b8003f003200016 + ((0xfffb1e80b271f572 + (0xdcf81f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0xffd8f405938fab93 + ((0x2c986c5c9ee7c0ff + ((0xe4f63e07fffec7a0 + ((0x3ffff63d0164c362 + ((0xe80b271f5727b1f0 + ((0xfa092dcf81ffffb1 + ((0x7c003ffd8f404138 + ((0xec7a02c9c7d5c9ee + ((0x4e3eae4f73e07fff + ((0x7b9f03ffff63d016 + ((0xfffb1e80b271f572 + (0xdcf81f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0xffd8f405938fab93 + ((0x2c8c19580ee7c0ff + ((0xc0f70007e0064000 + ((0x3f1c3618016463ca + ((0xb230e5627b800 + ((0xfab93dc001ff01b1 + ((0x7c0ffffd8f405938 + ((0xec7a02c9c7d5c9ee + ((0x4e3eae4f73e07fff + ((0x7b9f03ffff63d016 + ((0xfffb1e80b271f572 + (0xdcf81f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0xffd8f405938fab93 + ((0x2c9c7d5c9ee7c0ff + ((0xe4f73e07fffec7a0 + ((0x3ffff63d0164e3ea + ((0xe80b271f5727b9f0 + ((0xfab93dcf81ffffb1 + ((0x7c0ffffd8f405938 + ((0xec7a02c9c7d5c9ee + ((0x4e3eae4f73e07fff + ((0x7b9f03ffff63d016 + ((0xfffb1e80b271f572 + (0xdcf81f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0xffdaf57fb3cfab93 + ((0x2c9c7d5c9effc1ff + ((0xf5f73e07fffec7a0 + ((0x7ffff6bd5feef3ea + ((0xeaff779f57afbff0 + ((0xfab93dff83ffffb5 + ((0x7c0ffffd8f405938 + ((0xfe7f42cbc7d7d9ee + ((0x5ebfbecff3e17fff + ((0x7f9f0bfffff7fa17 + ((0xffffbfd0baf5fdf6 + (0xfcf85f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0xffd2f57a22deb09a + ((0xfd9efddcd8ffdd03 + ((0xe6f7feeffffed7ab + ((0x7ffff6bd5fecf7ee + ((0xfd082e3b2975bff7 + ((0xfbfbbe0fdc07fff9 + ((0x7eefffffcfe85979 + ((0xfe7f42cbcfdfddfe + ((0x2010011bf3f77fff + ((0x4300000000400000 + ((0x2200008248800 + (0x800000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x10001c9204b45 + ((0xe49225a3cc000fc + ((0xd1e60007e0008800 + ((0x7f0004c05efa799a + ((0x150bba4a9ecf3e00 + ((0xe6b47f8005f8007a + ((0xfc70516001c9a + ((0x283000000600014e + ((0xa308811000080038 + ((0xc3e04400010805e8 + ((0xe0a4c2f4519c408 + (0x1f0220 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x7052617ba8ce2b47 + ((0xdd4e715a38f811fc + ((0xd167c08fe382930b + ((0x7f0010805eea708a + ((0xc2f7539c568f3e04 + ((0xe2b479f023f8e0a4 + ((0x811fc7052617ba9c + ((0x2930bdd4e715a3cf + ((0xa789ad167c08fe38 + ((0xf3e047f0010c05ef + ((0x800a602f7d3ccd68 + (0x9f023f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x7053617be9ee6b47 + ((0xdf4f735a3cf811fc + ((0xd1e7c08fe3829b0b + ((0x7f1c14d85efa7b9a + ((0xc2f7d3dcd68f3e04 + ((0x40009f023f8e0a6 + ((0x100000410000412 + ((0x28b0002096200140 + ((0x6b9ac0e00080038 + ((0xf38043f1c1458007 + ((0x8e0a2c0039258968 + (0x98021f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x7053617a69ee6046 + ((0xdf4f735a3cf81100 + ((0xd1e7c08fe3829b0b + ((0x7f1c14d85efa7b9a + ((0xc2f7d3dcd68f3e04 + ((0x26b459f023f8e0a6 + ((0x811fc0043017be9e + ((0x2180bdf4f135a2cf + ((0xa789ad167c08fe00 + ((0xb3e047f0010c05ef + ((0x8e086c2f7d3d4d68 + (0x9f023f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x43017be9e26b45 + ((0xdf4f335a3cf811fc + ((0xd1e7c08fe002980b + ((0x7f1c14d85efa7b9a + ((0xc2f7d3dcd68f3e04 + ((0xe6b479f023f8e0a6 + ((0x811fc7053617be9e + ((0x2980bdf4f335a3cf + ((0xa799ad1e7c08fe00 + ((0xf3e047f0014c05ef + ((0x800a602f7d3ccd68 + (0x9f023f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x7053617be9ee6b47 + ((0xdf4f735a3cf811fc + ((0xd1e7c08fe3829b0b + ((0x7f1c14d85efa7b9a + ((0xc2f7d3dcd68f3e04 + ((0xe6b479f023f8e0a6 + ((0x811fc7053617be9e + ((0x29b0bdf4f735a3cf + ((0xa7b9ad1e7c08fe38 + ((0xf3e047f1c14d85ef + ((0x8e0a6c2f7d3dcd68 + (0x9f023f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x7053617be9ee6b47 + ((0xdf4f735a3cf811fc + ((0xd1e7c08fe3829b0b + ((0x7f1c14d85efa7b9a + ((0xc2f7d3dcd68f3e04 + ((0xeebc79f023f8e0a6 + ((0xfd1fc7f53757bebe + ((0x29b0bdf4f735a3cf + ((0xafbbaf5e7c08fe38 + ((0xf3ff47fffd4fd5ef + ((0xfe0a7c2f7d3dcd6a + (0x9f023f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0xff53f57bebeeebd7 + ((0xdf5f775ebcffd1ff + ((0xf5e7fe8ffffa9fab + ((0x7fffd4fd5efafbba + ((0xc2f7d3dcd68f3ff4 + ((0xe6b479f023f8e0a6 + ((0x811fc7053617be9e + ((0xa9fabdf5f775ebcf + ((0xb7b9bd9e7fe8ffff + ((0xf7e04ff1c1ddafef + ((0x8e0fed7fffbdedec + (0xff027f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x707f6bfffdef6f67 + ((0xd156f58677f813fc + ((0xf3c7fee803fa93ab + ((0x7f1fd4dd5efaffbe + ((0xeaf7d7fdf79f3ff7 + ((0xe7f6f9ffbbf8fea6 + ((0x83ffc70776bfbedf + ((0x3bb5fdf6ff3fb7df + ((0x64952d5efc1ffe38 + ((0xfb0003fe02660017 + ((0xfffb3e80bb75fd7a + (0xdcf81f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0xf0dbe17ff9ef6b57 + ((0xffcf7b5abef811ff + ((0x35b7c08fff86df0b + ((0x40fff4bd5e8ab3a8 + ((0xeaff779f57ae3ff4 + ((0xfabd7dffa3ffffb5 + ((0xfd1ffffdaf57fbbc + ((0xe9fabdf5f775ebef + ((0xafbbaf5e7fe8ffff + ((0x53ff47ffff4fd5ef + ((0x7ffb3e808a65b812 + (0xc0fa00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0xffd9f405d3afeb93 + ((0x2e9d7f5c9ee7d0ff + ((0xd1773e87fffecfa0 + ((0x7f0032c05ffe78da + ((0xeafff7dfd7afbe04 + ((0xf6b47dffa3ffffb7 + ((0x811fc70db617ff9e + ((0xedfabffdf7f5ebef + ((0xe78dad177fe8ffff + ((0xfbe047f0032c05ff + ((0xfffb7eafff7dfd7a + (0xdffa3f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x70db617ff9ef6b47 + ((0xffdf7f5ebef811fc + ((0x4b7fe8ffffedfab + ((0xe0242000000100 + ((0x100000880008 + ((0x4005618040000100 + ((0x200380908000080 + ((0x4c4002cc8285ab8c + ((0x24912d5f60107fc0 + ((0x130083fe02460007 + ((0x15a1508aa42884 + (0xe00440 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x80bd8a8455254432 + ((0x2ea92a799f002203 + ((0xccf80117fc05ec54 + ((0xbfe02f62a1754953 + ((0x150baa429e43f008 + ((0x54f33f8045f8015a + ((0x22ff80bd8a85d52 + ((0x5ec542ea92a799fc + ((0x54953ccfe0117fc0 + ((0xbf008bfe02f62a17 + ((0x8015a150bba429ec + (0xf8045f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xbd0a85dd254f67 + ((0x2ee92a7bbfc022fc + ((0xddfe0117fc05ec54 + ((0xbfe02f62a1774953 + ((0x150bba4a9eeff008 + ((0x54f77f8045ff017b + ((0x22ff80bd8a85dd2 + ((0x5ec5422e92a23b7c + ((0x74953ddfe01101c0 + ((0xff008bfe02f62a17 + ((0xf017b150bba4a9ee + (0xf8045f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x80bd8a85dd254f77 + ((0x2ee90a7b2fc022ff + ((0xd97e0117e0056854 + ((0xbf002b42a1774853 + ((0x150bba429ecbf008 + ((0x14f75f8045f8015a + ((0x22ff80ad8a85dd2 + ((0x568542ee90a7b2fc + ((0x74953d9fe0117e00 + ((0xff008bf002f42a17 + ((0xf017b150bba4a9ee + (0xf8045f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x80bd8a85dd254f77 + ((0x2ee92a7bbfc022ff + ((0xd9fe0117fc05ec54 + ((0xbf002f42a1774953 + ((0x150bba4a9ecff008 + ((0x54f67f8045f8017a + ((0x22fc00bd0a85dd2 + ((0x5ec542ee92a7bbfc + ((0x74953ddfe0117fc0 + ((0xff008bfe02f62a17 + ((0xf017b150bba4a9ee + (0xf8045f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x80bd8a85dd254f77 + ((0x2ee92a7bbfc022ff + ((0xddfe0117fc05ec54 + ((0xbfe02f62a1774953 + ((0x150bba4a9eeff008 + ((0x54f77f8045ff017b + ((0x22ff80bd8a85dd2 + ((0x5ec542ee92a7bbfc + ((0x74953ddfe0117fc0 + ((0xff008bfe02f62a17 + ((0xf017b150bba4a9ee + (0xf8045f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x80bd8a85dd254f77 + ((0x2ef92e7fbfc022ff + ((0xddfe3f17fc7decf4 + ((0xbfe02f62a1774953 + ((0xfd0bbe5b9feff008 + ((0xd4f77f8fc5ffff7b + ((0x22fff0bdea85dd2 + ((0xdeff42ef96e7fbfc + ((0x7cb73fdfe3f17fff + ((0xff1f8bfffef7fa17 + ((0xfff7bfd0bbe5b9fe + (0xf8fc5f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0x80bd8a85dd254f77 + ((0x2ef96e7fbfc022ff + ((0xddfe3f17fffdeff4 + ((0xffe02fe2ffff5953 + ((0x17fffbcedeeff608 + ((0x76f77ff047ff017f + ((0x823ff80bf8bfffde + ((0x5ec542ee92a7bbff + ((0x7cd77fffe0117fc0 + ((0x5f1fbbfe3ef67a17 + ((0x71f7b3d08ae6ba97 + (0xe0fdc0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0x8fbd9e85df35dfff + ((0xffebaafbffc7eeff + ((0xdffec1fffc05fc5f + ((0xffe02fe2ffff5d57 + ((0xd50bbb5edeeff60f + ((0xf6f77fc045ffe1fb + ((0x22fff0fdea85dda + ((0xe87a000547506b7e + ((0x6e3eaf5c73f001ff + ((0xfb9f83ffff63d016 + ((0xfffb1e80b371f57a + (0xdcfc1f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xfffdfe85df2dcff7 + ((0x2eed1b7b2fc7e2ff + ((0xfdff0117e0076854 + ((0xbfffff7fa177ebfb + ((0x150bbb4edeeff9f8 + ((0xfeff7fc045ff01fb + ((0x7e2fffffdfe85dfa + ((0xfeff422b96e2597e + ((0x5ebfbecf83f101ff + ((0x7f9f8bfffff7fa17 + ((0xffffbfd0baf5fdf6 + (0xfcfc5f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xfffdfe85df2dcff7 + ((0x2eed1b7b2fc7e2ff + ((0xfdff0117e0076854 + ((0xbfffff7fa177ebfb + ((0x150bbb4edeeff9f8 + ((0xfeff7fc045ff01fb + ((0x7e2fffffdfe85dfa + ((0x6970bd1467102b7e + ((0xa7b9ad5c7c1881f8 + ((0xf3e0c7ffc34f85ef + ((0xfe1a7c2f7d3dcd6a + (0x9f063f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xf0ffebfffdef6f77 + ((0x2ee96a7bbff833ff + ((0xd97e0197ff87ef54 + ((0xff003bc2ffff78db + ((0xd7fffbdedecffe0c + ((0x76f77ff067f8e1fe + ((0x833ff80ff8bfffde + ((0x7ff5fffef7b7bbff + ((0x54b510cbfc19fff8 + ((0xbc00c80fc3f7aa11 + ((0x801de17fffbc6dec + (0xff067f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x70ff6bfffdef6f67 + ((0xffef3b7bbff833fc + ((0xddffc19ffc07fc5f + ((0xfffc3ffaffff7bdb + ((0xd50bba5a9eeffe0c + ((0x36f65f8065ffe1fb + ((0x833fc00ef0bfffde + ((0x7fb5fffef7b7b3ff + ((0xf79dbddffc19fe38 + ((0xffe0cffe03fe2fff + ((0xfe1ffd7fffbdedee + (0xff067f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xffffffffffefeff7 + ((0xffff7f7fbffff3ff + ((0xfdffff9fffffffff + ((0xfffffffffffffbfb + ((0x202011fffc + ((0xc909a00078000180 + ((0x7fc03ffd0f400021 + ((0xe87a00014f584d00 + ((0xa348c13073fe01ff + ((0xc3e0f400030805e8 + ((0x7ffa5eaf455bd61b + (0x1fffa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xffd2f57a2adeb0de + ((0xd156f586f0fffd03 + ((0x3787ffe81ffe97ab + ((0x40fff4bd5e8ab7ac + ((0xe800143921bc3fff + ((0xeb0de18ff807ffa1 + ((0xffd03ffd2f57a2ad + ((0x6100bd146918260f + ((0xab7ac3787c1e8000 + ((0xc3fff40fff4bd5e8 + ((0x7ffa5eaf455bd61b + (0x1fffa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0x70d2617a28de304e + ((0xd156f586f0f83d00 + ((0x1787ffe81ffe97ab + ((0x40e034a05e8a358c + ((0xeaf455bd61bc3e0f + ((0xeb0de1fffa07ffa5 + ((0xffd03ffd2f57a2ad + ((0xe97abd156f586f0f + ((0xab7ac3787ffe81ff + ((0xc3fff40fff4bd5e8 + ((0x7ffa5eaf455bd61b + (0x1fffa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xffd2f57a2adeb0de + ((0xd156f586f0fffd03 + ((0x3787ffe81ffe97ab + ((0x40fff4bd5e8ab7ac + ((0xeaf455bd61bc3fff + ((0xeb0de1fffa07ffa5 + ((0xffd03ffd2f57a2ad + ((0xe97abdd56f5def8f + ((0x8b7ac2687ffeffff + ((0x80fff40fff4bd5e8 + ((0x18402f451a4609 + (0x1f07a0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0x7fc2757a2adab0cc + ((0xd156f586f0fffd00 + ((0x3787ffe81ffe97ab + ((0x40fff4bd5e8ab7ac + ((0xeaf455bd61bc3fff + ((0xd94ba1fffa07ffa5 + ((0x7fe03fffcfe84161 + ((0xff7fff1f6fda7f30 + ((0xb3c9d1b1ffff81ff + ((0xc7e0fc00039c2fe9 + ((0x7ffeffff4ddfde9f + (0x3fffe0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xffd2f57babdebbdf + ((0xfddefddefcfffdff + ((0xf7f7ffeffffed7ab + ((0x7ffff6bd5feef7ee + ((0xe808263b2135bfff + ((0xfbb9bc0ff807ffb1 + ((0x7fcffffd8f405939 + ((0xec7a02c9cfddcdee + ((0xef7eef7f73fe7fff + ((0xfbfff7ffff6bd5fe + ((0xfffb5eaff77bf77b + (0xdfffbf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xffdaf57fbbdfbbdf + ((0xf1defd86f6fffdff + ((0xd377ffe81ffed7ab + ((0x7f0032805fee74ce + ((0xeaff77bf77bfbe0f + ((0xfbbdfdfffbffffb5 + ((0xffdffffdaf57fbbd + ((0xed7abfddefddefef + ((0xaffbef7f7ffeffff + ((0x53fff7ffff4fd5ef + ((0x7ffa3e8008679a13 + (0x80ff80 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0xc3017be9f27b4d + ((0xdf4ff3da7cf83dfc + ((0xf7e7c1efe3869b0b + ((0x7ffff4fd5efaffbe + ((0xeaf7d7fdf7bf3fff + ((0xef0de9fffbffffa7 + ((0xffd03ffd3f57a6bf + ((0x6180bdf4f93da6cf + ((0xa7f9ed3e7c1efe00 + ((0xf3e0f7f1c34d85ef + ((0xfffa7eaf7d7fdf7b + (0x9fffbf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0xffd3f57bebfefbdf + ((0xffdfffdefcfffdff + ((0xf7f7ffeffffedfab + ((0x7ffff6fd5ffefffe + ((0x1508aa62a851bfff + ((0xdd4bae007c0001da + ((0x7fe03fffdfe84573 + ((0xfeff422b9eea5d70 + ((0x5efffeef83ff01ff + ((0x7f9ffbfffff7fa17 + ((0xffffbfd0baf7fff7 + (0xfcffdf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0xef0bfffdf37f6d + ((0xffeffbfb7ff83ffc + ((0xdfffc1ffe387fb5f + ((0xffe03fe2ffff7ddf + ((0xfffffffffffffe0f + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0x74c57db7ffffffff + ((0xff00fbf003b42a17 + ((0xf01fb150bba6abef + (0xf807df <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0xfffdfe85df3ddfff + ((0x2ef9eeffffc7feff + ((0xfffe3ff7ffffeff4 + ((0xbfffff7fa177efff + ((0x17fffbe6fedbf9ff + ((0x77f7fff07ff801de + ((0x83fff80ff8bfffdf + ((0xffffffffffffffff + ((0xffffd3fbffffffff + ((0xdffffc0ffffffff9 + ((0x7fffffffcffffe9f + (0xffffe0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0xef0bfffdf37f6d + ((0xfffffffffff83ffc + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0x17fffbe6fedbffff + ((0xfffffff07ff801de + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xf7cdfdb7ffffffff + ((0xffe0fff003bc2fff + ((0xffffffffffffffff + (0xffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0x70ff6bfffdff7f6f + ((0xffefbbfbfff83ffc + ((0xffffc1fffc07fc5f + ((0xffffffffffffffff + ((0xd7fffbfefeffffff + ((0xfffffff07fffe1ff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + (0xffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xdd4bafffffffffff + ((0x7fe03fffdfe84573 + ((0xfeff422b9eea5d70 + ((0x5efffeef83ff01ff + ((0xbf9ffbfffff7fa17 + ((0x801de17fffbe6fed + (0xff07ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0xffffffffffffffff + ((0xffffffffffffffff + ((0x2ebfffffffffffff + ((0x80ffff7fa115cf75 + ((0x17fffbe6fedbc1ff + ((0xf7f6fff07ff801de + ((0x83ffc70ff6bfffdf + ((0xffffffffffffffff + ((0xf7cdfdb7ffffffff + ((0xffe0fff003bc2fff + ((0x8e1fed7fffbfefed + (0xff07ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0xffffffffffffffff + ((0x22a98aa147ffffff + ((0x2eb801f000076854 + ((0x80ffff7fa115cf75 + ((0xfd08ae7ba975c1ff + ((0xd542ae0ffc07fffb + ((0x3e0070fd6a84553 + ((0xfeff422b9eea5d70 + ((0x54d550eb83ff01ff + ((0x5c00f80e03f62a11 + ((0x7fffbfd08ae7ba97 + (0xe0ffc0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0xfffdfe84573dd4ba + ((0x22b9eea5d707fe03 + ((0x2eb83ff01fffeff4 + ((0x80ffff7fa115cf75 + ((0xfd08ae7ba975c1ff + ((0xdd4bae0ffc07fffb + ((0x7fe03fffdfe84573 + ((0xfeff422b9eea5d70 + ((0x5cf752eb83ff01ff + ((0x5c1ff80ffff7fa11 + ((0x7fffbfd08ae7ba97 + (0xe0ffc0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0xfffdfe84573dd4ba + ((0x2eb9eefddf07fe03 + ((0x2eb83ff7ffffeff4 + ((0xc0ffffffff9dfffd + ((0x1508aa62a851cfff + ((0x1d4b8e007c0001da + ((0x7fe038fed9e84573 + ((0xfeff422b9eea5d70 + ((0x5cf752eb83ff01ff + ((0x5c1ff80ffff7fa11 + ((0x7fffbfd08ae7ba97 + (0xe0ffc0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0xef0bfe7d71546c + ((0xf3fbeea7f7183f00 + ((0xeef8fff81fffffff + ((0xbfffff7fa175efff + ((0xfd0baf7fff77f9ff + ((0xddfbbfcffdfffffb + ((0x7fefffffdfe85d73 + ((0xfeff422bdffa5d7c + ((0x56cdfca7f3ff01ff + ((0x7f80fbf003b42a17 + ((0xffffbfd0baf7fff7 + (0xfcffdf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 7 => (0xfffdfe85d7bfffbb + ((0x2ebdfffddfe7feff + ((0xffff3ff7ffffeff4 + ((0xbfffff7fa177cf77 + ((0xfffcffffe9fdf1ff + ((0xff4feffffe07ffff + ((0xfff03fffffffe7ff + ((0x7785fffef9bfb6ff + ((0xfffffffffc1ffe00 + ((0xffffffffffffffff + ((0xffffffffffffffff + (0xffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 0 => (0xef0bfffdf37f6d + ((0xfffffffffff83ffc + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0x17fffbe6fedbffff + ((0xfffffff07ff801de + ((0xffffffffffffffff + ((0x7fb5fffeffbfb7ff + ((0xfffffffffc1ffe38 + ((0xffffffffffffffff + ((0xf01ff17fffbeefef + (0xff07ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 1 => (0xf0ffebfffdff7f7f + ((0xfffffffffff83fff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + (0xffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 2 => (0xffffffffffffffff + ((0xffef9bfb6fffffff + ((0xffffc1ffe007785f + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xdd4fefffffffffff + ((0x7fe03fffdfe845f3 + ((0x768542ee98afb6fc + ((0x74d57dffe01f7e00 + ((0xff00fbfe03f62a17 + ((0xffffbfd0bbe7bbff + (0xf8ffdf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 3 => (0xfffdfe85df3ddfff + ((0x2efdffffffc7feff + ((0xdb7f3ff7ffffeff4 + ((0xff003bc2ffff7cdf + ((0x17fffbeefefffe0f + ((0xfffffff07fff01ff + ((0xffffffffffffffff + ((0x7785ff3ef9ba367f + ((0xffffd3fbfc1f8000 + ((0xdffffc0ffffffff9 + ((0x7fffffffcffffe9f + (0xffffe0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 4 => (0xfffffffe7ffff4fe + ((0xffef9bfb6fffff03 + ((0xffffc1ffe007785f + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0x37f6dfffffffffff + ((0x83ffc00ef0bfffdf + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xbfffffffffffffff + ((0x801de17fffbe6fed + (0xff07ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 5 => (0xffffffffffffffff + ((0xffffffffffffffff + ((0xdb7fffffffffffff + ((0xff003bc2ffff7cdf + ((0x17fffbe6fedbfe0f + ((0x37f6dff07ff801de + ((0x83ffc00ef0bfffdf + ((0x7785fffef9bfb6ff + ((0xf7cdfdb7fc1ffe00 + ((0xbfe0fff003bc2fff + ((0x8ffdefffffff7ffd + (0xffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 6 => (0x8fef9ffffff3fffd + ((0xffef9bfb6fffffff + ((0xdbffc1ffe007785f + ((0xff1c3fdaffff7fdf + ((0x17fffbeefefffe0f + ((0xfffffff07fff01ff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + (0xffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 7 => (0xff0bfffdf77f6f + ((0xffeffbfb7ff83ffc + ((0xdbffc1ffe387fb5f + ((0xff1c3fdaffff7fdf + ((0xd7fffbfefedffe0f + ((0xfffffff07ff8e1fe + ((0xffffffffffffffff + ((0x7fc5fffefbbfbfff + ((0xf7ddfdfffc1fffc0 + ((0xffe0fffe03fe2fff + ((0xf01ff17fffbeefef + (0xff07ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 0 => (0xffffffffffffffff + ((0xffeffbfbffffffff + ((0xffffc1ffff87ff5f + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + (0xffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 1 => (0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + ((0xffffffffffffffff + (0xfffffffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def leftAt (i : Nat) : Nat :=
  (leftAtPacked (i / 64) (i / 8 % 8) >>> (91 * (i % 8))) &&& (0xffffffffffffffff + (0x7ffffff <<< 64))

private def rightAtPacked : Nat → Nat → Nat
  | 0, 0 => (0x930021080a028202 + ((0x148108068433c + ((0x22380c1ae968a010 + ((0x49fdc018020092a0 + ((0x803013002e5 + ((0x40088209d497fe09 + ((0xe3f124600c3000c6 + ((0x8a10040105c10910 + ((0x29b8080b30e036dc + ((0x59ac54d000418c20 + ((0x10290600184a042 + (0xec8d4b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xd200e1080e46808a + ((0x40733c14d06e7c22 + ((0x263b73f3d6d0a718 + ((0x10db053080011b40 + ((0xc6101cde0535c1ef + ((0xf829aedf7aeed829 + ((0xfff7fff14e3080e6 + ((0x800461084027a0f6 + ((0x8a4a84000801ce00 + ((0x806006924c00c160 + ((0x14421216020580 + (0x100010 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x93a21090b010ac04 + ((0xc5d0957030804288 + ((0x2707421de49d118c + ((0xb2ffe9a4242d046b + ((0xe7317cff5d3c613a + ((0x4445fdfffffff6d + ((0x8031002220902281 + ((0x116581163a226681 + ((0x4a0aac088f1f8923 + ((0x438102b24600c362 + ((0xb732861b12517562 + (0xdc381d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x84200804141 + ((0x5054121a18100000 + ((0xd0c3c009a000014a + ((0x4d00041ad282bb90 + ((0x130530009c8f9ec5 + ((0x2a0061c084300144 + ((0x8402092a23118aa1 + ((0x511ccd5d0977238e + ((0xc241b51474211c49 + ((0xe24002000288634a + ((0x9234471b56525de8 + (0x1e0815 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x92a239daba92ed47 + ((0xd5d4977a38f840a0 + ((0xd5c7c21de49d11ce + ((0xff6fed8ef6aeaefb + ((0xf7b57deddf9ffe70 + ((0xfefdf3fcff7daf45 + ((0xfffffffb6fbdabef + ((0x248232a0c008907f + ((0x620448008004000 + ((0x46061495241195 + ((0xa5aba0cca8352266 + (0xe2307b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xf749646d43ca91a8 + ((0x6a7f7c9dd01b95a7 + ((0x483bfffffffaef3b + ((0x696dd24d1f58e6ac + ((0x29ebe3317a480660 + ((0xfbfbe123871b6fd6 + ((0xffffffffff7fdfff + ((0xf59efffdcd7fb3ff + ((0x400470c07ce1dedb + ((0x84020b24b4301200 + ((0x37f5c29216023786 + (0x301859 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x4010a2200205461 + ((0x106322a749100310 + ((0xc408f1f892300e59 + ((0x334a570131546242 + ((0x499aa71716258060 + ((0x84341cc381db72b8 + ((0x1011400510a6741a + ((0x2895b7a5d521a1e1 + ((0x400131073c809a00 + ((0x2000000000002208 + ((0x1028150420429ca + (0xe0004b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x8148b821c254e53 + ((0x14c10a72bf646a58 + ((0xc3f0212c045b05c + ((0x104b174189504a44 + ((0x1cce8352a6e3c060 + ((0x5d61e2302aa58ba + ((0x8000490ce7518 + ((0xae8673a8c4afb881 + ((0x46a575c708c06694 + ((0x3c460304b1743b9d + ((0xa5aba1dcea352bee + (0xe2307b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0xbf5d2fef5babdf73 + ((0x3aef6affcf79c3fd + ((0xfef8fdfefb7aee7f + ((0xffffd77bfbd7fbf7 + ((0x3defe373feebdfff + ((0xbff77f2387bb7ffe + ((0x9c3fdbfff3ffffbb + ((0x840a08100858547f + ((0xc042f2b0004041fb + ((0x2030a2fdea85242 + ((0xfee9228eac331635 + (0x23030 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x46014020205010a8 + ((0x2b0ec08d401a1502 + ((0x4000dcac3b3a4a23 + ((0x296c520d1750e2a8 + ((0xc0da879402000060 + ((0xa43430362a480082 + ((0xb15340041696f4bc + ((0x380c1129504407 + ((0x52042a0050a1169 + ((0xe500d91251095 + ((0xfea92e8fa8795635 + (0x7294 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x49046541801120 + ((0x6a1e508d40100000 + ((0x4800dca93b224b23 + ((0x200012451d58640c + ((0x68fac73562400400 + ((0xa3120023014b6292 + ((0xb15a40049747d63d + ((0x24ba3eb1e958d401 + ((0x8760c6a00d0a5169 + ((0x4e520d912551d5 + ((0xfee92e8fac7b5635 + (0x372b4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0xf749757d6bdab3aa + ((0xeb1fdd9dc07bd7bf + ((0x6e38dcbffffaebb3 + ((0xfbffd37d1f59f6ec + ((0xeefadffd635047ff + ((0xfb3ba23f7f6fee93 + ((0xfffffff5df77d6ff + ((0xf5ba7ef9ed5ed677 + ((0xfffefef84debd7fb + ((0xbfffffffffffdff7 + ((0xfeed6fafed7b5ebd + (0x372f6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0xf7eb7dfffbdaffef + ((0xfb9fdfffc8fbd7bf + ((0x2b38dcbffffaebf7 + ((0x809188a000090405 + ((0x212168217958410a + ((0x1a810308d515af45 + ((0xc0c9b98c1490900 + ((0x5340404a00860a08 + ((0x50853954c2352404 + ((0x9e11a96022da2a0a + ((0x5a54520214821411 + (0x108d00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0xfbae9490b411a89c + ((0x858081602084e8cb + ((0x2704000000051084 + ((0x92b6a9a4242d046b + ((0x80008022170611a + ((0x3c242095086d819 + ((0x8000aa1490b01 + ((0xd70a485808de1a08 + ((0xd044f0d0406064dc + ((0x8611ab2022ba5242 + ((0x5a55529216821795 + (0x108d10 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x6cae9490b4113cbc + ((0x85a08de5e184a8c3 + ((0xaf8c27565ffd74a4 + ((0xffffebad662f84ef + ((0x2d2168737d787b3a + ((0xbbcbcf0bd7bfff7d + ((0xfffefffaef498b65 + ((0xd76bc85e3ade5e18 + ((0xf9fefaf8c77fedff + ((0xffbffffffefbde62 + ((0xfff5d7bb57d27fff + (0x3f9d7f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0xffef94f5f599bdbc + ((0xeffffdfdf195ebcf + ((0x3f7fffffffffffbf + ((0xf6ffebe7acad0c7f + ((0x3defeb73fffa653a + ((0xbbdbcf2bd7bfffff + ((0xfffefffeff4fdf7d + ((0xa5910432202099 + ((0x2b990d0c0d0a8800 + ((0xa1e854d00005ada8 + ((0x4516041848888 + (0x208542 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x8368b821c254e55 + ((0x162a00467042a58 + ((0x334071e012111608 + ((0x449088f2c88b1d10 + ((0x960458e8899a078f + ((0x410a821c7c248445 + ((0x63c024401c220046 + ((0xe5910632287490 + ((0x319153b48f1e8922 + ((0xa418f849108f2c88 + ((0x4610444020a8c + (0x20000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x4223c9222c5454ed + ((0x1123a2a7681e3c02 + ((0x3b48b1e012211e51 + ((0xc49188f2c88b1d15 + ((0xd6545cedadde478f + ((0xd56fd2fcfe7dae47 + ((0xfbf5f6f37cb222c7 + ((0x9bf595173feb7ff1 + ((0xbbdbd7b7bfffbfff + ((0xa478fedb5c8fede8 + ((0x5af47b76578e9f9d + (0x33cff3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0xd7a3fbfabef6ffef + ((0x3b6fe2af69fe7fbe + ((0x3f48fdfcbb3b5e7b + ((0xf6dbcbf3e88f1d57 + ((0x9fcefbfabffa47af + ((0xef5ede3f7fbedeff + ((0xfbfb7f76bff7f6ff + ((0xd7efd95e3afe7e91 + ((0x808cf7fedff + ((0x5980000000400000 + ((0x40100404000 + (0xc0004 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x50000541080000 + ((0x2a0c000806010000 + ((0xc080000000020002 + ((0x90014081350e280 + ((0x409a871706259840 + ((0xa4343cc380db72a8 + ((0x901340050294f4b8 + ((0x4000004000000167 + ((0x4004070200000 + ((0x1800010020500000 + ((0x10001012000100 + (0x100000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x894008090010a12 + ((0x44905c5096e04048 + ((0x94f70e036dcca104 + ((0x96022502a0a40853 + ((0x419ba7161625f810 + ((0xdc280d811a8 + ((0x0 + ((0x4008084000100000 + ((0x80a800840000000 + ((0x438100824200c062 + ((0x9230061b12505560 + (0x1c0815 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x909030188202a202 + ((0x6a1c501816e04020 + ((0x40b3080120028102 + ((0x824300c1770e0a8 + ((0x60bb871546043810 + ((0x30212dc2804921a0 + ((0x6008142008020 + ((0x4a00404800850966 + ((0x4000a00370202404 + ((0x4200000002004242 + ((0x1210061312405500 + (0x1c0804 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x989430989203aa12 + ((0xee9c5d5896e04068 + ((0x370a0364c6a186 + ((0x120101504000 + ((0x80a821200200000 + ((0x90b10c03008250b8 + ((0x180cd295c04c5518 + ((0x2e0202a084810960 + ((0x600040330c02094 + ((0x1201115 + ((0x250b8088a8312022 + (0xc03008 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x285c244d438b0312 + ((0x2e88484086618065 + ((0x84b40c020946e024 + ((0x124a370121744242 + ((0x499ba7161625b870 + ((0xba012dc380da51b8 + ((0x1c061b8dc341dc30 + ((0x641a2ee1c150816e + ((0xe2e8c4870201048 + ((0x1b870196e370d177 + ((0x251b8292ba212502 + (0xd03008 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0xb8dc349dd30baa12 + ((0xae8c014806e1c069 + ((0xc0840004000640a6 + ((0x2900360d3774e28a + ((0x29aba3025625b840 + ((0x2900dc0819011b8 + ((0x8000c814d5d18 + ((0x641a6ee9c1548108 + ((0x4e2aac0870205048 + ((0x5b8502924360d377 + ((0x131b869bba707562 + (0xdc081d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x28dc14d5d1892910 + ((0xee9c5958968180c1 + ((0xc4b70c072946e1a6 + ((0x324a37053574624a + ((0x69bba7175225b870 + ((0xbab12dc381c371b8 + ((0x1c0edb9dc34ddd38 + ((0xee1aeeedc5d5896e + ((0x4eaeac4b74e1fedd + ((0x5f870ff6f770db77 + ((0xfffb9efbbbfdf573 + (0xfdffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0xbbdc34ddf39bab12 + ((0xef9cdd78b6f9c1ed + ((0xc5b70e176ddff1a6 + ((0x3b6eff8d777ee6ea + ((0x7bbff737deafba70 + ((0xbbb32df387fb77fc + ((0x1c1edbddd34fdd38 + ((0xee1a6ee9c5df996f + ((0x4eaeeccbf0e176de + ((0x7f8703b6f774dbf7 + ((0xb7bba7dffa757fee + (0xfe387f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0xf7c9747de3dab1aa + ((0xef9cddd990fbd5a7 + ((0xeeb78e076dcee9a7 + ((0x7bfff75d3f7cf6ee + ((0x292bea337979bef5 + ((0xbbf36f0bd597fffd + ((0x1c0edb9fe34ddf39 + ((0xff5a6efbcddfdf6e + ((0x2010000bf2f577ff + ((0x180000000000400 + ((0x2004000048000 + (0xc00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x80200004041 + ((0x1041221218000000 + ((0xd0f3000080008058 + ((0x4d00040ad282a990 + ((0x1704304a9ca79e00 + ((0xe4343ec004b01028 + ((0x1003400502b4f4ba + ((0x20000022000066 + ((0x10a0000 + ((0x4000000000000000 + ((0xc210148c000 + (0xd4284 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x694a0ac64343 + ((0x40523010107a1534 + ((0x403350a100008308 + ((0x100011506000 + ((0x409a871406040000 + ((0x60102cc2004800a0 + ((0xa14200040614d4bc + ((0x2830a6a5e7018106 + ((0x10107358a1200 + ((0x6000000000002008 + ((0x2016041048848 + (0xcc0002 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x690a0a464043 + ((0x50533212186a1420 + ((0xd0f350a180008358 + ((0x900140a13d0e290 + ((0xd69e97dc86879840 + ((0xcd6286800a0 + ((0x410025410 + ((0x28a112a0b6000000 + ((0xfb80c0b018a0000 + ((0x798c5090014589b5 + ((0xa2964e92d8848 + (0xcc6282 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x51632d4b6e0002 + ((0x6a5f7018166b1420 + ((0x107358a120028b1b + ((0x145289d05b10 + ((0xd65e96dc848780c5 + ((0x4141cd6286000a2 + ((0x410867418 + ((0x2094b7a5c121a181 + ((0x6a10d043c009a00 + ((0x384404500144299d + ((0x80082d0de8794828 + (0x362a4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x414b6749e44141 + ((0x3a0c021a181a1510 + ((0x50f3800000028843 + ((0x800104a1bd0e090 + ((0x10ce831082821c00 + ((0xa4343c22000000a2 + ((0x100240051286f438 + ((0x2084b3a4c220a1e7 + ((0x691050438000000 + ((0x784000000144299d + ((0xa216ce9348868 + (0xce0002 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x512b6f4bae4343 + ((0x3a0e220a0e710034 + ((0x50c090a000020a43 + ((0x800105a5bd2f190 + ((0xd2de979c86861e85 + ((0x64343cf6284800a2 + ((0xa143000516b6f4be + ((0x28a533a0f620a0e7 + ((0xfb90d0f098a0000 + ((0x79cc50900145a9bd + ((0xa296ce93d8868 + (0xce6282 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x516b6f4bee4143 + ((0x7a5f721a1e7b1420 + ((0xd0f3d8a9a0028b5b + ((0xcf24d45adbd2fbb0 + ((0xd6de97de86a79ed5 + ((0xec3cbef72efa5aaa + ((0xb9537f7516b6f4be + ((0x28f5b7a7f721e5e7 + ((0x2fbf0d4fbf9f9b23 + ((0x79ef55f6e555adbd + ((0x810abd6de9fde86a + (0xefefef <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0xd251eb6f4feec3cb + ((0x7a7f7a1ede7f7d36 + ((0xf6fbfdebbb62af5b + ((0xdfffd57adbd3fbf0 + ((0xf7fff7fdde8fdfff + ((0xe5363df6af7927e6 + ((0xb95b525596f6f4be + ((0xaef7b7a7f7e9fde7 + ((0x2fb95d8fbfffffff + ((0x7dec5cd01145adbd + ((0xa58badede97dea6e + (0xef72ae <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x2d5d6fef5bef5f73 + ((0xeb5ef58d577b97fd + ((0xfac3dcad3fba4bab + ((0x4dd9165bdbd2fb94 + ((0xfefed7fde7d79ee5 + ((0xe53ebcf72b6feeb2 + ((0xf3d364451eb6f4fe + ((0x39f5b7b7ff2bf7f7 + ((0x6095294fbf9f9b23 + ((0x7b81016022502e0a + ((0xb73b87fbfb75fd6a + (0xdc381f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x8556b6f4bef4353 + ((0x7edf7a5a9e7b1574 + ((0xb7daabe046ab5f + ((0x824201c462291a8 + ((0x69bba71756243a95 + ((0xfab12dc381db73b8 + ((0xbd4edb9dc75dddbc + ((0x28b5b7a5f721a1ee + ((0x2fbb8d0f3d8a9a00 + ((0x1bed54d24345edff + ((0x250ba8c4a82da002 + (0xc07288 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0xb9dd34fdd38bab12 + ((0xee9f7d5896e1c0ed + ((0x50771ea76dceebb7 + ((0x124319d06010 + ((0x18ce831282a20400 + ((0xe4343c23008250ba + ((0xb153400596f6f4be + ((0x2eb7b7a5f7a1a9e7 + ((0x4601a5073dcaba94 + ((0x62400200032473df + ((0xb73ba79ffa717d6a + (0xde381d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xd97fffdbee6b43 + ((0xfedf7f5a9efb15b4 + ((0x37deafedceebff + ((0x2000010100 + ((0x100000008010a + ((0x4000610000000144 + ((0x4680000a281008c0 + ((0x5b40c04e02850b0e + ((0x3091091f72342404 + (0x1b91a04002ca2c0a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x814820004250010 + ((0x10a12a728f042840 + ((0x84b82152c040a454 + ((0x1002052080010940 + ((0x10120001001d90a + ((0x10a1210000000100 + ((0x404808940080900 + ((0x4a41404a1284086e + ((0x5094284bc2142004 + ((0x3f91a12022520a02 + (0x10040000808 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x100b0208244243 + ((0x10212a028e600010 + ((0x94f821420040a450 + ((0x14020522c0830950 + ((0x1105200294a7d90a + ((0x54a53dc080901128 + ((0x4685808948b829c2 + ((0x5b41804612800b7e + ((0x7094285bf2342004 + ((0xff91a12022da0e02 + ((0x14512051808808 + (0x1c8d00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x8b68b028c254257 + ((0x148002622fe46850 + ((0x91c4000000051044 + ((0x8600288260a60013 + ((0x150520429caa3810 + ((0x14c55f0004b0116c + ((0x46a4808a68882940 + ((0x5145c14e12262298 + ((0x4001391cc2150800 + ((0xfb80000002c8220a + ((0x14411052000988 + (0x1c0800 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x8b6088290014c55 + ((0x14800a72be800040 + ((0x11f702024045b044 + ((0x288260a60113 + ((0x15052048988a3800 + ((0x44e47d0000000164 + ((0x1000b20b82982 + ((0x5b05c14c12a72bee + ((0x5011311770202c04 + ((0xe210a000028a220a + ((0x14513053808988 + (0x1c8d00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x8b689829c054e57 + ((0x14e122723ee46848 + ((0x157723408005945c + ((0x10022da2a0a50953 + ((0x1505284a9cafe10a + ((0x54e57fc8d090116d + ((0x4285008b68b829c2 + ((0x5b45c14e12a62bfe + ((0x7095395ff2342004 + ((0xff91a96022da2e0a + ((0x9376d57153c4f9ca + (0xfd8d6f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x2db68b829c2d4e57 + ((0x14e12e76ffe5eb5d + ((0xb7ff2752dffdb45c + ((0xd693adb2e0a71953 + ((0x57153c5f9caffb9f + ((0xf4e57fcbd4fb736d + ((0xf7f7c08b6eb8a9e6 + ((0x5b75c54f33e76ffe + ((0x71b53b7ff73f3d6d + ((0xff9ff96db2db2e0a + ((0xfff6dd7153cdf9db + (0xfdffef <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0x9bb69b92bc35ee57 + ((0xd5f3ff76ffe46ad8 + ((0x95ff7ffffffdb7dc + ((0xd602ada2e0af0d53 + ((0x77357c6fdcafff1a + ((0x7ef57fd8d4f1356d + ((0xc6bfc9bb6bbdabeb + ((0xffc7f3eed6afbbff + ((0xf0d7bb7ffaf5ee96 + ((0x9f91a96b6ada6e4a + ((0x7ff7d2d21686b797 + (0xf09d59 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xffbe9f92bc35feff + ((0x15e3aa76ffe4eadb + ((0xbfff73f2d255b65c + ((0xd693adf2e8af1d57 + ((0x57153c4e9cafff9f + ((0xf4f57fc8d4f0116d + ((0x56a7c08f6abcfdfa + ((0x51588c470350037e + ((0x4e2eac5872341048 + ((0xdb8703b6e7f8d377 + ((0xb73fd6bbbbf1f562 + (0xdcbd1d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0x8b68b829c254e57 + ((0x948003622fe46a58 + ((0x11c40000000510c4 + ((0x824288e26a480bb + ((0x3725384adcae3810 + ((0x7ee57fc8d4b0116d + ((0x46a7898b6bb9a9e2 + ((0x2e4302a29680087e + ((0x4e2eac4b82d42094 + ((0x5b8703b6e770d377 + ((0xb73b96dbbaf5f562 + (0xfcbd1d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0x28fe8f87dd2d4e57 + ((0xbe8c036a2fe5ea59 + ((0xd5c40004000750e6 + ((0x3b6e7f8f37f4e2fb + ((0x3fafbb4adeafb870 + ((0xfef57fc8d5b011fd + ((0x5eafdb9febfdfdfa + ((0x517084472300037e + ((0x3fb90d0c773e1000 + ((0xf9fcf4d00147adbd + ((0x801e7d6df9fdc868 + (0xdfefa6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0x814eb0a0e674253 + ((0x14e32a72bf6e3c70 + ((0x117f33f2c045b65c + ((0x288220a40013 + ((0xd315348c988e2000 + ((0x54e571d428400144 + ((0x46a5808b68b829c2 + ((0x5b75c54f33a72bfe + ((0x15b40043f73f3c04 + ((0x3c1cf10021570895 + ((0x8210ce8300828 + (0x20000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x516b6f4bee4343 + ((0x3a2d2a0a8e7b1534 + ((0xd4f8a1420042ac53 + ((0x5d02157adbd3fbd0 + ((0x974fbada9cafdfcf + ((0x4d45fcefcb011ef + ((0xe308e7d18 + ((0x79b5f7edf727a389 + ((0x76953d5f7d8a9a00 + ((0xffd1a96023de2f9f + ((0x811efd7dfbfde9ea + (0xffefef <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0x98b6fb9a9e67ee57 + ((0x7a7f7a1a9fee7e78 + ((0xd5fbfdeba942ef7b + ((0xff6e7ffffff7fbfb + ((0x1ffff + ((0x4008800000000000 + ((0x63c024000c000044 + ((0x40780c4323504500 + ((0x733e1168 + ((0x0 + ((0x4800180000888011 + (0xc780 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0x4000e1080e46008a + ((0xc4101500106e3c22 + ((0x2287020104840180 + ((0x8b4203c462391a8 + ((0x82011888011c3b9f + ((0x6008e1ccf8048145 + ((0xe7c2240a2e1088e4 + ((0x510808500810020e + ((0x8040801040000000 + ((0xc200000002884042 + ((0x1214460314425400 + (0x1c0804 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xa27118aa562006 + ((0xc552b50030ea1420 + ((0x18752a104851388 + ((0x28a4442b0508 + ((0x62315c2d400c391a + ((0x4208c1c8d0412145 + ((0x63c0240a2d010a45 + ((0x51780c532b504708 + ((0xb9588238733e1168 + ((0xc3b8f089028bc462 + ((0x48145a22158a8411 + (0x1ccf80 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xd2a2f118ae56a08e + ((0xc572b51470ee7c22 + ((0x238773f9f69d1788 + ((0xccb5a8bcc62b9da8 + ((0xe6315cff453c7b9f + ((0x6ac8efdffeffff6d + ((0xe7eaad3a2f198be5 + ((0xd17ced5f6b77e78e + ((0x9f7ac6a07f3fdf69 + ((0x807ef69fdd27d1f5 + ((0x1d628ebc320624 + (0x120010 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xf7eb747de3dab1ac + ((0xef7eb58d709b95a7 + ((0x6b87f3e516975fab + ((0x69fdfafd5f7bf7ac + ((0xeefbdfff677c3fff + ((0x5bcbcfffffffffff + ((0x6fecbffaed490b45 + ((0xd77acc5f2bde5f18 + ((0xb1d1d3b4f77f75ff + ((0xe678fc491a8f6cca + ((0x5ad47f6755cede9d + (0x3fcfe6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xd2f2f15defdea38e + ((0xc5f2b54476ef7c26 + ((0xa78773e11695178c + ((0x1ab6adbc662f95ea + ((0x880a8a9a0131bb9f + ((0xbab12c0f7886d0b9 + ((0x1c0edb9dc34ddd38 + ((0xee7a6eebe7d5cd6e + ((0xe2c0c4b73fe77fc + ((0x59860194a1709135 + ((0xed0b9ca9a9f9e073 + (0xcdf78c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xb9dc34ddd38bab12 + ((0xef7afd04f6e1c0ed + ((0x41377fe31fd7f7a8 + ((0x20003a85357c640a + ((0x69bbe737562c2000 + ((0x6a98edc381db73fc + ((0xe7ca2d2eaf5ddffd + ((0xff7aeeffefd5cf0e + ((0xb9db8b3f77fe77fd + ((0x1bb9f0cb4acbec6a + ((0x480a3844a8ad8011 + (0xc0e780 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0x41086741804141 + ((0x7a5f721a18100000 + ((0x7273d8a9a0028b5b + ((0x90107219d17110 + ((0xd6de9fdc8796058f + ((0xea08ecfe7a6c80a3 + ((0xf7c22d2f3f33def7 + ((0x718c3bf0c830a2ee + ((0xaff98d1c48000000 + ((0xfbec54d003cdedff + ((0x5a5c7f2ffdfadc39 + (0x1fcf84 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0xd2f3fb7feffee3cf + ((0x7a7f7a1edeff7d36 + ((0xf7f3fdebbb42ef7b + ((0x7ffefffffffffffa + ((0x1bfff + ((0x4008800000000000 + ((0x63c024000c000044 + ((0xa61000232804c00 + ((0x480ea84b831e2124 + ((0x5b8101a26250c262 + ((0x5b129e5312ccf553 + (0xfccf8d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0x80200004041 + ((0x5053321218000000 + ((0x94f350a180008358 + ((0x14020522c0830950 + ((0xd2141c8c8197d90a + ((0x540d90dc78448001 + ((0x63c424814ca02046 + ((0xa75850733a16df0 + ((0x40013117b71e3924 + ((0xe20000000288220a + ((0x116d1705384a9ca + (0xfc8d4b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0x40a2c88294444ccd + ((0x14e32a76f8863c02 + ((0xb7ff33f2d245b65c + ((0x9eb62dbee6a799fb + ((0x11052000988bf99f + ((0x54e5710000000144 + ((0x46a5808b68b829c2 + ((0x5b75c54f33a76ffe + ((0xb95a823bf73f3d24 + ((0xc3b9f08b4a8bc462 + ((0x5b56de6315cef413 + (0xfdcf8c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0xa21090b0102804 + ((0xc5f2b54470800000 + ((0xa78773e11695178c + ((0x1ab6adbce62f9dea + ((0x30254020c08bfb9f + ((0x6e0cf10000000144 + ((0xe7c22d2a2f91aae5 + ((0x5b7d8d573bf16f8e + ((0xc041b117f73e396d + ((0xe20000000288624a + ((0x1316c71356427dca + (0xdc080d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0xb27b9aba766e47 + ((0x95e1ab72beea1430 + ((0x95ff2352c045b4dc + ((0x9e262daee6af8dfb + ((0xf7357ceedcaff91a + ((0x6eccffdcfcf0116d + ((0xe7c22d2a2f99abe5 + ((0x5b7ccd5f2bf76f8e + ((0xf9dbbb3f773e356d + ((0xbbb9f0cb4acbee6a + ((0x4916db52568ead9b + (0xf0c788 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0x48b6db92bc756edf + ((0xd5f3bf66ffe67e5a + ((0xb7ff73e316d5b7dc + ((0x9eb6adbee6af9dfb + ((0xf7357cffddbffb9f + ((0x90010fdffeffff6d + ((0x18041285c0405410 + ((0x2e6302a2b6804c60 + ((0x4e2eac4b83de21b4 + ((0xbb8703b6e770d377 + ((0x1d439afe320da8 + (0x100010 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0xb9fe3cdff39bef57 + ((0xffffff7efee1c0ed + ((0x263f7ff7ffdff7fe + ((0x1092157089515b40 + ((0x10ce83008283c1cf + ((0xe434302000000082 + ((0xb153400516b6f4be + ((0x2af5b7a7f7a1ede7 + ((0xc641b517bf9ebb24 + ((0xe2400000038c63df + ((0x801e6f7fff7fcde8 + (0xdf62a6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0xdaf7fbffffffefdf + ((0x2a08008107ff7f7e + ((0x800000000024821 + ((0x124109504004 + ((0x84a821220600000 + ((0xc1020c03008250ba + ((0x3140000594625416 + ((0x2ea312a0b6881860 + ((0x149440c301ca2094 + ((0x1c10a10021761895 + ((0x250bb0c4a8a5a206 + (0xe0b508 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0x4049c425454410a8 + ((0x2a2a6885c0063c02 + ((0x2a303de21b42ee21 + ((0x90167189515b04 + ((0x8c4a8aca217181cf + ((0xd10b8e0c788490bb + ((0x7bc436c5dc625456 + ((0xaee312a2b6895c70 + ((0x35b442e383dfafb6 + ((0x5c3efd4db9771c95 + ((0xffebbce5a9edf257 + (0xedffef <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0x6d5dc66545ed11b8 + ((0x3aaf6affcf17bdc7 + ((0x6e38bdfefb6aee77 + ((0x79ffd77d9f59ffec + ((0x296be2207849c7ef + ((0x1bcbc100010001d6 + ((0x4eacbffef94b5f51 + ((0x7feb5afabe9e5e18 + ((0xd5f6f2f3c3de61b6 + ((0xde1ffb2fffff5ad7 + ((0xfffffef7bfeff7d7 + (0xfdffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0x466bcf276d7454ed + ((0x3b6beaa7e91e3f12 + ((0x6e38fdfa9b73fe79 + ((0x10db177199517b44 + ((0xccda8fde2775c1ef + ((0xd1abaecf78ced8bb + ((0x7fc4b6cddc6a5d56 + ((0x6efb1ee3b7d85d7e + ((0x4600e483f3fe31fe + ((0x42000200032453d7 + ((0xb73ba69fba717766 + (0xdc381d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 7 => (0x6cddd6f5d5ed39b8 + ((0xeebf7dddd787bcc3 + ((0xbeff3fe77feeefb7 + ((0x14db1773c9d35b54 + ((0x8c4a8ada2171d9ef + ((0xf10bae0f7886d8bb + ((0xfbc636c5de72d4f6 + ((0x248232a0c0089076 + ((0x17b446e000000000 + ((0x5c1ef10db1771995 + ((0xed8bbceda9fde277 + (0xedf78c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 0 => (0x490c2741005061 + ((0x3a2b6a87c8000000 + ((0xbef83de21b62ee71 + ((0x1cdb177bcbd3dbd4 + ((0x18ce8300a2c3dbef + ((0xb537302000000092 + ((0x18065285d2c6f438 + ((0x2cb7b7a5f729b1e7 + ((0x2fbd4dcf3d8a9a00 + ((0x79ee55d4a175bdbd + ((0x10bb1ece9b4aa6e + (0xee850a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 1 => (0x85def6f4fef5373 + ((0x7a7e328f5f7f3d74 + ((0xfac3f1e112024f6b + ((0x4d90167bdbd3fb94 + ((0x9cce8bdaa3f39fcf + ((0xf53fbe2f7886d8bb + ((0x7bc676c5dee6f47e + ((0x2ee7b3a6f6a9fdf7 + ((0x3fbd47efbbde29b6 + ((0x7dfef18db177bdbd + ((0xed8bbdede9fdea7f + (0xeff7ae <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 2 => (0xff5def6f4fefd3fb + ((0xbe8c03cb0f7fff7f + ((0xdcc48004000648e7 + ((0x3b6e774f3ff4e2fe + ((0xffffbfdff7f7bc70 + ((0xd10beffffbfffbbb + ((0x7fc436cffc725cd6 + ((0x758653e8802e32fe + ((0x749579dc40000000 + ((0xbf91a96023fe3e9f + ((0x6d9ff9d4faadab9f + (0xf0f788 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 3 => (0x6cffcfa7dd6d5eff + ((0xfeff7fffffe7fe5b + ((0x597f3ff7ffefffff + ((0x3ac339f46017 + ((0x1fcfbb4abeee2400 + ((0xf5ffffe8d4b011ff + ((0xfff7f6cffefefdfe + ((0x758a1af08818127f + ((0xbd5ac2b840000000 + ((0x83b9f08b4bafd4f7 + ((0x6d9ffac6bcafa617 + (0xf0f788 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 4 => (0xfefff73def7fb0be + ((0xaf8c81c927effc63 + ((0xcd840004000758a7 + ((0x3b6e7fcd3f7ce6ee + ((0xeffbffff777db870 + ((0x7165fdff9dfffff + ((0xeb1c77e19 + ((0x75febff7eb78f789 + ((0xbfffcffc7f3e1169 + ((0xbffff5dffbfffdff + ((0x1d6396fe220f8c + (0x100000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 5 => (0x6cffdeb7f57d7cfd + ((0xfffbfff7ff87bc43 + ((0x597f7ff3dff7fffd + ((0x20003ac73dfc641f + ((0x39efe321faca2400 + ((0x2ff67120851127d6 + ((0x843bc93eb3dfffb9 + ((0xf58e7bf8cc3eb28f + ((0xc6e5fdd448c0c292 + ((0xbe460f74b7fc7bdf + ((0xfefd6f9ffe7b5fbd + (0x1372b4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 6 => (0xffef9cf7f591fdfd + ((0xbfefa3ef6994eacb + ((0xd9ccf1fc92375eff + ((0x29003ecf3ffce69f + ((0x39efe322feefbc40 + ((0x7d65de0819011fe + ((0x8000eb1cf7f19 + ((0x759e7ff9c97eb389 + ((0xc665f5d478205048 + ((0xfa460304a3fc73df + ((0xb73fe79ffe737fee + (0xde381d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 9, 7 => (0xfb1ff7f9b47f67 + ((0xffdeb3eb3ef00090 + ((0x5947d0a500075bef + ((0x20003ed7bdfc7f1f + ((0xfffff7fcfecfa4c5 + ((0xfff77df62b6801f6 + ((0xbd5fdb9ff7ffffbf + ((0x75cefbfeca3eb3ef + ((0xd6d5f5d47a344000 + ((0xfe50a30023fe7bdf + ((0x11ff3feffb6afee + (0xfe8d5b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 0 => (0xb9ffbfffffbfff77 + ((0xfffffbfbbff5eafd + ((0x7b7ffbffe047ffff + ((0x20903af73dfd751f + ((0xfbffffadfbde258f + ((0xfffff1fcf945a5d7 + ((0xffceffbfffdffffd + ((0x7dffffffff7ff7ef + ((0xffdfffff7fbedb69 + ((0xbff9fbeb6bffffff + ((0x6d9ffbdefebfafbf + (0xf2f798 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 10, 1 => (0xfdfffefff7ffffff + ((0xfffffbfffff7fcef + ((0xfffffdefbb67ffff + ((0xb6db3ff7fdff7f5f + ((0xfffffffffbfffdff + (0xffff9c7fdff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def rightAt (i : Nat) : Nat :=
  (rightAtPacked (i / 64) (i / 8 % 8) >>> (91 * (i % 8))) &&& (0xffffffffffffffff + (0x7ffffff <<< 64))

private def preDecor (i : Nat) : Nat × Nat × Nat :=
  (wireAt i, leftAt i, rightAt i)

private def checkDecor (i : Nat) : Bool := preDecor i == decorate (wireAt i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_0 : span checkDecor 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_8 : span checkDecor 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_16 : span checkDecor 8 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_24 : span checkDecor 8 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_32 : span checkDecor 8 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_40 : span checkDecor 8 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_48 : span checkDecor 8 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_56 : span checkDecor 8 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_64 : span checkDecor 8 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_72 : span checkDecor 8 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_80 : span checkDecor 8 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_88 : span checkDecor 8 88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_96 : span checkDecor 8 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_104 : span checkDecor 8 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_112 : span checkDecor 8 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_120 : span checkDecor 8 120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_128 : span checkDecor 8 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_136 : span checkDecor 8 136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_144 : span checkDecor 8 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_152 : span checkDecor 8 152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_160 : span checkDecor 8 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_168 : span checkDecor 8 168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_176 : span checkDecor 8 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_184 : span checkDecor 8 184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_192 : span checkDecor 8 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_200 : span checkDecor 8 200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_208 : span checkDecor 8 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_216 : span checkDecor 8 216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_224 : span checkDecor 8 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_232 : span checkDecor 8 232 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_240 : span checkDecor 8 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_248 : span checkDecor 8 248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_256 : span checkDecor 8 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_264 : span checkDecor 8 264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_272 : span checkDecor 8 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_280 : span checkDecor 8 280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_288 : span checkDecor 8 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_296 : span checkDecor 8 296 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_304 : span checkDecor 8 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_312 : span checkDecor 8 312 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_320 : span checkDecor 8 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_328 : span checkDecor 8 328 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_336 : span checkDecor 8 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_344 : span checkDecor 8 344 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_352 : span checkDecor 8 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_360 : span checkDecor 8 360 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_368 : span checkDecor 8 368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_376 : span checkDecor 8 376 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_384 : span checkDecor 8 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_392 : span checkDecor 8 392 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_400 : span checkDecor 8 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_408 : span checkDecor 8 408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_416 : span checkDecor 8 416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_424 : span checkDecor 8 424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_432 : span checkDecor 8 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_440 : span checkDecor 8 440 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_448 : span checkDecor 8 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_456 : span checkDecor 8 456 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_464 : span checkDecor 8 464 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_472 : span checkDecor 8 472 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_480 : span checkDecor 8 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_488 : span checkDecor 8 488 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_496 : span checkDecor 8 496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_504 : span checkDecor 8 504 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_512 : span checkDecor 8 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_520 : span checkDecor 8 520 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_528 : span checkDecor 8 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_536 : span checkDecor 8 536 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_544 : span checkDecor 8 544 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_552 : span checkDecor 8 552 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_560 : span checkDecor 8 560 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_568 : span checkDecor 8 568 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_576 : span checkDecor 8 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_584 : span checkDecor 8 584 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_592 : span checkDecor 8 592 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_600 : span checkDecor 8 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_608 : span checkDecor 8 608 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_616 : span checkDecor 8 616 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_624 : span checkDecor 8 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_632 : span checkDecor 8 632 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_640 : span checkDecor 8 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem proj_648 : span checkDecor 4 648 = true := by decide +kernel

private theorem decorRows : ∀ i, 0 ≤ i → i < 652 → checkDecor i = true :=
  (range_split (lo := 0) (mid := 328) (hi := 652)
  (range_split (lo := 0) (mid := 160) (hi := 328)
    (range_split (lo := 0) (mid := 80) (hi := 160)
      (range_split (lo := 0) (mid := 40) (hi := 80)
        (range_split (lo := 0) (mid := 16) (hi := 40)
          (range_split (lo := 0) (mid := 8) (hi := 16)
            (span_ok proj_0)
            (span_ok proj_8))
          (range_split (lo := 16) (mid := 24) (hi := 40)
            (span_ok proj_16)
            (range_split (lo := 24) (mid := 32) (hi := 40)
              (span_ok proj_24)
              (span_ok proj_32))))
        (range_split (lo := 40) (mid := 56) (hi := 80)
          (range_split (lo := 40) (mid := 48) (hi := 56)
            (span_ok proj_40)
            (span_ok proj_48))
          (range_split (lo := 56) (mid := 64) (hi := 80)
            (span_ok proj_56)
            (range_split (lo := 64) (mid := 72) (hi := 80)
              (span_ok proj_64)
              (span_ok proj_72)))))
      (range_split (lo := 80) (mid := 120) (hi := 160)
        (range_split (lo := 80) (mid := 96) (hi := 120)
          (range_split (lo := 80) (mid := 88) (hi := 96)
            (span_ok proj_80)
            (span_ok proj_88))
          (range_split (lo := 96) (mid := 104) (hi := 120)
            (span_ok proj_96)
            (range_split (lo := 104) (mid := 112) (hi := 120)
              (span_ok proj_104)
              (span_ok proj_112))))
        (range_split (lo := 120) (mid := 136) (hi := 160)
          (range_split (lo := 120) (mid := 128) (hi := 136)
            (span_ok proj_120)
            (span_ok proj_128))
          (range_split (lo := 136) (mid := 144) (hi := 160)
            (span_ok proj_136)
            (range_split (lo := 144) (mid := 152) (hi := 160)
              (span_ok proj_144)
              (span_ok proj_152))))))
    (range_split (lo := 160) (mid := 240) (hi := 328)
      (range_split (lo := 160) (mid := 200) (hi := 240)
        (range_split (lo := 160) (mid := 176) (hi := 200)
          (range_split (lo := 160) (mid := 168) (hi := 176)
            (span_ok proj_160)
            (span_ok proj_168))
          (range_split (lo := 176) (mid := 184) (hi := 200)
            (span_ok proj_176)
            (range_split (lo := 184) (mid := 192) (hi := 200)
              (span_ok proj_184)
              (span_ok proj_192))))
        (range_split (lo := 200) (mid := 216) (hi := 240)
          (range_split (lo := 200) (mid := 208) (hi := 216)
            (span_ok proj_200)
            (span_ok proj_208))
          (range_split (lo := 216) (mid := 224) (hi := 240)
            (span_ok proj_216)
            (range_split (lo := 224) (mid := 232) (hi := 240)
              (span_ok proj_224)
              (span_ok proj_232)))))
      (range_split (lo := 240) (mid := 280) (hi := 328)
        (range_split (lo := 240) (mid := 256) (hi := 280)
          (range_split (lo := 240) (mid := 248) (hi := 256)
            (span_ok proj_240)
            (span_ok proj_248))
          (range_split (lo := 256) (mid := 264) (hi := 280)
            (span_ok proj_256)
            (range_split (lo := 264) (mid := 272) (hi := 280)
              (span_ok proj_264)
              (span_ok proj_272))))
        (range_split (lo := 280) (mid := 304) (hi := 328)
          (range_split (lo := 280) (mid := 288) (hi := 304)
            (span_ok proj_280)
            (range_split (lo := 288) (mid := 296) (hi := 304)
              (span_ok proj_288)
              (span_ok proj_296)))
          (range_split (lo := 304) (mid := 312) (hi := 328)
            (span_ok proj_304)
            (range_split (lo := 312) (mid := 320) (hi := 328)
              (span_ok proj_312)
              (span_ok proj_320)))))))
  (range_split (lo := 328) (mid := 488) (hi := 652)
    (range_split (lo := 328) (mid := 408) (hi := 488)
      (range_split (lo := 328) (mid := 368) (hi := 408)
        (range_split (lo := 328) (mid := 344) (hi := 368)
          (range_split (lo := 328) (mid := 336) (hi := 344)
            (span_ok proj_328)
            (span_ok proj_336))
          (range_split (lo := 344) (mid := 352) (hi := 368)
            (span_ok proj_344)
            (range_split (lo := 352) (mid := 360) (hi := 368)
              (span_ok proj_352)
              (span_ok proj_360))))
        (range_split (lo := 368) (mid := 384) (hi := 408)
          (range_split (lo := 368) (mid := 376) (hi := 384)
            (span_ok proj_368)
            (span_ok proj_376))
          (range_split (lo := 384) (mid := 392) (hi := 408)
            (span_ok proj_384)
            (range_split (lo := 392) (mid := 400) (hi := 408)
              (span_ok proj_392)
              (span_ok proj_400)))))
      (range_split (lo := 408) (mid := 448) (hi := 488)
        (range_split (lo := 408) (mid := 424) (hi := 448)
          (range_split (lo := 408) (mid := 416) (hi := 424)
            (span_ok proj_408)
            (span_ok proj_416))
          (range_split (lo := 424) (mid := 432) (hi := 448)
            (span_ok proj_424)
            (range_split (lo := 432) (mid := 440) (hi := 448)
              (span_ok proj_432)
              (span_ok proj_440))))
        (range_split (lo := 448) (mid := 464) (hi := 488)
          (range_split (lo := 448) (mid := 456) (hi := 464)
            (span_ok proj_448)
            (span_ok proj_456))
          (range_split (lo := 464) (mid := 472) (hi := 488)
            (span_ok proj_464)
            (range_split (lo := 472) (mid := 480) (hi := 488)
              (span_ok proj_472)
              (span_ok proj_480))))))
    (range_split (lo := 488) (mid := 568) (hi := 652)
      (range_split (lo := 488) (mid := 528) (hi := 568)
        (range_split (lo := 488) (mid := 504) (hi := 528)
          (range_split (lo := 488) (mid := 496) (hi := 504)
            (span_ok proj_488)
            (span_ok proj_496))
          (range_split (lo := 504) (mid := 512) (hi := 528)
            (span_ok proj_504)
            (range_split (lo := 512) (mid := 520) (hi := 528)
              (span_ok proj_512)
              (span_ok proj_520))))
        (range_split (lo := 528) (mid := 544) (hi := 568)
          (range_split (lo := 528) (mid := 536) (hi := 544)
            (span_ok proj_528)
            (span_ok proj_536))
          (range_split (lo := 544) (mid := 552) (hi := 568)
            (span_ok proj_544)
            (range_split (lo := 552) (mid := 560) (hi := 568)
              (span_ok proj_552)
              (span_ok proj_560)))))
      (range_split (lo := 568) (mid := 608) (hi := 652)
        (range_split (lo := 568) (mid := 584) (hi := 608)
          (range_split (lo := 568) (mid := 576) (hi := 584)
            (span_ok proj_568)
            (span_ok proj_576))
          (range_split (lo := 584) (mid := 592) (hi := 608)
            (span_ok proj_584)
            (range_split (lo := 592) (mid := 600) (hi := 608)
              (span_ok proj_592)
              (span_ok proj_600))))
        (range_split (lo := 608) (mid := 632) (hi := 652)
          (range_split (lo := 608) (mid := 616) (hi := 632)
            (span_ok proj_608)
            (range_split (lo := 616) (mid := 624) (hi := 632)
              (span_ok proj_616)
              (span_ok proj_624)))
          (range_split (lo := 632) (mid := 640) (hi := 652)
            (span_ok proj_632)
            (range_split (lo := 640) (mid := 648) (hi := 652)
              (span_ok proj_640)
              (span_ok proj_648))))))))

private def decorAt (i : Nat) : Nat × Nat × Nat :=
  if i < 652 then preDecor i else decorate (wireAt i)

private theorem decorAt_eq (i : Nat) : decorAt i = decorate (wireAt i) := by
  by_cases hi : i < 652
  · have hc := decorRows i (Nat.zero_le _) hi
    simpa only [checkDecor, beq_iff_eq, decorAt, if_pos hi] using hc
  · simp only [decorAt, if_neg hi]

private def decodeDecor : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, w => decorAt (w &&& 1023) :: decodeDecor n (w >>> 10)

private theorem decodeDecor_eq (n w : Nat) : decodeDecor n w = (decodeWords n w).map decorate := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [decodeDecor, decodeWords, List.map_cons, decorAt_eq, ih]

private def SD (s i : Nat) : List (Nat × Nat × Nat) :=
  let w := dataAt s i
  decodeDecor (w &&& 15) (w >>> 4)

private theorem SD_eq (s i : Nat) : SD s i = (S s i).map decorate := by
  unfold SD S
  rw [decodeDecor_eq]

private def rejects (s : Nat) (ws : List Nat) : Bool :=
  if s = 0 then !(ws == [goal]) else found S N idx s ws

private def checkState : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dom_63 pMask s (s + 2 - dws.length) dws
      (fun dzs => !(rejects s (dzs.map Prod.fst))))

private theorem goal_mask : goal &&& dom_63 = goal := by decide +kernel

private theorem pairsOK :
    pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
      !(goal &&& dom_63).testBit p.1 && (goal &&& dom_63).testBit p.2) = true := by
  decide +kernel

private theorem statesSound {cap : Nat} (checked : ∀ s ≤ cap, ∀ i < N s, checkState s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dom_63 goal s (S s i) := by
  have hd : dom_63 &&& mask256 = dom_63 := by decide +kernel
  have hrL : ∀ r ∈ leftRows, dom_63.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have h := List.all_eq_true.1 pairsOK p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  have hrR : ∀ r ∈ rightRows, dom_63.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have h := List.all_eq_true.1 pairsOK p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi h
    have hb := checked s hs i hi
    cases s with
    | zero => simp [checkState, zero_done h rfl] at hb
    | succ s =>
      let F (zs : List Nat) : Bool := coversP pairs s zs && !(rejects s zs)
      have hfun (zs : List Nat) (hz : RunD dom_63 goal s zs) : F zs = true := by
        have hc : coversP pairs s zs = true := coversP_ok hd pairs pairsOK (by rwa [goal_mask])
        by_cases h0 : s = 0
        · subst s
          have he : zs = [goal] := zero_done hz rfl
          subst zs
          simp [F, rejects, hc]
        · have hf : found S N idx s zs = false := by
            cases he : found S N idx s zs with
            | false => rfl
            | true =>
              simp only [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at he
              exact absurd (Run.perm he.2 hz) (ih s (by omega) (by omega) _ he.1)
          simp [F, rejects, h0, hc, hf]
      have hN := nextD_complete h s rfl _ (List.Perm.refl _) F hfun
      simp only [checkState, SD_eq, List.length_map, pMask] at hb
      have hdecor : decorate = (fun w => (w, projBit (pairs.map Prod.fst) w,
          projBit (pairs.map Prod.snd) w)) := rfl
      rw [hdecor, nextD_cov_eq, nextD_decor_eq hd pairs hrL hrR] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s
          (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          !(rejects s ((zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst))) = F := by
        funext zs
        rw [coversD_eq]
        simp [F, List.map_map, Function.comp_def]
      rw [hFeq, hN] at hb
      contradiction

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
private theorem check_4_0 : span (checkState 4) 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_8 : span (checkState 4) 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_16 : span (checkState 4) 2 16 = true := by decide +kernel
private theorem rows_4 : ∀ i, 0 ≤ i → i < 18 → checkState 4 i = true :=
  (range_split (lo := 0) (mid := 8) (hi := 18)
  (span_ok check_4_0)
  (range_split (lo := 8) (mid := 16) (hi := 18)
    (span_ok check_4_8)
    (span_ok check_4_16)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_0 : span (checkState 5) 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_8 : span (checkState 5) 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_16 : span (checkState 5) 8 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_24 : span (checkState 5) 8 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_32 : span (checkState 5) 8 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_40 : span (checkState 5) 8 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_48 : span (checkState 5) 8 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_56 : span (checkState 5) 8 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_64 : span (checkState 5) 8 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_72 : span (checkState 5) 8 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_80 : span (checkState 5) 8 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_88 : span (checkState 5) 8 88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_96 : span (checkState 5) 8 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_104 : span (checkState 5) 8 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_112 : span (checkState 5) 8 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_120 : span (checkState 5) 8 120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_128 : span (checkState 5) 8 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_136 : span (checkState 5) 8 136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_144 : span (checkState 5) 8 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_152 : span (checkState 5) 8 152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_160 : span (checkState 5) 8 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_168 : span (checkState 5) 8 168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_176 : span (checkState 5) 8 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_184 : span (checkState 5) 8 184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_192 : span (checkState 5) 8 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_200 : span (checkState 5) 8 200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_208 : span (checkState 5) 8 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_216 : span (checkState 5) 8 216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_224 : span (checkState 5) 8 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_232 : span (checkState 5) 8 232 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_240 : span (checkState 5) 8 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_248 : span (checkState 5) 8 248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_256 : span (checkState 5) 8 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_264 : span (checkState 5) 8 264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_272 : span (checkState 5) 8 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_280 : span (checkState 5) 8 280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_288 : span (checkState 5) 8 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_296 : span (checkState 5) 8 296 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_304 : span (checkState 5) 8 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_312 : span (checkState 5) 8 312 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_320 : span (checkState 5) 8 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_328 : span (checkState 5) 8 328 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_336 : span (checkState 5) 8 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_344 : span (checkState 5) 8 344 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_352 : span (checkState 5) 8 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_360 : span (checkState 5) 6 360 = true := by decide +kernel
private theorem rows_5 : ∀ i, 0 ≤ i → i < 366 → checkState 5 i = true :=
  (range_split (lo := 0) (mid := 184) (hi := 366)
  (range_split (lo := 0) (mid := 88) (hi := 184)
    (range_split (lo := 0) (mid := 40) (hi := 88)
      (range_split (lo := 0) (mid := 16) (hi := 40)
        (range_split (lo := 0) (mid := 8) (hi := 16)
          (span_ok check_5_0)
          (span_ok check_5_8))
        (range_split (lo := 16) (mid := 24) (hi := 40)
          (span_ok check_5_16)
          (range_split (lo := 24) (mid := 32) (hi := 40)
            (span_ok check_5_24)
            (span_ok check_5_32))))
      (range_split (lo := 40) (mid := 64) (hi := 88)
        (range_split (lo := 40) (mid := 48) (hi := 64)
          (span_ok check_5_40)
          (range_split (lo := 48) (mid := 56) (hi := 64)
            (span_ok check_5_48)
            (span_ok check_5_56)))
        (range_split (lo := 64) (mid := 72) (hi := 88)
          (span_ok check_5_64)
          (range_split (lo := 72) (mid := 80) (hi := 88)
            (span_ok check_5_72)
            (span_ok check_5_80)))))
    (range_split (lo := 88) (mid := 136) (hi := 184)
      (range_split (lo := 88) (mid := 112) (hi := 136)
        (range_split (lo := 88) (mid := 96) (hi := 112)
          (span_ok check_5_88)
          (range_split (lo := 96) (mid := 104) (hi := 112)
            (span_ok check_5_96)
            (span_ok check_5_104)))
        (range_split (lo := 112) (mid := 120) (hi := 136)
          (span_ok check_5_112)
          (range_split (lo := 120) (mid := 128) (hi := 136)
            (span_ok check_5_120)
            (span_ok check_5_128))))
      (range_split (lo := 136) (mid := 160) (hi := 184)
        (range_split (lo := 136) (mid := 144) (hi := 160)
          (span_ok check_5_136)
          (range_split (lo := 144) (mid := 152) (hi := 160)
            (span_ok check_5_144)
            (span_ok check_5_152)))
        (range_split (lo := 160) (mid := 168) (hi := 184)
          (span_ok check_5_160)
          (range_split (lo := 168) (mid := 176) (hi := 184)
            (span_ok check_5_168)
            (span_ok check_5_176))))))
  (range_split (lo := 184) (mid := 272) (hi := 366)
    (range_split (lo := 184) (mid := 224) (hi := 272)
      (range_split (lo := 184) (mid := 200) (hi := 224)
        (range_split (lo := 184) (mid := 192) (hi := 200)
          (span_ok check_5_184)
          (span_ok check_5_192))
        (range_split (lo := 200) (mid := 208) (hi := 224)
          (span_ok check_5_200)
          (range_split (lo := 208) (mid := 216) (hi := 224)
            (span_ok check_5_208)
            (span_ok check_5_216))))
      (range_split (lo := 224) (mid := 248) (hi := 272)
        (range_split (lo := 224) (mid := 232) (hi := 248)
          (span_ok check_5_224)
          (range_split (lo := 232) (mid := 240) (hi := 248)
            (span_ok check_5_232)
            (span_ok check_5_240)))
        (range_split (lo := 248) (mid := 256) (hi := 272)
          (span_ok check_5_248)
          (range_split (lo := 256) (mid := 264) (hi := 272)
            (span_ok check_5_256)
            (span_ok check_5_264)))))
    (range_split (lo := 272) (mid := 320) (hi := 366)
      (range_split (lo := 272) (mid := 296) (hi := 320)
        (range_split (lo := 272) (mid := 280) (hi := 296)
          (span_ok check_5_272)
          (range_split (lo := 280) (mid := 288) (hi := 296)
            (span_ok check_5_280)
            (span_ok check_5_288)))
        (range_split (lo := 296) (mid := 304) (hi := 320)
          (span_ok check_5_296)
          (range_split (lo := 304) (mid := 312) (hi := 320)
            (span_ok check_5_304)
            (span_ok check_5_312))))
      (range_split (lo := 320) (mid := 344) (hi := 366)
        (range_split (lo := 320) (mid := 328) (hi := 344)
          (span_ok check_5_320)
          (range_split (lo := 328) (mid := 336) (hi := 344)
            (span_ok check_5_328)
            (span_ok check_5_336)))
        (range_split (lo := 344) (mid := 352) (hi := 366)
          (span_ok check_5_344)
          (range_split (lo := 352) (mid := 360) (hi := 366)
            (span_ok check_5_352)
            (span_ok check_5_360)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_0 : span (checkState 6) 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_8 : span (checkState 6) 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_16 : span (checkState 6) 8 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_24 : span (checkState 6) 8 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_32 : span (checkState 6) 8 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_40 : span (checkState 6) 8 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_48 : span (checkState 6) 8 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_56 : span (checkState 6) 8 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_64 : span (checkState 6) 8 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_72 : span (checkState 6) 8 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_80 : span (checkState 6) 8 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_88 : span (checkState 6) 8 88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_96 : span (checkState 6) 8 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_104 : span (checkState 6) 8 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_112 : span (checkState 6) 8 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_120 : span (checkState 6) 8 120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_128 : span (checkState 6) 8 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_136 : span (checkState 6) 8 136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_144 : span (checkState 6) 8 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_152 : span (checkState 6) 8 152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_160 : span (checkState 6) 8 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_168 : span (checkState 6) 8 168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_176 : span (checkState 6) 8 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_184 : span (checkState 6) 8 184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_192 : span (checkState 6) 8 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_200 : span (checkState 6) 8 200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_208 : span (checkState 6) 8 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_216 : span (checkState 6) 8 216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_224 : span (checkState 6) 8 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_232 : span (checkState 6) 8 232 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_240 : span (checkState 6) 8 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_248 : span (checkState 6) 8 248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_256 : span (checkState 6) 8 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_264 : span (checkState 6) 8 264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_272 : span (checkState 6) 8 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_280 : span (checkState 6) 8 280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_288 : span (checkState 6) 8 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_296 : span (checkState 6) 8 296 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_304 : span (checkState 6) 8 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_312 : span (checkState 6) 8 312 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_320 : span (checkState 6) 8 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_328 : span (checkState 6) 8 328 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_336 : span (checkState 6) 8 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_344 : span (checkState 6) 8 344 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_352 : span (checkState 6) 8 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_360 : span (checkState 6) 8 360 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_368 : span (checkState 6) 8 368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_376 : span (checkState 6) 8 376 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_384 : span (checkState 6) 8 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_392 : span (checkState 6) 8 392 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_400 : span (checkState 6) 8 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_408 : span (checkState 6) 8 408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_416 : span (checkState 6) 8 416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_424 : span (checkState 6) 8 424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_432 : span (checkState 6) 8 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_440 : span (checkState 6) 8 440 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_448 : span (checkState 6) 8 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_456 : span (checkState 6) 8 456 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_464 : span (checkState 6) 8 464 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_472 : span (checkState 6) 8 472 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_480 : span (checkState 6) 8 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_488 : span (checkState 6) 8 488 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_496 : span (checkState 6) 8 496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_504 : span (checkState 6) 8 504 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_512 : span (checkState 6) 8 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_520 : span (checkState 6) 8 520 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_528 : span (checkState 6) 8 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_536 : span (checkState 6) 8 536 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_544 : span (checkState 6) 8 544 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_552 : span (checkState 6) 8 552 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_560 : span (checkState 6) 8 560 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_568 : span (checkState 6) 8 568 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_576 : span (checkState 6) 8 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_584 : span (checkState 6) 8 584 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_592 : span (checkState 6) 8 592 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_600 : span (checkState 6) 8 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_608 : span (checkState 6) 8 608 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_616 : span (checkState 6) 8 616 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_624 : span (checkState 6) 8 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_632 : span (checkState 6) 8 632 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_640 : span (checkState 6) 8 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_648 : span (checkState 6) 8 648 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_656 : span (checkState 6) 8 656 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_664 : span (checkState 6) 8 664 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_672 : span (checkState 6) 8 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_680 : span (checkState 6) 8 680 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_688 : span (checkState 6) 8 688 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_696 : span (checkState 6) 8 696 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_704 : span (checkState 6) 8 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_712 : span (checkState 6) 8 712 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_720 : span (checkState 6) 8 720 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_728 : span (checkState 6) 8 728 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_736 : span (checkState 6) 8 736 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_744 : span (checkState 6) 8 744 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_752 : span (checkState 6) 8 752 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_760 : span (checkState 6) 8 760 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_768 : span (checkState 6) 8 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_776 : span (checkState 6) 8 776 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_784 : span (checkState 6) 8 784 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_792 : span (checkState 6) 8 792 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_800 : span (checkState 6) 8 800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_808 : span (checkState 6) 8 808 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_816 : span (checkState 6) 8 816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_824 : span (checkState 6) 8 824 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_832 : span (checkState 6) 8 832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_840 : span (checkState 6) 8 840 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_848 : span (checkState 6) 8 848 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_856 : span (checkState 6) 8 856 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_864 : span (checkState 6) 8 864 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_872 : span (checkState 6) 8 872 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_880 : span (checkState 6) 8 880 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_888 : span (checkState 6) 8 888 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_896 : span (checkState 6) 8 896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_904 : span (checkState 6) 8 904 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_912 : span (checkState 6) 8 912 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_920 : span (checkState 6) 8 920 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_928 : span (checkState 6) 8 928 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_936 : span (checkState 6) 8 936 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_944 : span (checkState 6) 8 944 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_952 : span (checkState 6) 8 952 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_960 : span (checkState 6) 8 960 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_968 : span (checkState 6) 8 968 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_976 : span (checkState 6) 8 976 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_984 : span (checkState 6) 8 984 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_992 : span (checkState 6) 8 992 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1000 : span (checkState 6) 8 1000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1008 : span (checkState 6) 8 1008 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1016 : span (checkState 6) 8 1016 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1024 : span (checkState 6) 8 1024 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1032 : span (checkState 6) 8 1032 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1040 : span (checkState 6) 8 1040 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1048 : span (checkState 6) 8 1048 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1056 : span (checkState 6) 8 1056 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1064 : span (checkState 6) 8 1064 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1072 : span (checkState 6) 8 1072 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1080 : span (checkState 6) 8 1080 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1088 : span (checkState 6) 8 1088 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1096 : span (checkState 6) 8 1096 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1104 : span (checkState 6) 8 1104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1112 : span (checkState 6) 8 1112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1120 : span (checkState 6) 8 1120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1128 : span (checkState 6) 8 1128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1136 : span (checkState 6) 8 1136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1144 : span (checkState 6) 8 1144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1152 : span (checkState 6) 8 1152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1160 : span (checkState 6) 8 1160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1168 : span (checkState 6) 8 1168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1176 : span (checkState 6) 8 1176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1184 : span (checkState 6) 8 1184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1192 : span (checkState 6) 8 1192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1200 : span (checkState 6) 8 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1208 : span (checkState 6) 8 1208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1216 : span (checkState 6) 8 1216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1224 : span (checkState 6) 8 1224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1232 : span (checkState 6) 8 1232 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1240 : span (checkState 6) 8 1240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1248 : span (checkState 6) 8 1248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1256 : span (checkState 6) 8 1256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1264 : span (checkState 6) 8 1264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1272 : span (checkState 6) 8 1272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1280 : span (checkState 6) 8 1280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1288 : span (checkState 6) 8 1288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1296 : span (checkState 6) 8 1296 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1304 : span (checkState 6) 8 1304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1312 : span (checkState 6) 8 1312 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1320 : span (checkState 6) 8 1320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1328 : span (checkState 6) 8 1328 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1336 : span (checkState 6) 8 1336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1344 : span (checkState 6) 8 1344 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1352 : span (checkState 6) 8 1352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1360 : span (checkState 6) 8 1360 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1368 : span (checkState 6) 8 1368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1376 : span (checkState 6) 8 1376 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1384 : span (checkState 6) 8 1384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1392 : span (checkState 6) 8 1392 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1400 : span (checkState 6) 8 1400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1408 : span (checkState 6) 8 1408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1416 : span (checkState 6) 1 1416 = true := by decide +kernel
private theorem rows_6 : ∀ i, 0 ≤ i → i < 1417 → checkState 6 i = true :=
  (range_split (lo := 0) (mid := 712) (hi := 1417)
  (range_split (lo := 0) (mid := 352) (hi := 712)
    (range_split (lo := 0) (mid := 176) (hi := 352)
      (range_split (lo := 0) (mid := 88) (hi := 176)
        (range_split (lo := 0) (mid := 40) (hi := 88)
          (range_split (lo := 0) (mid := 16) (hi := 40)
            (range_split (lo := 0) (mid := 8) (hi := 16)
              (span_ok check_6_0)
              (span_ok check_6_8))
            (range_split (lo := 16) (mid := 24) (hi := 40)
              (span_ok check_6_16)
              (range_split (lo := 24) (mid := 32) (hi := 40)
                (span_ok check_6_24)
                (span_ok check_6_32))))
          (range_split (lo := 40) (mid := 64) (hi := 88)
            (range_split (lo := 40) (mid := 48) (hi := 64)
              (span_ok check_6_40)
              (range_split (lo := 48) (mid := 56) (hi := 64)
                (span_ok check_6_48)
                (span_ok check_6_56)))
            (range_split (lo := 64) (mid := 72) (hi := 88)
              (span_ok check_6_64)
              (range_split (lo := 72) (mid := 80) (hi := 88)
                (span_ok check_6_72)
                (span_ok check_6_80)))))
        (range_split (lo := 88) (mid := 128) (hi := 176)
          (range_split (lo := 88) (mid := 104) (hi := 128)
            (range_split (lo := 88) (mid := 96) (hi := 104)
              (span_ok check_6_88)
              (span_ok check_6_96))
            (range_split (lo := 104) (mid := 112) (hi := 128)
              (span_ok check_6_104)
              (range_split (lo := 112) (mid := 120) (hi := 128)
                (span_ok check_6_112)
                (span_ok check_6_120))))
          (range_split (lo := 128) (mid := 152) (hi := 176)
            (range_split (lo := 128) (mid := 136) (hi := 152)
              (span_ok check_6_128)
              (range_split (lo := 136) (mid := 144) (hi := 152)
                (span_ok check_6_136)
                (span_ok check_6_144)))
            (range_split (lo := 152) (mid := 160) (hi := 176)
              (span_ok check_6_152)
              (range_split (lo := 160) (mid := 168) (hi := 176)
                (span_ok check_6_160)
                (span_ok check_6_168))))))
      (range_split (lo := 176) (mid := 264) (hi := 352)
        (range_split (lo := 176) (mid := 216) (hi := 264)
          (range_split (lo := 176) (mid := 192) (hi := 216)
            (range_split (lo := 176) (mid := 184) (hi := 192)
              (span_ok check_6_176)
              (span_ok check_6_184))
            (range_split (lo := 192) (mid := 200) (hi := 216)
              (span_ok check_6_192)
              (range_split (lo := 200) (mid := 208) (hi := 216)
                (span_ok check_6_200)
                (span_ok check_6_208))))
          (range_split (lo := 216) (mid := 240) (hi := 264)
            (range_split (lo := 216) (mid := 224) (hi := 240)
              (span_ok check_6_216)
              (range_split (lo := 224) (mid := 232) (hi := 240)
                (span_ok check_6_224)
                (span_ok check_6_232)))
            (range_split (lo := 240) (mid := 248) (hi := 264)
              (span_ok check_6_240)
              (range_split (lo := 248) (mid := 256) (hi := 264)
                (span_ok check_6_248)
                (span_ok check_6_256)))))
        (range_split (lo := 264) (mid := 304) (hi := 352)
          (range_split (lo := 264) (mid := 280) (hi := 304)
            (range_split (lo := 264) (mid := 272) (hi := 280)
              (span_ok check_6_264)
              (span_ok check_6_272))
            (range_split (lo := 280) (mid := 288) (hi := 304)
              (span_ok check_6_280)
              (range_split (lo := 288) (mid := 296) (hi := 304)
                (span_ok check_6_288)
                (span_ok check_6_296))))
          (range_split (lo := 304) (mid := 328) (hi := 352)
            (range_split (lo := 304) (mid := 312) (hi := 328)
              (span_ok check_6_304)
              (range_split (lo := 312) (mid := 320) (hi := 328)
                (span_ok check_6_312)
                (span_ok check_6_320)))
            (range_split (lo := 328) (mid := 336) (hi := 352)
              (span_ok check_6_328)
              (range_split (lo := 336) (mid := 344) (hi := 352)
                (span_ok check_6_336)
                (span_ok check_6_344)))))))
    (range_split (lo := 352) (mid := 528) (hi := 712)
      (range_split (lo := 352) (mid := 440) (hi := 528)
        (range_split (lo := 352) (mid := 392) (hi := 440)
          (range_split (lo := 352) (mid := 368) (hi := 392)
            (range_split (lo := 352) (mid := 360) (hi := 368)
              (span_ok check_6_352)
              (span_ok check_6_360))
            (range_split (lo := 368) (mid := 376) (hi := 392)
              (span_ok check_6_368)
              (range_split (lo := 376) (mid := 384) (hi := 392)
                (span_ok check_6_376)
                (span_ok check_6_384))))
          (range_split (lo := 392) (mid := 416) (hi := 440)
            (range_split (lo := 392) (mid := 400) (hi := 416)
              (span_ok check_6_392)
              (range_split (lo := 400) (mid := 408) (hi := 416)
                (span_ok check_6_400)
                (span_ok check_6_408)))
            (range_split (lo := 416) (mid := 424) (hi := 440)
              (span_ok check_6_416)
              (range_split (lo := 424) (mid := 432) (hi := 440)
                (span_ok check_6_424)
                (span_ok check_6_432)))))
        (range_split (lo := 440) (mid := 480) (hi := 528)
          (range_split (lo := 440) (mid := 456) (hi := 480)
            (range_split (lo := 440) (mid := 448) (hi := 456)
              (span_ok check_6_440)
              (span_ok check_6_448))
            (range_split (lo := 456) (mid := 464) (hi := 480)
              (span_ok check_6_456)
              (range_split (lo := 464) (mid := 472) (hi := 480)
                (span_ok check_6_464)
                (span_ok check_6_472))))
          (range_split (lo := 480) (mid := 504) (hi := 528)
            (range_split (lo := 480) (mid := 488) (hi := 504)
              (span_ok check_6_480)
              (range_split (lo := 488) (mid := 496) (hi := 504)
                (span_ok check_6_488)
                (span_ok check_6_496)))
            (range_split (lo := 504) (mid := 512) (hi := 528)
              (span_ok check_6_504)
              (range_split (lo := 512) (mid := 520) (hi := 528)
                (span_ok check_6_512)
                (span_ok check_6_520))))))
      (range_split (lo := 528) (mid := 616) (hi := 712)
        (range_split (lo := 528) (mid := 568) (hi := 616)
          (range_split (lo := 528) (mid := 544) (hi := 568)
            (range_split (lo := 528) (mid := 536) (hi := 544)
              (span_ok check_6_528)
              (span_ok check_6_536))
            (range_split (lo := 544) (mid := 552) (hi := 568)
              (span_ok check_6_544)
              (range_split (lo := 552) (mid := 560) (hi := 568)
                (span_ok check_6_552)
                (span_ok check_6_560))))
          (range_split (lo := 568) (mid := 592) (hi := 616)
            (range_split (lo := 568) (mid := 576) (hi := 592)
              (span_ok check_6_568)
              (range_split (lo := 576) (mid := 584) (hi := 592)
                (span_ok check_6_576)
                (span_ok check_6_584)))
            (range_split (lo := 592) (mid := 600) (hi := 616)
              (span_ok check_6_592)
              (range_split (lo := 600) (mid := 608) (hi := 616)
                (span_ok check_6_600)
                (span_ok check_6_608)))))
        (range_split (lo := 616) (mid := 664) (hi := 712)
          (range_split (lo := 616) (mid := 640) (hi := 664)
            (range_split (lo := 616) (mid := 624) (hi := 640)
              (span_ok check_6_616)
              (range_split (lo := 624) (mid := 632) (hi := 640)
                (span_ok check_6_624)
                (span_ok check_6_632)))
            (range_split (lo := 640) (mid := 648) (hi := 664)
              (span_ok check_6_640)
              (range_split (lo := 648) (mid := 656) (hi := 664)
                (span_ok check_6_648)
                (span_ok check_6_656))))
          (range_split (lo := 664) (mid := 688) (hi := 712)
            (range_split (lo := 664) (mid := 672) (hi := 688)
              (span_ok check_6_664)
              (range_split (lo := 672) (mid := 680) (hi := 688)
                (span_ok check_6_672)
                (span_ok check_6_680)))
            (range_split (lo := 688) (mid := 696) (hi := 712)
              (span_ok check_6_688)
              (range_split (lo := 696) (mid := 704) (hi := 712)
                (span_ok check_6_696)
                (span_ok check_6_704))))))))
  (range_split (lo := 712) (mid := 1064) (hi := 1417)
    (range_split (lo := 712) (mid := 888) (hi := 1064)
      (range_split (lo := 712) (mid := 800) (hi := 888)
        (range_split (lo := 712) (mid := 752) (hi := 800)
          (range_split (lo := 712) (mid := 728) (hi := 752)
            (range_split (lo := 712) (mid := 720) (hi := 728)
              (span_ok check_6_712)
              (span_ok check_6_720))
            (range_split (lo := 728) (mid := 736) (hi := 752)
              (span_ok check_6_728)
              (range_split (lo := 736) (mid := 744) (hi := 752)
                (span_ok check_6_736)
                (span_ok check_6_744))))
          (range_split (lo := 752) (mid := 776) (hi := 800)
            (range_split (lo := 752) (mid := 760) (hi := 776)
              (span_ok check_6_752)
              (range_split (lo := 760) (mid := 768) (hi := 776)
                (span_ok check_6_760)
                (span_ok check_6_768)))
            (range_split (lo := 776) (mid := 784) (hi := 800)
              (span_ok check_6_776)
              (range_split (lo := 784) (mid := 792) (hi := 800)
                (span_ok check_6_784)
                (span_ok check_6_792)))))
        (range_split (lo := 800) (mid := 840) (hi := 888)
          (range_split (lo := 800) (mid := 816) (hi := 840)
            (range_split (lo := 800) (mid := 808) (hi := 816)
              (span_ok check_6_800)
              (span_ok check_6_808))
            (range_split (lo := 816) (mid := 824) (hi := 840)
              (span_ok check_6_816)
              (range_split (lo := 824) (mid := 832) (hi := 840)
                (span_ok check_6_824)
                (span_ok check_6_832))))
          (range_split (lo := 840) (mid := 864) (hi := 888)
            (range_split (lo := 840) (mid := 848) (hi := 864)
              (span_ok check_6_840)
              (range_split (lo := 848) (mid := 856) (hi := 864)
                (span_ok check_6_848)
                (span_ok check_6_856)))
            (range_split (lo := 864) (mid := 872) (hi := 888)
              (span_ok check_6_864)
              (range_split (lo := 872) (mid := 880) (hi := 888)
                (span_ok check_6_872)
                (span_ok check_6_880))))))
      (range_split (lo := 888) (mid := 976) (hi := 1064)
        (range_split (lo := 888) (mid := 928) (hi := 976)
          (range_split (lo := 888) (mid := 904) (hi := 928)
            (range_split (lo := 888) (mid := 896) (hi := 904)
              (span_ok check_6_888)
              (span_ok check_6_896))
            (range_split (lo := 904) (mid := 912) (hi := 928)
              (span_ok check_6_904)
              (range_split (lo := 912) (mid := 920) (hi := 928)
                (span_ok check_6_912)
                (span_ok check_6_920))))
          (range_split (lo := 928) (mid := 952) (hi := 976)
            (range_split (lo := 928) (mid := 936) (hi := 952)
              (span_ok check_6_928)
              (range_split (lo := 936) (mid := 944) (hi := 952)
                (span_ok check_6_936)
                (span_ok check_6_944)))
            (range_split (lo := 952) (mid := 960) (hi := 976)
              (span_ok check_6_952)
              (range_split (lo := 960) (mid := 968) (hi := 976)
                (span_ok check_6_960)
                (span_ok check_6_968)))))
        (range_split (lo := 976) (mid := 1016) (hi := 1064)
          (range_split (lo := 976) (mid := 992) (hi := 1016)
            (range_split (lo := 976) (mid := 984) (hi := 992)
              (span_ok check_6_976)
              (span_ok check_6_984))
            (range_split (lo := 992) (mid := 1000) (hi := 1016)
              (span_ok check_6_992)
              (range_split (lo := 1000) (mid := 1008) (hi := 1016)
                (span_ok check_6_1000)
                (span_ok check_6_1008))))
          (range_split (lo := 1016) (mid := 1040) (hi := 1064)
            (range_split (lo := 1016) (mid := 1024) (hi := 1040)
              (span_ok check_6_1016)
              (range_split (lo := 1024) (mid := 1032) (hi := 1040)
                (span_ok check_6_1024)
                (span_ok check_6_1032)))
            (range_split (lo := 1040) (mid := 1048) (hi := 1064)
              (span_ok check_6_1040)
              (range_split (lo := 1048) (mid := 1056) (hi := 1064)
                (span_ok check_6_1048)
                (span_ok check_6_1056)))))))
    (range_split (lo := 1064) (mid := 1240) (hi := 1417)
      (range_split (lo := 1064) (mid := 1152) (hi := 1240)
        (range_split (lo := 1064) (mid := 1104) (hi := 1152)
          (range_split (lo := 1064) (mid := 1080) (hi := 1104)
            (range_split (lo := 1064) (mid := 1072) (hi := 1080)
              (span_ok check_6_1064)
              (span_ok check_6_1072))
            (range_split (lo := 1080) (mid := 1088) (hi := 1104)
              (span_ok check_6_1080)
              (range_split (lo := 1088) (mid := 1096) (hi := 1104)
                (span_ok check_6_1088)
                (span_ok check_6_1096))))
          (range_split (lo := 1104) (mid := 1128) (hi := 1152)
            (range_split (lo := 1104) (mid := 1112) (hi := 1128)
              (span_ok check_6_1104)
              (range_split (lo := 1112) (mid := 1120) (hi := 1128)
                (span_ok check_6_1112)
                (span_ok check_6_1120)))
            (range_split (lo := 1128) (mid := 1136) (hi := 1152)
              (span_ok check_6_1128)
              (range_split (lo := 1136) (mid := 1144) (hi := 1152)
                (span_ok check_6_1136)
                (span_ok check_6_1144)))))
        (range_split (lo := 1152) (mid := 1192) (hi := 1240)
          (range_split (lo := 1152) (mid := 1168) (hi := 1192)
            (range_split (lo := 1152) (mid := 1160) (hi := 1168)
              (span_ok check_6_1152)
              (span_ok check_6_1160))
            (range_split (lo := 1168) (mid := 1176) (hi := 1192)
              (span_ok check_6_1168)
              (range_split (lo := 1176) (mid := 1184) (hi := 1192)
                (span_ok check_6_1176)
                (span_ok check_6_1184))))
          (range_split (lo := 1192) (mid := 1216) (hi := 1240)
            (range_split (lo := 1192) (mid := 1200) (hi := 1216)
              (span_ok check_6_1192)
              (range_split (lo := 1200) (mid := 1208) (hi := 1216)
                (span_ok check_6_1200)
                (span_ok check_6_1208)))
            (range_split (lo := 1216) (mid := 1224) (hi := 1240)
              (span_ok check_6_1216)
              (range_split (lo := 1224) (mid := 1232) (hi := 1240)
                (span_ok check_6_1224)
                (span_ok check_6_1232))))))
      (range_split (lo := 1240) (mid := 1328) (hi := 1417)
        (range_split (lo := 1240) (mid := 1280) (hi := 1328)
          (range_split (lo := 1240) (mid := 1256) (hi := 1280)
            (range_split (lo := 1240) (mid := 1248) (hi := 1256)
              (span_ok check_6_1240)
              (span_ok check_6_1248))
            (range_split (lo := 1256) (mid := 1264) (hi := 1280)
              (span_ok check_6_1256)
              (range_split (lo := 1264) (mid := 1272) (hi := 1280)
                (span_ok check_6_1264)
                (span_ok check_6_1272))))
          (range_split (lo := 1280) (mid := 1304) (hi := 1328)
            (range_split (lo := 1280) (mid := 1288) (hi := 1304)
              (span_ok check_6_1280)
              (range_split (lo := 1288) (mid := 1296) (hi := 1304)
                (span_ok check_6_1288)
                (span_ok check_6_1296)))
            (range_split (lo := 1304) (mid := 1312) (hi := 1328)
              (span_ok check_6_1304)
              (range_split (lo := 1312) (mid := 1320) (hi := 1328)
                (span_ok check_6_1312)
                (span_ok check_6_1320)))))
        (range_split (lo := 1328) (mid := 1376) (hi := 1417)
          (range_split (lo := 1328) (mid := 1352) (hi := 1376)
            (range_split (lo := 1328) (mid := 1336) (hi := 1352)
              (span_ok check_6_1328)
              (range_split (lo := 1336) (mid := 1344) (hi := 1352)
                (span_ok check_6_1336)
                (span_ok check_6_1344)))
            (range_split (lo := 1352) (mid := 1360) (hi := 1376)
              (span_ok check_6_1352)
              (range_split (lo := 1360) (mid := 1368) (hi := 1376)
                (span_ok check_6_1360)
                (span_ok check_6_1368))))
          (range_split (lo := 1376) (mid := 1400) (hi := 1417)
            (range_split (lo := 1376) (mid := 1384) (hi := 1400)
              (span_ok check_6_1376)
              (range_split (lo := 1384) (mid := 1392) (hi := 1400)
                (span_ok check_6_1384)
                (span_ok check_6_1392)))
            (range_split (lo := 1400) (mid := 1408) (hi := 1417)
              (span_ok check_6_1400)
              (range_split (lo := 1408) (mid := 1416) (hi := 1417)
                (span_ok check_6_1408)
                (span_ok check_6_1416)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_0 : span (checkState 7) 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_8 : span (checkState 7) 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_16 : span (checkState 7) 8 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_24 : span (checkState 7) 8 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_32 : span (checkState 7) 8 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_40 : span (checkState 7) 8 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_48 : span (checkState 7) 8 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_56 : span (checkState 7) 8 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_64 : span (checkState 7) 8 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_72 : span (checkState 7) 8 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_80 : span (checkState 7) 8 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_88 : span (checkState 7) 8 88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_96 : span (checkState 7) 8 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_104 : span (checkState 7) 8 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_112 : span (checkState 7) 8 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_120 : span (checkState 7) 8 120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_128 : span (checkState 7) 8 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_136 : span (checkState 7) 8 136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_144 : span (checkState 7) 8 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_152 : span (checkState 7) 8 152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_160 : span (checkState 7) 8 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_168 : span (checkState 7) 8 168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_176 : span (checkState 7) 8 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_184 : span (checkState 7) 8 184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_192 : span (checkState 7) 8 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_200 : span (checkState 7) 8 200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_208 : span (checkState 7) 8 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_216 : span (checkState 7) 8 216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_224 : span (checkState 7) 8 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_232 : span (checkState 7) 8 232 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_240 : span (checkState 7) 8 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_248 : span (checkState 7) 8 248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_256 : span (checkState 7) 8 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_264 : span (checkState 7) 8 264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_272 : span (checkState 7) 8 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_280 : span (checkState 7) 8 280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_288 : span (checkState 7) 8 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_296 : span (checkState 7) 8 296 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_304 : span (checkState 7) 8 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_312 : span (checkState 7) 8 312 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_320 : span (checkState 7) 8 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_328 : span (checkState 7) 8 328 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_336 : span (checkState 7) 8 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_344 : span (checkState 7) 8 344 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_352 : span (checkState 7) 8 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_360 : span (checkState 7) 8 360 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_368 : span (checkState 7) 8 368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_376 : span (checkState 7) 8 376 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_384 : span (checkState 7) 8 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_392 : span (checkState 7) 8 392 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_400 : span (checkState 7) 8 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_408 : span (checkState 7) 8 408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_416 : span (checkState 7) 8 416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_424 : span (checkState 7) 8 424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_432 : span (checkState 7) 8 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_440 : span (checkState 7) 8 440 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_448 : span (checkState 7) 8 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_456 : span (checkState 7) 8 456 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_464 : span (checkState 7) 8 464 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_472 : span (checkState 7) 8 472 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_480 : span (checkState 7) 8 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_488 : span (checkState 7) 8 488 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_496 : span (checkState 7) 8 496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_504 : span (checkState 7) 8 504 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_512 : span (checkState 7) 8 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_520 : span (checkState 7) 8 520 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_528 : span (checkState 7) 8 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_536 : span (checkState 7) 8 536 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_544 : span (checkState 7) 8 544 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_552 : span (checkState 7) 8 552 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_560 : span (checkState 7) 8 560 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_568 : span (checkState 7) 8 568 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_576 : span (checkState 7) 8 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_584 : span (checkState 7) 8 584 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_592 : span (checkState 7) 8 592 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_600 : span (checkState 7) 8 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_608 : span (checkState 7) 8 608 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_616 : span (checkState 7) 8 616 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_624 : span (checkState 7) 8 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_632 : span (checkState 7) 8 632 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_640 : span (checkState 7) 8 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_648 : span (checkState 7) 8 648 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_656 : span (checkState 7) 8 656 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_664 : span (checkState 7) 8 664 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_672 : span (checkState 7) 8 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_680 : span (checkState 7) 8 680 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_688 : span (checkState 7) 8 688 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_696 : span (checkState 7) 8 696 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_704 : span (checkState 7) 8 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_712 : span (checkState 7) 8 712 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_720 : span (checkState 7) 8 720 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_728 : span (checkState 7) 8 728 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_736 : span (checkState 7) 8 736 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_744 : span (checkState 7) 8 744 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_752 : span (checkState 7) 8 752 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_760 : span (checkState 7) 8 760 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_768 : span (checkState 7) 8 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_776 : span (checkState 7) 8 776 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_784 : span (checkState 7) 8 784 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_792 : span (checkState 7) 8 792 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_800 : span (checkState 7) 8 800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_808 : span (checkState 7) 8 808 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_816 : span (checkState 7) 8 816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_824 : span (checkState 7) 8 824 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_832 : span (checkState 7) 8 832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_840 : span (checkState 7) 8 840 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_848 : span (checkState 7) 8 848 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_856 : span (checkState 7) 8 856 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_864 : span (checkState 7) 8 864 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_872 : span (checkState 7) 8 872 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_880 : span (checkState 7) 8 880 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_888 : span (checkState 7) 8 888 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_896 : span (checkState 7) 8 896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_904 : span (checkState 7) 8 904 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_912 : span (checkState 7) 8 912 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_920 : span (checkState 7) 8 920 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_928 : span (checkState 7) 6 928 = true := by decide +kernel
private theorem rows_7 : ∀ i, 0 ≤ i → i < 934 → checkState 7 i = true :=
  (range_split (lo := 0) (mid := 464) (hi := 934)
  (range_split (lo := 0) (mid := 232) (hi := 464)
    (range_split (lo := 0) (mid := 112) (hi := 232)
      (range_split (lo := 0) (mid := 56) (hi := 112)
        (range_split (lo := 0) (mid := 24) (hi := 56)
          (range_split (lo := 0) (mid := 8) (hi := 24)
            (span_ok check_7_0)
            (range_split (lo := 8) (mid := 16) (hi := 24)
              (span_ok check_7_8)
              (span_ok check_7_16)))
          (range_split (lo := 24) (mid := 40) (hi := 56)
            (range_split (lo := 24) (mid := 32) (hi := 40)
              (span_ok check_7_24)
              (span_ok check_7_32))
            (range_split (lo := 40) (mid := 48) (hi := 56)
              (span_ok check_7_40)
              (span_ok check_7_48))))
        (range_split (lo := 56) (mid := 80) (hi := 112)
          (range_split (lo := 56) (mid := 64) (hi := 80)
            (span_ok check_7_56)
            (range_split (lo := 64) (mid := 72) (hi := 80)
              (span_ok check_7_64)
              (span_ok check_7_72)))
          (range_split (lo := 80) (mid := 96) (hi := 112)
            (range_split (lo := 80) (mid := 88) (hi := 96)
              (span_ok check_7_80)
              (span_ok check_7_88))
            (range_split (lo := 96) (mid := 104) (hi := 112)
              (span_ok check_7_96)
              (span_ok check_7_104)))))
      (range_split (lo := 112) (mid := 168) (hi := 232)
        (range_split (lo := 112) (mid := 136) (hi := 168)
          (range_split (lo := 112) (mid := 120) (hi := 136)
            (span_ok check_7_112)
            (range_split (lo := 120) (mid := 128) (hi := 136)
              (span_ok check_7_120)
              (span_ok check_7_128)))
          (range_split (lo := 136) (mid := 152) (hi := 168)
            (range_split (lo := 136) (mid := 144) (hi := 152)
              (span_ok check_7_136)
              (span_ok check_7_144))
            (range_split (lo := 152) (mid := 160) (hi := 168)
              (span_ok check_7_152)
              (span_ok check_7_160))))
        (range_split (lo := 168) (mid := 200) (hi := 232)
          (range_split (lo := 168) (mid := 184) (hi := 200)
            (range_split (lo := 168) (mid := 176) (hi := 184)
              (span_ok check_7_168)
              (span_ok check_7_176))
            (range_split (lo := 184) (mid := 192) (hi := 200)
              (span_ok check_7_184)
              (span_ok check_7_192)))
          (range_split (lo := 200) (mid := 216) (hi := 232)
            (range_split (lo := 200) (mid := 208) (hi := 216)
              (span_ok check_7_200)
              (span_ok check_7_208))
            (range_split (lo := 216) (mid := 224) (hi := 232)
              (span_ok check_7_216)
              (span_ok check_7_224))))))
    (range_split (lo := 232) (mid := 344) (hi := 464)
      (range_split (lo := 232) (mid := 288) (hi := 344)
        (range_split (lo := 232) (mid := 256) (hi := 288)
          (range_split (lo := 232) (mid := 240) (hi := 256)
            (span_ok check_7_232)
            (range_split (lo := 240) (mid := 248) (hi := 256)
              (span_ok check_7_240)
              (span_ok check_7_248)))
          (range_split (lo := 256) (mid := 272) (hi := 288)
            (range_split (lo := 256) (mid := 264) (hi := 272)
              (span_ok check_7_256)
              (span_ok check_7_264))
            (range_split (lo := 272) (mid := 280) (hi := 288)
              (span_ok check_7_272)
              (span_ok check_7_280))))
        (range_split (lo := 288) (mid := 312) (hi := 344)
          (range_split (lo := 288) (mid := 296) (hi := 312)
            (span_ok check_7_288)
            (range_split (lo := 296) (mid := 304) (hi := 312)
              (span_ok check_7_296)
              (span_ok check_7_304)))
          (range_split (lo := 312) (mid := 328) (hi := 344)
            (range_split (lo := 312) (mid := 320) (hi := 328)
              (span_ok check_7_312)
              (span_ok check_7_320))
            (range_split (lo := 328) (mid := 336) (hi := 344)
              (span_ok check_7_328)
              (span_ok check_7_336)))))
      (range_split (lo := 344) (mid := 400) (hi := 464)
        (range_split (lo := 344) (mid := 368) (hi := 400)
          (range_split (lo := 344) (mid := 352) (hi := 368)
            (span_ok check_7_344)
            (range_split (lo := 352) (mid := 360) (hi := 368)
              (span_ok check_7_352)
              (span_ok check_7_360)))
          (range_split (lo := 368) (mid := 384) (hi := 400)
            (range_split (lo := 368) (mid := 376) (hi := 384)
              (span_ok check_7_368)
              (span_ok check_7_376))
            (range_split (lo := 384) (mid := 392) (hi := 400)
              (span_ok check_7_384)
              (span_ok check_7_392))))
        (range_split (lo := 400) (mid := 432) (hi := 464)
          (range_split (lo := 400) (mid := 416) (hi := 432)
            (range_split (lo := 400) (mid := 408) (hi := 416)
              (span_ok check_7_400)
              (span_ok check_7_408))
            (range_split (lo := 416) (mid := 424) (hi := 432)
              (span_ok check_7_416)
              (span_ok check_7_424)))
          (range_split (lo := 432) (mid := 448) (hi := 464)
            (range_split (lo := 432) (mid := 440) (hi := 448)
              (span_ok check_7_432)
              (span_ok check_7_440))
            (range_split (lo := 448) (mid := 456) (hi := 464)
              (span_ok check_7_448)
              (span_ok check_7_456)))))))
  (range_split (lo := 464) (mid := 696) (hi := 934)
    (range_split (lo := 464) (mid := 576) (hi := 696)
      (range_split (lo := 464) (mid := 520) (hi := 576)
        (range_split (lo := 464) (mid := 488) (hi := 520)
          (range_split (lo := 464) (mid := 472) (hi := 488)
            (span_ok check_7_464)
            (range_split (lo := 472) (mid := 480) (hi := 488)
              (span_ok check_7_472)
              (span_ok check_7_480)))
          (range_split (lo := 488) (mid := 504) (hi := 520)
            (range_split (lo := 488) (mid := 496) (hi := 504)
              (span_ok check_7_488)
              (span_ok check_7_496))
            (range_split (lo := 504) (mid := 512) (hi := 520)
              (span_ok check_7_504)
              (span_ok check_7_512))))
        (range_split (lo := 520) (mid := 544) (hi := 576)
          (range_split (lo := 520) (mid := 528) (hi := 544)
            (span_ok check_7_520)
            (range_split (lo := 528) (mid := 536) (hi := 544)
              (span_ok check_7_528)
              (span_ok check_7_536)))
          (range_split (lo := 544) (mid := 560) (hi := 576)
            (range_split (lo := 544) (mid := 552) (hi := 560)
              (span_ok check_7_544)
              (span_ok check_7_552))
            (range_split (lo := 560) (mid := 568) (hi := 576)
              (span_ok check_7_560)
              (span_ok check_7_568)))))
      (range_split (lo := 576) (mid := 632) (hi := 696)
        (range_split (lo := 576) (mid := 600) (hi := 632)
          (range_split (lo := 576) (mid := 584) (hi := 600)
            (span_ok check_7_576)
            (range_split (lo := 584) (mid := 592) (hi := 600)
              (span_ok check_7_584)
              (span_ok check_7_592)))
          (range_split (lo := 600) (mid := 616) (hi := 632)
            (range_split (lo := 600) (mid := 608) (hi := 616)
              (span_ok check_7_600)
              (span_ok check_7_608))
            (range_split (lo := 616) (mid := 624) (hi := 632)
              (span_ok check_7_616)
              (span_ok check_7_624))))
        (range_split (lo := 632) (mid := 664) (hi := 696)
          (range_split (lo := 632) (mid := 648) (hi := 664)
            (range_split (lo := 632) (mid := 640) (hi := 648)
              (span_ok check_7_632)
              (span_ok check_7_640))
            (range_split (lo := 648) (mid := 656) (hi := 664)
              (span_ok check_7_648)
              (span_ok check_7_656)))
          (range_split (lo := 664) (mid := 680) (hi := 696)
            (range_split (lo := 664) (mid := 672) (hi := 680)
              (span_ok check_7_664)
              (span_ok check_7_672))
            (range_split (lo := 680) (mid := 688) (hi := 696)
              (span_ok check_7_680)
              (span_ok check_7_688))))))
    (range_split (lo := 696) (mid := 816) (hi := 934)
      (range_split (lo := 696) (mid := 752) (hi := 816)
        (range_split (lo := 696) (mid := 720) (hi := 752)
          (range_split (lo := 696) (mid := 704) (hi := 720)
            (span_ok check_7_696)
            (range_split (lo := 704) (mid := 712) (hi := 720)
              (span_ok check_7_704)
              (span_ok check_7_712)))
          (range_split (lo := 720) (mid := 736) (hi := 752)
            (range_split (lo := 720) (mid := 728) (hi := 736)
              (span_ok check_7_720)
              (span_ok check_7_728))
            (range_split (lo := 736) (mid := 744) (hi := 752)
              (span_ok check_7_736)
              (span_ok check_7_744))))
        (range_split (lo := 752) (mid := 784) (hi := 816)
          (range_split (lo := 752) (mid := 768) (hi := 784)
            (range_split (lo := 752) (mid := 760) (hi := 768)
              (span_ok check_7_752)
              (span_ok check_7_760))
            (range_split (lo := 768) (mid := 776) (hi := 784)
              (span_ok check_7_768)
              (span_ok check_7_776)))
          (range_split (lo := 784) (mid := 800) (hi := 816)
            (range_split (lo := 784) (mid := 792) (hi := 800)
              (span_ok check_7_784)
              (span_ok check_7_792))
            (range_split (lo := 800) (mid := 808) (hi := 816)
              (span_ok check_7_800)
              (span_ok check_7_808)))))
      (range_split (lo := 816) (mid := 872) (hi := 934)
        (range_split (lo := 816) (mid := 840) (hi := 872)
          (range_split (lo := 816) (mid := 824) (hi := 840)
            (span_ok check_7_816)
            (range_split (lo := 824) (mid := 832) (hi := 840)
              (span_ok check_7_824)
              (span_ok check_7_832)))
          (range_split (lo := 840) (mid := 856) (hi := 872)
            (range_split (lo := 840) (mid := 848) (hi := 856)
              (span_ok check_7_840)
              (span_ok check_7_848))
            (range_split (lo := 856) (mid := 864) (hi := 872)
              (span_ok check_7_856)
              (span_ok check_7_864))))
        (range_split (lo := 872) (mid := 904) (hi := 934)
          (range_split (lo := 872) (mid := 888) (hi := 904)
            (range_split (lo := 872) (mid := 880) (hi := 888)
              (span_ok check_7_872)
              (span_ok check_7_880))
            (range_split (lo := 888) (mid := 896) (hi := 904)
              (span_ok check_7_888)
              (span_ok check_7_896)))
          (range_split (lo := 904) (mid := 920) (hi := 934)
            (range_split (lo := 904) (mid := 912) (hi := 920)
              (span_ok check_7_904)
              (span_ok check_7_912))
            (range_split (lo := 920) (mid := 928) (hi := 934)
              (span_ok check_7_920)
              (span_ok check_7_928))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_0 : span (checkState 8) 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_8 : span (checkState 8) 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_16 : span (checkState 8) 8 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_24 : span (checkState 8) 8 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_32 : span (checkState 8) 8 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_40 : span (checkState 8) 7 40 = true := by decide +kernel
private theorem rows_8 : ∀ i, 0 ≤ i → i < 47 → checkState 8 i = true :=
  (range_split (lo := 0) (mid := 24) (hi := 47)
  (range_split (lo := 0) (mid := 8) (hi := 24)
    (span_ok check_8_0)
    (range_split (lo := 8) (mid := 16) (hi := 24)
      (span_ok check_8_8)
      (span_ok check_8_16)))
  (range_split (lo := 24) (mid := 32) (hi := 47)
    (span_ok check_8_24)
    (range_split (lo := 32) (mid := 40) (hi := 47)
      (span_ok check_8_32)
      (span_ok check_8_40))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_9_0 : span (checkState 9) 1 0 = true := by decide +kernel
private theorem rows_9 : ∀ i, 0 ≤ i → i < 1 → checkState 9 i = true :=
  (span_ok check_9_0)
private theorem checked : ∀ s ≤ 9, ∀ i < N s, checkState s i = true := by
  intro s hs i hi
  interval_cases s
  · simp [N] at hi
  · simp [N] at hi
  · simp [N] at hi
  · simp [N] at hi
  · exact rows_4 i (Nat.zero_le i) hi
  · exact rows_5 i (Nat.zero_le i) hi
  · exact rows_6 i (Nat.zero_le i) hi
  · exact rows_7 i (Nat.zero_le i) hi
  · exact rows_8 i (Nat.zero_le i) hi
  · exact rows_9 i (Nat.zero_le i) hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem low_63 : Lower dom_63 roots_63 goal 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal := by
    have hb : isConstB dom_63 goal = false := by decide +kernel
    intro h
    exact Bool.noConfusion (hb.symm.trans ((isConstB_iff _ _).2 h))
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
  have hnotFive : s ≠ 5 := by
    intro hs
    subst s
    have h0 : goal.testBit 0 = true := by decide
    have h63 : goal.testBit 63 = false := by decide
    have hl := runD_bits_le hzs (show roots_63.length = 5 + 1 from rfl) 0 63
      (by decide) (by decide) (by decide +kernel)
    rw [h0, h63] at hl
    exact (by decide : ¬ (true ≤ false)) hl
  have hmin : 6 ≤ s := by have := run_len hzs; change 6 ≤ s + 1 at this; omega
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
theorem upper :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (4278746647363583 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 10 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [0, 3]⟩,
      ⟨.and, [1, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 11]⟩,
      ⟨.and, [13, 8]⟩, ⟨.not, [14]⟩], 15⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_77128__k10_aux

theorem PEqualNP.Outside.V_meta_77128__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278746647363583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278746647363583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77128__k10_aux.upper, PEqualNP.Outside.V_meta_77128__k10_aux.lower⟩
