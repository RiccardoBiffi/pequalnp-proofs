import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77359__k10_aux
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

private def goal : Nat := 17215830811734502056
private def dom_63 : Nat := 18446744073709551615
private def roots_63 : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
private def limbs : List Nat → Nat := List.foldr (fun w a => w + (a <<< 64)) 0
private def wordWidth : Nat := 11
private def wordMask : Nat := 2047

private def wireAtBlocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xf0f,0x3333,0x5555,0xaaaa,0xcccc,0xff00,0xffff,0xf000f])
    | 1 => (limbs [0x330033,0xaa00aa,0xcc00cc,0xf000f0,0xff00ff,0xffffff,0xc0c0c0c,0xf0f0f0f])
    | 2 => (limbs [0xf0fffff,0xfff0fff,0x11111111,0x22222222,0x30303030,0x33003300,0x33333333,0x3333ffff])
    | 3 => (limbs [0x33ff33ff,0x44444444,0x55005500,0x55555555,0x5555ffff,0x77777777,0xaaaa0000,0xaaaaaaaa])
    | 4 => (limbs [0xc0c0c0c0,0xcc00cc00,0xcccccccc,0xeeeeeeee,0xf000f000,0xf0f0f0f0,0xfcfcfcfc,0xff000000])
    | 5 => (limbs [0xff00ff00,0xffaaffaa,0xffccffcc,0xfff0fff0,0xffff0000,0xffffaaaa,0xffffcccc,0xffffff00])
    | 6 => (limbs [0xffffffff,0xf0000000f,0x3300000033,0x5500000055,0xaa000000aa,0xf0000000f0,0xff00000000,0xff000000ff])
    | 7 => (limbs [0xff00ff00ff,0xffffffffff,0x50500000505,0xa0a00000a0a,0xc0c00000c0c,0xf0000000f00,0xf0f00000000,0xf0f00000f0f])
    | 8 => (limbs [0xf0f0000ffff,0xf0f00ff0fff,0xf0fffffffff,0x333300000000,0x333300003333,0x333333333333,0x33ff000033ff,0x3f3f00003f3f])
    | 9 => (limbs [0x550000005500,0x555500000000,0x555500005555,0x555555555555,0x55ff000055ff,0x5f5f00005f5f,0x777700007777,0x888800008888])
    | 10 => (limbs [0xa0a00000a0a0,0xaa000000aa00,0xaaaa0000aaaa,0xaaaaaaaaaaaa,0xcccc00000000,0xcccc0000cccc,0xcccccccccccc,0xeeee0000eeee])
    | 11 => (limbs [0xf0f00000f0f0,0xf0f0f0f0f0f0,0xff0000000000,0xff000000ff00,0xffaa0000ffaa,0xffff00000000,0xffff0000ff00,0xffff0000ffff])
    | 12 => (limbs [0xffff00ffffff,0xffff3333ffff,0xffff5555ffff,0xffffffffffff,0x3000300030003,0x5000500050005,0xa000a000a000a,0xc000c000c000c])
    | 13 => (limbs [0xf000f00000000,0xf000f000f000f,0xf000f00ff00ff,0xf00ff000f00ff,0xf0f0f000f0f0f,0xfffff000fffff,0x30003000300030,0x33003300000000])
    | 14 => (limbs [0x33003300330033,0x33003300ff00ff,0x33003333333333,0x3300ff003300ff,0x33333300333333,0x44004400440044,0x50005000500050,0x55005500000000])
    | 15 => (limbs [0x55005500550055,0x550055ffffffff,0x55ffff0055ffff,0x5f005f00000000,0x5f005f005f005f,0x77007700000000,0x77007700770077,0xa000a000a000a0])
    | 16 => (limbs [0xaa000000aa0000,0xaa00aa00000000,0xaa00aa00aa00aa,0xaa00aaaaaaaaaa,0xaaaaaa00aaaaaa,0xc000c000c000c0,0xcc00cc00000000,0xcc00cc00cc00cc])
    | 17 => (limbs [0xcc00cccccccccc,0xee00ee00000000,0xee00ee00ee00ee,0xf0000000f00000,0xf000f000000000,0xf000f000f000f0,0xf000f0f0f0f0f0,0xf050f000f050f0])
    | 18 => (limbs [0xf0f0f000f0f0f0,0xff000000000000,0xff000000ff0000,0xff00aa00ff00aa,0xff00cc00ff00cc,0xff00f000000000,0xff00ff00000000,0xff00ff00880088])
    | 19 => (limbs [0xff00ff00a000a0,0xff00ff00aa00aa,0xff00ff00ff0000,0xff00ff00ff00ff,0xff00ff0fff0fff,0xff00ff33ff33ff,0xff00ff55ff55ff,0xff00ffff00ff00])
    | 20 => (limbs [0xff00ffffffffff,0xff0fff00000000,0xff0fff00ff0fff,0xff33ff00000000,0xff33ff00ff33ff,0xff55ff00000000,0xffffff00000000,0xffffff00ffffff])
    | 21 => (limbs [0xffffffffffffff,0x101010101010101,0x202020202020202,0x303030300000000,0x303030303030303,0x3030303ffffffff,0x303ffff0303ffff,0x30f030f030f030f])
    | 22 => (limbs [0x333033303330333,0x3ff03ff00000000,0x3ff03ff03ff03ff,0x505050500000000,0x505050505050505,0x50505050f0f0f0f,0x505050555555555,0x5050505ffffffff])
    | 23 => (limbs [0x5050f0f05050f0f,0x505555505055555,0x50f0000050f0000,0x50f050f050f050f,0x555055505550555,0x5ff05ff00000000,0x5ff05ff05ff05ff,0x707000007070000])
    | 24 => (limbs [0x808080808080808,0xa0a00000a0a0000,0xa0a0a0a0a0a0a0a,0xaaa0aaa0aaa0aaa,0xc0c00000c0c0000,0xc0c0c0c00000000,0xc0c0c0c0c0c0c0c,0xc0c0c0ccccccccc])
    | 25 => (limbs [0xccc0ccc0ccc0ccc,0xe0e0e0e0e0e0e0e,0xf0000000f000000,0xf000f000f000f00,0xf000f00ff00ff00,0xf00ff00ff00ff00,0xf0a00000f0a0000,0xf0a0f0a0f0a0f0a])
    | 26 => (limbs [0xf0c0f0c0f0c0f0c,0xf0f000000000000,0xf0f00000c0c0000,0xf0f00000f000000,0xf0f00000f0f0000,0xf0f0000ffff0000,0xf0f0000fffff0f0,0xf0f0c0c0f0f0c0c])
    | 27 => (limbs [0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xf0f0f0f0f0fffff,0xf0f0f0f0fff0fff,0xf0f0f0f5f5f5f5f,0xf0f0f0fffffffff])
    | 28 => (limbs [0xf0fffff00000000,0xf0fffff0f0fffff,0xf5f0f5f00000000,0xfff00000fff0000,0xfff0000ffff0000,0xfff00f00fff00f0,0xfff0fff00000000,0xfff0fff0fff0fff])
    | 29 => (limbs [0xfffffff0fffffff,0x1100110011001100,0x1111000011110000,0x1111111111111111,0x1111111133333333,0x11111111ffffffff,0x1111555511115555,0x1111ffff1111ffff])
    | 30 => (limbs [0x1133113311331133,0x11ff11ff11ff11ff,0x1313131313131313,0x1515151515151515,0x1f1f00001f1f0000,0x1f1f1f1f1f1f1f1f,0x2200220022002200,0x2222000022220000])
    | 31 => (limbs [0x2222222222222222,0x2222aaaa2222aaaa,0x2a2a2a2a2a2a2a2a,0x2a2a2a2aaaaaaaaa,0x2aaa2aaa2aaa2aaa,0x3000300030003000,0x3030303000000000,0x3030303030303030])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x30f030f030f030f0,0x30f0f0f030f0f0f0,0x3300330000000000,0x3300330033003300,0x33003300ff00ff00,0x3300ff003300ff00,0x3322332233223322,0x3330333033303330])
    | 1 => (limbs [0x3333000000000000,0x3333000033330000,0x3333330033333300,0x3333333300000000,0x3333333322222222,0x3333333333003300,0x3333333333330000,0x3333333333333333])
    | 2 => (limbs [0x333333333333ffff,0x3333333333ff33ff,0x3333333377777777,0x33333333ffffffff,0x333333ff333333ff,0x3333ffff00000000,0x3333ffff3333ffff,0x3333ffffffffffff])
    | 3 => (limbs [0x333f333f333f333f,0x3377337733773377,0x33ff000033ff0000,0x33ff33ff00000000,0x33ff33ff33003300,0x33ff33ff33ff33ff,0x33ff33ffffffffff,0x33ffffff00000000])
    | 4 => (limbs [0x33ffffff33ffffff,0x3737000037370000,0x3f003f003f003f00,0x3f3f00003f3f0000,0x3f3f3f3f3f3f3f3f,0x3fff00003fff0000,0x3fff3fff3fff3fff,0x4400440044004400])
    | 5 => (limbs [0x4444000044440000,0x4444444444444444,0x4444cccc4444cccc,0x4444cccccccccccc,0x444c444c444c444c,0x44cc44cc44cc44cc,0x4c4c4c4c4c4c4c4c,0x4c4c4c4ccccccccc])
    | 6 => (limbs [0x4c4ccccc4c4ccccc,0x4ccc4ccc4ccc4ccc,0x5000500050005000,0x5050505000000000,0x5050505050505050,0x50505050f0f0f0f0,0x50f050f050f050f0,0x50f0f0f050f0f0f0])
    | 7 => (limbs [0x5454545454545454,0x5500550000000000,0x5500550055005500,0x55005500ff00ff00,0x5500ff005500ff00,0x5500ff00ff00ff00,0x5550555055505550,0x5555000000000000])
    | 8 => (limbs [0x5555000055550000,0x55550000ffff0000,0x5555505055555050,0x5555550055555500,0x5555555500000000,0x5555555544444444,0x5555555555550000,0x5555555555555555])
    | 9 => (limbs [0x555555555555ffff,0x5555555555ff55ff,0x555555555f5f5f5f,0x55555555ffffffff,0x5555777755557777,0x5555ffff5555ffff,0x5555ffffffffffff,0x555f555f00000000])
    | 10 => (limbs [0x555f555f555f555f,0x5577557700000000,0x55ff000055ff0000,0x55ff0000ffff0000,0x55ff50f055ff50f0,0x55ff55ff00000000,0x55ff55ff55005500,0x55ff55ff55ff55ff])
    | 11 => (limbs [0x55ff55ffffffffff,0x55ffffff00000000,0x55ffffff55ffffff,0x5700570057005700,0x5757575700000000,0x5757575757575757,0x5f005f005f005f00,0x5f00ff005f00ff00])
    | 12 => (limbs [0x5f5f00005f5f0000,0x5f5f5f5f00000000,0x5f5f5f5f5f5f5f5f,0x5fff5fff00000000,0x5fff5fff5fff5fff,0x7070707070707070,0x70707070f0f0f0f0,0x7070f0f07070f0f0])
    | 13 => (limbs [0x70f070f070f070f0,0x7700770077007700,0x7777000077770000,0x7777707077777070,0x7777777700000000,0x7777777777777777,0x7777ffff00000000,0x7777ffff7777ffff])
    | 14 => (limbs [0x77ff77ff77ff77ff,0x7f7f00007f7f0000,0x7f7f7f7f00000000,0x8000800080008000,0x8080808080808080,0x8800000088000000,0x8800880000000000,0x8800880088008800])
    | 15 => (limbs [0x8880888088808880,0x8888000000000000,0x8888000088880000,0x8888808088888080,0x8888880088888800,0x8888888800000000,0x8888888888880000,0x8888888888888888])
    | 16 => (limbs [0x88888888aaaaaaaa,0x88888888ffffffff,0x8888cccc8888cccc,0x88ff88ff00000000,0x88ff88ff88ff88ff,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0x8f8f88888f8f8888])
    | 17 => (limbs [0x8f8f8f8f8f8f8f8f,0xa000a00000000000,0xa000a000a000a000,0xa080a080a080a080,0xa0a0000000000000,0xa0a00000a0a00000,0xa0a0a000a0a0a000,0xa0a0a0a000000000])
    | 18 => (limbs [0xa0a0a0a080808080,0xa0a0a0a0a000a000,0xa0a0a0a0a0a00000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0ffffffff,0xa0a0aaaaa0a0aaaa,0xa0a0ffffa0a0ffff,0xa0aaa0aaa0aaa0aa])
    | 19 => (limbs [0xa0f0a0f0a0f0a0f0,0xa0f0f0f0a0f0f0f0,0xa0ffa0ffa0a0a0a0,0xa2a2a2a2a2a2a2a2,0xa888a888a888a888,0xa8a88888a8a88888,0xa8a8a0a0a8a8a0a0,0xa8a8a8a888888888])
    | 20 => (limbs [0xa8a8a8a8a0a0a0a0,0xa8a8a8a8a8a8a8a8,0xaa000000aa000000,0xaa00aa0000000000,0xaa00aa0088008800,0xaa00aa00aa00aa00,0xaa00aa00ff00ff00,0xaa00aa00ffffffff])
    | 21 => (limbs [0xaa00aaaaaa00aaaa,0xaa00ff00aa00ff00,0xaa00ffffaa00ffff,0xaa80aa80aa80aa80,0xaa880000aa880000,0xaa88aa8800000000,0xaa88aa88aa88aa88,0xaaa00000aaa00000])
    | 22 => (limbs [0xaaa0a0a0aaa0a0a0,0xaaa0aa00aaa0aa00,0xaaa0aaa0aa00aa00,0xaaa0aaa0aaa0aaa0,0xaaa8aaa8aaa8aaa8,0xaaaa000000000000,0xaaaa000088880000,0xaaaa0000a0a00000])
    | 23 => (limbs [0xaaaa0000aaaa0000,0xaaaa0000aaaaaaaa,0xaaaa0000ffff0000,0xaaaa0000ffffffff,0xaaaa00aaaaaa00aa,0xaaaa0a0aaaaa0a0a,0xaaaa8800aaaa8800,0xaaaa888888888888])
    | 24 => (limbs [0xaaaa8888aaaa0000,0xaaaa8888aaaa8888,0xaaaaa000aaaaa000,0xaaaaa0a000000000,0xaaaaa0a0a0a0a0a0,0xaaaaa0a0aa00a000,0xaaaaa0a0aaaa0000,0xaaaaa0a0aaaaa0a0])
    | 25 => (limbs [0xaaaaa8a8aaaaa8a8,0xaaaaaa00aaaa0000,0xaaaaaa00aaaaaa00,0xaaaaaa88aaaaaa88,0xaaaaaaa0aaaaaaa0,0xaaaaaaa8aaaaaaa8,0xaaaaaaaa00000000,0xaaaaaaaa22222222])
    | 26 => (limbs [0xaaaaaaaa88008800,0xaaaaaaaa88888888,0xaaaaaaaaa000a000,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaa8aaa8,0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaa8888])
    | 27 => (limbs [0xaaaaaaaaaaaaa0a0,0xaaaaaaaaaaaaffff,0xaaaaaaaaaaffaaff,0xaaaaaaaaeeeeeeee,0xaaaaaaaaffaaffaa,0xaaaaaaaaffffffff,0xaaaaaaffaaaaaaff,0xaaaabbbbaaaabbbb])
    | 28 => (limbs [0xaaaaffaaaaaaffaa,0xaaaaffffaaaaaaaa,0xaaaaffffaaaaffff,0xaaaaffffffffffff,0xaaafaaafaaafaaaf,0xaafaaafa00000000,0xaafaaafaaafaaafa,0xaaff00ffaaff00ff])
    | 29 => (limbs [0xaaffaaaaaaffaaaa,0xaaffaaff00000000,0xaaffaaffaaaaaaaa,0xaaffaaffaaffaaff,0xaaffaaffffffffff,0xaaffffffaaffffff,0xabababababababab,0xaeae0000aeae0000])
    | 30 => (limbs [0xaeaeaeaeaeaeaeae,0xaf00af00af00af00,0xaf0f0000af0f0000,0xaf0faf0faf0faf0f,0xafaf00000f0f0000,0xafaf0000afaf0000,0xafaf0000ffff0000,0xafaf0f0fafaf0f0f])
    | 31 => (limbs [0xafafa0a0afafa0a0,0xafafaaaaafafaaaa,0xafafafaf00000000,0xafafafafafafafaf,0xafffafff00000000,0xafffafffafffafff,0xbb00bb00bb00bb00,0xbb33bb33bb33bb33])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xbbaabbaabbaabbaa,0xbbbbaaaabbbbaaaa,0xbbbbbbbb00000000,0xbbbbbbbb33333333,0xbbbbbbbbbbbbbbbb,0xbbbbffffbbbbffff,0xbfbf0000bfbf0000,0xbfbfbfbfbfbfbfbf])
    | 1 => (limbs [0xc0000000c0000000,0xc000c000c000c000,0xc0c0000000000000,0xc0c00000c0c00000,0xc0c08080c0c08080,0xc0c0c000c0c0c000,0xc0c0c0c000000000,0xc0c0c0c080808080])
    | 2 => (limbs [0xc0c0c0c0c000c000,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0f0f0f0f0,0xc0c0ccccc0c0cccc,0xc0c0f0f0c0c0f0f0,0xc0c0f0f0f0f0f0f0,0xc0c0ffffc0c0ffff,0xc0ccc0ccc0ccc0cc])
    | 3 => (limbs [0xc0f0c0f0c0f0c0f0,0xc4c4c4c4c4c4c4c4,0xc800c800c800c800,0xc888c888c888c888,0xc8c80000c8c80000,0xc8c8c0c0c8c8c0c0,0xc8c8c8c800000000,0xc8c8c8c8c0c0c0c0])
    | 4 => (limbs [0xc8c8c8c8c8c8c8c8,0xcc000000cc000000,0xcc00c000cc00c000,0xcc00cc0000000000,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xcc00cc00ffffffff,0xcc00cccccc00cccc])
    | 5 => (limbs [0xcc00ff00cc00ff00,0xcc00ffffcc00ffff,0xcc4ccc4ccc4ccc4c,0xcc80cc80cc80cc80,0xcc888888cc888888,0xcc88cc8888888888,0xcc88cc88cc88cc88,0xccc0ccc000000000])
    | 6 => (limbs [0xccc0ccc0c0c0c0c0,0xccc0ccc0cc00cc00,0xccc0ccc0ccc0ccc0,0xccc8c8c8ccc8c8c8,0xccc8ccc8ccc8ccc8,0xcccc000000000000,0xcccc0000cc000000,0xcccc0000cccc0000])
    | 7 => (limbs [0xcccc0000ffff0000,0xcccc8080cccc8080,0xcccc8800cccc8800,0xcccc888800000000,0xcccc888888888888,0xcccc8888cccc8888,0xccccc000ccccc000,0xccccc0c000000000])
    | 8 => (limbs [0xccccc0c0cc00c000,0xccccc0c0cccc0000,0xccccc0c0ccccc0c0,0xccccc0ccccccc0cc,0xccccc8c8cc88c888,0xccccc8c8ccccc8c8,0xcccccc0000000000,0xcccccc00cc00cc00])
    | 9 => (limbs [0xcccccc00cccc0000,0xcccccc00cccccc00,0xccccccc0ccccccc0,0xccccccc8ccccccc8,0xcccccccc00000000,0xcccccccc0000cccc,0xcccccccc00cc00cc,0xcccccccc0c0c0c0c])
    | 10 => (limbs [0xcccccccc44444444,0xcccccccc44cc44cc,0xcccccccc4c4c4c4c,0xcccccccc88880000,0xcccccccc88888888,0xccccccccc000c000,0xccccccccc0c0c0c0,0xccccccccc8c8c8c8])
    | 11 => (limbs [0xcccccccccc00cc00,0xcccccccccc0ccc0c,0xcccccccccc88cc88,0xccccccccccc0ccc0,0xcccccccccccc0000,0xcccccccccccc8888,0xccccccccccccc0c0,0xccccccccccccc8c8])
    | 12 => (limbs [0xcccccccccccccc00,0xccccccccccccffff,0xccccccccccfcccfc,0xccccccccccffccff,0xccccccccdddddddd,0xcccccccceeeeeeee,0xccccccccfcfcfcfc,0xccccccccffccffcc])
    | 13 => (limbs [0xccccccccffffffff,0xccccccffccccccff,0xcccccdcdcccccdcd,0xcccccfcccccccfcc,0xcccccfcfcccccfcf,0xccccececccccecec,0xcccceecccccceecc,0xccccffff0000ffff])
    | 14 => (limbs [0xccccffffcccccccc,0xccccffffccccffff,0xccccffffffffffff,0xcccdcccdcccdcccd,0xcccf0000cccf0000,0xcccfcccfcccfcccf,0xccecccecccecccec,0xccfcccfcccfcccfc])
    | 15 => (limbs [0xccff0000ccff0000,0xccff0000ffff0000,0xccff00ff00000000,0xccff00ffccff00ff,0xccffccff00000000,0xccffccff00ff00ff,0xccffccffcc00cc00,0xccffccffcccccccc])
    | 16 => (limbs [0xccffccffccffccff,0xccffffff00000000,0xccffffffccffffff,0xcdcdcdcdcdcdcdcd,0xce00ce00ce00ce00,0xcece0000cece0000,0xcececece00000000,0xcececececececece])
    | 17 => (limbs [0xcf00cf00cf00cf00,0xcf00cf00ff00ff00,0xcf00ff00cf00ff00,0xcf0f0000cf0f0000,0xcf0fcf0fcf0fcf0f,0xcfcf0000cccc0000,0xcfcf0000cfcf0000,0xcfcfcccc00000000])
    | 18 => (limbs [0xcfcfcccccfcfcccc,0xcfcfcfcf00000000,0xcfcfcfcfcccccccc,0xcfcfcfcfcf00cf00,0xcfcfcfcfcfcfcfcf,0xcfcfffffcfcfffff,0xcfff0000cfff0000,0xcfffcfffcfffcfff])
    | 19 => (limbs [0xdd00dd00dd00dd00,0xdd55dd55dd55dd55,0xddccddccddccddcc,0xdddd0000dddd0000,0xdddddddd55555555,0xddddddddcccccccc,0xdddddddddddddddd,0xddddddddffffffff])
    | 20 => (limbs [0xddffddff00000000,0xdf00df00df00df00,0xdfdfdfdf00000000,0xdfdfdfdfdfdfdfdf,0xe000e000e000e000,0xe0a0e0a0e0a0e0a0,0xe0c0e0c0e0c0e0c0,0xe0e00000e0e00000])
    | 21 => (limbs [0xe0e0e0e000000000,0xe0e0e0e0a0a0a0a0,0xe0e0e0e0c0c0c0c0,0xe0e0e0e0e0a0e0a0,0xe0e0e0e0e0e0e0e0,0xe0e0f0f0e0e0f0f0,0xe8e8e8e8e8e8e8e8,0xeaaaaaaaeaaaaaaa])
    | 22 => (limbs [0xeaaaeaaaeaaaeaaa,0xeaeac0c0eaeac0c0,0xeaeaeaea00000000,0xeaeaeaeaaaaaaaaa,0xeaeaeaeac0c0c0c0,0xeaeaeaeaea00ea00,0xeaeaeaeaeaaaeaaa,0xeaeaeaeaeaeaeaea])
    | 23 => (limbs [0xeca0eca0eca0eca0,0xeccceccccccccccc,0xeccceccceccceccc,0xecec0000ecec0000,0xececcccccccccccc,0xececccccececcccc,0xecececec00000000,0xececececa0a0a0a0])
    | 24 => (limbs [0xececececcccccccc,0xecececececcceccc,0xecececececececec,0xee000000ee000000,0xee00aa00ee00aa00,0xee00ea00ee00ea00,0xee00ee00aa00aa00,0xee00ee00cc00cc00])
    | 25 => (limbs [0xee00ee00ee00ee00,0xee00ff00ee00ff00,0xee88ee88ee88ee88,0xeea0eea0eea0eea0,0xeeaa0000cc000000,0xeeaa0000eeaa0000,0xeeaaaaaaaaaaaaaa,0xeeaaaaaaeeaaaaaa])
    | 26 => (limbs [0xeeaaeaaaeeaaeaaa,0xeeaaeeaa00000000,0xeeaaeeaaaaaaaaaa,0xeeaaeeaaeeaaeeaa,0xeecc0000eecc0000,0xeecccccceecccccc,0xeecceccceecceccc,0xeecceecc00000000])
    | 27 => (limbs [0xeecceeccaa00aa00,0xeecceecccccccccc,0xeecceecceccceccc,0xeecceecceecccccc,0xeecceecceecceecc,0xeee0e0e0eee0e0e0,0xeee0eee0eee0eee0,0xeeea0000eeea0000])
    | 28 => (limbs [0xeeeaeeeaeeeaeeea,0xeeeccccceeeccccc,0xeeecececeeececec,0xeeeceeececececec,0xeeeceeeceeeceeec,0xeeee000000000000,0xeeee0000aaaa0000,0xeeee0000cccc0000])
    | 29 => (limbs [0xeeee0000ee000000,0xeeee0000eeaa0000,0xeeee0000eecc0000,0xeeee0000eeee0000,0xeeeea0a0eeeea0a0,0xeeeeaa00eeeeaa00,0xeeeeaaaaaaaaaaaa,0xeeeeaaaaeeeeaaaa])
    | 30 => (limbs [0xeeeec0c0eeeec0c0,0xeeeecccc00000000,0xeeeeccccaaaa0000,0xeeeecccccccccccc,0xeeeeccccee00cc00,0xeeeecccceecccccc,0xeeeecccceeeecccc,0xeeeee000eeeee000])
    | 31 => (limbs [0xeeeee0e000000000,0xeeeee0e0ee00e000,0xeeeee0e0eeee0000,0xeeeee0e0eeeee0e0,0xeeeee8e8eeeee8e8,0xeeeeeaea00000000,0xeeeeeaeaeeeeeaea,0xeeeeecec00000000])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xeeeeececeecceccc,0xeeeeececeeeeecec,0xeeeeeeaaeeeeeeaa,0xeeeeeecc00000000,0xeeeeeecccccccccc,0xeeeeeecceecceecc,0xeeeeeeee00000000,0xeeeeeeee88888888])
    | 1 => (limbs [0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccccccc,0xeeeeeeeee0e0e0e0,0xeeeeeeeeecececec,0xeeeeeeeeee00ee00,0xeeeeeeeeeecceecc,0xeeeeeeeeeeee0000,0xeeeeeeeeeeeeaaaa])
    | 2 => (limbs [0xeeeeeeeeeeeecccc,0xeeeeeeeeeeeeeeee,0xeeeeffff00000000,0xeeeeffffeeeeffff,0xeeff0000eeff0000,0xeeffeeffeeffeeff,0xef00ef00ef00ef00,0xefef0000efef0000])
    | 3 => (limbs [0xf000000000000000,0xf0000000f0000000,0xf000f00000000000,0xf000f000a000a000,0xf000f000c000c000,0xf000f000f0000000,0xf000f000f000f000,0xf000f000ff00ff00])
    | 4 => (limbs [0xf000f000ffffffff,0xf000ff00f000ff00,0xf000fffff000ffff,0xf080f080f080f080,0xf0a0f000f0a0f000,0xf0a0f0a000000000,0xf0a0f0a0a0a0a0a0,0xf0a0f0a0f000f000])
    | 5 => (limbs [0xf0a0f0a0f0a0f0a0,0xf0c00000f0c00000,0xf0c0f000f0c0f000,0xf0c0f0c000000000,0xf0c0f0c0f000f000,0xf0c0f0c0f0c0f0c0,0xf0e0f0e0e0e0e0e0,0xf0e0f0e0f0a0f0a0])
    | 6 => (limbs [0xf0e0f0e0f0e0f0e0,0xf0f0000000000000,0xf0f00000f0000000,0xf0f00000f0f00000,0xf0f00000ffff0000,0xf0f00000ffffffff,0xf0f000f0f0f000f0,0xf0f05050f0f05050])
    | 7 => (limbs [0xf0f050f0f0f050f0,0xf0f07070f0f07070,0xf0f08080f0f08080,0xf0f0a000f0f0a000,0xf0f0a0a000000000,0xf0f0a0a0a0a0a0a0,0xf0f0a0a0f0f0a0a0,0xf0f0c000f0f0c000])
    | 8 => (limbs [0xf0f0c0c000000000,0xf0f0c0c0c0c0c0c0,0xf0f0c0c0f0f00000,0xf0f0c0c0f0f0c0c0,0xf0f0c0f0f0f0c0f0,0xf0f0e0e0f0f0e0e0,0xf0f0f000f000f000,0xf0f0f000f0f0f000])
    | 9 => (limbs [0xf0f0f0a0f0f0f0a0,0xf0f0f0c0f0f0f0c0,0xf0f0f0f000000000,0xf0f0f0f00000f0f0,0xf0f0f0f000f0f0f0,0xf0f0f0f030303030,0xf0f0f0f050505050,0xf0f0f0f070707070])
    | 10 => (limbs [0xf0f0f0f0a000a000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c000c000,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0e0e0e0e0,0xf0f0f0f0f0000000,0xf0f0f0f0f000f000,0xf0f0f0f0f030f030])
    | 11 => (limbs [0xf0f0f0f0f0a0f0a0,0xf0f0f0f0f0c0f0c0,0xf0f0f0f0f0e0f0e0,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0a0a0,0xf0f0f0f0f0f0c0c0,0xf0f0f0f0f0f0e0e0,0xf0f0f0f0f0f0f0a0])
    | 12 => (limbs [0xf0f0f0f0f0f5f0f5,0xf0f0f0f0f0fff0ff,0xf0f0f0f0f3f3f3f3,0xf0f0f0f0f5f5f0f0,0xf0f0f0f0f8f8f8f8,0xf0f0f0f0fafafafa,0xf0f0f0f0fcfcfcfc,0xf0f0f0f0fff0fff0])
    | 13 => (limbs [0xf0f0f0f0ffffffff,0xf0f0f0fff0f0f0ff,0xf0f0f3f0f0f0f3f0,0xf0f0f5f5f0f0f5f5,0xf0f0f8f8f0f0f8f8,0xf0f0faf0f0f0faf0,0xf0f0fcfcf0f0fcfc,0xf0f0fff0f0f0fff0])
    | 14 => (limbs [0xf0f0ffff00000000,0xf0f0fffff0f0ffff,0xf0f0ffffffffffff,0xf0f1f0f1f0f1f0f1,0xf0faf0fa00000000,0xf0faf0faf0faf0fa,0xf0ff0000f0ff0000,0xf0ff00fff0ff00ff])
    | 15 => (limbs [0xf0fff0ff00000000,0xf0fff0ff00ff00ff,0xf0fff0fff0f0f0f0,0xf0fff0fff0fff0ff,0xf0fff0ffffffffff,0xf0ffffff00000000,0xf0fffffff0ffffff,0xf1f0f1f0f1f0f1f0])
    | 16 => (limbs [0xf1f1f0f0f1f1f0f0,0xf1f1f1f1f0f0f0f0,0xf1f1f1f1f1f1f1f1,0xf300f300f300f300,0xf333f333f333f333,0xf3f0f0f0f3f0f0f0,0xf3f0f3f0f3f0f3f0,0xf3f30000f3f30000])
    | 17 => (limbs [0xf3f33333f3f33333,0xf3f3f0f000000000,0xf3f3f3f300000000,0xf3f3f3f3f0f0f0f0,0xf3f3f3f3f3f3f3f3,0xf3f3fffff3f3ffff,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500])
    | 18 => (limbs [0xf555f555f555f555,0xf5f0f0f0f5f0f0f0,0xf5f0f5f0f5f0f5f0,0xf5f5f5f500000000,0xf5f5f5f555555555,0xf5f5f5f5f0f0f0f0,0xf5f5f5f5f5f5f5f5,0xf5f5f5f5ffffffff])
    | 19 => (limbs [0xf5fff5ff00000000,0xf700f700f700f700,0xf7f70000f7f70000,0xf7f7f0f0f7f7f0f0,0xf7f7f7f700000000,0xf800f800f800f800,0xf888f888f888f888,0xf8f0f0f0f8f0f0f0])
    | 20 => (limbs [0xf8f0f8f0f0f0f0f0,0xf8f0f8f0f8f0f8f0,0xf8f80000f8f80000,0xf8f88888f8f88888,0xf8f8f0f0f0f0f0f0,0xf8f8f0f0f8f8f0f0,0xf8f8f8f0f8f8f8f0,0xf8f8f8f8f0f0f0f0])
    | 21 => (limbs [0xf8f8f8f8f8f0f8f0,0xf8f8f8f8f8f8f0f0,0xf8f8f8f8f8f8f8f8,0xfa00fa0000000000,0xfa00fa00aa00aa00,0xfa00fa00fa00fa00,0xfaaa0000faaa0000,0xfaaaaaaafaaaaaaa])
    | 22 => (limbs [0xfaaafaaaf000f000,0xfaaafaaafaaafaaa,0xfaeafaeafaeafaea,0xfaf0aa00faf0aa00,0xfaf0f0f0f0f0f0f0,0xfaf0f0f0faf0f0f0,0xfaf0faf000000000,0xfaf0faf0f0f0f0f0])
    | 23 => (limbs [0xfaf0faf0f8f0f8f0,0xfaf0faf0faf0f0f0,0xfaf0faf0faf0faf0,0xfaf8f0f0faf8f0f0,0xfaf8f8f8faf8f8f8,0xfaf8faf8f0f0f0f0,0xfaf8faf8faf0faf0,0xfaf8faf8faf8faf8])
    | 24 => (limbs [0xfafa000000000000,0xfafa0000fafa0000,0xfafaaaaa00000000,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa,0xfafac8c8fafac8c8,0xfafaeaeafafaeaea,0xfafaf0f000000000])
    | 25 => (limbs [0xfafaf0f0aaaa0000,0xfafaf0f0f0f0f0f0,0xfafaf0f0f8f8f0f0,0xfafaf0f0faf0f0f0,0xfafaf0f0fafaf0f0,0xfafaf8f800000000,0xfafaf8f8f0f0f0f0,0xfafaf8f8f8f8f8f8])
    | 26 => (limbs [0xfafaf8f8fafaf8f8,0xfafafaaafafafaaa,0xfafafaf000000000,0xfafafaf0faf0faf0,0xfafafaf0fafafaf0,0xfafafafa00000000,0xfafafafa88888888,0xfafafafaaa00aa00])
    | 27 => (limbs [0xfafafafaaaaaaaaa,0xfafafafac800c800,0xfafafafaeaeaeaea,0xfafafafaf000f000,0xfafafafaf0f0f0f0,0xfafafafaf8f8f8f8,0xfafafafafa000000,0xfafafafafa00fa00])
    | 28 => (limbs [0xfafafafafaaafaaa,0xfafafafafaf0faf0,0xfafafafafafafafa,0xfafafafaffffffff,0xfafffaff00000000,0xfafffafffafffaff,0xfbf0fbf0fbf0fbf0,0xfbfbfbfb00000000])
    | 29 => (limbs [0xfbfbfbfbfbfbfbfb,0xfc00cc00fc00cc00,0xfc00fc00cc00cc00,0xfc00fc00fc00fc00,0xfca8fca8fca8fca8,0xfccc0000fccc0000,0xfcccfccccccccccc,0xfcccfcccf000f000])
    | 30 => (limbs [0xfcccfcccfcccfccc,0xfcf00000fcf00000,0xfcf0f0f0fcf0f0f0,0xfcf0fcf000000000,0xfcf0fcf0f0f0f0f0,0xfcf0fcf0fcf0fcf0,0xfcf8f0f0fcf8f0f0,0xfcf8f8f8fcf8f8f8])
    | 31 => (limbs [0xfcf8fcf8fcf8fcf8,0xfcfc000000000000,0xfcfc0000f0f00000,0xfcfc0000fcfc0000,0xfcfca8a8fcfca8a8,0xfcfccccc00000000,0xfcfccccccccccccc,0xfcfcccccfcfccccc])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0xfcfcececfcfcecec,0xfcfcf0f0fcfcf0f0,0xfcfcf8f8fcfcf8f8,0xfcfcfc00fcfcfc00,0xfcfcfcccfcfcfccc,0xfcfcfcf0fcfcfcf0,0xfcfcfcfc00000000,0xfcfcfcfccccccccc])
    | 1 => (limbs [0xfcfcfcfcecececec,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcccfccc,0xfcfcfcfcfcfc0000,0xfcfcfcfcfcfccccc,0xfcfcfcfcfcfcf0f0,0xfcfcfcfcfcfcfcfc,0xfcfff0f0fcfff0f0])
    | 2 => (limbs [0xfcfffcfffcfffcff,0xfe00fe00ee00ee00,0xfe00fe00fe00fe00,0xfeaa0000feaa0000,0xfeccfeccfeccfecc,0xfeeefeee00000000,0xfeeefeeef000f000,0xfeeefeeefeeefeee])
    | 3 => (limbs [0xfef0f0f0fef0f0f0,0xfef0faf0fef0faf0,0xfef0fef0ee00ee00,0xfef0fef0fef0fef0,0xfefafefa00000000,0xfefafefacc00cc00,0xfefcfefcfefcfefc,0xfefe0000cccc0000])
    | 4 => (limbs [0xfefe0000eeee0000,0xfefe0000fcfc0000,0xfefe0000fefe0000,0xfefeaaaafefeaaaa,0xfefef0f000000000,0xfefef0f0fcfcf0f0,0xfefef0f0fefef0f0,0xfefefafafefefafa])
    | 5 => (limbs [0xfefefcfcfefefcfc,0xfefefefe00000000,0xfefefefecccccccc,0xfefefefef0f0f0f0,0xfefefefefcfcfcfc,0xfefefefefefefefe,0xff00000000000000,0xff000000f0000000])
    | 6 => (limbs [0xff000000ff000000,0xff000000ffffffff,0xff000f00ff000f00,0xff003300ff00ff00,0xff005f00ff005f00,0xff008800ff008800,0xff00a000ff00a000,0xff00aa0000000000])
    | 7 => (limbs [0xff00aa00ff000000,0xff00aa00ff00aa00,0xff00aa00ff00ff00,0xff00c000ff00c000,0xff00cc0000000000,0xff00cc00ff000000,0xff00cc00ff00cc00,0xff00cf00ff00cf00])
    | 8 => (limbs [0xff00ea00ff00ea00,0xff00ee00ee00ee00,0xff00ee00ff00ee00,0xff00f00000000000,0xff00f000ff000000,0xff00f000ff00f000,0xff00f300ff00f300,0xff00fa00ff00fa00])
    | 9 => (limbs [0xff00fc00ff00fc00,0xff00fe00ff00fe00,0xff00ff0000000000,0xff00ff000000ff00,0xff00ff0033003300,0xff00ff00aa000000,0xff00ff00aa00aa00,0xff00ff00cc00cc00])
    | 10 => (limbs [0xff00ff00ee00ee00,0xff00ff00f0000000,0xff00ff00f000f000,0xff00ff00fe00fe00,0xff00ff00ff000000,0xff00ff00ff00aa00,0xff00ff00ff00f000,0xff00ff00ff00fa00])
    | 11 => (limbs [0xff00ff00ff00ffff,0xff00ff00ff0fff0f,0xff00ff00ff11ff11,0xff00ff00ff33ff33,0xff00ff00ff55ff55,0xff00ff00ffaaffaa,0xff00ff00ffffff00,0xff00ff00ffffffff])
    | 12 => (limbs [0xff00ff0cff00ff0c,0xff00ff0fff00ff0f,0xff00ff11ff00ff11,0xff00ff30ff00ff30,0xff00ff55ff00ff55,0xff00ffa0ff00ffa0,0xff00ffccff00ff00,0xff00fff0ff00ff00])
    | 13 => (limbs [0xff00fff0ff00fff0,0xff00ffffff00ff00,0xff00ffffff00ffff,0xff030000ff030000,0xff03ff03ff03ff03,0xff05ff05ff05ff05,0xff08ff08ff08ff08,0xff0cff0cff0cff0c])
    | 14 => (limbs [0xff0f00000f0f0000,0xff0f0000ff000000,0xff0f0000ff0f0000,0xff0f0f0fff0f0f0f,0xff0ff000ff0ff000,0xff0fff00ff0fff00,0xff0fff0fff00ff00,0xff0fff0fff0fff0f])
    | 15 => (limbs [0xff11ff11ff11ff11,0xff20ff20ff20ff20,0xff220000ff220000,0xff22ff22ff22ff22,0xff30ff00ff30ff00,0xff30ff30ff30ff30,0xff330000ff330000,0xff330000ffff0000])
    | 16 => (limbs [0xff333333ff333333,0xff33f030ff33f030,0xff33ff00ff00ff00,0xff33ff33ff00ff00,0xff33ff33ff33ff33,0xff33ffffff33ffff,0xff3f0000ff3f0000,0xff3fff3fff3fff3f])
    | 17 => (limbs [0xff55ff5500000000,0xff55ff5555555555,0xff55ff55ff00ff00,0xff55ff55ff55ff55,0xff55ff55ffffffff,0xff5fff5f00000000,0xff5fff5fff00ff00,0xff5fff5fff5fff5f])
    | 18 => (limbs [0xff77ff77ff77ff77,0xff80ff80ff80ff80,0xff880000ff880000,0xff888888ff888888,0xff88ff00ff88ff00,0xff88ff80ff88ff80,0xff88ff8800000000,0xff88ff88ff00ff00])
    | 19 => (limbs [0xff88ff88ff88ff88,0xffa00000ffa00000,0xffa0a0a0ffa0a0a0,0xffa0ff00ffa0ff00,0xffa0ffa000000000,0xffa0ffa0ff00ff00,0xffa0ffa0ff80ff80,0xffa0ffa0ffa0ffa0])
    | 20 => (limbs [0xffa8ff88ffa8ff88,0xffa8ffa8ffa0ffa0,0xffa8ffa8ffa8ffa8,0xffaa000000000000,0xffaa0000cc880000,0xffaa0000eeaa0000,0xffaa0000ff000000,0xffaa0000ffaa0000])
    | 21 => (limbs [0xffaa0000ffff0000,0xffaaaa00ffaaaa00,0xffaaaaaa00000000,0xffaaaaaaaaaaaaaa,0xffaaaaaaffaaaaaa,0xffaacc88ffaacc88,0xffaaf0a0ff00f000,0xffaaf0a0ffaaf0a0])
    | 22 => (limbs [0xffaafaa0ffaafaa0,0xffaafaaaffaafaaa,0xffaaff0000000000,0xffaaff00ff00ff00,0xffaaff00ff88ff00,0xffaaff00ffa0ff00,0xffaaff00ffaaff00,0xffaaffa0ff00ff00])
    | 23 => (limbs [0xffaaffa0ffaaffa0,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaf0a0f0a0,0xffaaffaaff00ff00,0xffaaffaaffaa0000,0xffaaffaaffaaaaaa,0xffaaffaaffaaff00])
    | 24 => (limbs [0xffaaffaaffaaffaa,0xffaaffaaffffffff,0xffc0c0c0ffc0c0c0,0xffc0ff00ff00ff00,0xffc0ffc0c0c0c0c0,0xffc0ffc0ff00ff00,0xffc0ffc0ff80ff80,0xffc0ffc0ffc0ffc0])
    | 25 => (limbs [0xffc8ffc8ff00ff00,0xffc8ffc8ffc8ffc8,0xffcc0000ff000000,0xffcc0000ffcc0000,0xffccaa88ffccaa88,0xffcccccc00000000,0xffccccccff000000,0xffccccccffcccccc])
    | 26 => (limbs [0xffccf0c0ffccf0c0,0xffccfcccffccfccc,0xffccff00cccc0000,0xffccff00ff00ff00,0xffccff00ffccff00,0xffccff88ffccff88,0xffccffc0ffccffc0,0xffccffcc00000000])
    | 27 => (limbs [0xffccffcccccccccc,0xffccffccff00ff00,0xffccffccffccffcc,0xffccffccffffffff,0xffccffffffccffff,0xffcf0000ffcf0000,0xffcfffcf00000000,0xffddffddffddffdd])
    | 28 => (limbs [0xffe0ffe0ff00ff00,0xffe0ffe0ffa0ffa0,0xffe0ffe0ffe0ffe0,0xffeaffc0ff00ff00,0xffeaffea00000000,0xffeaffeaff00ff00,0xffeaffeaffeaffea,0xffecffecffecffec])
    | 29 => (limbs [0xffee0000cccc0000,0xffee0000eeee0000,0xffee0000ff000000,0xffee0000ffaa0000,0xffee0000ffcc0000,0xffee0000ffee0000,0xffeeaaaaffeeaaaa,0xffeeeeeeff000000])
    | 30 => (limbs [0xffeeeeeeffeeeeee,0xffeef0e0ff00f000,0xffeef0e0ffeef0e0,0xffeeffaaffeeffaa,0xffeeffccff00ff00,0xffeeffee00000000,0xffeeffeecccccccc,0xffeeffeeeeeeeeee])
    | 31 => (limbs [0xffeeffeeff00ff00,0xffeeffeeffeeffee,0xfff0000000000000,0xfff00000f0f00000,0xfff00000ff000000,0xfff00000fff00000,0xfff0f0f000000000,0xfff0f0f0f0f0f0f0])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0xfff0f0f0faf0f0f0,0xfff0f0f0ff000000,0xfff0f0f0ff00f000,0xfff0f0f0fff0f0f0,0xfff0f3f0fff0f3f0,0xfff0f8f0fff0f8f0,0xfff0faf0faf0faf0,0xfff0faf0ffa0faa0])
    | 1 => (limbs [0xfff0faf0fff0f0f0,0xfff0faf0fff0faf0,0xfff0ff00f0f00000,0xfff0ff00ff00ff00,0xfff0ff00ffa0ff00,0xfff0ff00fff0ff00,0xfff0ffc0ff00ff00,0xfff0fff000000000])
    | 2 => (limbs [0xfff0fff0aaa0aaa0,0xfff0fff0ccc0ccc0,0xfff0fff0f0f0f0f0,0xfff0fff0faf0faf0,0xfff0fff0fcf0fcf0,0xfff0fff0ff00ff00,0xfff0fff0ffa0ffa0,0xfff0fff0ffc0ffc0])
    | 3 => (limbs [0xfff0fff0fff00000,0xfff0fff0fff0f0f0,0xfff0fff0fff0ff00,0xfff0fff0fff0fff0,0xfff0fff0ffffffff,0xfff0fffffff0ffff,0xfff30000fff30000,0xfff3f0f0fff3f0f0])
    | 4 => (limbs [0xfff3fff0ff00ff00,0xfff3fff3fff3fff3,0xfff5fff5fff5fff5,0xfff8f0f0fff8f0f0,0xfff8f8f8fff8f8f8,0xfff8fff8ff00ff00,0xfff8fff8fff8fff8,0xfffa0000ff000000])
    | 5 => (limbs [0xfffa0000ffaa0000,0xfffa0000fffa0000,0xfffaf0f000000000,0xfffaf0f0ff000000,0xfffaf0f0ff00f000,0xfffaf0f0fff0f0f0,0xfffaf0f0fff8f0f0,0xfffaf0f0fffaf0f0])
    | 6 => (limbs [0xfffafafa00000000,0xfffafafaff000000,0xfffafafafffafafa,0xfffaff00ff00ff00,0xfffaff00fffaff00,0xfffaffc8ff00ff00,0xfffafff000000000,0xfffafff0ff00ff00])
    | 7 => (limbs [0xfffafff0fff0fff0,0xfffafff0fffafff0,0xfffafffa00000000,0xfffafffaaaaaaaaa,0xfffafffafafafafa,0xfffafffaff00ff00,0xfffafffafff0fff0,0xfffafffafffafffa])
    | 8 => (limbs [0xfffc0000fffc0000,0xfffcfcfcfffcfcfc,0xfffcfff0fffcfff0,0xfffcfffccccccccc,0xfffcfffcf0f0f0f0,0xfffcfffcfcfcfcfc,0xfffcfffcff00ff00,0xfffcfffcffccffcc])
    | 9 => (limbs [0xfffcfffcfffcfffc,0xfffe0000fffe0000,0xfffefffeff00ff00,0xfffefffefffefffe,0xffff000000000000,0xffff000000ff0000,0xffff000005050000,0xffff00000c0c0000])
    | 10 => (limbs [0xffff00000f0f0000,0xffff000033330000,0xffff000055550000,0xffff000077770000,0xffff000088880000,0xffff0000a0a00000,0xffff0000aa000000,0xffff0000aaaa0000])
    | 11 => (limbs [0xffff0000afaf0000,0xffff0000c0c00000,0xffff0000cc000000,0xffff0000cc880000,0xffff0000cccc0000,0xffff0000ccff0000,0xffff0000ecec0000,0xffff0000ee000000])
    | 12 => (limbs [0xffff0000eeaa0000,0xffff0000eecc0000,0xffff0000eeee0000,0xffff0000f0000000,0xffff0000f0f00000,0xffff0000f5f50000,0xffff0000fafa0000,0xffff0000fc000000])
    | 13 => (limbs [0xffff0000fccc0000,0xffff0000fcf00000,0xffff0000fcfc0000,0xffff0000ff000000,0xffff0000ff330000,0xffff0000ff550000,0xffff0000ff880000,0xffff0000ffa00000])
    | 14 => (limbs [0xffff0000ffaa0000,0xffff0000ffc00000,0xffff0000ffcc0000,0xffff0000ffee0000,0xffff0000fff00000,0xffff0000fffa0000,0xffff0000ffff0055,0xffff0000ffff00aa])
    | 15 => (limbs [0xffff0000ffff00cc,0xffff0000ffff00f0,0xffff0000ffff00ff,0xffff0000ffff0303,0xffff0000ffff0f0f,0xffff0000ffff3300,0xffff0000ffff3333,0xffff0000ffff5555])
    | 16 => (limbs [0xffff0000ffffa0a0,0xffff0000ffffaaaa,0xffff0000ffffc0c0,0xffff0000ffffcccc,0xffff0000fffff0f0,0xffff0000fffffafa,0xffff0000ffffff00,0xffff0000ffffffff])
    | 17 => (limbs [0xffff000fffff000f,0xffff0011ffff0011,0xffff0044ffff0044,0xffff0050ffff0050,0xffff005500000000,0xffff0055ffff0000,0xffff0055ffff0055,0xffff0055ffff00ff])
    | 18 => (limbs [0xffff0088ffff0088,0xffff00aaffff00aa,0xffff00cc00000000,0xffff00ccffff0000,0xffff00ccffff00cc,0xffff00f000000000,0xffff00f0ff000000,0xffff00f0ffff0000])
    | 19 => (limbs [0xffff00f0ffff00f0,0xffff00fcffff00fc,0xffff00ff00000000,0xffff00ff00ff00ff,0xffff00ffff000000,0xffff00ffffff0000,0xffff00ffffff00ff,0xffff00ffffffffff])
    | 20 => (limbs [0xffff0101ffff0101,0xffff0300ffff0300,0xffff0303ffff0303,0xffff0c0cffff0c0c,0xffff0f00ffff0f00,0xffff0f0fffff0f0f,0xffff0f0fffffffff,0xffff0fff00000000])
    | 21 => (limbs [0xffff0fffffff0fff,0xffff1111ffff0000,0xffff1111ffff1111,0xffff1155ffff1155,0xffff2020ffff2020,0xffff2200ffff2200,0xffff2222ffff2222,0xffff3000ffff3000])
    | 22 => (limbs [0xffff3030ffff3030,0xffff3030fffff0f0,0xffff30f0ffff30f0,0xffff3300ffff3300,0xffff3330ffff3330,0xffff333333333333,0xffff3333ffff0000,0xffff3333ffff3333])
    | 23 => (limbs [0xffff33ff00000000,0xffff33ffffff33ff,0xffff3f3fffff3f3f,0xffff444400000000,0xffff5000ffff5000,0xffff505000000000,0xffff5050ff005000,0xffff5050ffff0000])
    | 24 => (limbs [0xffff5050ffff5050,0xffff50f0ffff50f0,0xffff5500ffff5500,0xffff555500000000,0xffff555555555555,0xffff5555ffff0000,0xffff5555ffff5555,0xffff5555ffffffff])
    | 25 => (limbs [0xffff55ff00000000,0xffff5f5f00000000,0xffff5f5fffff5f5f,0xffff7070ffff7070,0xffff8080ffff0000,0xffff8080ffff8080,0xffff8800ffff0000,0xffff8800ffff8800])
    | 26 => (limbs [0xffff8880ffff8880,0xffff888800000000,0xffff888888888888,0xffff8888cccc8888,0xffff8888ff008800,0xffff8888ff888888,0xffff8888ffff0000,0xffff8888ffff8080])
    | 27 => (limbs [0xffff8888ffff8800,0xffff8888ffff8888,0xffff8888ffffaaaa,0xffff88ccffff88cc,0xffffa000ffffa000,0xffffa080ffffa080,0xffffa0a0a0a0a0a0,0xffffa0a0ff00a000])
    | 28 => (limbs [0xffffa0a0ffa0a0a0,0xffffa0a0ffff0000,0xffffa0a0ffffa000,0xffffa0a0ffffa0a0,0xffffa800ffffa800,0xffffa888ffffa888,0xffffa8a0ffffa8a0,0xffffa8a8ffff0000])
    | 29 => (limbs [0xffffa8a8ffffa8a8,0xffffaa0000000000,0xffffaa00eeccaa00,0xffffaa00ffff0000,0xffffaa00ffff8800,0xffffaa00ffffa000,0xffffaa00ffffaa00,0xffffaa00ffffaaaa])
    | 30 => (limbs [0xffffaa80ffffaa80,0xffffaa88ffff0000,0xffffaa88ffffaa88,0xffffaaa0ffff0000,0xffffaaa0ffffa0a0,0xffffaaa0ffffaa00,0xffffaaa0ffffaaa0,0xffffaaa8ffffaaa8])
    | 31 => (limbs [0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaacccc8888,0xffffaaaaeeeeaaaa,0xffffaaaaf0f0a0a0,0xffffaaaaff00aa00,0xffffaaaaffaaaaaa,0xffffaaaaffff0000])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0xffffaaaaffffa0a0,0xffffaaaaffffaa00,0xffffaaaaffffaaaa,0xffffaaaaffffffff,0xffffaaffffffaaff,0xffffbb00ffffbb00,0xffffbbbbffffbbbb,0xffffc000ffff0000])
    | 1 => (limbs [0xffffc000ffffc000,0xffffc080ffffc080,0xffffc0c000000000,0xffffc0c0cc00c000,0xffffc0c0ff000000,0xffffc0c0ff00c000,0xffffc0c0ffc0c0c0,0xffffc0c0ffff0000])
    | 2 => (limbs [0xffffc0c0ffffc000,0xffffc0c0ffffc0c0,0xffffc0c0fffff0f0,0xffffc0ccffffc0cc,0xffffc0f0ffffc0f0,0xffffc8c0ffffc8c0,0xffffc8c800000000,0xffffc8c8ff00c800])
    | 3 => (limbs [0xffffc8c8ffff0000,0xffffc8c8ffff8888,0xffffc8c8ffffc0c0,0xffffc8c8ffffc8c8,0xffffcc00cc00cc00,0xffffcc00ffff0000,0xffffcc00ffffcc00,0xffffcc88ffffcc88])
    | 4 => (limbs [0xffffccc000000000,0xffffccc0ffffccc0,0xffffcccc00000000,0xffffcccca0a08080,0xffffccccaa008800,0xffffcccccc00cc00,0xffffcccccccccccc,0xffffcccceeeecccc])
    | 5 => (limbs [0xffffccccf0f0c0c0,0xffffccccff000000,0xffffccccff00cc00,0xffffccccffcccccc,0xffffccccffff0000,0xffffccccffff8888,0xffffccccffffcc00,0xffffccccffffcccc])
    | 6 => (limbs [0xffffccff00000000,0xffffccffffffccff,0xffffd0d0ffffd0d0,0xffffdddd00000000,0xffffddddffffdddd,0xffffe000ffffe000,0xffffe0c0ffffe0c0,0xffffe0e000000000])
    | 7 => (limbs [0xffffe0e0ff00e000,0xffffe0e0ffff0000,0xffffe0e0ffffa0a0,0xffffe0e0ffffe0e0,0xffffea00ffffea00,0xffffeaeaffffeaea,0xffffecec00000000,0xffffececffffecec])
    | 8 => (limbs [0xffffee00ffffee00,0xffffeeaaffffeeaa,0xffffeecc00000000,0xffffeeccaa00aa00,0xffffeeccffffeecc,0xffffeeee00000000,0xffffeeeeeeeeeeee,0xffffeeeeffff0000])
    | 9 => (limbs [0xffffeeeeffffcccc,0xffffeeeeffffeeee,0xfffff000ccccc000,0xfffff000f000f000,0xfffff000fcccf000,0xfffff000ff00f000,0xfffff000ffff0000,0xfffff000ffffa000])
    | 10 => (limbs [0xfffff000ffffc000,0xfffff000fffff000,0xfffff030fffff030,0xfffff050fffff050,0xfffff0a0ffffa0a0,0xfffff0a0fffff000,0xfffff0a0fffff0a0,0xfffff0c000000000])
    | 11 => (limbs [0xfffff0c0ff00f000,0xfffff0c0ffffc0c0,0xfffff0c0fffff0c0,0xfffff0e0fffff0e0,0xfffff0f000000000,0xfffff0f005050000,0xfffff0f00c0c0000,0xfffff0f055555050])
    | 12 => (limbs [0xfffff0f088888080,0xfffff0f0a0a0a0a0,0xfffff0f0aa00a000,0xfffff0f0aaaaa0a0,0xfffff0f0cc00c000,0xfffff0f0cccc0000,0xfffff0f0ccccc0c0,0xfffff0f0ee00e000])
    | 13 => (limbs [0xfffff0f0eeeee0e0,0xfffff0f0f0f0f0f0,0xfffff0f0f5f5f0f0,0xfffff0f0fafaf0f0,0xfffff0f0fcf0f0f0,0xfffff0f0fcfcf0f0,0xfffff0f0fefef0f0,0xfffff0f0ff000000])
    | 14 => (limbs [0xfffff0f0ff00a000,0xfffff0f0ff00c000,0xfffff0f0ff00f000,0xfffff0f0ff88f080,0xfffff0f0ffa0f0a0,0xfffff0f0ffaaf0a0,0xfffff0f0fff0f0f0,0xfffff0f0fffaf0f0])
    | 15 => (limbs [0xfffff0f0fffcf0f0,0xfffff0f0ffff0000,0xfffff0f0ffff3030,0xfffff0f0ffff8080,0xfffff0f0ffffa000,0xfffff0f0ffffa0a0,0xfffff0f0ffffc000,0xfffff0f0ffffc0c0])
    | 16 => (limbs [0xfffff0f0ffffe0e0,0xfffff0f0fffff000,0xfffff0f0fffff0a0,0xfffff0f0fffff0c0,0xfffff0f0fffff0f0,0xfffff0f0fffff0ff,0xfffff0f0fffffafa,0xfffff0f0ffffffff])
    | 17 => (limbs [0xfffff0ff00000000,0xfffff0fffffff0ff,0xfffff1f1fffff1f1,0xfffff3f0fffff3f0,0xfffff3f300000000,0xfffff3f3fffff3f3,0xfffff800fffff800,0xfffff8f0fffff8f0])
    | 18 => (limbs [0xfffff8f800000000,0xfffff8f888888888,0xfffff8f8ff88f888,0xfffff8f8ffff0000,0xfffff8f8ffff8888,0xfffff8f8fffff0f0,0xfffff8f8fffff8f8,0xfffffa00ffff0000])
    | 19 => (limbs [0xfffffa00ffffaa00,0xfffffa00fffff000,0xfffffa00fffffa00,0xfffffaaafffffaaa,0xfffffaf000000000,0xfffffaf0aa00aa00,0xfffffaf0ff00aa00,0xfffffaf0ff00fa00])
    | 20 => (limbs [0xfffffaf0ffa0faa0,0xfffffaf0ffff0000,0xfffffaf0fffff0f0,0xfffffaf0fffffaf0,0xfffffaf8fffffaf8,0xfffffafa00000000,0xfffffafaaaaaaaaa,0xfffffafaffaafaaa])
    | 21 => (limbs [0xfffffafaffff0000,0xfffffafaffffaaaa,0xfffffafafffffafa,0xfffffccc00000000,0xfffffcf000000000,0xfffffcf0cc00cc00,0xfffffcf0fffffcf0,0xfffffcfc00000000])
    | 22 => (limbs [0xfffffcfccccccccc,0xfffffcfcf0f0f0f0,0xfffffcfcff00fc00,0xfffffcfcffccfccc,0xfffffcfcffffcccc,0xfffffcfcfffff0f0,0xfffffcfcfffffcfc,0xfffffefe00000000])
    | 23 => (limbs [0xfffffefefffffefe,0xffffff0000000000,0xffffff00f0f0f000,0xffffff00ff00ff00,0xffffff00ffaaff00,0xffffff00fff0ff00,0xffffff00ffff0000,0xffffff00ffffcc00])
    | 24 => (limbs [0xffffff00fffff000,0xffffff00ffffff00,0xffffff00ffffffff,0xffffff0fffffff0f,0xffffff33ffffff33,0xffffff55ff00ff00,0xffffff55ffffff55,0xffffff88ffffff88])
    | 25 => (limbs [0xffffffa0ffffffa0,0xffffffaaaaaaaaaa,0xffffffaaffaaffaa,0xffffffaaffffffaa,0xffffffc0ff00ff00,0xffffffcc00000000,0xffffffcccccccccc,0xffffffccff00ff00])
    | 26 => (limbs [0xffffffccffccffcc,0xffffffccffffcccc,0xffffffccffffff00,0xffffffccffffffcc,0xffffffee00000000,0xfffffff000000000,0xfffffff0ff00ff00,0xfffffff0fff0fff0])
    | 27 => (limbs [0xfffffff0fffff0f0,0xfffffff0ffffff00,0xfffffff0fffffff0,0xfffffffa00000000,0xfffffffaff00ff00,0xfffffffc00000000,0xfffffffcff00ff00,0xfffffffcfffffffc])
    | 28 => (limbs [0xffffffff0000000f,0xffffffff000000aa,0xffffffff00000303,0xffffffff00000a0a,0xffffffff00000c0c,0xffffffff00000f00,0xffffffff00000f0f,0xffffffff00001111])
    | 29 => (limbs [0xffffffff00002222,0xffffffff00003300,0xffffffff00003333,0xffffffff00003f3f,0xffffffff00005500,0xffffffff00008888,0xffffffff0000a0a0,0xffffffff0000aaaa])
    | 30 => (limbs [0xffffffff0000f000,0xffffffff0000ff00,0xffffffff0000ffff,0xffffffff00050005,0xffffffff000c000c,0xffffffff00550055,0xffffffff00880088,0xffffffff00a000a0])
    | 31 => (limbs [0xffffffff00aa00aa,0xffffffff00ff0000,0xffffffff00ff00ff,0xffffffff03000300,0xffffffff03030303,0xffffffff05050505,0xffffffff0a000a00,0xffffffff0c000c00])
    | _ => 0
  | 7, j =>
    match j with
    | 0 => (limbs [0xffffffff0c0c0000,0xffffffff0c0c0c0c,0xffffffff0f000000,0xffffffff0f000f00,0xffffffff0f00ff00,0xffffffff0f0f0f0f,0xffffffff10101010,0xffffffff11001100])
    | 1 => (limbs [0xffffffff11111111,0xffffffff11113333,0xffffffff30300000,0xffffffff30303030,0xffffffff33000000,0xffffffff33003300,0xffffffff33333333,0xffffffff3333ffff])
    | 2 => (limbs [0xffffffff44004400,0xffffffff44444444,0xffffffff55005500,0xffffffff5500ff00,0xffffffff55555555,0xffffffff5f5f5f5f,0xffffffff77777777,0xffffffff80008000])
    | 3 => (limbs [0xffffffff80808080,0xffffffff88008800,0xffffffff88880000,0xffffffff88888080,0xffffffff88888888,0xffffffffa0000000,0xffffffffa000a000,0xffffffffa0a00000])
    | 4 => (limbs [0xffffffffa0a0a0a0,0xffffffffa8a88888,0xffffffffa8a8a0a0,0xffffffffa8a8a8a8,0xffffffffaa000000,0xffffffffaa008800,0xffffffffaa00a000,0xffffffffaa00aa00])
    | 5 => (limbs [0xffffffffaa00aaaa,0xffffffffaa00ff00,0xffffffffaa888888,0xffffffffaa88aa00,0xffffffffaa88aa88,0xffffffffaaa0a0a0,0xffffffffaaa0aaa0,0xffffffffaaaa0000])
    | 6 => (limbs [0xffffffffaaaa8888,0xffffffffaaaaa0a0,0xffffffffaaaaaaaa,0xffffffffaaffaaff,0xffffffffaf00af00,0xffffffffbb00bb00,0xffffffffc000c000,0xffffffffc080c080])
    | 7 => (limbs [0xffffffffc0c0c0c0,0xffffffffc888c888,0xffffffffcc000000,0xffffffffcc008800,0xffffffffcc00c000,0xffffffffcc00cc00,0xffffffffcc80cc80,0xffffffffcc880000])
    | 8 => (limbs [0xffffffffcc88cc88,0xffffffffcccc0000,0xffffffffccccc0c0,0xffffffffcccccc00,0xffffffffcccccccc,0xffffffffccccffff,0xffffffffccffccff,0xffffffffcf00cf00])
    | 9 => (limbs [0xffffffffe000e000,0xffffffffe0e0e0e0,0xffffffffea00ea00,0xffffffffec00ec00,0xffffffffeca0eca0,0xffffffffee000000,0xffffffffee00cc00,0xffffffffee00ee00])
    | 10 => (limbs [0xffffffffeeaaeeaa,0xffffffffeecceecc,0xffffffffeeee0000,0xffffffffeeeeaaaa,0xffffffffeeeeeeee,0xfffffffff0000000,0xfffffffff000f000,0xfffffffff000ff00])
    | 11 => (limbs [0xfffffffff030f030,0xfffffffff080f080,0xfffffffff0a00000,0xfffffffff0a0f0a0,0xfffffffff0c0f0c0,0xfffffffff0f00000,0xfffffffff0f0a0a0,0xfffffffff0f0f0f0])
    | 12 => (limbs [0xfffffffff800f800,0xfffffffff888f888,0xfffffffff8f8f8f8,0xfffffffffa000000,0xfffffffffa00fa00,0xfffffffffaf0faf0,0xfffffffffafa0000,0xfffffffffafaaaaa])
    | 13 => (limbs [0xfffffffffafaf0f0,0xfffffffffafafafa,0xfffffffffc000000,0xfffffffffc00f000,0xfffffffffc00fc00,0xfffffffffca8fca8,0xfffffffffcccfccc,0xfffffffffcf0fcf0])
    | 14 => (limbs [0xfffffffffcfc0000,0xfffffffffcfcfcfc,0xfffffffffe00fe00,0xfffffffffefefefe,0xffffffffff000000,0xffffffffff000f00,0xffffffffff005500,0xffffffffff008800])
    | 15 => (limbs [0xffffffffff00a000,0xffffffffff00aa00,0xffffffffff00cc00,0xffffffffff00ee00,0xffffffffff00f000,0xffffffffff00fa00,0xffffffffff00fc00,0xffffffffff00ff00])
    | 16 => (limbs [0xffffffffff00ff33,0xffffffffff00ffff,0xffffffffff05ff05,0xffffffffff0cff0c,0xffffffffff0fff0f,0xffffffffff11ff11,0xffffffffff30ff30,0xffffffffff33ff33])
    | 17 => (limbs [0xffffffffff55ff55,0xffffffffff80ff80,0xffffffffff880000,0xffffffffff88ff88,0xffffffffffa00000,0xffffffffffa0a0a0,0xffffffffffa0ff00,0xffffffffffa0ffa0])
    | 18 => (limbs [0xffffffffffa8ffa8,0xffffffffffaa0000,0xffffffffffaaff00,0xffffffffffaaffaa,0xffffffffffc0ffc0,0xffffffffffcc0000,0xffffffffffccffcc,0xfffffffffff00000])
    | 19 => (limbs [0xfffffffffff0f0f0,0xfffffffffff0ff00,0xfffffffffff0fff0,0xfffffffffffafffa,0xffffffffffff0000,0xffffffffffff0f0f,0xffffffffffff3333,0xffffffffffff5555])
    | 20 => (limbs [0xffffffffffff8888,0xffffffffffffa0a0,0xffffffffffffaa00,0xffffffffffffaaaa,0xffffffffffffcc00,0xffffffffffffcccc,0xffffffffffffeeee,0xfffffffffffff000])
    | 21 => (limbs [0xfffffffffffff0f0,0xfffffffffffffafa,0xfffffffffffffcfc,0xffffffffffffff00,0xffffffffffffffcc,0xfffffffffffffff0])
    | _ => 0
  | _, _ => 0
private def wireAt (i : Nat) : Nat :=
  (wireAtBlocks (i / 256) (i / 8 % 32) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xd20304005039e883,0x800676a2c83d6746,0xb4b4c1001b596821,0x30014de96a0f3951,0x9e8da0c005bea368,0x19])
    | 1 => (limbs [0xe8da0c0051b9e283,0xc00672a0e830019c,0xaa12830019ca0da0,0x3001b59f920c0062,0x3d67a18006cfa068,0x1b])
    | 2 => (limbs [0xe8da0f2e51b5a0c2,0x80051b5f28300185,0xba3683001b5967a1,0x30014b68aa0c0060,0xc96f20c006a0a368,0x19])
    | 3 => (limbs [0xd6e30400672a4c83,0xf3951b468c1ce546,0xea06830014b66ca0,0x3001b3df920c006d,0xce9320c006389c48,0x19])
    | 4 => (limbs [0xa8b20f3951b488c1,0xc0060da36830019c,0x2a70830019ca8da0,0x3001b3281a0c0067,0x5e8120c00674a368,0x1b])
    | 5 => (limbs [0x28da0c0052ca3683,0xf39548464c100196,0x2a3683001b3e84a0,0x3ced46d2d3040069,0x6d80304006c5a068,0xce54])
    | 6 => (limbs [0xe84a0c00671a3683,0x400676a2a83001a7,0xce546d7230])
    | _ => 0
  | _, _ => 0
private def states3 (i : Nat) : Nat :=
  (states3Blocks (i / 256) (i / 8 % 32) >>> (42 * (i % 8))) &&& 0x3ffffffffff
private def jumps3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xf800480d018d406,0x3])
    | 1 => 0x6d020fb70000f
    | 2 => 0xb60a
    | _ => 0
  | _, _ => 0
private def jumps3 (i : Nat) : Nat :=
  (jumps3Blocks (i / 256) (i / 8 % 32) >>> (9 * (i % 8))) &&& 0x1ff
private def states4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x18a00000672a36a3,0xe1821c0056b93096,0x223a45628000014d,0x33951b63cc300197,0xc00000ae8d611600,0x261800eff46d7db0,0x19728da2])
    | 1 => (limbs [0x98600336d15694c3,0xe81a0c0077fd0949,0xf0dd1b61800001b3,0x3bfd1b56cd2001df,0xc00000e654b51600,0xf63000001b3e81a1,0x1dff60ac])
    | 2 => (limbs [0x916003bfe6da36c3,0xe0730c00000bc0d5,0xe8dbdf61800ce546,0x3d4672a36c30015a,0xc00672a3626d8600,0xb61800f5b9ca8db0,0x1dff51d1])
    | 3 => (limbs [0xd460000056aa2a87,0x281b0c00000ceb46,0x34251661800dad97,0x36b672a36c3001d1,0xc00000d093854600,0xb61800000002971a,0x19caa451])
    | 4 => (limbs [0x9460035b672a36c3,0x32c13c00000960ee,0xa8d8416180000000,0x3bfedaa06c30019c,0x400000dad2c50e00,0xa468000019c98023,0x2ada5])
    | 5 => (limbs [0x11600000574a2a87,0xd2c30c00000ce8d6,0x31c2ac45800ced46,0xcce4f00000,0xc00000c449151a00,0x6618000019ce4c21,0x1c834251])
    | 6 => (limbs [0x9e0036b6aaa36c3,0xa5ba1c000000014b,0x2b5a5a468000019c,0x3bfe7fa36c300000,0xc00672cb946d8600,0xa61800a9945681b0,0x197222bb])
    | 7 => (limbs [0xd86000006d687287,0xce3b0c0065ca1311,0x336d1543800ce546,0x3bfd4ca12c300000,0xc0077fc773898600,0x3618000014dd1ba1,0x1dd35dd0])
    | 8 => (limbs [0x89e003bfe5aa36c3,0x5f930c0000000165,0x34251b61800effb0,0x3c7e84a2cc3001b7,0xc0000000185c9e00,0x743800001095a522,0x31144])
    | 9 => (limbs [0x5160000067211a8b,0x95bac800000a7b4b,0xf3951b6180000128,0x2b5d1b7c0c3001ac,0xc000000014dcae00,0xf438000019c95622,0x33949])
    | 10 => (limbs [0xd160033951b018c3,0x1a522c00000cb940,0x1d530c4c8000019b,0x5377929300000,0xc00000cdaf551600,0x227800001df684a4,0x69])
    | 11 => (limbs [0x5860033951b980c3,0x5ab22c00672a36c4,0xb0151b618000019b,0x3a7e84a36c30019c,0xc0069c88eee98600,0xa61800f17a128db0,0x19ca8dc4])
    | 12 => (limbs [0x9e000006764b48d,0x28b21c000000019d,0x28b1ce6180000157,0x33951b21ec1001a1,0xc00000c44fc91600,0x9618000019ca8aa1,0x1df74250])
    | 13 => (limbs [0x98a003be684a36c3,0x30693c0056ba3696,0x3392454680000000,0x676a2a9300000,0x400000ce511d0e00,0xb61f7fd0946d1a40,0x1c4b4251])
    | 14 => (limbs [0x50e0033951b21ec3,0xa63a1c00000d7740,0xa8da11618000019c,0xa564f0019c,0x400000dad40d2600,0x6518000012618625,0x308d1])
    | 15 => (limbs [0x1860000056e4b48d,0xe5621c006bba0693,0xa8d97f61800001b3,0x2b5baa4b0c90019c,0xc00000a6f49d0e00,0xe58800ce546d2630,0x1642a])
    | 16 => (limbs [0x91600000552a2a87,0x522a3400000cecd2,0xf3951b61800001b5,0x77fa5a8b001e4,0xc000000019c89e00,0xb618000019ca8da2,0x1e733951])
    | 17 => (limbs [0x526003be672a36c3,0xcdc30c00000a2af2,0x73951b61800ce546,0x32e51b88ec3001b0,0xc000000019c49e00,0x327800d65a128db0,0x67])
    | 18 => (limbs [0xd16000006d644287,0x1ab22c00000d5f40,0x3bfca9438000019e,0x3bfe0ea36c300000,0xc00000a2abcd2a00,0xc43800001b5a7ea1,0x36b4a])
    | 19 => (limbs [0xd460035dd03694c3,0x68db0c00000d7740,0x28dae480800effa1,0x629a068beffa1,0xc0077fc2146d8600,0xf43800eff5ae84b0,0x36b4a])
    | 20 => (limbs [0x51600367e22a06c3,0xe8db0c00000cecf5,0x33b35545800effa0,0x66998a9300000,0xc00672a366958600,0x745800cb946e22b0,0x281bc])
    | 21 => (limbs [0x10e00000000c164f,0x68da0c00000dad3f,0xf422de6180000183,0x3a2672a36c3001df,0xfbfe84a908ca0200,0x458000019ca1ca1,0x33b21])
    | 22 => (limbs [0x10e0000060a88087,0xdac22c00000ce526,0x306cc7438000015a,0x5d54b08d00000,0xc00000ce4b711a00,0xe27800ce546d2030,0x5b])
    | 23 => (limbs [0xd860039ee11a36c3,0x1a922c0079ace546,0x359a40468000019b,0x6d688a8700000,0xfbfe84a3696a0200,0x345800eff9da8db0,0x36b50])
    | 24 => (limbs [0xd86000006cfa06a3,0x33813c0073dcfd46,0x33950d4380000000,0x33b51ba2ac300000,0xc00672a369618600,0xb61800001c8297a2,0x1a9f3951])
    | 25 => (limbs [0xd0e0000050996ca3,0xa8db0c00000c1b46,0x222adc62800effa0,0x33953fa36c300197,0x800720d094558600,0x76180000188967a3,0x19ca8d94])
    | 26 => (limbs [0x9c2003bfed3a06c3,0x284b0c00684a3696,0xe81adc68800effa1,0x4257aa8b001df,0x400000ab94550e00,0xd438000015ad2ca3,0x34d53])
    | 27 => (limbs [0x50e00342664a36c3,0xc1830c00000ab545,0xf3b4c761800ce546,0x5726b08b001df,0xc00672a3651d8400,0x4468000000030613,0x33924])
    | 28 => (limbs [0xd0e000005155ce87,0x67e30c00000dad40,0x367d0349800cd345,0x69f7748b00000,0xc0000093ef7d2600,0x264800e65aee81b0,0x1a11eaac])
    | 29 => (limbs [0x5920033951ba06c3,0x27893c0069075491,0xe8dc266180000000,0x3bfebba06c3001df,0xc0077fd2d4998600,0xb51800ce55328db0,0x33251])
    | 30 => (limbs [0x11c001d5306590d1,0x5a8a2c00000cb8b4,0x367a21438000019b,0x3bfd0396cc300000,0xc00672a366cd8600,0xf27800ce546e22b0,0x66])
    | 31 => (limbs [0x9860036b503860c3,0xc34b0c00672a3740,0x296bd545800ce546,0x676a2a8300000,0xc00672a368c98600,0x9618000015ae62a1,0x153281cd])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xd06000006766b08b,0xdaba2c00000ce546,0xb4251b618000015a,0x5f24f001b7,0xc0077fccd46d8600,0x9458000019a9a522,0x32e50])
    | 1 => (limbs [0x5160033951b694c3,0x284a2c00000ee94b,0x33251b43800001a7,0x66fa068b00000,0xc006d7ce546d8600,0xa45800e7b9928db0,0x33c34])
    | 2 => (limbs [0x9260034253da36c3,0x97e2a400000a7aee,0x175aae54800000ea,0xa6a5700000,0xc0068493ef558600,0x2548000000032e93,0x297ac])
    | 3 => (limbs [0x89e0000040178e8b,0x162a1c0000000197,0x3bfd094980000197,0x6bba12a300000,0xc00684a2a74d8600,0x661800d998468db0,0x19da8ab5])
    | 4 => (limbs [0x91a00000666a2a87,0xe1821c00000ab496,0x33951b61800001b3,0x3bfe75a36c3001a1,0xc00000ce41a50600,0xf61800ab546da930,0x19ca8dd0])
    | 5 => (limbs [0x516003bfec1a06c3,0xd67a9800000cccd4,0x2b5ab347000001ae,0x3bfe84a36c300000,0xc00000001480ae00,0x561800001a7223a1,0x1dff3b51])
    | 6 => (limbs [0xd160033951b38ac3,0xd08b0c00000a5540,0x33251b49800c1b46,0x367e2fa06c300000,0xc00000eff4112600,0x261800eff8468db0,0x1dff424e])
    | 7 => (limbs [0x5860000066da1e8b,0xd22a340077fd8342,0x28dac280800001ab,0xd3c4feffa1,0x40000000138cae00,0x141800000f7d6126,0x28d84])
    | _ => 0
  | _, _ => 0
private def states4 (i : Nat) : Nat :=
  (states4Blocks (i / 256) (i / 8 % 32) >>> (53 * (i % 8))) &&& 0x1fffffffffffff
private def jumps4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x201a085000029036,0x3a00401])
    | 1 => (limbs [0xa0000000200160e5,0x800209])
    | 2 => (limbs [0x20ed000002006000,0x401607])
    | 3 => (limbs [0x11110500001a000,0x801])
    | 4 => (limbs [0x2e00e0000c002a,0x4403a03])
    | 5 => (limbs [0xe04a16211b098000,0x1207])
    | 6 => (limbs [0x800400e0c803a036,0x3800600])
    | 7 => (limbs [0x8004000016135046,0x3c00402])
    | 8 => (limbs [0xa000060002014004,0x100ce07])
    | 9 => (limbs [0xe17101a00022205a,0x401e800])
    | 10 => (limbs [0x20840081bf0200e8,0x31400400])
    | 11 => (limbs [0x803202005a21120b,0x21790])
    | 12 => (limbs [0xb00009a048002040,0x19800023])
    | 13 => 0x2e004048
    | _ => 0
  | _, _ => 0
private def jumps4 (i : Nat) : Nat :=
  (jumps4Blocks (i / 256) (i / 8 % 32) >>> (12 * (i % 8))) &&& 0xfff
private def states5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x8be00000000c986f,0x9612e400000001c7,0x5af37800000ee,0x6724228f00000,0xc00000e392612e00,0xa37800000002a99b,0xb])
    | 1 => (limbs [0x9560000071cd088f,0x1581f800000c22ea,0xe4c25a6a80000000,0x720b9a8f001e2,0xc00000000af0fa00,0xd3b800000001de9e,0x47])
    | 2 => (limbs [0xd460000071892297,0xef123c00000d7740,0x357bfb47800001df,0x77fba88f00000,0xc0077fa130e5a600,0xc47800001c2f4223,0x2b5a4])
    | 3 => (limbs [0x4be000005524988f,0x1af1ec00000001c8,0x3902c84b80000000,0x26e7b00000,0x400000c569613a00,0xb3d8000000011a1f,0x3b])
    | 4 => (limbs [0xcde000000009de5f,0x663b1c00000001a2,0x34b24556800eff84,0x74d5d68f00000,0x800000e3fa111e00,0xc78800001945582b,0xb21612a])
    | 5 => (limbs [0x99600000000b086f,0xdac34c0077fd46ee,0x2b25154b800eff46,0x60a4848f00000,0xc000000015b8de00,0xb71800001a372e23,0x1dff3b51])
    | 6 => (limbs [0x14e000000006065f,0x68aa9c00000bdd2f,0x41f378000017d,0x72726c9b00000,0xc000004b47393a00,0x24e800001a108da3,0x391ac])
    | 7 => (limbs [0x972000000004d47d,0x2199dc00000a06b0,0x248ac25a80000000,0xe305f00000,0xc000006acb097200,0x74bf7fd0946d1bc0,0x32e44])
    | 8 => (limbs [0x56a003bfde393ec7,0x2e7a3c00000936af,0x28da4265800001c7,0x8ce7700197,0xc00000e9fa111e00,0xb65800001945eaa3,0x1a129d51])
    | 9 => (limbs [0x11e0000069a774ab,0x969bc800000dc5a1,0x3bfac44b800a36f8,0x77f4f08f00000,0xc000000019c89e00,0x266800001c3ab5a3,0x1c82f1ac])
    | 10 => (limbs [0x4de003bfd1b07ec3,0x5e97c0000000196,0x3424a25380000000,0x8f46f00000,0xc00000eacbad1e00,0xd65800000000b41e,0x1a104b08])
    | 11 => (limbs [0x11e000000006087d,0xd6429c00000e7b58,0x332b4a47800000be,0x6844b4ad00000,0xc00000cd34552e00,0x53b800000002af9b,0x2c])
    | 12 => (limbs [0x14e0000070bb608f,0x12fab400000d9f0c,0x2513e800001a1,0x77f5bc9700000,0xc00000d08d715600,0xe47800000d15642c,0x3bcde])
    | 13 => (limbs [0x11e000005eea2aa7,0x33097c00000ce496,0x3423865580000000,0xef85f00000,0xc00000ee82413600,0xb37800dada1112b1,0x63])
    | 14 => (limbs [0xde00000000ad46f,0x18325c000000011d,0x2ec3780000114,0x56b7aa8f00000,0xc00000efe8613600,0x24e800001cf6ad23,0x3bfa6])
    | 15 => (limbs [0x54e000006bb860a7,0x24b9dc00000b611f,0x1d50964d80000000,0xf1e5f00000,0xc00000bb34155600,0x955800001c72b5a3,0x3013c])
    | 16 => (limbs [0xd96002f1ac2422e9,0xeee23c006696948d,0x39c2f800001c9,0x5151a8a700000,0xc00000001948de00,0x553800e39765d532,0x34249])
    | 17 => (limbs [0xd96000006847eaab,0x10c2ac0062fc4540,0x32e1404780000185,0x8e46f00000,0xc0000081cc313a00,0x53d800001c82ae23,0x50])
    | 18 => (limbs [0x4ee000007485589b,0xc4b23c0000000149,0x52a2f80000164,0xca06f00000,0xc0077fad72d98e00,0x44780000188b07a3,0x35668])
    | 19 => (limbs [0x4de0034251539cc7,0x1643940000000162,0x342519558005d6b7,0x3d55589b00000,0xc00000a6ef312e00,0x83d80000183e8aa9,0x35])
    | 20 => (limbs [0x96a000006a5d088f,0xd2140c0000058457,0x5e437f7fd0946,0x3e46f00000,0xc006e6d08dc59600,0x53d8000018ed562a,0x34])
    | 21 => (limbs [0xcde000000006c67b,0xe1831c000000017d,0x6fe2f800effb4,0x77fc1e8f00000,0xc0000000190cbe00,0xb4b800eff46d0834,0x3bfc9])
    | 22 => (limbs [0xcde0032e2422fecd,0x9a532c0000000176,0xf4251b63800eff9d,0x5e193ea7001df,0xc00000cb89091e00,0x92f8000015ad8323,0x15])
    | 23 => (limbs [0x8be000003aa622b9,0xf3ca3c0000000038,0x73f2f800001df,0x351e9c774cb00000,0xc00000e4f5711e00,0x6558000019c8a3a3,0x34213])
    | 24 => (limbs [0x4de00000000e185f,0xcf8a5c000000013a,0x34251b65800001df,0x2b85f001c8,0xc00000efeba11e00,0x647800001765d3aa,0x3bfc2])
    | 25 => (limbs [0x9660000068469aab,0x34223c0000093eee,0x253b5855800001b9,0x598b2a8f00000,0xc00000eff78d1e00,0x6478000000030c9b,0x2f730])
    | 26 => (limbs [0x53600000000b406f,0x13c1bc00000e4eed,0x988ac87880000000,0x2d66f000ea,0xc00684a37159c600,0xd2f8000000037717,0x76])
    | 27 => (limbs [0xd1e0000077494e8f,0xb5523c00000ead78,0x3be3d800001b5,0x6e85f00000,0xc000000012dcee00,0x369800eff5ae8db1,0x1dfe8db4])
    | 28 => (limbs [0xd36003906846a2cb,0x12d33400000efef2,0x7572f800effa1,0xe0e5f00000,0x400000eff16d2e00,0xb3780000128988ad,0x2e])
    | 29 => (limbs [0xcde0000056e930a7,0x96e2b40000000038,0x32e55c478000017b,0x6845b2ad00000,0x400000a36bed5600,0xb3e80000178d6e2b,0x12])
    | 30 => (limbs [0xd2e0000073d5d68f,0xe9523c00000e9f46,0x3a43d8000014b,0x31de37558cb00000,0xc00000001bccbe00,0xd478000018f70523,0x36acf])
    | 31 => (limbs [0xd5600000000dd45f,0xb2e23c00000ab940,0x2b934a478000019c,0x4980fa9700000,0xc00000774b917200,0x3b800000003c017,0x4a])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xde0000062f7e4ab,0x887a3c000000019a,0x1d52eb558000019c,0x3bfe84930c700000,0xc00000a06b897200,0x84780000140ce0aa,0x1862e])
    | 1 => (limbs [0xd1e00000774c228f,0x28dc0c00000e10ba,0x3bfad94ef96effa1,0xeec5f00000,0xc00000d08f551e00,0x665800000001e917,0x1a128d89])
    | 2 => (limbs [0xd3c0039ed1b7c4d3,0x17b9bc00000e7ab3,0x3bfd744780000000,0x3bfec1a06c700000,0xc0000000027cbe00,0x85380000127c4b25,0x2afac])
    | 3 => (limbs [0x16600000000ac46f,0xddd2cc000008fae3,0x1313e800000fa,0x6846dcab00000,0xc00000d9f3012e00,0x35c8000015724c29,0x1e4af])
    | 4 => (limbs [0x58e0000034a5ce8f,0x39b17c0077fa990e,0x3be6514780000000,0x77fa528f00000,0xc000005842593a00,0x56a800000a3c6a23,0x1cf56e22])
    | 5 => (limbs [0x1e200000000f185f,0xa4a25c0040e590ab,0x39392d4e800001c6,0x5ee754ab00000,0x400000590ab16600,0xf47800001c9d6e27,0x3bfd6])
    | 6 => (limbs [0x11e0000077f5e69d,0x2d09bc00000eff84,0x5b82f80000000,0x3422c8558e300000,0xc00000c448f51e00,0x647800a9940d2632,0x3bfd7])
    | 7 => (limbs [0xde000000005e67d,0x15638c0000000154,0x3ab61147800c76b2,0xb786f00000,0xc00000efee093600,0xc37800001ceab5a3,0x5e])
    | 8 => (limbs [0x92e000000004dc7d,0xeeca3c00000824c1,0x6232f800001e2,0x77f6609b00000,0xc00000001cd4be00,0xe2f800001cfa4fa5,0x4d])
    | 9 => (limbs [0x52e000005e8944a7,0x29b95c00000e4f45,0x2733e80000000,0x4a793ea700000,0xc00000ce4c791e00,0x47800000002ae1b,0x32e4d])
    | 10 => (limbs [0x4be0000073d8a097,0xaad23c0000000079,0xf3b51b61800001ce,0x727bb28f001df,0xfbfe84ce546e0600,0xf4780000188a5623,0x38cdc])
    | 11 => (limbs [0xde2000006842aa8f,0x671bc002c85585f,0x1dd2257180000000,0x38e696754cb001a1,0xc00000000594f600,0xd378000018ab0123,0x5d])
    | 12 => (limbs [0xd56000004982cab3,0x37417c00000b0f40,0x3bfc944b80000000,0x672a36a300000,0xc00000ce451d1c00,0xa4d800000003bb97,0x3ba3b])
    | 13 => (limbs [0x12fdff4262fa3703,0x1d2a6c00000e111e,0x3b73d800001c7,0xce46f00000,0xc00000efeaad3600,0x82f800001299a523,0x2f])
    | 14 => (limbs [0xe06002604a7774e3,0x2bc1bfbfe84a9946,0x334bd54d80000000,0x77fc1c8f00000,0xc000009dab214e00,0x147800001c82af23,0x31161])
    | 15 => (limbs [0x4be000000009ea5f,0xe8aa9c00000001e2,0x65f3780000178,0xef05f00000,0xc00000ac51414e00,0x45c8000015adac26,0x1f12e])
    | 16 => (limbs [0xd8e00000000e7a5f,0xe2c25c006d6d0946,0x2819b855800001df,0xc405f00000,0xc000005b85553a00,0x72f8000019972e23,0x71])
    | 17 => (limbs [0x156000006845c8ad,0x5572e400000d0945,0x31aaac55800000c4,0x705ab88f00000,0xc00000564ab13600,0xd63800001c7b28a3,0x1dff4250])
    | 18 => (limbs [0x1ca0000077fa4c97,0xd7da3c0068488ab7,0x32888d55800001df,0x6726228f00000,0xc00000eff6111e00,0x763800001a124ba9,0x1dfe6d4a])
    | 19 => (limbs [0x9960000079cce48f,0xe7f32c0075fd08d2,0x58f37800a9940,0x34265ca06cb00000,0xc00000d08ac15c00,0x85a800000003a717,0x16aac])
    | 20 => (limbs [0xd06000000001305f,0xc2ea3c00000ce546,0x342491538000015a,0x3bfe02a12d300000,0xc0000094f26d4e00,0xa658000014bcc9aa,0x1dfeecba])
    | 21 => (limbs [0xd9600000000b166f,0x1d49ec00774d0940,0x38f6844780000000,0x6a548a9d00000,0xc00000e58b713a00,0x93e800001d3eafa3,0x2d])
    | 22 => (limbs [0x1aa000000001aa6f,0x2549bc0040e60cb2,0x179aeb5680000000,0xf4251b2ff0300000,0xc00000cecd291fdf,0x87180000188aae23,0x1a128dc9])
    | 23 => (limbs [0x18e000006845fa8f,0x96e2d40078badd26,0x175ac8538000010f,0xbec6f00000,0xc00000000e80f600,0x22f8000000038317,0x77])
    | 24 => (limbs [0xbe00351c47774e3,0xf41a3c00000001ca,0x34226a56800001df,0x4982d89700000,0xc00000792d293600,0xb3e800001571aa2a,0x26])
    | 25 => (limbs [0x1c60000072759097,0x28eaac00684a3730,0x38e67b47800001a1,0x77f59a8f00000,0xc00000000a80be00,0x72f800000002c69b,0x73])
    | 26 => (limbs [0xd72000007607549b,0x8ea27400000584ad,0x2f03780000096,0xf4251b4230300000,0x400000001cb4bfdf,0xc4e800000e31612e,0x26d30])
    | 27 => (limbs [0xd2e0035dd4ca06e3,0x8dc23c00000f1f27,0x3ab651478000019c,0xb826f00000,0xc00000e405811e00,0x147800001a123029,0x355e5])
    | 28 => (limbs [0xd8e0036ae84a36cb,0xf3ca3c0073dab546,0x3110d447800001c9,0x77f25a9d00000,0xc00000000dfcf600,0xf468000019ca6023,0x33910])
    | 29 => (limbs [0x92e000000003f06f,0x584a5c00000c4543,0x3926844780000145,0x49f660b300000,0xc000008a0d516600,0xd37800001a334223,0x4d])
    | 30 => (limbs [0xde000006d688a8f,0xdf12cc0000000108,0x3115035580000127,0x34251b44ae300000,0xc00000ead7b91e00,0xb71800000003c717,0x1dff40d1])
    | 31 => (limbs [0x91e00000000c2c5f,0x16431c00000ca225,0x2b5b5847800d0997,0x6846ceab00000,0xc00000000e60be00,0xc47800eff8ed5632,0x33ce5])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x59600000000af66f,0x2d49bc00684cb823,0x2f5bb75580000000,0x71c5909700000,0xc0077f860ee9a600,0xb63800eff5ae1cb1,0x1dfeae51])
    | 1 => (limbs [0xd4e0000049f686b3,0x8f97c00000824ba,0x6ff2f80000000,0x73dcfc8f00000,0xc000008fa8456600,0x74d800000002ad1b,0x3bfbb])
    | 2 => (limbs [0x8de0000071cbac8f,0x972b4000000007d,0x3bfbaa4d80000058,0x6dace48f00000,0xc000000013c8de00,0x12f8000015adf023,0x2f])
    | 3 => (limbs [0x4ee0000065cc9c8f,0x15626c0000000112,0x28dd1581800001c2,0x2607deffa1,0xc00000ad74551e00,0xa2f8000015ae8aa5,0x76])
    | 4 => (limbs [0x1960000055c60c8f,0x112b94003065d6ab,0x28ab064b800d08b7,0x2c21a8ad00000,0xc000000004b8fa00,0x747800001c4a8da5,0x31123])
    | 5 => (limbs [0x91e0034251b050e3,0x24ea5c00000cb888,0x56837800001c8,0xe145f00000,0xc00000a5b2995600,0x4b800001d3e2825,0x36b4c])
    | 6 => (limbs [0x55600000000aec6f,0xaba23c00000a0642,0x2818d455800001cc,0x74f5589b00000,0xc00000a514554e00,0xb8180000140e53aa,0xeff9dab5d1])
    | 7 => (limbs [0x8ee000006117aa8f,0x1cf9ec0000000111,0xf4251b6580000000,0x5dc5b8ad001c9,0xc0000000183cde00,0xa698000015aa0323,0x1dfe603b])
    | 8 => (limbs [0x8ee0000000026c7b,0xdab40c00000000a2,0x3114984bf7fd0346,0x78fa2c9700000,0xc0056b9b49619a00,0xf4d800eff46da9b4,0x32e4f])
    | 9 => (limbs [0x5c6000000009f05f,0x1dd38c00684a372c,0x39ed034d800d4730,0x60278e8f00000,0xc00000bf14552e00,0x52f800001a8e8daa,0x62])
    | 10 => (limbs [0x11e0000052fa06ab,0x91935400000ae493,0xf3951b63800eff36,0x77fbbe8f001df,0xc00000000258be00,0xd4b800001aee81ac,0x39ed0])
    | 11 => (limbs [0x91e0000053aa2a97,0xd942ac00000ad625,0x2a3a315a8000014b,0x62a8608f00000,0xc000007742593600,0x43d800000002b61b,0x3b])
    | 12 => (limbs [0x9b20000000083477,0x33c9bc007207c4b0,0x28aca75380000000,0x77f8e48f00000,0x400611a36895c600,0x15980000140d19ae,0x25121])
    | 13 => (limbs [0x8de00000000de85f,0x13d17c0000000160,0x3420a14780000000,0x3bfd6b930c700000,0xc00000001a60de00,0xf37800001a11c92a,0x51])
    | 14 => (limbs [0x9b2000004125b8b5,0xe1823c0077f6b096,0x3a63d800001b3,0x61e7e4ab00000,0xc00000001c6cbe00,0xb53800000002c81b,0x34250])
    | 15 => (limbs [0xd9600000684884a7,0x3bf17c006d6d0946,0x5cc3780000000,0x5d46f00000,0xc00000cb95ad1e00,0xd2f800000000000f,0x3c])
    | 16 => (limbs [0x95600352e84a36cb,0x9dbaac0000094efd,0x28dc45818000017b,0x774ae48feffa1,0x400000000b7cde00,0xb818000012e52d27,0xeffccb4251])
    | 17 => (limbs [0x96c0000049f6b0b3,0x65e25c000005a66b,0x2819c75580000136,0x77fbb08f00000,0xc0000060cacd3c00,0x537800001dfee6a3,0x67])
    | 18 => (limbs [0xee000003ba25ab9,0x188b540000000110,0x1dd15255800eff26,0x67238a8f00000,0xc00000e70acd3c00,0x647800effa115632,0x39967])
    | 19 => (limbs [0x51e00000000c946f,0x910a3c00000bb2f5,0x3ab2ba4e80000188,0xc726f00000,0xc00000774b657200,0x33b800e899e68ab1,0x45])
    | 20 => (limbs [0xd5600000000caa6f,0x1569ec00000d44ed,0x28a8684b80000000,0x7327700000,0x400000d6d9c91e00,0xf65800001dfd6027,0x1a132e4f])
    | 21 => (limbs [0x51e0000056b4b49d,0x2f69bc00000e399e,0x5243d80000000,0x4505b8b500000,0x4000000010fcee00,0x3538000000016e1f,0x2b5cb])
    | 22 => (limbs [0xcbe000000005166f,0x46a23c00000001b6,0x24c16a53800001c0,0x51b48ab900000,0xc00000bd6ee95600,0xc74800effa122fb1,0x178d612a])
    | 23 => (limbs [0x91e000000005b47d,0xb4823c00000ae8d5,0x3bfe8547800001a5,0xbb46f00000,0x40000000058cbe00,0xf47800001dfd5d27,0x3112e])
    | 24 => (limbs [0x51e000000001625f,0x33117c00000e7b76,0x3bfc784b80000000,0x73dad68f00000,0xc0000076eb717200,0xe47800000000699b,0x38e5e])
    | 25 => (limbs [0x16600393cc05b8d5,0xb4a5c000009c0ab,0x4193d8000005b,0x34265ca24cb00000,0xc006d6d093018e00,0xb478000019c81823,0x33909])
    | 26 => (limbs [0x9c600000000a9e6f,0x9ab2ac005ee980ee,0x4ff3d8000019d,0x6d87b00000,0xc00000d094595600,0xe478000000038d17,0x2b585])
    | 27 => (limbs [0xbe000006842bca7,0x38f97c0000000199,0x2b52f80000000,0xace6f00000,0xc00000d1cea95600,0x753800000000729b,0x259ca])
    | 28 => (limbs [0xda60000077f7749b,0x979a740077fd0346,0x1d51295c800001cc,0x75693e9700000,0xc00000ef71092e00,0x871800001dfe5c25,0x1a120dac])
    | 29 => (limbs [0xd9600000000dce5f,0x2301dc0079ad0943,0x14f2f80000000,0x3327b00000,0xc00000001524de00,0x438000000028b1d,0x367c3])
    | 30 => (limbs [0x174003bfd6b796cb,0x28ab1c00000560ab,0x291c9859800e89a1,0x72fab88f00000,0xc00000e7b78d1e00,0x6378000000037697,0x66])
    | 31 => (limbs [0xbe000000008e06f,0x2bd1bc00000000c3,0x3b53d80000000,0x67281c8f00000,0xc00000a2a74d2e00,0xb4b800001de6b5a3,0x3bfd1])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x93600000000af26f,0xe84a6c00000754c1,0x3be51b4b800001df,0x5c67d00000,0xc00000001628de00,0x42f800001e4ab5a3,0x76])
    | 1 => (limbs [0xcfa000006766948b,0xdb026c0000000090,0x34227c47800001df,0x56b754ab00000,0xc00000000358de00,0xa65800000002e99b,0x1dff4b3a])
    | 2 => (limbs [0xcf6000006425b89d,0x3039bc0000000059,0x24c2f65a80000000,0xed65f00000,0x4000000019fcde00,0xb47800001dfd2ca7,0x3bfe1])
    | 3 => (limbs [0xde000006e0d088f,0x1d534c000000013a,0x2ad35247800f1726,0xf4251b3710300000,0xc00000a373e12fdf,0xc5c800000000fa1b,0x1d52d])
    | 4 => (limbs [0x5e2000006720828f,0x98326c0049f58484,0x32b49f53800000ee,0x77fbd08f00000,0xc00000001108ee00,0xb55800001a127faa,0x297d1])
    | 5 => (limbs [0x95600000676a06ab,0xa99bc00000b66e1,0x39ee644780000000,0x3bfc9f584d500000,0x4006d6cb90c18e00,0x54b800001735612b,0x3afd1])
    | 6 => (limbs [0x4be00000000ac06f,0x9612740000000054,0x3ab2ac4d800000c1,0xa087b00000,0xc00000d082395600,0x3478000000021d1d,0x3bf8e])
    | 7 => (limbs [0xd1e0000000096a77,0x36b17c00000ad743,0x3892f80000000,0x71c2d48f00000,0xc00000ee92612e00,0x52f800000002a517,0xa])
    | 8 => (limbs [0x91e00000000c9c6f,0xd8623c0000084cc1,0x3bfc9d4b8000015a,0x79a6b09b00000,0xc00000bb2c191e00,0xe5a800001251d2ac,0xaf12])
    | 9 => (limbs [0x527dff4251b36703,0x9dd26c00000eff42,0x3aad034d80000188,0xf4251b8610300000,0x400000efed1537df,0x947800001dfd60a7,0x31143])
    | 10 => (limbs [0x12e003bfd7aa36c7,0xb4223c00000efe33,0x65337800001b9,0x6d644a9700000,0xc00000884b716a00,0x665800eff40cd2b4,0x15ae8db5])
    | 11 => (limbs [0x8f6000005c32808f,0x58336400000000f2,0xf60d0371800754c4,0x1125f001df,0xc000000002fcde00,0xa4e800d0942623b8,0x3a025])
    | 12 => (limbs [0x14fdff4251b1b703,0x967ae800000d772b,0x3922d54e800000fc,0x352e8448acd00000,0xc00000f2d4552e00,0x747800001c82f723,0x32d65])
    | 13 => (limbs [0x4be0000047d7c4b3,0x94429c00000001ca,0x2b935647800000a3,0x8485f00000,0xc00000ad6b095a00,0x447800000b9d2623,0x3818d])
    | 14 => (limbs [0xcf6000006daa06ab,0xdac32c00000000cb,0x1612116c800eff5a,0x2d9590b5001c8,0xc000000012ccee00,0x2558000000020b17,0x34221])
    | 15 => (limbs [0x11e000006b3ce48f,0xdac32c00000ced97,0x337d6b47800f275a,0x4a7558ab00000,0xc00000d4711d4e00,0x9478000014546ca5,0x37967])
    | 16 => (limbs [0xd3c000004b6774b3,0xd5d2b400000a98ac,0x196ac25c80000178,0x62f48aad00000,0xc0077fad6b719a00,0x865800001cf70423,0x1d7f423d])
    | 17 => (limbs [0x51e000000008c477,0x175aac00000eff93,0x3c9d7247800000d5,0x77f6ae9b00000,0xc00000001420f600,0x8378000019c92023,0x59])
    | 18 => (limbs [0x53600000000ab06f,0xa4ba9c00000e4ee8,0x253b305580000175,0x25e7d00000,0xc0000000172cde00,0x74b800d09971e4b2,0x38e49])
    | 19 => (limbs [0xdc7dff4251b0d303,0x34417c00684a3727,0x28db118180000000,0x42260c8feffa1,0xc00000928ea96600,0xc4e800000002e497,0x39ead])
    | 20 => (limbs [0x56600000000cdc6f,0x2c01bc00000966f2,0x393deb4780000000,0xbce6f00000,0xc00000001990de00,0x3658000014b4e72a,0x1dd2b5d0])
    | 21 => (limbs [0x51e000004a7928a7,0x1ef97c00000e7b5a,0x1599ce4f00000000,0x3aa7e00000,0xc0077fd0946dc600,0xf47800001dfe8b25,0x39edc])
    | 22 => (limbs [0x572000006ccc228f,0x1b8b2c0000058484,0x3823d800d0997,0x2072111a8e900000,0xc00684a372f1c600,0x447800000002109b,0x3938d])
    | 23 => (limbs [0x14e0000077f8a097,0x37d97c00000ab8b2,0x336b535580000000,0x4ea60c8f00000,0xc00000c4c9613a00,0xd378000013e16425,0x57])
    | 24 => (limbs [0x95a000002c84a8b5,0x31d1bc00000bb8b0,0x259b4a4b80000000,0x2b5d1ba2ac700000,0xc00000eac38d1e00,0xe63800001765dd2a,0x19e68a9c])
    | 25 => (limbs [0xd6600000672a36a7,0x1612d400000a0727,0x38e5cd47800000b2,0x684716ab00000,0xc00000e4eea93600,0x956800001e4eae23,0x2f5ad])
    | 26 => (limbs [0x14e000000006c87b,0xe4da9c00000b551e,0x350bba5580000178,0x77fadc8f00000,0xc0000094eb715a00,0x547800e39a11d532,0x34209])
    | 27 => (limbs [0xd1e00000000b7a5f,0x84da1c00000e9eba,0x3e72f8000019c,0xe005f00000,0xbbfe84a360fe0600,0xc5680000129d67ab,0x351ad])
    | 28 => (limbs [0x91e0000072094e8f,0x37b97c00000ce512,0x13c2185580000000,0x6229fa8f00000,0xc0077fa36881a600,0xc5a800000c1973a3,0x227ad])
    | 29 => (limbs [0xf6000000004e86f,0xc9d38c00000000ef,0x33903f47800d0946,0x4da7d00000,0xc00000cf32614e00,0x86a80000108a0929,0x1dfd6e2c])
    | 30 => (limbs [0x966000000006e67b,0x2f923c00000908ee,0x2b5b5845800001cb,0x367e22860c700000,0xc0056ba36d598e00,0x353800001c7aee23,0x3424b])
    | 31 => (limbs [0x95600000000ada6f,0xeb5a3c00000bdcee,0x328c9853800001b3,0x73d5909700000,0x400000000a34de00,0xc47800000001259f,0x393e7])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0xd6600000000d286f,0xb0123c00000a1311,0x3bd56b478000019c,0x77459e9e00000,0x400000001848de00,0x5638000000016d9f,0x1972229a])
    | 1 => (limbs [0xcde00000756cf28f,0xecc23c0000000193,0x7472f800001df,0x478704b300000,0xc00000e96b093a00,0x947800000001649d,0x32e43])
    | 2 => (limbs [0xd1e00342672a36c3,0x912b5400000ab935,0x2ee2ba568009b4c1,0x2f72dc590e500000,0x4000005583d15600,0x62f800000001199f,0x28])
    | 3 => (limbs [0xcf6000007565b89d,0x16e39400000000f3,0xe8ab5663800d0930,0x84a6f0015a,0xc00000000b28ee00,0x356800001c9281a6,0x2ae2f])
    | 4 => (limbs [0x11e00000574a06ab,0xe53b1c00000eada1,0x70b2f800eff46,0x7aa5f00000,0xc0071cbb2c459a00,0x247800001c70b4a5,0xaa95])
    | 5 => (limbs [0x1d3d7f4251569503,0xb2e23c005ee774b7,0xb424456380000199,0x77fd468f001b5,0xc00000001d64be00,0xe818000009e04b23,0xeffa128db1])
    | 6 => (limbs [0xd2e003bfe84970c7,0x1fc2ac00000d4b11,0x179a3756800001a1,0x2f1c9f584e500000,0x40078b930c45aa00,0x237800000b09102e,0xd])
    | 7 => (limbs [0x166003cd684694cb,0x5a8aac00000a06b2,0x337c304780000184,0x5d9584ad00000,0xc000000014dcee00,0x971800000b204b25,0x1a128dcd])
    | 8 => (limbs [0x92e00000000a1877,0x2641dc00000e8945,0x3bfaf54e80000000,0x5f65c8ad00000,0xc00000effa691e00,0xa658000000036a17,0x153281b4])
    | 9 => (limbs [0x51e000006845fe8f,0x96127400000a9940,0xe4fa1169800001d5,0x93077001e3,0xc000000003d0de00,0xc47800d4ba1223b1,0x34216])
    | 10 => (limbs [0x51e003bfd6b5eacd,0xef1a3c0000083ef5,0x2a65164b800001e3,0xeb05f00000,0xc00000c8abad1e00,0x32f800001945562a,0x18])
    | 11 => (limbs [0x996000004f89d48f,0x684aac0075fd0883,0x3bfa5a4e800001b0,0xa9c6f00000,0x400000cecd295600,0xa65800eff46d6e35,0x19a70134])
    | 12 => (limbs [0x9a6000004785d6a7,0xc4b23c00727980ee,0x2a625a4e80000129,0x5eea06ab00000,0xc00000001a18de00,0x14e800000002629d,0x179af])
    | 13 => (limbs [0x11e0000073d5849d,0x2b5a3c00000e4177,0x56137800001df,0x49f754b300000,0xc000002a44b55a00,0x55800000001ef17,0x34251])
    | 14 => (limbs [0x53a00000684836ab,0x1c89ec0000060cb6,0x7902f80000000,0xf4251b34b0300000,0xc0000093ef3167df,0x37800effa1046b2,0x16])
    | 15 => (limbs [0x4de0000070eab88f,0x973a3c00000000bb,0x12537800001cc,0x3065909700000,0x400000d08b214e00,0x853800efeb095636,0x2e6c9])
    | 16 => (limbs [0x98e000000002e45f,0x39397c0055ca2ad2,0x2112ac5580000000,0x5445f00000,0xc00000001c94be00,0x53d8000000017d1b,0x21])
    | 17 => (limbs [0x1e2000000e61c68f,0x1d538c003ba5b8b2,0x6e02f800d0926,0x68411aab00000,0xc00000bc6ea95600,0xa2f8000000037097,0x19])
    | 18 => (limbs [0xd5600000000f0a5f,0x24f1dc00000ebf4b,0x3424575380000000,0x784ad68f00000,0xc00000efed613600,0x33b80000178cb0a3,0x53])
    | 19 => (limbs [0x556003bfd1b468d5,0x1c29ec00000cda84,0x2b534a4780000000,0x3bfd72a36c700000,0xc00000000e84f600,0x647800000002b49b,0x3bfe7])
    | 20 => (limbs [0xd1e0000030c59097,0x28dc0c00000c7d78,0x39edee47f9ceffa1,0x727bdc8f00000,0xc00000000b40fc00,0xa55800dad97222b1,0x349ba])
    | 21 => (limbs [0x51e003bfbba5b8d9,0x39217c0000094ef5,0x377e844780000000,0xcb46f00000,0xc00000c22fd55600,0xd55800000002f81b,0x3423d])
    | 22 => (limbs [0x9a600000774a069b,0x2da1bc0071c930ea,0x28aac05a80000000,0x342526930e300000,0xc00000e88d613600,0x1378000000038c97,0x5b])
    | 23 => (limbs [0x5e2000002881a8a7,0xe4fa5c004da55889,0x3d62f800001df,0x71ca069b00000,0xfbfe84ad746e0600,0xd55800effa1034b0,0x30888])
    | 24 => (limbs [0xbe0000050314c9b,0x36e97c0000000167,0x24f87b4b80000000,0x651a06ab00000,0xc00000ac2b715a00,0xe598000000016e9e,0x1dd22])
    | 25 => (limbs [0x967dff4251b98103,0x918ad40000087cee,0x66d3780000136,0xf045f00000,0xc00000cb85091e00,0x537800001549a523,0x60])
    | 26 => (limbs [0x92e003bfc39370c7,0x33923c00000c8b10,0x74251b63800001ea,0x75da2a97001cf,0xc00000d093895600,0x2478000000020a97,0x32e60])
    | 27 => (limbs [0xcbe0000071c2ca9b,0xb2e23c0000000028,0x2a650365800001aa,0x5744988f001dd,0x400000a06f315600,0xe3b800000001709f,0x50])
    | 28 => (limbs [0x8de000005e357aad,0x37b17c0000000186,0xdf12c27880000000,0x4305e6ad00127,0xc00000db49155a00,0xa3e8000019d9a526,0x22])
    | 29 => (limbs [0xdc60000065c7749b,0x508bc4006bbd0946,0x1eaadc4e800a9089,0xc266f00000,0x400000cb97b91e00,0x2f800000ea91a2e,0x74])
    | 30 => (limbs [0x8f60000056b774ab,0x175a9c00000000da,0x5ef3780000114,0xe985f00000,0xc00720d088459600,0x93b8000019156425,0x28])
    | 31 => (limbs [0xbe0000078fad68f,0x35697c000000007f,0x3111404780000000,0x4be7d00000,0xc00000001b88be00,0x12f8000000034e17,0xa])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0x4ee000000007507b,0xc4826c0000000104,0x308d0355800001df,0x2d46f00000,0xc00000e397651e00,0x95980000196d982a,0x3bfd0])
    | 1 => (limbs [0x5660000056b558ab,0xd2c38c0000077489,0x28f2f800d0946,0x67234a8f00000,0xc0000000103cde00,0x74d800001cdb4223,0x3bfba])
    | 2 => (limbs [0x15600315d6b4b0cd,0xa22a3c00000d0886,0x188b066a80000188,0xe045f00126,0x4000000007bcde00,0xa2f8000019e5612b,0x78])
    | 3 => (limbs [0x92e000000001f67e,0x9562cc00000eff17,0x48d2f80000110,0x68478e8f00000,0xc00000001104ee00,0xa47800d0946e22b8,0x3845a])
    | 4 => (limbs [0x51e003bfc30394c7,0xf4a3c00000e4178,0x3bfced47800001a1,0x9427700000,0x400000ee95c11e00,0xd3d80000178d602b,0x36])
    | 5 => (limbs [0x1c6003996847b8cb,0x34223c0052fa3730,0x369d0355800001d9,0x679580ad00000,0xc00000efeb553a00,0xa59800000002541b,0x222bb])
    | 6 => (limbs [0xd8e00000672a36b3,0x5ac26c00793ad746,0x28dc45618000012e,0x824f00197,0xc00000001ac8be00,0x53e80000173648a9,0x30])
    | 7 => (limbs [0x4de0000077f8fc8f,0x29ea3c0000000182,0x3bfc984b800001a1,0xf065f00000,0xc00000f17a111e00,0x34d8000012992623,0x3bfd0])
    | 8 => (limbs [0x1a600000684792ab,0x86a23c0077fa36f7,0x1832c863800000c1,0x55c584ad001a1,0xc000000016fcde00,0x345800e89a11a8b2,0x32e50])
    | 9 => (limbs [0x5aa00393bba44ad3,0x222a3c0077f5b889,0xf3b51b6980000197,0x4f85f001df,0xc00000000ab0f600,0x381800001cf68da5,0xeffa128db3])
    | 10 => (limbs [0x92e00000000dd65f,0xb0423c00000eff0c,0x78b2f800001cd,0x65c4828f00000,0xc0077fd090e58e00,0x447800000001a61e,0x391e8])
    | 11 => (limbs [0x12e00000000b326f,0x14097c00000eff4d,0x17d97f5680000000,0xf4251b0bf0300000,0xc0077fad6ee997df,0xf538000000033d1b,0x308c9])
    | 12 => (limbs [0x91e000006846deab,0x1291f400000eff5f,0x5723780000000,0x73a7e49b00000,0xc00000cf2ab15600,0xf74800000002329d,0xbad5617])
    | 13 => (limbs [0xbe000000001c86f,0x29e97c0000000198,0x73c2f80000000,0x8fe6f00000,0x7bfe84a368ca0600,0x647800e9eb716435,0x3975f])
    | 14 => (limbs [0x9560000074f5b89d,0x2f99bc00000d2d49,0x1640d45380000000,0x34251ba2ae300000,0xc00000000b38fc00,0x63d800000000af9d,0x3e])
    | 15 => (limbs [0x14e0000054c6b09b,0xe6cacc00000c22b2,0x5853780000140,0x3bfd1b7bed300000,0xc00000b965955600,0x24b8000018455923,0x3bf92])
    | 16 => (limbs [0x18e003423e2584e9,0xb2a6c0077fad6b2,0x2a64c54b8000005b,0x77f59e9e00000,0x400000774b717200,0x547800000f551a27,0x3bfd7])
    | 17 => (limbs [0x956000006847be8f,0x4daa5c00000ab8f2,0x23c3064b80000145,0xf1a5f00000,0xc00000bc6ee95600,0x24f000000003289b,0x159ab])
    | 18 => (limbs [0x91e00000000d0a6f,0x1be97c0000085308,0x5703780000000,0x5167c4b300000,0xc00000000c58ee00,0x571800001ccab923,0x19728dc4])
    | 19 => (limbs [0x13c0000077ad088f,0x15d1f400000e6cac,0x1d52c25c80000000,0x65c7549b00000,0xc00000884bad4e00,0xe47800000002521b,0x2b5a0])
    | 20 => (limbs [0x55c0000077f92297,0x33793c00000d0873,0x64fa117180000000,0x3bfe11a36c700184,0x400000eff45d2e00,0xb65800000bad6aab,0x1cbb4251])
    | 21 => (limbs [0xd4e000005297aa8f,0x281b2c00000bb927,0x360a4556800eff53,0x11e7b00000,0xc00000eff9b51e00,0x565800001abd2123,0x1a132e3f])
    | 22 => (limbs [0x53a00000727bc68f,0x2ca1bc0000058458,0x3425135580000000,0x2e4558b900000,0xc00000001934de00,0xf47f7fd0946e7ec0,0x34266])
    | 23 => (limbs [0xd160000077f82497,0x39a17c00000ce546,0x3ab4984b80000000,0x77fbec8f00000,0xc006847b8f559600,0xe37800000001659d,0x4a])
    | 24 => (limbs [0x956000000008525f,0x13c23c00000b9eee,0xe8db2d698000009f,0x62e6f001df,0xc000000017c8de00,0x453800001a124ea9,0x2ae4b])
    | 25 => (limbs [0x936000006847b8ab,0x38997c00000e46ea,0x6653780000000,0x77f6b49b00000,0x40065ca37115a600,0x647800001261192d,0x3420a])
    | 26 => (limbs [0xd2e0000065cb3c8f,0xd6127400000e8146,0x39b37800001df,0xd412c8f00000,0xc0075fd0943d9600,0x447800001a3dd0aa,0x36f68])
    | 27 => (limbs [0x52e000000001f87e,0x9572e400000d7345,0x41c2f800000b0,0x9867700000,0xfbfe84a3643e0600,0x581800000001eb97,0xd099728da2])
    | 28 => (limbs [0x5a60038e3aa622d9,0x64c29c0077fa36d6,0x372e844780000184,0x2c2268b900000,0xc00000001294de00,0x553800001dfef723,0x308cc])
    | 29 => (limbs [0x11e000000003ea6f,0x975a3c00000c450c,0x28537800000c1,0x74094e8f00000,0xc00000001890be00,0xc4d800000003ba97,0x32e2a])
    | 30 => (limbs [0x19a000000004ec7d,0xf2b23c0077fd08b7,0x28b1ce4b800001d6,0x77fae68f00000,0xc00000000cb8f600,0x638000000039d97,0x1dd35dc3])
    | 31 => (limbs [0x8ee00393dee980c7,0x29d17c0000000116,0x39ee114780000000,0x2a6401694cb00000,0xc00727bdcee99600,0xb47800000f252626,0x1eaae])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0x53600000000a6e5f,0x18323c00000c44d1,0x36b44553800001a1,0x3bee8488ec700000,0xc0077fd8340d8600,0x14b800001861eaa3,0x38e49])
    | 1 => (limbs [0x51e000002b3558ba,0x38217c00000c1a84,0x33917f4780000000,0x77f70c9b00000,0xc00793ad69699a00,0x5558000000027297,0x34213])
    | 2 => (limbs [0xcbe00000793ce48f,0xe6d34c00000001d8,0x3bf8d447800eff40,0x498612b500000,0xc00000000a58de00,0x556800001759d52a,0x2f72d])
    | 3 => (limbs [0x4de000005c126cab,0x1e71ec000000005c,0x366e844780000000,0x3583a89b00000,0xc00000000f64be00,0xe3780000136653a9,0x5c])
    | 4 => (limbs [0xcde0034234a584e9,0xda934c0000000061,0x3d6e7247800e7b46,0x8c67700000,0xc00000980b716a00,0x147800001e2e4c25,0x32e40])
    | 5 => (limbs [0xcbe0000077f5ce8f,0x9562cc0000000025,0x3be6844780000104,0x65cbfe8f00000,0xc00000a072d95600,0x64d8000000039117,0x334b5])
    | 6 => (limbs [0x156000005dc774ab,0xa8db4c00000c72ab,0x33cc9d53800eff9c,0x2b67700000,0xc00000ab8b715a00,0xa65800001b561823,0x1c9f51bb])
    | 7 => (limbs [0xd1e00000684c448f,0xa1831c00000eff73,0x5d531174800eff2d,0xbae6f00176,0xc0077fa36969aa00,0xa5680000173dd52a,0x253a5])
    | 8 => (limbs [0x572000006764988f,0xb31ec00000774b5,0x2f72d95680000000,0x71c7429b00000,0xc0077f754c45b200,0x355800e7ba128db4,0x2a650])
    | 9 => (limbs [0xa06000002ba558b9,0x2dd97fbfd6ba36f8,0x32e2c24e80000000,0x6be7b00000,0xc00720bc68459600,0x12f800000002801e,0x76])
    | 10 => (limbs [0x91e000006a7ce48f,0x1eaa5c00000dad9c,0x34249f6380000126,0x691d088f001c8,0xc00000ce4d291e00,0x84b800effa11ac32,0x3a049])
    | 11 => (limbs [0x8be00000684b868f,0x281aac00000000ac,0x6c52f8000018b,0x3afe846accb00000,0xc00000944f896600,0xc5c8000019711ea3,0x1dfad])
    | 12 => (limbs [0x8de003afe84a2ae3,0xd6133400000000e6,0x34b49853800eff5a,0x3bfd48464d500000,0xfbfe84a3651e0600,0xb47800eff2d91bb1,0x3c5d6])
    | 13 => (limbs [0x51e00000000d046f,0x1599f800000dd784,0x4133780000000,0x2dc5f00000,0xc00000e495ad1e00,0x32f800001a11b4aa,0x29])
    | 14 => (limbs [0x98e000006842caab,0x5a534c0077fd092d,0x5ac37800cd345,0x8d66f00000,0xc00000a7b3692e00,0xc6680000145908ac,0x1dfef72d])
    | 15 => (limbs [0x14e003906847c4cb,0x1d52ac00000bdd26,0x28dc61718000017a,0x1207b001a1,0xc00000e48b713a00,0xc56800000000aa1b,0x33cad])
    | 16 => (limbs [0x8be00000756a069b,0x5e3a6c00000001d2,0xe4fac26a800000f2,0x3bfd1b5c8d5001e3,0xc00000ef99c91e00,0xb63800eff29cd2b1,0x1dfe8dae])
    | 17 => (limbs [0x9a6000005d6930a7,0x2b723c0077f93ed5,0x3e42f800001c7,0x1612bc9700000,0xc00000c548dd1e00,0x9378000017fde4aa,0x27])
    | 18 => (limbs [0x51e000005ee12c8f,0xa22a1c00000e659b,0x2e05bd47800001b5,0x7209229700000,0xc00000001a64de00,0xe4d800001571562a,0x1ac1c])
    | 19 => (limbs [0x8de00000000e4c5f,0x1d2acc0000000163,0x3a055b4780000126,0x6764b08f00000,0x400684a36b4dc600,0xe2f800000f31612e,0x48])
    | 20 => (limbs [0xbe0000000083a5f,0x37617c0000000139,0x3906794780000000,0x5aa558ab00000,0xc00000cf2b214e00,0x22f8000000013f17,0x31])
    | 21 => (limbs [0x4de00000732ab48f,0x9ac2ac000000018d,0x28dc4581800001a0,0x69e7bd0997,0xc00000b9eb715a00,0x14d800001c4b4223,0x39eba])
    | 22 => (limbs [0x91e003afe84a2ac7,0x5612d400000cb8bf,0x2b12c85380000127,0xad66f00000,0xc00000a2ab096a00,0x13b80000165c4b23,0x2a])
    | 23 => (limbs [0x9960000077fa1a97,0x16a9f400684cd2d2,0xf4251b8180000000,0x60a46e8ff51df,0xc00000e4f1412e00,0xc3e800000001661b,0x12])
    | 24 => (limbs [0xbe000005cd754ab,0x2ae23c00000001cb,0x3aae5147800001c7,0x666a36ab00000,0xc0073dd0946dc600,0x853800000002c09b,0x253c9])
    | 25 => (limbs [0x51e003bfe79a36c7,0x4e725c00000a4ef5,0x2ae5154380000131,0x67998aa700000,0xc00000d0892d5a00,0xb818000019a50726,0xeffb074251])
    | 26 => (limbs [0xd1e00000515566b6,0xb523c00000e4f73,0x27aca7478000005b,0x71ca2a9700000,0xc000000013b0de00,0x54b800001dff08a3,0x31351])
    | 27 => (limbs [0x16600000684ce48f,0x68db1c0000093e4d,0x2f72c853800eff94,0x77f8ba9700000,0xc00000cb99451e00,0xb4780000163ac623,0x32e4c])
    | 28 => (limbs [0xd960000065c48a9d,0x2ae9bc00774d8340,0x3803d80000000,0xf4251b28f0200000,0xc00000ad6f2d57df,0x85c800001dff4223,0x1d525])
    | 29 => (limbs [0x15600000000e725f,0x1dfaac00000d08ab,0x7092f800001a1,0x75b94e8f00000,0xc000009669312e00,0x94b800001a133223,0x3ab43])
    | 30 => (limbs [0x1560000000050877,0xcd2a9c00000d08d6,0x2b7c9f538000012b,0x382590b300000,0x400000eff0e52e00,0x74b80000176584ab,0x3bfc9])
    | 31 => (limbs [0x16a000000004b47d,0xd75a3c000005b8b2,0x334d154d800001c9,0x6a477eab00000,0xc00000ce49311e00,0x4780000187a81aa,0x3bfd5])
    | _ => 0
  | 7, j =>
    match j with
    | 0 => (limbs [0x99a000000002a46f,0xf4123c0077fbc6b0,0x2e937800001df,0x7205749d00000,0xc00000ee83511e00,0x7478000013d55626,0x3ad4a])
    | 1 => (limbs [0x51e00000701d088f,0xd6e3a400000ce511,0xf4251b81800d0946,0x8dc77f5bdf,0xc00000d08fd15600,0xa59800ebfa11a8b2,0x248ba])
    | 2 => (limbs [0x9720000049812c97,0x3421bc00000774ae,0x3bfd774780000000,0x3d56509b00000,0xc00000e655711e00,0x83d800001261dfac,0x3b])
    | 3 => (limbs [0x57200000000d2a6f,0x74223c000004ee84,0x223a455a800001a7,0x75b6b09b00000,0xc00000ad69691a00,0xb538000019722223,0x28aae])
    | 4 => (limbs [0xbe000004984b4b5,0xdec23c00000001b3,0x3424c5538000015a,0x5c6a06ab00000,0xc0000096d0e54e00,0x6478000005a4b2ac,0x30889])
    | 5 => (limbs [0x11e000002e444ab5,0xd08b8c00000ae896,0x63c37800d0927,0x6727b00000,0xc0077fbdd0c18e00,0x84d800d0946e5c38,0x3ab35])
    | 6 => (limbs [0xd5600000000b806f,0xe4c2cc00000d0940,0x5063d80000140,0x67da2ca700000,0xc00306590ab1a600,0xb53800e899b5a532,0x33cd0])
    | 7 => (limbs [0x4ee00000000ae26f,0x9642cc0000000033,0xf4251b71800000ea,0xe565f001e4,0xc00000bb32514e00,0x853800000c197da3,0x2ecac])
    | 8 => (limbs [0xd1e000005f6774ab,0x72e23c00000c0570,0x68037800001aa,0xbbfe84a370300000,0xc00000ef3a111fe6,0xd2f800001c81dd26,0x71])
    | 9 => (limbs [0x58e000004ed60c8f,0x3b017c0065c9b511,0x2b93e80000000,0x6cd46e8f00000,0xc00000d9b8091e00,0xf808000015720323,0xeffa128d90])
    | 10 => (limbs [0xcbe000000006887b,0xdd532c0000000170,0x5e037800eff5a,0x78e5f00000,0x400000000b88fa00,0x5378000015ad7aab,0x5e])
    | 11 => (limbs [0x8ee00000000a625f,0x5582780000000119,0x317d0355800001cf,0x7a67b00000,0xc00000c4540d3600,0x637800001c828b25,0x5e])
    | 12 => (limbs [0x9a6000006bba2a97,0xa8da5c0077f93ef8,0x3813d8000019c,0x3b55aab900000,0xc0000060cb713a00,0xf47800d0946e4238,0x2b5bd])
    | 13 => (limbs [0x8ee0000077fb608f,0xd6431c0000000104,0x37ee8447800efeba,0x6846d6ab00000,0x800000e9f06d2e00,0x537800000001579f,0x61])
    | 14 => (limbs [0x8be000004185d6ab,0x2511dc0000000055,0x340d155380000000,0xbe86f00000,0xc00000d82fc95600,0x2f80000188a4fa5,0x6f])
    | 15 => (limbs [0x8be0000000086877,0xe62a5c0000000190,0x26d4af53800001df,0x67960c8f00000,0xfbfe84a3671e0600,0x84b800000002411d,0x214ac])
    | 16 => (limbs [0x1ca000006b2d088f,0x908bc4004c094eb7,0x4943b800a368b,0x77493e9700000,0xc00000ef546d2e00,0x359800001e59ac26,0x1dd2d])
    | 17 => (limbs [0xd8e0000055c7aa8f,0xd08b4c0077fad727,0x57437800e4127,0x71ad088f00000,0xc0000000127cee00,0x378000000023c9d,0x5d])
    | 18 => (limbs [0x8de0032e503860cb,0x2f1a3c000000018d,0xf425036580000197,0x3bfe84774cb001df,0xc0056b81c9619a00,0x54780000146e57a9,0x3424f])
    | 19 => (limbs [0xd2e00000000d6e5f,0x12c2d400000ed946,0x68da118180000126,0xaca6feff84,0xc00000000404f600,0x54b800001c706a23,0x24fbd])
    | 20 => (limbs [0xfa00000000cfa6f,0x33923c00000000b9,0x2ffaf356800001d1,0x3be684a36c300000,0x400000e5ef253600,0x256800001cf52d27,0x3422c])
    | 21 => (limbs [0x15a000007275589b,0xeb6a3c00000d088d,0x38d55c47800001df,0x78fade8f00000,0xc00000be4efd5600,0x63e8000019c8ea23,0x2d])
    | 22 => (limbs [0x95600000000b4e5f,0x92c36400000d08cd,0xaa650365800efeea,0x2426f001cc,0xc00000ee99e51e00,0x25c80000188a81a3,0x1ee2c])
    | 23 => (limbs [0x93a000007206b09b,0x28db2c00000e3896,0x5d937800ef9a1,0x679a06ab00000,0x400000c22ee95600,0x83d8009b4c196435,0x33])
    | 24 => (limbs [0x14e000007277749b,0xa00a3c00000c2310,0x3446844780000188,0x98c7700000,0xc00000e40d513600,0xa4d800001c91daa6,0x38cbb])
    | 25 => (limbs [0x11e000006c1ce48f,0x9dd26c00000d0997,0x33b51b55800001d5,0x6286f00000,0xc0077fd0946d8600,0x637800effa068ab1,0x20])
    | 26 => (limbs [0xa0600000000ca86f,0x2701dfbfe84a3703,0x2132c85380000000,0x2c8440b500000,0xc000000019bcde00,0xa478000002984826,0x3bfe5])
    | 27 => (limbs [0x11e00000000a605f,0xd2d23c00000e11a1,0x3ab55c478000015a,0x5ea7d00000,0x400000001a5cde00,0xb478000017b9612b,0x32e3f])
    | 28 => (limbs [0x51e000006ddd088f,0x1fab2c00000ead76,0x299bd54b800effa1,0x65ca2a9700000,0xc00000001c20be00,0xd3b800000002759b,0x13])
    | 29 => (limbs [0x99a000006d6cf28f,0xca923c0077fad696,0x11c2f800001df,0x56ba2aa700000,0x40000059021d6a00,0xb2f8000017ad6e2b,0x3d])
    | 30 => (limbs [0x8de000006845a0ae,0xe7ea9c000000016c,0x67837800001ae,0x7868fa9700000,0xc00000e38b093a00,0xa4d800001b734223,0x38e3b])
    | 31 => (limbs [0x13a0000069574eab,0x1d526c00000a748d,0x51e37800001c7,0xcfc6f00000,0xc000000019dcde00,0x247800001d574223,0x33ce2])
    | _ => 0
  | 8, j =>
    match j with
    | 0 => (limbs [0xcbe000000008f877,0xb28a3c000000018c,0x28ad0359800001cd,0x3bfe81a36cb00000,0xc00000bc6f715600,0xe4e8000000031817,0x3bf92])
    | 1 => (limbs [0xe06003bfdd9a36c7,0x25323fc9f7fd0946,0x48637800001dd,0xe1a5f00000,0x400000eff9991e00,0xc69800000c252a27,0x1dfe8daa])
    | 2 => (limbs [0x51e0000015526c9b,0xe4c29c00000bc6f5,0x2183d80000173,0x672a988f00000,0xc00000cdb46d5600,0x82f800000002389b,0x5c])
    | 3 => (limbs [0xcbe000000007145f,0x30693c00000000c1,0x5362f80000000,0xa067b00000,0xc00000d14e095600,0x178800001b3d1ba3,0x1261d531])
    | 4 => (limbs [0x11e00000000b2a5f,0x38817c00000ab896,0x4813780000000,0x3a7aeb590c700000,0xc000000018c8de00,0xe558000000008d97,0x34253])
    | 5 => (limbs [0x92e003cd6846accb,0xead23c00000e4057,0x34266147800001df,0x7ee7b00000,0xc00000a754a51e00,0xd56f7fd095228dc0,0x2f712])
    | 6 => (limbs [0x11e000007445669e,0xf3aa3c00000c150c,0x35b24556800001df,0x77fae48f00000,0x400000774bad5600,0xa65800000bad102b,0x19a61834])
    | 7 => (limbs [0xf7dff4253fa3703,0xcb2a6c00000000d8,0x360c4753800001df,0x77f8be9700000,0xc00000d08d515600,0xa47800001cb9dd26,0x2b5b4])
    | 8 => (limbs [0x16600000000bd46f,0x60925c00000774b2,0x3afab34f0000010a,0x342672a36d300000,0xc0000093e5814e00,0x859800000002ea9b,0x28ab5])
    | 9 => (limbs [0xcde00000000be26f,0x65ca5c000000016a,0x2ca5924780000145,0x5e85f00000,0xc002eb584ab1d200,0xb618000000039017,0x1dff08d1])
    | 10 => (limbs [0x12e00000000b5a6f,0xa8daac00000eff19,0xeb5d0365800001a5,0xdd25f001df,0xc00000cf39bd1e00,0x847800001261d52c,0x2b5b0])
    | 11 => (limbs [0x8be0000060f566ae,0xa8da3c00000001ca,0x3b93d8000019c,0x77fac48f00000,0xc0077fd8329d8e00,0xf47800001dd2ba23,0x39056])
    | 12 => (limbs [0xcbe00000602966a7,0x75523c00000001b8,0xe8db7b69800001b5,0x68459eae001df,0xc00684754909d200,0xb638000019a5a8a6,0x1a133951])
    | 13 => (limbs [0xcbe000006cf86097,0x1b32ac00000001d6,0x1a1])
    | _ => 0
  | _, _ => 0
private def states5 (i : Nat) : Nat :=
  (states5Blocks (i / 256) (i / 8 % 32) >>> (53 * (i % 8))) &&& 0x1fffffffffffff
private def jumps5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x2019002002c004,0x5001800c])
    | 1 => (limbs [0x28000000000,0x21800004a])
    | 2 => (limbs [0x490130000000004,0x4200600a4])
    | 3 => (limbs [0x610190018008008,0x3001806c])
    | 4 => (limbs [0x200000900fe000,0x40038010])
    | 5 => (limbs [0x930080008010000,0xa0040044])
    | 6 => (limbs [0xd90000040000000,0x20108])
    | 7 => (limbs [0x80c884e4060119,0x100004])
    | 8 => (limbs [0x601c0000004030,0xf8])
    | 9 => (limbs [0x400f0050000000,0x190040])
    | 10 => (limbs [0x2000e00d811c050,0xe78148000])
    | 11 => (limbs [0x1000b0140000000,0x3809c])
    | 12 => (limbs [0x7a0f580901381d3,0xfb8108008])
    | 13 => (limbs [0x21078020000000,0x1f091c008])
    | 14 => (limbs [0x27504b00d806026f,0x4008000c])
    | 15 => (limbs [0x2c700f0000000000,0x48])
    | 16 => (limbs [0x400000c0000000,0x1698100018])
    | 17 => (limbs [0xa21728018004002,0xc8622])
    | 18 => (limbs [0x60090d3c000008,0x110008000])
    | 19 => (limbs [0x1bc8070000012,0x80100024])
    | 20 => (limbs [0x580020040024024,0x158702])
    | 21 => (limbs [0x14000000005805e,0xe2c000])
    | 22 => (limbs [0x48001026079e000,0x300b0004])
    | 23 => (limbs [0x600c04000003f7,0x170070004])
    | 24 => (limbs [0x6400001400d6,0x21083d002c])
    | 25 => (limbs [0x1a0060060008000,0x12111c024])
    | 26 => (limbs [0x45306101c000c008,0x22b80d0034])
    | 27 => (limbs [0x4d525691c400c01c,0x6400000fc])
    | 28 => (limbs [0xe0040018170000,0x28280d0088])
    | 29 => (limbs [0x5a0010008a9252f,0x400f800c])
    | 30 => (limbs [0x1d800b0008004000,0xc16c4040])
    | 31 => (limbs [0x200a1abc038627,0x20180d6e])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x240150000000000,0x7000c])
    | 1 => (limbs [0x203100000d4004,0x201b1c014])
    | 2 => (limbs [0x5c00d0028018014,0x110048000])
    | 3 => (limbs [0x1c0030100dce002,0x38f81f8000])
    | 4 => (limbs [0x260020038ec6086,0x31e44138])
    | 5 => (limbs [0x43d48140000066,0x20138008])
    | 6 => (limbs [0x280010258000022,0x400000034])
    | 7 => (limbs [0x260c1005801400e,0xb0110f76])
    | 8 => (limbs [0x62000005806c000,0x3e18058000])
    | 9 => (limbs [0xfa3ec80c80ec05e,0x118008])
    | 10 => (limbs [0xa00800100fc82b,0x98014])
    | 11 => (limbs [0x800b007802800e,0x2920d401c])
    | 12 => (limbs [0x1400b02a8208060,0x10058004])
    | 13 => (limbs [0x2002805406c,0x3217c12c])
    | 14 => (limbs [0x78051221402816c,0x822340cc])
    | 15 => (limbs [0xb201d01981d801e,0x34])
    | 16 => (limbs [0x100019126002,0x900000004])
    | 17 => (limbs [0x404d0159192014,0x300d8028])
    | 18 => (limbs [0x8d946881a8044002,0xc00000d0])
    | 19 => (limbs [0x2002b005005c000,0x3601b802c])
    | 20 => (limbs [0xa0012525216020,0x300e92fe])
    | 21 => (limbs [0xba016013829803a,0x1eb0178144])
    | 22 => (limbs [0x600200901f8034,0x26fd316])
    | 23 => (limbs [0x21600300000a0036,0x501a8000])
    | 24 => (limbs [0x29003002c9e1,0x6800e0024])
    | 25 => (limbs [0x500a7a4004062,0x302894270])
    | 26 => (limbs [0x1e005051801402a,0xb0129462])
    | 27 => (limbs [0x601100094de006,0x92a141cc])
    | 28 => (limbs [0x300010030014a8b,0x2d2aec000])
    | 29 => (limbs [0x7c037008833004c,0x2d0149582])
    | 30 => (limbs [0x6d0000044000,0xae0540050])
    | 31 => (limbs [0x5c032022800007e,0x360000018])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x3c00b0248014ac3,0x24])
    | 1 => (limbs [0x1545628030154012,0xb0030420])
    | 2 => (limbs [0x4200801e8078ad1,0x10900080d8])
    | 3 => (limbs [0xadf006000006000a,0x9100295c2])
    | 4 => (limbs [0x204504680100fc,0x2000e8])
    | 5 => (limbs [0x77000807c00e,0x240068000])
    | 6 => (limbs [0x8e58e80015fa4b8,0xd06b0000])
    | 7 => (limbs [0xb6b0040378320000,0xfd0008000])
    | 8 => (limbs [0xbd500600a001c000,0x101797ee])
    | 9 => (limbs [0xd8569f82e1856018,0x6ca8c90028])
    | 10 => (limbs [0x21215f00a00cc0d4,0x6db8001b56])
    | 11 => (limbs [0x120360150000012,0x340028090])
    | 12 => (limbs [0xe3b00500383bc008,0x2110171caa])
    | 13 => (limbs [0x160183b35ce6016,0xe0030078])
    | 14 => (limbs [0xef100003d0000eeb,0x78d8cf8080])
    | 15 => (limbs [0xb07d680c800800c,0x7fe80a1f9a])
    | 16 => (limbs [0x700000ae8044000,0x600509ec])
    | 17 => (limbs [0xcc0000002006028,0xd0a012])
    | 18 => (limbs [0xd68228dd000c000,0x3e411c000])
    | 19 => (limbs [0x1640000000010054,0x500050090])
    | 20 => (limbs [0x4c0004154028084,0x101e0020])
    | 21 => (limbs [0x640018004026,0x250008044])
    | 22 => (limbs [0x1200e000848505d,0x50310124])
    | 23 => (limbs [0x3520f300e0060072,0xe4008024c])
    | 24 => (limbs [0x1e217e79a,0xe0020000])
    | 25 => (limbs [0x20fa0010dcc122,0xf0044])
    | _ => 0
  | _, _ => 0
private def jumps5 (i : Nat) : Nat :=
  (jumps5Blocks (i / 256) (i / 8 % 32) >>> (13 * (i % 8))) &&& 0x1fff
private def states6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x508bcf99602a98cf,0xc000004127fa3689,0x65d6cf001944bfab,0xf0000027f9ed88b0,0x3d072bc005e30bea,0x18])
    | 1 => (limbs [0x2e21fc0049f694b7,0x8000008a07f00000,0x49a0af001dd0a3a7,0xf001dfd612740068,0x43af40016d2d89,0xa])
    | 2 => (limbs [0x512abc00684a98af,0xc0077f7549b000b3,0xa908b7000002021f,0xe0015ae602bc004d,0x824fa7c002b0412b,0x1c])
    | 3 => (limbs [0x42fa7c000007ca7f,0xc0077f6669f001bc,0x6b67f0000013d9f,0xb000ccd75abc0000,0xfeeca7c00684a06a,0x1d])
    | 4 => (limbs [0x86a2bc00796efe9f,0xc000006f87f00180,0xd2d2b7001dfdb8a7,0xf0000001a1fc0016,0x54a3a7c0079ae649,0xf])
    | 5 => (limbs [0xcd1a7c000003ea6f,0xc0000042e7f001df,0xf4469f001d7d8427,0x70010c167af80077,0xe46daac0051b8eeb,0x19])
    | 6 => (limbs [0x5ab2dc003ba76cbb,0xc0077f3b49f00145,0x4a36ebeff5ac2fb3,0xf0000027e9ff5b68,0x72602bc00756ac69,0x15])
    | 7 => (limbs [0x2769fc000003687f,0xc00000b865f00000,0x3b87f0000038597,0x7000bac4da9c0000,0x70d12f4002c8370b,0xb])
    | 8 => (limbs [0x5c1fc000001e07f,0xe4c3112fef500000,0xf2269f0000018e9f,0xf000f71eaa7c0077,0xaca3abc003d57809,0x15])
    | 9 => (limbs [0x14c1fc006849acaf,0xc003115f6af00000,0xf39c9f0000038f97,0xf0015728dabc0072,0x38697c00738c22a])
    | 10 => (limbs [0x951fc000008e67b,0xf4251b694eb00000,0x95d6af0010c175ab,0xf0017fcdaabc0064,0xe5f12bc0000027c7,0x19])
    | 11 => (limbs [0x2451fc007a2e4e9f,0x7a224c060dd00000,0x71a7f0008b908af,0xf001dfc4b27c0000,0x704da7c000005b07,0x1c])
    | 12 => (limbs [0x2fa3f4b3aa2feeb,0xc0053fa52af001dd,0x51b69b000000709f,0xd000003b31fc003d,0x7e8aa5eecb112fee,0x1d])
    | 13 => (limbs [0xf69a7c003ba498bb,0xc000000fe7f001df,0xe676af000002e69f,0xf000003cc1fc005e,0x1c9fc000000aa7])
    | 14 => (limbs [0xc4b27c006b1c449f,0xc007446a8bb000de,0x121eaf0016504da9,0x7001a101dabc0065,0x6d2c35c0044a590b,0xeff4])
    | 15 => (limbs [0xdb1fc000003647f,0xfbff32ad6cf00000,0xfbdc8f000003ce9f,0xf000000259fc0077,0x12282dc00000d9e7,0x1d])
    | 16 => (limbs [0xef1abe073e2622f9,0xc0077f3269f0018f,0xc136b300146d102e,0xf001b06f1abc002a,0x946a2bc0073dd089,0x8])
    | 17 => (limbs [0x2b5b3c0031e558bb,0xc006844b0afeffd1,0x12c9f0019a508ae,0xfd0997087b3c0028,0x749fc00679894a])
    | 18 => (limbs [0xd612f4000001e277,0x4000004067f0018f,0x31b6fa000b716baf,0x700127c87ad5f119,0x1931ffcd77fa36d])
    | 19 => (limbs [0xd2a7c005ee39caf,0xc000009127f001c7,0x4622af000dc42c2e,0xb000003169fc0068,0x1759bc002ac0609])
    | 20 => (limbs [0xe39fc005e3860af,0xc006b6860af00000,0x7907f000001111f,0xf00103996aec0000,0x7e53abc00622c04a,0x1d])
    | 21 => (limbs [0x21fc0077f2529f,0xc000007627f00000,0xd326bd001dff0f27,0xf000baca3ab8002b,0x34d1fc0038c7149])
    | 22 => (limbs [0xe6ba7c004305b8bd,0xc000008467f001d7,0x1207f000000609f,0x7000000e01fc0000,0xad8f2bc00278136a,0x15])
    | 23 => (limbs [0x1b71fc00000d127f,0xc00000f167f00000,0xf3429feffb074233,0xf001946182bc0077,0x2341fc000004c07])
    | 24 => (limbs [0xe99ff4209b11ae3,0xc000006907f00000,0xc387f000003221f,0xb000001029fc0000,0x5843a7c0043076ab,0x2])
    | 25 => (limbs [0x1599fc000007b47f,0xc004980bea700000,0x4a98cf000ee912ac,0xf001a126cabf9968,0xb11baefbfe84422c,0xa])
    | 26 => (limbs [0xe49fc003ba2eebb,0x800684662af00000,0xc7f000694412f,0xf001e592627c0000,0x9b1fc000004387])
    | 27 => (limbs [0xb6aa7c000007467f,0x400602a2ab7001b6,0xd867f0010c1612f,0xc001a1007abc0000,0x41ffbf94721ed])
    | 28 => (limbs [0x381fc0077f1369f,0xf4265c38ecf00000,0x7e27f0007d46daa,0xdf5bdff4233c0000,0xad12abc0060248ab,0xb])
    | 29 => (limbs [0x31123c006843a2af,0xc002804f0af001a1,0xcb47f000002e01f,0xf0010c1562ec0000,0xca81aec005e346ea,0x14])
    | 30 => (limbs [0xcaaa7d88aeb590e7,0xfbfec146ecf00055,0xc7aa9f000000999f,0xf001dfc84a7c0054,0x1041fc0055ca98a])
    | 31 => (limbs [0xfd1fc007566669f,0xc00221370af00000,0xece7f001dfc6da7,0xb000930e8a7c0000,0x446a2bc003aa440b,0xc])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x4da5c0067934aaf,0xc00684528af001c8,0x21a8af001dfcd727,0xf0000027d1fc0073,0x5a1827c00000bf47,0x1d])
    | 1 => (limbs [0x7422bc006aacb88f,0xfa7b11590d7001b5,0xb21ead0013d66d27,0xf000880c9aec0056,0x2dd1fc0042b60c9])
    | 2 => (limbs [0xf19ffbfd6b46ccf,0xc007525d6af00000,0xb558af001129dbae,0xe0000022b1fc002e,0x2491fc0071228e9])
    | 3 => (limbs [0x44da7c006c1ad6af,0x400000e105f000f5,0xee07f000fc188af,0xf001449f12ec0000,0xc17c0025439c9])
    | 4 => (limbs [0x87aec000001d47f,0xc0042d8529f000ab,0x7f27f0005fcb627,0xf00145512adc0000,0x821827c000006aa7,0x1c])
    | 5 => (limbs [0xc9a7c000960be8f,0xc0000015c7f001c8,0x9754af0000018e1f,0xbeff9e5a533c005d,0x3d88af4003ba28eb,0x13])
    | 6 => (limbs [0xc6a2bc000005b27d,0xc00000b467f0008d,0xb21ed70000039b17,0xf9b4c4583377bfd1,0x26a9fc000009167])
    | 7 => (limbs [0x3c99fc000000dc7f,0xc00333584bd00000,0x9e7f0000000f1f,0xf001eaf422bc0000,0x886da7c0068499ea,0x18])
    | 8 => (limbs [0x33913c005eea98af,0xc000004f07f00000,0x534ad7001c798f27,0xf001dfe2527f9ea2,0xca5ca7c0000084c7,0x1c])
    | 9 => (limbs [0xc18354005c6860af,0xc0072028e9e21e26,0x1762af00146e4fad,0xf00194599abc0065,0x1209fc00000a967])
    | 10 => (limbs [0x8c9aec003060be9f,0xe07225422f9000ea,0xf44ab7001a124fab,0xf001300d2adc0049,0xe8d2aec00000bd67,0xe])
    | 11 => (limbs [0x56e2f4000001907f,0xc0051b12c9f001b0,0x8d08af0000024c1d,0xf000b08e72f4006b,0x2ca1fc000001b87])
    | 12 => (limbs [0x30f2bc0056b81caf,0xc006a57c49f001a1,0x42feaf000000b81f,0xf000c24bfaf40068,0x10632bc000004607,0x1a])
    | 13 => (limbs [0x1d79fc00608412af,0xc00684c4caf00000,0xa447fa990c1a533,0xf000f89dd2ec0000,0x8512aec002eb590a,0xe])
    | 14 => (limbs [0x18f33c0055c89eaf,0xc007558609feada1,0xb370d700055c9b2e,0xf000002291ffbfd1,0x7871abc00684326a,0xc])
    | 15 => (limbs [0x6602bc0077446e9f,0x40077fde49f0014a,0xc0be9fd0843c4db9,0x700178d08abc0065,0x70db2bc003065909,0x15])
    | 16 => (limbs [0xcdc33c0038621ebb,0xc000009647feff5a,0x2326eb00145599ad,0xf001a105a2bef1be,0x10a227c000008d27,0x1d])
    | 17 => (limbs [0x599abfbfd6b666cf,0xc003fb370af00176,0x7567f000002649f,0xb00102508aec0000,0xc41fbafa2684a36e,0xd08d])
    | 18 => (limbs [0x3bd1fc0034a36a9f,0xc00548464bd00000,0x25b8bd001dfc46a7,0xf000001a59fc0073,0x38f17c000002107])
    | 19 => (limbs [0x21897c005e131eaf,0xc000000f87700000,0x39b4af0000007e9f,0xb001dfd10a7c005e,0xac4db3c002eb1b6a,0xeff5])
    | 20 => (limbs [0xa1fc000005667e,0xc0000067c7f00000,0xa867f000694aaa7,0xf001dfda1a7c0000,0x14e727c00684386a,0x1c])
    | 21 => (limbs [0x61833c000000bc7f,0xc8789b12cd5ee9b0,0xa622bbf27dfeb5b3,0xf000002d29fc003a,0x2081fc0040e12c9])
    | 22 => (limbs [0x43abc0054c5e6bd,0xc0073d4429f00165,0x2b8cafebfa11a536,0xf001dfefea7c0060,0x118f2bc00000ab27,0x1a])
    | 23 => (limbs [0xaa62bc0076fe7a9f,0xc000008be7f00167,0x28e7e001c70ba27,0xf000000d09fc0000,0xa8dc2bc000006767,0x1a])
    | 24 => (limbs [0x28da7c000000247f,0xc003ba1b6bb001dd,0xfd08cf0015ad08ab,0xf00051c4b27bcd77,0x261fc0071944a9])
    | 25 => (limbs [0x291fc00651a36af,0xf905e3326cf00000,0x2e409f0000029a1f,0xf00176487ab40073,0x6c4b33c00000a1a7,0xd082])
    | 26 => (limbs [0xf9ea7c000004a07f,0xc000961049f001d7,0xa9a7f001dfeae2b,0xf000001ef9fc0000,0x6ffabc00000d7a7,0x1b])
    | 27 => (limbs [0x68da5c00727d089f,0xca390f0beec001cf,0x48eeab000002061f,0xf001e2e4c25c0068,0x720733c00000dea7,0xd099])
    | 28 => (limbs [0x6da7c000003367f,0xc00684584ad00197,0x3025f000001f79f,0xf001972182bc0000,0x27c17c000009387])
    | 29 => (limbs [0x2799fc007248609f,0xc000007e67f00000,0x4018af000003cc9f,0xf001302272dc0068,0x2c09bc0072c9b49])
    | 30 => (limbs [0xe6c27c00756c5e9f,0xf17e22c04cf001df,0x2067f00188908a7,0xf0000000e1fc0000,0x31a527c000007827,0x15])
    | 31 => (limbs [0xd8427c00669a36bb,0xc00684464af001df,0x3dc7f0000034d9f,0xf000000341fc0000,0x2fb1ffbfe841b6c])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x1721f400000bb26f,0xc0010f136b500000,0xbb2af0018be182b,0xf00126108adc007a,0xfd2627c00000da27,0x1d])
    | 1 => (limbs [0x2a09fc000960be9f,0xc0077f1ce9f00000,0x6e47f0010c0492b,0xf0000017f1fc0000,0x29eaa7c006228609,0x11])
    | 2 => (limbs [0xc1831c003a12febb,0xfbfd6b1b6cfd0826,0xa227f00188a1823,0xf000000889fc0000,0x12ae2bc007416949,0x1a])
    | 3 => (limbs [0xf4233c000002f27f,0xc000007da7ff51df,0x5007f000001e19f,0xf0011a82dadc0000,0x6c4b27c00000f4c7,0x3])
    | 4 => (limbs [0x46aac000001da7f,0xc0073d6a49f001a1,0xb0beaf001dfd9927,0x70000028d9fc0056,0xb8dc2bc00333590b,0x17])
    | 5 => (limbs [0xb422bc00000f487f,0xc00000c4c7f001a5,0xe805feff5ae2533,0xf000ea999aec0000,0x9642dc000960609,0x18])
    | 6 => (limbs [0x269fc006849b4af,0xc00000ab46f00000,0xfd08af001a1169ab,0xf000f60e727c0075,0x101d2bc00000ad47,0x1a])
    | 7 => (limbs [0x18f1fc000006ba7f,0xc0077f21a9f00000,0xf1a8af001adb57a7,0xf001a1223adc0017,0x224fadc000000bc6,0x1b])
    | 8 => (limbs [0x12627c000006107f,0xc0055c894af001c8,0xe1b6af001d07422b,0xf00127d612f4005e,0x9f17a7c0000072a7,0x1c])
    | 9 => (limbs [0x8e733c0077f87c9f,0xc0051b930b7cf2d2,0x34ae70000022a9f,0xf001d77422bf424c,0x6c0625c0000008c7,0x2])
    | 10 => (limbs [0x222abc00000af46f,0xc005ffa98af001a1,0xf1f0be0000023e9f,0xfeff2d8dc35c0017,0xb5eaa7c003d575a9,0x10])
    | 11 => (limbs [0xacd27c0077f8a89f,0xc005e32e8af00167,0xae87f001aa9e0ab,0xf000001bc9fc0000,0x971fc0077f1b49])
    | 12 => (limbs [0x230abc00774ad69f,0xfafe84694eb001a1,0xc147f00176508ab,0xb000002a29fc0000,0x579fc00649558b])
    | 13 => (limbs [0x508af4002dc590bd,0xc00732ab8af0008f,0x9f87f000e94bfae,0xf0000012e1fc0000,0xc46daac005c646ea,0xd])
    | 14 => (limbs [0x912a7c002ac1eabb,0xc000000807f00188,0xa427f000002f91b,0xf0000019017c0000,0x431fc0077f00c9])
    | 15 => (limbs [0x1f12bc002d9346bd,0xe4fbe2326f3001a1,0xa48abd001b0681ab,0xf0019721827c006a,0xfa9fc0077fcf2a])
    | 16 => (limbs [0x3331bc0065cc5e9f,0xc000003187f00000,0x3147f000f5588a7,0xf000000b21fc0000,0xc11fc006c19faa])
    | 17 => (limbs [0x2671fc0000059a7f,0xc0054ca06af00000,0xc6949f00145588ad,0xfd0946c183ac003d,0xfe1cadc00000ec85,0x1d])
    | 18 => (limbs [0xeaba7c003d521e9f,0xf4265c136c7001df,0x2f47f001210d2ad,0x7000c1975a3c0000,0xfd3427c0043944ab,0x1d])
    | 19 => (limbs [0x4da7c0071c0be9f,0xc00732ab88f001dd,0x43709f000002ca1b,0xd0010396e2f40072,0x2f71fc002dc44ab])
    | 20 => (limbs [0x46fadc00000e2a7f,0xc0065181caf00145,0x3860bb000003c91f,0xf0000029e9fc0050,0x446dabc000006747,0x19])
    | 21 => (limbs [0x1f41fc000000207f,0xc000003827f00000,0x121eaf000001561e,0xf001d12f72bc0061,0xd8caec0059a1369,0x14])
    | 22 => (limbs [0xb01bf4265c1b6cb,0xc00684bfeaf00000,0x81b6b70000001f1f,0xb000000741fc002c,0xa82faac006846e2b,0xe])
    | 23 => (limbs [0x245abc4d8960bec7,0x40077fac89f001a1,0xf366b721e36c1836,0xf001301eaa7c0049,0x3b9fc000001b27])
    | 24 => (limbs [0x2e19fc0042d5d6af,0xfbfe84a36c300000,0x1647f000c798327,0xf001deb17a7c0000,0x9d6e27c00000c8c7,0x1c])
    | 25 => (limbs [0xd88abc0068414eaf,0xc0050339cbb00178,0x28a7f00026c4b25,0xf001a1203abc0000,0x64e727c00705d08a,0x13])
    | 26 => (limbs [0x811fc003e2366bb,0xc004b96949f00000,0x7a989f0000010c1e,0x70019a6182bc0072,0x9b4223fbfec1980d,0x1b])
    | 27 => (limbs [0x9cb2ec0077f89c9f,0xc003ba346bb000f8,0x4047f0000006a9f,0xf0000000897c0000,0x128dabfbfd6b7c4c,0x1a])
    | 28 => (limbs [0x86da7c0000062a7f,0xc0000037c7f001d5,0x4367f001d7d75ab,0xf0000018d1fc0000,0x28e1fc000009947])
    | 29 => (limbs [0x2b5abc000000d47f,0xc000001fc7f001e7,0xf5909f000001f81f,0xb000000c01fc0074,0x5068abf08c0e422e,0x3])
    | 30 => (limbs [0xa3adc0072081c9f,0xc0022510ebd000b2,0x40a4af930ea8bfbc,0x7000000551fc0068,0xfc87bf0004d9980b,0x6225])
    | 31 => (limbs [0x200abc0079aad6af,0xc0069bca2af00153,0x494eaf000000cb1f,0xf001e5ab5abc0068,0xbe562bc004ac94ea,0x18])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x4d12ef4251ba1eeb,0xfafd15694d7000ed,0xf326e7001c712a27,0xb000ccd5eaf6f1c9,0x261bc0054ca06b])
    | 1 => (limbs [0xbeadc000008547f,0xc00684974af00126,0xb422af001a11e22b,0xf0010c18327c002e,0xb153aec00000a2c7,0xa])
    | 2 => (limbs [0x11aabc0065c46e9f,0xc0038a21e9f001a1,0xc280af0000024c9f,0xb001b1e4c2dc0054,0xc9d52ec0054c9feb,0x1c])
    | 3 => (limbs [0x87b3400000df07f,0xc00356326bbd0997,0xe28eaf00127cc7ad,0xb000003079bc005e,0xc31fc005ee774b])
    | 4 => (limbs [0xc2927c0000098a77,0xc005ee622af001bb,0xa34aebd098be8dba,0xf001dfc9227ef73b,0x31612f4000006ea7,0x15])
    | 5 => (limbs [0x6a1fc00656980af,0xc0049739cb700000,0xfeac9f000001699f,0x7001a1f422bc0077,0xc42aaf40079c930b,0x9])
    | 6 => (limbs [0xd2a27c004f59809f,0xc00714aa4af001df,0x621eb90000011e1f,0xf0019dab5abc0038,0x728aadc0023736aa,0x1e])
    | 7 => (limbs [0x31e9fc00237440bd,0xc005e8342af00000,0x92fecf001dfe0327,0xf000001521ff8e5d,0x1ac2ec0000016a7,0x13])
    | 8 => (limbs [0x439fc000002ca7b,0xc000001ce7f00000,0x4487f0000038a1f,0xf0015ca6d2bc0000,0xe7eaefc9f7fd08c,0x14])
    | 9 => (limbs [0x82faec00684370af,0xc004bc6949f000ee,0xf136f40018bd642d,0xf0019451babca390,0x11612f4000006367,0x1d])
    | 10 => (limbs [0x1929ff4251b88ae7,0xf421471b6ea00000,0xf0c09f0019458f2b,0xf000000019fc0077,0x3cbbabc000001de6,0x17])
    | 11 => (limbs [0x1939fc0071c1b69f,0xc0055c326af00000,0xc02caf0000021d9f,0xf000001241fc0055,0x2108aec005d986aa,0x15])
    | 12 => (limbs [0x8c9bd400651370af,0xc00651422af93eb0,0x463ccf0017b81823,0xf000001239ffbfe8,0xb0dc2ec000008bc7,0xa])
    | 13 => (limbs [0xab5a7c0077f53c9f,0xc000003407f001cc,0xc07e8f001d7dec27,0x7001a129fabc0065,0x728db6c0049f422b,0xd099])
    | 14 => (limbs [0xb4233c007560be9f,0xc0062f12c9feffcc,0x3be7f001c9df127,0xfe655321833c0000,0x1739fc00000a747])
    | 15 => (limbs [0x27b9fc0005f0188f,0xc00526754bb00000,0xe67f0019e4e72b,0xb001b061cabc0000,0x2851fc003ba060b])
    | 16 => (limbs [0x1842bc0000054c7f,0xc00000a067f001a1,0x2365f000002bd1f,0xb001aee182bc0000,0x3c2fb340034a04ab,0xefe4])
    | 17 => (limbs [0x3ad97c00000d927f,0x4003ba622bb00000,0xe5b8af0013692c2f,0xf001a101823c005e,0x718f27c005e331aa,0x1c])
    | 18 => (limbs [0x1009fc000000347f,0xc00684094af00000,0xbab8af0000035d9f,0xf0016946a2bc005f,0x1551fc0071cd088])
    | 19 => (limbs [0x8c9bac0049b31ab7,0xfa2515694d7d08d2,0x1558f9001b068aad,0xf001d7e8aade6d31,0x3a31fc0056ba98a])
    | 20 => (limbs [0x19e1fc006d3860af,0xc0079a4b09f00000,0x8754b30013fe252e,0xf000001dd1fc0049,0x1046aec005e331ea,0x1a])
    | 21 => (limbs [0x1aa1fc000006f67f,0xc004da930b700000,0x6d089f000002b59b,0x3001039192f4006e,0x39eaa7ddd22534af,0x10])
    | 22 => (limbs [0x108a7c0000046a7f,0xfbf8db196d7001c6,0x128eae0000021e1f,0xf001a12e32bc0037,0xfef1a3c003563a89,0x1d])
    | 23 => (limbs [0x55babc000009b67f,0xc000005607e00184,0xfd02af0000017897,0xf001c68bfa7c0077,0x446dbe40077f1849,0x81c8])
    | 24 => (limbs [0xbfadc0077f5589f,0xc000002727f00126,0xc28eba000003aa9f,0x7000001161fc002a,0x37422bc0051ba2ab,0x1a])
    | 25 => (limbs [0xe4fa7c0062f60c9f,0xc0073d8949f001e3,0x4390af001846072b,0xf000001951fc0068,0x7f1127c0070d2069,0x1d])
    | 26 => (limbs [0x39d1fc00000c627f,0xc0000088e7f00000,0xc422cf001ce912a7,0xf0014f5eaa7f4265,0x82fab7a2684498c,0xb])
    | 27 => (limbs [0x8c9b7400000bf87f,0xc00515326b7efeb0,0xf07e8f000000da9f,0xf001e23bfa7c0077,0xe41fc006117c4a])
    | 28 => (limbs [0x6c1fc0077f28e9f,0xfc9f7fa36d700000,0x11a8af001c9c6da6,0xfc2346d08bac006c,0x721827c006da860a,0x1c])
    | 29 => (limbs [0xe6ba7c00684284af,0xc0062f5deaf001df,0xf5909f001a102aab,0xb0000016e1f40077,0xb0bfaefbfbba34ad,0xa])
    | 30 => (limbs [0xd562ec003061369f,0xc007277749f000ad,0x6a7f000001b79f,0xf00145487adc0000,0xe97c007322169])
    | 31 => (limbs [0x2739fc00000e5e7f,0xc000009747f00000,0x5462b7000002ce9f,0xf001454a3ad80051,0x97bfa7fce684cb8c,0x1e])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x931fc00602774bb,0xc005d9754bb00000,0x563cb7000000339f,0xd000001079fc0051,0xfd38a7c0065121ea,0x1d])
    | 1 => (limbs [0x108a7c0075f6d0bb,0xc0000033a7f001c8,0xa44ad7000000311f,0xf00189988af7bfcd,0xff5b27c0000014e7,0x1d])
    | 2 => (limbs [0xc4daefbfe8434acf,0xc001f51b6af00140,0x4078af000c45562e,0xf001dffaea7c0068,0xe598abc00720a369,0x19])
    | 3 => (limbs [0xb3cabc00744e0a9f,0xc000009567f001cc,0xda36b700064cb0a7,0xf0017b8c9abc0073,0xf01ffbfd6b63cc])
    | 4 => (limbs [0x89fc006111b6ab,0xc007746949f00000,0x54e7f001260c9ad,0xf0016c087ab40000,0xac6dabc005fead6a,0x15])
    | 5 => (limbs [0x41faac0000041a7f,0xc0079394eaf000dc,0xd4469f000003cb1f,0xf000003601fc0073,0x21522dc00651980a,0xb])
    | 6 => (limbs [0x1da9ec0000044c5f,0xc000000707f00000,0x2aa7f0000011f1f,0xf001dffb4a7c0000,0x1c11ec0000037a7])
    | 7 => (limbs [0x1817c003aa060bb,0xc000009cc7f00000,0xb5c7f000d28ea27,0xf000000719fc0000,0x811ba7c000d4194a,0x1c])
    | 8 => (limbs [0x87b34000003487f,0xc007364229feffa1,0xa39ccf001a1034ab,0xf000002d31ff4234,0xfd2d27c000001c66,0x1d])
    | 9 => (limbs [0xc3e2dc0068421eaf,0xc00000da07f00127,0xb727f001a10bd2b,0xdbdcb70d2bb40000,0x6c4dbc40051b468b,0x21e3])
    | 10 => (limbs [0x18327c00000a2e7f,0xc005b7212af001a1,0xa0889f001262072d,0x7001a11d6abc006e,0x1196abfbfd48a36d,0x1a])
    | 11 => (limbs [0x2369fc002111febb,0xc00774ebe9f00000,0x86229f001dfdaca7,0xf000ea8d0aec0070,0x392c374000009b87,0xeff0])
    | 12 => (limbs [0xaf4abe604a734ae7,0xc0021111abb0017b,0x20a7f000002d21f,0x7000000459fc0000,0x6d1fc006c193eb])
    | 13 => (limbs [0xc9adc000005347f,0xc00491326b7000b2,0x1b69b000000bf1f,0xf000002da9fc0072,0x3d12af800000e1e7,0xb])
    | 14 => (limbs [0xc9abc0077fa1a97,0xc0077f89e9f00177,0x21e4bd000001189f,0xf000001251fc002c,0xe188adc0054c5dea,0x11])
    | 15 => (limbs [0xd2bd4000003c87f,0xc003b1622be980b7,0x546ebb001cf6ad23,0xf000001099fc003a,0x8f1fc000004307])
    | 16 => (limbs [0x611fc006bb860b7,0xc00000f347f00000,0x4afcaf0015311eab,0xd001a11942bc0074,0x35e1ff424da622e])
    | 17 => (limbs [0xda527c006223829f,0xc0071e3149f001df,0x7ba7feff5acd2b3,0xf000ae8c52f40000,0x8969af8000002787,0xf])
    | 18 => (limbs [0x24c2dc002252369f,0x40071c6229f00153,0xa647f000b084daf,0xd0000014a9fc0000,0x54bfa7c0017f252b,0xf])
    | 19 => (limbs [0x17b1fc004c03d6be,0xc00000e2c7f00000,0x9347f001c70a3a7,0xf000dc41823c0000,0x129fc000003fc7])
    | 20 => (limbs [0x2cf1fc0072739c9f,0xc0077f8be9f00000,0x6047f0000020a1f,0xf001cf42fa3c0000,0x25d9fc0077fc029])
    | 21 => (limbs [0x31d9fc006f10b69f,0xfbfe84622cf00000,0xd7c7f00153259ad,0xf001dd02fa7c0000,0xdd9ffcb77fad6c])
    | 22 => (limbs [0xc182780054c872af,0xc0062246e8f00051,0xf0608f0000003b1f,0xf000000fb9fc0005,0xb96e2b400000cfe6,0x17])
    | 23 => (limbs [0x299fc000007d67f,0xc0049f0bea700000,0xac46f00126112ad,0xfe899e5a533c0000,0x34ba2bc00430394a,0x17])
    | 24 => (limbs [0x52627c00684634af,0xfbfe816accf001d0,0xc4229f001a10d12b,0xd0015aa072bc0065,0x684b27c002c246eb,0x13])
    | 25 => (limbs [0x16e2d4004b3370b7,0xc00386206bb00130,0x5687f0018be81aa,0xf000001a01fc0000,0x70e1a7c00669c04a,0x19])
    | 26 => (limbs [0x2be1fc004d4980b7,0xc0074494eaf00000,0xb0beaf001a107fab,0xb00146e5b2dc002e,0x39ee2ec005d91b6a,0x10])
    | 27 => (limbs [0x5072dc001ce12c9f,0xc0071cbb2af00131,0x81b6b3001c64bfa7,0xf001aee1829c0049,0xb49fc0077f9169])
    | 28 => (limbs [0x3989fc0077f3a29f,0xc00000dac5f00000,0xe827f001e8f422b,0xf000000549fc0000,0x704b27c004c094ea,0x1e])
    | 29 => (limbs [0xe8da5c0000020e7f,0xc00684346af001df,0x91a8af001cf4a3a7,0xf000bacc9abc001f,0x55e0a7c0009611a9,0xf])
    | 30 => (limbs [0x4da9c00000f527f,0xc000007987f00157,0x811aafefeea8bfb6,0xa000000401fc0059,0xad1fca38db060d])
    | 31 => (limbs [0x40faf80070b21e9f,0xc00771e649f00077,0x28eaf000002ab1f,0xf00161c162bc005c,0x16a9f400000f507])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0x879fc0079ad08af,0xc003060be8f00000,0x16c7f000000ce1f,0xf000001b11fc0000,0x199fc000007b87])
    | 1 => (limbs [0xcd2a7c003aa694bb,0xc000003e67f001c9,0xbe7f000003139f,0xfd0946e81bac0000,0x1851fc0077fd08a])
    | 2 => (limbs [0xe9fc000008947f,0xc000003d87f00000,0x93a7f001dffb8a7,0xf00191717a7c0000,0xfddd2ec000005627,0x1d])
    | 3 => (limbs [0xb7927c005ee774ab,0xc00503370ab001cc,0x8136a7000001871f,0xf000b086daf40059,0x1108abc0068485aa,0x1a])
    | 4 => (limbs [0xc6a3a8007329789f,0xc006da88aaf28e36,0xc0bebd000002c19f,0xf0013018327c002d,0x257abc0000087c7,0x13])
    | 5 => (limbs [0x1fa1fc0035639c9f,0xfbfe2fad6cf00000,0x2307f000ab112ae,0xe000738a227c0000,0x51fc001eb104b])
    | 6 => (limbs [0x2e1bc005e339caf,0xc005297c4af00000,0xc81c9f000000229f,0x700184423abc0065,0x3d19fc0060288eb])
    | 7 => (limbs [0x8d2af4000009107f,0xc000008007f000ae,0x99b4af000001339f,0xb000003c09fc005d,0xff08a7fafe84694c,0x1d])
    | 8 => (limbs [0xd53abc00000e4e5f,0xc000000fc7f000ba,0x412caf000844d0ae,0xb000001b09fc0068,0x127cabc004c0558b,0x1a])
    | 9 => (limbs [0xd6e2f4000002ee7f,0xc007270be9f00146,0x1607f000000649f,0xf000bad562ec0000,0x284b27c000007587,0xd])
    | 10 => (limbs [0xe183ac006025ecaf,0xc00684124afd0940,0xb46eaf001dfdd52e,0xf000003201fc006b,0xe12627c00000d747,0x1c])
    | 11 => (limbs [0x26f9fc0079c5b8bd,0xfcd77fad6cf00000,0x2370cf000c20e727,0xf000b3d10afbbfe0,0x10a02bc0077fd029,0x1a])
    | 12 => (limbs [0x9d9fc0000070e7f,0xfbfd1b7c4f300000,0xd34a9f001dfd9f27,0xf001dfc2f23c0073,0x35f9ff6d6d5d08c])
    | 13 => (limbs [0x1a69fc0045f12c9f,0xc005eb346af00000,0x42daaf000000c49f,0xf000f558f27c0068,0xfe81aec000004ca7,0x1d])
    | 14 => (limbs [0x98f27fbfe2fc04cf,0xc0077f584bd001cd,0x1387fd09970bfb3,0xf000000419fc0000,0x30e733c006b4cf2a,0xd089])
    | 15 => (limbs [0x46a2bc006d9a2ab7,0xc000000ea7f0011d,0x153cbd0018bf012b,0x7001d5b4227c0031,0x28b1dc001a5274b])
    | 16 => (limbs [0x379fc00684590a7,0xc0000098a7f00000,0xf4129feff46cbfb5,0xf001a100fabc0077,0xea1827c007446a29,0x1c])
    | 17 => (limbs [0xd1babca385f060ce,0xc004a7136af000ba,0x1c149f001a12f72b,0xf001039f12ec0061,0x60b6adc006b946ea,0x12])
    | 18 => (limbs [0xc81fc00732d729f,0xc0000030a7f00000,0x328e9e001e4653ab,0xf0018bd562ec005c,0x63422bc00684050a,0x1b])
    | 19 => (limbs [0x3332bc0000058e7f,0xc000007067f001a1,0x6ec7f001d1281ae,0xf001dfeb5a7c0000,0x6e6038c0065144aa,0xd094])
    | 20 => (limbs [0x51babfbfe11422cf,0xc000003667f0019a,0x547f0015302ea7,0xf0000022c9fc0000,0xe22bac0062246e9,0xd094])
    | 21 => (limbs [0x3cf9fc000009207f,0xc0040e528bd00000,0x81c7f000002a41f,0xe000001959fc0000,0x397b2f74265c28ec,0x10])
    | 22 => (limbs [0x4a1fc0000009a6f,0xfab65163ccf00000,0xf5a7f000001149f,0xf000002421fc0000,0x592c27c006b688aa,0x1e])
    | 23 => (limbs [0x1c99fc0000085e7f,0xc0071c9309700000,0x860c9feffa128dbc,0xf000002561fc0030,0x19a9fc000008967])
    | 24 => (limbs [0x41827c000003ae7f,0xc007202fe9f000f5,0x41f0af001970dc27,0x2001c71d52ec0068,0x1809fca38db136f])
    | 25 => (limbs [0x894af400000e8a7f,0xc000001207b000a7,0xf326d7000001691f,0xf001844182bfc7c9,0x2159fc0074412c9])
    | 26 => (limbs [0x8dc27c0079cd08af,0xc0077f0589f000c1,0xc590b5001dff3ca3,0xf001dfdffa7c002d,0x9ef723c00684962a,0x1c])
    | 27 => (limbs [0x760a7c003cc326bb,0xc004980fcb7001b5,0xfe649f000ab075ae,0xfeff46ca3b580077,0x6d212ec00000b0c7,0x14])
    | 28 => (limbs [0x32e33c00515422b7,0xc00000b9e7fd61a1,0xa7f0015e80623,0xf001d079927c0000,0x7175abc0068407aa,0x1e])
    | 29 => (limbs [0x2c41fc0040639c9f,0xc0061b440af00000,0x7d08af0000011a1f,0x7000001c41fc0072,0xaf1abc004da89eb,0x18])
    | 30 => (limbs [0xd08b5c00000bac7f,0x40068406eafeff46,0xb060cb00152188af,0xf0000037e9ff4251,0x3109fc0000035a7])
    | 31 => (limbs [0xd99b5c0065c46eaf,0xfbfe84980cfeff46,0x9007f000f31e3a7,0xf000003391fc0000,0x2c9fc00684718a])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0xc9af40072021e9f,0xc00000c827f000b7,0xc4849f0000027b1f,0xf0000004d1fc0065,0xdce72ec0077f6189,0xe])
    | 1 => (limbs [0x2091dc0077f9589f,0xc0000067e7f00000,0x3a36af000003611f,0x70000012b9fc005e,0xba182beecc982fee,0x17])
    | 2 => (limbs [0x1491fc00430212af,0xc0073d4b09f00000,0x4ce4af001e3f9027,0xf000f54dc27c0068,0xe46fabc00000f0e7,0x19])
    | 3 => (limbs [0x653abc000009dc7f,0xfbfe8438ecf001b0,0x24e7f0000000c1f,0xf001dbbab27c0000,0x2681fc00000d827])
    | 4 => (limbs [0x12d1fc00602ab8af,0xc000002a07f00000,0xdd45f000000e79f,0xfd0936a6039c0000,0x716a2f4006841d6a,0xb])
    | 5 => (limbs [0xc4dacc0000073c7f,0xc000005c07f00036,0x2687f0015ad88ab,0xf001b3717a7c0000,0x309fc000004ee7])
    | 6 => (limbs [0x4d9dc00679370af,0xc000e11a8af00000,0x78609feff9dab5b3,0xb000001309fc0072,0x286a2bc005030d8b,0x11])
    | 7 => (limbs [0x1791fc0075fe409f,0xc00792efe9f00000,0xf498b70000010f1f,0xf0013689d2dc0049,0x3112bd40000043e7,0x9b49])
    | 8 => (limbs [0xc9fc006027aa9f,0xc0077f9969f00000,0x85c7f001a106daa,0xf001a11362bc0000,0x5e1fc000000cc7])
    | 9 => (limbs [0x28db5c005d946eaf,0xc0055c28eaeeffa1,0x11b69f0000008a1f,0xf001dfe5b2dc0070,0x542fa9c000006a07,0x14])
    | 10 => (limbs [0xc6dadc0077f0609f,0xc000002de7f00127,0x3ac7f001d5175ab,0xf001531562ec0000,0x8df12bc00684b4aa,0x17])
    | 11 => (limbs [0xcc9a7c00000b947f,0xc0062f7f6af001c9,0xd6229f000002cf9f,0xf00140e6d2ec0073,0x879027c00000eb87,0x1e])
    | 12 => (limbs [0xc1823c002f65d6af,0xf423330beeb0015a,0xc12c9f001a12172b,0xf001250bfadc0054,0x1249fc0072044a9])
    | 13 => (limbs [0xe2535c0079cca2af,0xc00744cccafeff46,0xa987f001dfeba2b,0xf000000301bc0000,0x29dd2ec0056b370a,0x11])
    | 14 => (limbs [0x17d9fc0040e6a6bb,0xc001471a8af00000,0xf9b29f000000429f,0xf0003646a2bc0075,0x10c9fc000003867])
    | 15 => (limbs [0x2e11ff60e84cb8cf,0xfbfe84c5ecf00000,0x20609d0000008c9f,0xf000ee8e72ec002c,0x55a539c0071c9809,0xcf34])
    | 16 => (limbs [0x421ffbfe02ad6cf,0xc003335b8bd00000,0x336ab7000002931f,0xf0000016a9fc004b,0x921fc0068456ea])
    | 17 => (limbs [0xc4b26c006cb94eaf,0xf93adc34add00036,0xb306f0000024d9f,0xf000001ff9fc0000,0xb69fc000000867])
    | 18 => (limbs [0xb9927c00000d887f,0xc00000d527f001e5,0x92daaf000001fe1f,0xf000002809fc005d,0xfc8b27fbfec1860c,0x1d])
    | 19 => (limbs [0xe4fadfbfe8428ece,0xc000000847f0018b,0xc7c4cf000002009f,0xf000bac87abf4265,0x6a5e2dc005e32fea,0x13])
    | 20 => (limbs [0xcd0a7c0075f754bb,0x400000a767f001c8,0x89e7f000b71532f,0xf0015ada523c0000,0x7e182dc0065c0849,0x12])
    | 21 => (limbs [0x39217c004c0196b7,0x8006b9c04af00000,0x2cfaaf000f89842f,0xb0000025c1fc0073,0xfd24a7fbfd1b7c4d,0x1d])
    | 22 => (limbs [0x4c9aec007743449f,0xc002eb586af000cb,0x90beaf000003d51f,0xf001cc975abc005d,0x41823c000005327,0x16])
    | 23 => (limbs [0xe8db5c0077f7749b,0xc003aa498bbeff5a,0xc46ecf00146deaa7,0xbd0851c4db9b9954,0x109a2bfafb4a060d,0x1a])
    | 24 => (limbs [0xdabc006511b6ab,0xc0053f468bd001a1,0x3e07f000002aa1f,0xf000002601fc0000,0x22d9fc007182fe9])
    | 25 => (limbs [0xc03a7c0077fe889f,0xc007563a49f001df,0x534ab70000003c9f,0xf001dfc7fa7c0022,0x60bd2dc003331a8a,0x12])
    | 26 => (limbs [0xe8db5c0060236aaf,0xc00754558bbeff4f,0xcde49f001dd281a6,0xfeffa128db6c0079,0x3b99fc0077fc5e9])
    | 27 => (limbs [0x11badd88b06590d7,0xc0049f7c4b7000b2,0x3ebe9f001a10a22b,0xf000b70a3af00079,0x12352bc0025839c9,0x1a])
    | 28 => (limbs [0x4bfbb4002e739caf,0xc006223709fd08c4,0x8b07f0019e6a62b,0xf001d5873a7c0000,0x730127c005b3206a,0x19])
    | 29 => (limbs [0x6072bc00000dae7f,0xc007081d69f00176,0x528e9e000003c597,0xf0016c087abc003d,0x2bf9fc00000c067])
    | 30 => (limbs [0x112abc00684584bd,0xc0077fa2ab7001a1,0xf6a6af0013e67aa7,0x7000002161fc0067,0x106fabc00548980b,0x1a])
    | 31 => (limbs [0x5a527c000007f47f,0xc0068431eaf001cf,0x2087f001c68dc27,0xf0008446a2bc0000,0xcaf72bc00000b1c6,0x1c])
    | _ => 0
  | 7, j =>
    match j with
    | 0 => (limbs [0x487ab40077f65a9f,0xc002c8558b7000dc,0xc1369f001a12602b,0x3000000169fc0027,0x4c4b27e8dcc07c4f,0x6])
    | 1 => (limbs [0x3bfa7c00000c8e7f,0xc00450622b7001e5,0xb44ad7001dfe5b27,0xf0000015f1ffbfd1,0xfef727c007323a29,0x1d])
    | 2 => (limbs [0xf09fc000007d87f,0xc003a739cbb00000,0x1314afd099712133,0xf001c9d6e2f40065,0xa39fc000002267])
    | 3 => (limbs [0xd59fc006a5d088f,0xc0077f6b09b00000,0x1c04af000003229f,0xf000003961fc006c,0x18c9a7c00741ab8a,0xc])
    | 4 => (limbs [0x28c1fc00000ad67f,0xc00684978af00000,0xf3709f0017659d2b,0xf0013e575abc0071,0x7df12cc0000091e7,0x12])
    | 5 => (limbs [0x8e3abfafe84cb8cf,0xf4251b44af300180,0x9980afd55a974233,0xf000000e31fc0067,0xd89fc0077f0c69])
    | 6 => (limbs [0x1642dc004a7694af,0xc000006f47f00130,0xc88acf000003bc9f,0xf001244ba2df4265,0x104db1c004a7894a,0xeffa])
    | 7 => (limbs [0x3ce1fc005ee2eeaf,0xc0077f9789f00000,0xf1249f0000000a9f,0xf000f24dc2ec0077,0xd110a7c007714989,0x1d])
    | 8 => (limbs [0x988abc005e386caf,0xc000009287f00109,0xfcec8f000002899f,0xf000000b51bc0077,0xcab82bc0077fcb89,0x1c])
    | 9 => (limbs [0x2621fc0077f4b09f,0xc000000ba7f00000,0x4044af000001ac1e,0xf000002181fc0068,0xfcb127c0000078c7,0x1d])
    | 10 => (limbs [0xcfaabc000005e67d,0xc0077fbf09f0007e,0xa93eb70018882fa7,0xf000000369fc004d,0x7c9fc0030646e9])
    | 11 => (limbs [0x15f9fc00000d607f,0xc006b9860af00000,0xf8d49f001cf52627,0xf001c70e8a7c0077,0x14e1fc00000ede7])
    | 12 => (limbs [0x19b1fc005c328e9f,0xc0010f0609d00000,0x97c7f001d592aa7,0xf001300d72dc0000,0x45563e40000047a7,0x81cc])
    | 13 => (limbs [0x3359fc00679136a7,0xc002c2342bd00000,0xf4209f001dfeb92b,0xf001c9c6da7c0077,0x72072bc000003987,0x15])
    | 14 => (limbs [0xc88a7c00529a36af,0xc000001a07f001df,0x22749f00158988ab,0xf001d112627c0071,0xbb1fc0077f1a8a])
    | 15 => (limbs [0x2461fc000007fa7f,0xc000003707f00000,0xf622bd00112975ab,0xf0010a5f127c003f,0x1087b3c000e71cc9,0xeffa])
    | 16 => (limbs [0x2123c000002247f,0xc00774d829f001a1,0x3027f001e13bfa7,0x7d09970e1b3c0000,0xa31fc0062f930b])
    | 17 => (limbs [0xe72f4000000b87f,0xc0040e612bd000b0,0xde649f000002ee1f,0xfd0946cdc3ac0073,0xe96e2ec000004a67,0xe])
    | 18 => (limbs [0x31127c000008de7f,0xc0073644a9f001d1,0x2407f000000d51f,0xf00178d99abc0000,0x27a97c0077f8a49])
    | 19 => (limbs [0x35a1fc0000096677,0xc003065d6af00000,0x3326bb001a117b2b,0xf001d138e27c0050,0x2e91fc0056b894a])
    | 20 => (limbs [0xc71fc0000084e7f,0xc00720d829f00000,0x12c5f001dff0127,0xf001e4fa227c0000,0x3a89fc0054c4989])
    | 21 => (limbs [0xcaba7c00774a06bb,0xc000000007f001df,0x411aaf000ea84dae,0xf000003631fc0068,0x6c6a32c002583a89,0xefe3])
    | 22 => (limbs [0x51badc002c20bebd,0xc00000b8a7f00145,0x114770000006e9f,0xf0000002d1fc0000,0xb8262bc000009547,0x17])
    | 23 => (limbs [0x5ab2bc004da44ab7,0xc000001567f001a0,0xb21ead001ce91ba7,0xf001946a62bc002e,0x94d2b5c00000bf67,0xefe8])
    | 24 => (limbs [0x1d29fc00684248af,0xc005ee2aeaf00000,0xd2ee9f000002a81f,0xf00131d12adc0073,0xfd2da7c0000005c7,0x1d])
    | 25 => (limbs [0x1eaa7c00311584bd,0xfbfc9f326d7001e7,0x21e9d0019398d2b,0x3000ee999aec0072,0x5904a7d88ac8558f,0x1d])
    | 26 => (limbs [0x922af40065a9b4af,0xc006847eaab000f8,0xb930b7000002569f,0xf000002a31fc0078,0x12dbabc00684408a,0x1a])
    | 27 => (limbs [0x9d52bc000005747f,0xc00000ce46f001a5,0x51a8af000002639f,0xf000001899fc0070,0x439ea7c0055c21ea,0x1d])
    | 28 => (limbs [0x64c2bc003ba0beab,0xc000007fc7f00176,0xb326cf0000013c1b,0xf0019e520abfbfd6,0xc91fc000004227])
    | 29 => (limbs [0xef72bc000006827f,0xc0068448abd0018b,0x27f0000012e9f,0xd00146d562ec0000,0x7e072dc0000021e7,0x12])
    | 30 => (limbs [0x5212bc00684366af,0xc000002347f001b0,0x49a7f00186df12b,0x7000001d71fc0000,0xfc6a23c00430590b,0x1d])
    | 31 => (limbs [0x6dae4005e3472af,0xc00000bec6f000b7,0x4147f0000000617,0xf00127cbfadc0000,0x3641fc000003747])
    | _ => 0
  | 8, j =>
    match j with
    | 0 => (limbs [0xa8db5c00328422bb,0xc00611248afeff80,0x2ea7f001049f12d,0xfd099a72e33c0000,0x12b5b3c005cd326a,0xeffa])
    | 1 => (limbs [0x504a7fbfe84ce4cf,0xc005ee7c4af001cf,0xb12cd3001dfdfda7,0xf00188a1f27c6d89,0x44a3abc0000045c7,0x19])
    | 2 => (limbs [0xc77abc000003467f,0xc006c1280af000ba,0xb6c7f000003259f,0xf00145603adc0000,0x81612f400000f2e7,0x1c])
    | 3 => (limbs [0x28dbac004da88ab7,0xc00754ac4aff35a1,0xf47aafeffa112133,0xf00151e8aadc0062,0x70d2abf4265c860c,0x17])
    | 4 => (limbs [0x29d17c006ef0be9f,0xc00000a887f00000,0x7422d7001ccafc27,0xf001b673cabfbfcc,0x19a1fc007acefe9])
    | 5 => (limbs [0x588a7c0051539c9f,0xc00218136bb0013d,0xb590a700106d642d,0xf0010796e2f4002e,0x3b41fc000001b67])
    | 6 => (limbs [0x2a89fc0051b07eab,0xfbfe84a36e300000,0x407ecf0000025f9f,0xb00109975abfbfe8,0xcb28abc003821d6b,0x1c])
    | 7 => (limbs [0xf39fc000000427f,0xfcb77fae4cf00000,0x3227f001d5b4223,0xf001b06cf2bc0000,0xfca4a7c0077f45c9,0x1d])
    | 8 => (limbs [0xe3abc0065c4848f,0xc0071c7549b001a1,0xb050b700197222ab,0xe0019b6ae2bc0051,0xf58f27c006025a6b,0x1c])
    | 9 => (limbs [0xf12bc00651622af,0xfbfd1b21ed5001a1,0x246ecf000002b31f,0x7000001e39ff17e2,0x6ca3b5c0048b44ab,0xeff4])
    | 10 => (limbs [0xd1027c004721b6af,0xc00000c3a7f001df,0x43acaf00037c6aab,0xf001d58d2a7c0068,0xa9ceaec005e309aa,0xe])
    | 11 => (limbs [0x1b81fc000001ae7f,0xc0044a050b700000,0x7be5f001c80c7a7,0xbeff7b8d2b3c0000,0x56252dc007546a8b,0x14])
    | 12 => (limbs [0x6ae2bc0067938caf,0xc00000b447f001e9,0xb558ab000000389f,0xb00157087ab40063,0xd12627c0062f754b,0x1d])
    | 13 => (limbs [0xf17a7c003dc326bb,0xc0000053c7f001ab,0xa167fd0946e7eba,0xf000001bf1fc0000,0xbddd2ec000005587,0x18])
    | 14 => (limbs [0x5a52dc00000e107f,0x40077fa2a9f00131,0xe136af00146d722f,0xf000c452a2f4005e,0x51442dc0000040e7,0xa])
    | 15 => (limbs [0x1119fc00756ca2af,0xd612ac326f900000,0x8ba7f000001e89f,0xf000001981fc0000,0x15d9fc0042a7aa9])
    | 16 => (limbs [0x73cabc00000e667f,0xc003d516e9f001aa,0xb980eb001a97422b,0xf00184487ab74251,0x9b012bc000008525,0x18])
    | 17 => (limbs [0x801fc00000c907f,0x4006510608f00000,0x43d6af001d7d6e2f,0xf001d7eecabc0068,0x310727c007323a69,0x15])
    | 18 => (limbs [0xcd2aec0000018a7f,0xc000002927f000ed,0x75649f0000030f1f,0xf001b9b422bc002b,0x70dc27c00684cf2a,0x1c])
    | 19 => (limbs [0x603abc005037c4bb,0xc000005c87f0019e,0xcfa6f0000020d9f,0xf001b1eecabc0000,0x2611fc005e363ca])
    | 20 => (limbs [0xc2faac0077f61a9f,0xc0054c4b09f00140,0x5ca7f001dfda3a7,0xb000000461fc0000,0x1e182be8dbe27aad,0x16])
    | 21 => (limbs [0xcd2bac0071c6669f,0xc005d9136a7d0946,0x32c4af000000d49f,0xf001808492bc005e,0xe912adc000008647,0xe])
    | 22 => (limbs [0xcd72ec0000022a7f,0xc00684cb88f000ef,0x6847f000001319f,0xf001c9eab27c0000,0x2c39fc000006e26])
    | 23 => (limbs [0xc4dbac000008047f,0xc0056b326afd0946,0x1807f001dfc0b27,0xf000908bfaf40000,0x4508abc0079ce409,0x18])
    | 24 => (limbs [0x16f1fc002c231abd,0xc00793d08af00000,0x8107f000c7846ae,0xf000000329fc0000,0x2a01fc00000d627])
    | 25 => (limbs [0xee9ffbfcda4b0dd,0xc0055c34aaf00000,0x13a7f000002b91f,0xb001d7d2a27c0000,0x2b51bc003aa63cb])
    | 26 => (limbs [0xe65abc001572a4af,0xfbfc982fed7001b4,0x67a7f000003289f,0xf000000949fc0000,0xc86daac000002827,0x11])
    | 27 => (limbs [0xcdc27c000006527f,0xc007a9d08af001df,0xfb6e9f0013e5562e,0xfeff5ae1833c0077,0x44bfabc000004e07,0x18])
    | 28 => (limbs [0x1519fc006842f6af,0xc00000bc67f00000,0x4e4e9f000001d09e,0xf000002e39fc0074,0x6d1bbac0061144aa,0xd094])
    | 29 => (limbs [0x1279fc000007c67f,0xc0072e3669f00000,0x61e7f00129cdc2b,0xf000001689fc0000,0x975abc0077421e9,0x18])
    | 30 => (limbs [0xce733c000000627f,0xc004f9660bbeff5a,0xb718bb00152196ae,0xfeff5aea633c0051,0x21c1fc007273a89])
    | 31 => (limbs [0x4a3abc000006587f,0xc004a281cb70019e,0x3ae0af000f545a27,0x3001d118327c0079,0x309be8dcc0422f])
    | _ => 0
  | 9, j =>
    match j with
    | 0 => (limbs [0xcf127c0056b136a7,0xc00756a3697001df,0x40b6af001a118323,0xf001a1012abc0068,0xae1833c005ee63ca,0xee95])
    | 1 => (limbs [0x799fc000003d07f,0xc000002207f00000,0xf1409f001c70e727,0xd0000023b1fc0077,0x701fb3c007445ecb,0xd099])
    | 2 => (limbs [0x575abf4222534ae7,0xc000004fa7f001b0,0xe622ed000002d41f,0xd0000018f9ff4240,0x1e397fbfa582fed])
    | 3 => (limbs [0x21cabc00679666af,0xc0051b6acbb001a1,0xc6949f00178c87ab,0xf000001f51fc0055,0x7d15adfcb77fd08c,0x12])
    | 4 => (limbs [0x24c2bc00000f367f,0xc000007207f001a1,0xd4989f00182908a7,0x700140c6daec0075,0xb06daec0077fa36b,0xa])
    | 5 => (limbs [0x1271fc0051b7d6b7,0xc00684a2aaf00000,0xfbb2af001039102e,0xfeff46c6db4c0077,0x10bfb3c0024c1a8a,0xeffa])
    | 6 => (limbs [0xdc33c0055c0c2af,0xc0077f6a69feffa1,0xf930b7001c702fa3,0xf000001889fc0077,0x15d1f40075d6949])
    | 7 => (limbs [0x28dbac000001ec7f,0xc003aa39cbbebfa1,0x4a36c7000001541f,0xf0018444da9fbfe8,0x771fc00000ab87])
    | 8 => (limbs [0x28a1fc005e328eae,0xfbfc0e422db00000,0xf2169f000002391b,0x70013b588abc0077,0xaa62bc00793a36b,0x18])
    | 9 => (limbs [0xd942dc006847b8ab,0x400602754bb00127,0x4647f000e2887a7,0xf00036c1826c0000,0x3af1fc000001d67])
    | 10 => (limbs [0xca9fc0077fd969f,0xc005ee474af00000,0x8067f000000fd9f,0xb000b0908ae40000,0x14d2b9f420db060c,0xd091])
    | 11 => (limbs [0x44da5c0050f39c9f,0xc000004d27f000f5,0x80beb7001e5bc9a7,0xd0019e487ab4002c,0x704dad4002c2326b,0xb])
    | 12 => (limbs [0x1dd2bc00442622b7,0xc00311342bd001a1,0x7060af000001cb9f,0xf000003369bc004a,0xc9ee27c00000bf07,0x1c])
    | 13 => (limbs [0xd1b27c003061b69f,0xc002ac21eb9001df,0x47e0af000000d61f,0xf001c691ba7c0068,0x2241fc0000099e7])
    | 14 => (limbs [0x5faa7c000007247f,0xc0050b694b7001cf,0x6ee7f000003a19f,0xf00146e6cadc0000,0xe39927fbfe84860c,0x1c])
    | 15 => (limbs [0x541fc0000001c7f,0xc00684a90af00000,0xc46ebda9940e183a,0xf001dfdefa7c002d,0x132e33c000008d87,0xd4da])
    | 16 => (limbs [0xa91bc000002707f,0xc000007287f00000,0x81a7f000a446da7,0xfeffcca8db5c0000,0x2ef1fc0000017c7])
    | 17 => (limbs [0x39b1fc0049f938b7,0xfce77fd08cf00000,0x11c7f001d1336ab,0xf0000009f9fc0000,0xfc1427c0068481ca,0x1d])
    | 18 => (limbs [0x108a7c00000cf26f,0xc00000f1e5f001dd,0x2ba7f000002c89f,0xf000000321fc0000,0xc8eeaf800684000a,0x1c])
    | 19 => (limbs [0xdc3ac00679cb88f,0xc0065c88a8fa070c,0x99a7f00093085a7,0xe001d7f08abc0000,0x468dabc002041f0b,0x18])
    | 20 => (limbs [0x8c9bb40000001a5f,0xc0019325cbdd08b0,0x521eb5eff78cc9b3,0xf000f5508a7c0051,0xe072ec000000647,0x14])
    | 21 => (limbs [0xe252bc0000004e7f,0xc0077f7b89f00178,0xc4989f00178c6daa,0xf0015aca3ab8004b,0x1631fc000006447])
    | 22 => (limbs [0xfc0077fc569f,0xc0071cbb28f00000,0x160c9f000001021f,0xf001dfc2f27c0031,0x2ae1bc000005047])
    | 23 => (limbs [0xd8327c00000e227f,0xc00124246af001df,0x4422eb001e4eb5ab,0xf000000159ffafe8,0x6c1825c0055c370a,0x2])
    | 24 => (limbs [0x1642dc0077444a9f,0xc003e2754bb000b7,0xc927f000000bd9f,0x90010b5562ec0000,0x5598adf4210f1b6e,0x14])
    | 25 => (limbs [0xf3b27c000007aa5f,0xc0054c774bb001df,0xa2aebb0018be81ae,0xf001a11dd2ec003b,0x10a3ab80077fc228,0x1a])
    | 26 => (limbs [0xa11fc0062f9faaf,0xc006a3d08af00000,0xe47f001c9c2fa3,0xb0000039617c0000,0x6894af4003aa0beb,0x13])
    | 27 => (limbs [0x8ba2f4007add08af,0xc000006427f000b0,0xfb4a9f001c68bd27,0xf001a10daabc0077,0x128db3c0000090a7,0xeffa])
    | 28 => (limbs [0x11badc0065c3269f,0xc003aa622b900125,0x21369f001455262d,0xfeffa12a633c0062,0x1529fc00000e1a7])
    | 29 => (limbs [0x84b27c0077fe7a9f,0xc0000066e7f000f8,0x4188af000f55d5a7,0x713617c1831c000d,0x9d262bc002c80609,0x12])
    | 30 => (limbs [0x1d52bc006c1558bb,0x8007560229f001a1,0x4908afefe51c2fb3,0xf000000b51fc0068,0x1324abc00000ea67,0x1a])
    | 31 => (limbs [0x8d1abc0000047e7f,0xf4251b44ae30017b,0xb6f09fd0946c6dba,0xf00140c2faec0037,0x54d2af40051b5d6a,0xb])
    | _ => 0
  | 10, j =>
    match j with
    | 0 => (limbs [0x3151fc0000007e7f,0xc000009a47f00000,0xfae88f001a122b2b,0xf001d1308abc0077,0xfc4b27c00684632a,0x9])
    | 1 => (limbs [0x39e9fc000001aa6f,0xc0071cc5e9f00000,0xfca29f001a10382b,0xf0000010b1fc0077,0x66e8abc0062fad6a,0x17])
    | 2 => (limbs [0x4272bc007969ae9f,0xc000009287700176,0x29b4af001aaaa62b,0xf001718a02bc005f,0x6e22b8c0075fca2a,0xd094])
    | 3 => (limbs [0xe5e2df423e27aacf,0xc0049d39cb700146,0x3a07f000002a81b,0xf001a1200abc0000,0x1549ffa2684694c])
    | 4 => (limbs [0xd642df011b80beee,0xc00503060bb001df,0x46e7f001aa8e3ab,0x79b4c4512bd40000,0x908aec0043075ab,0xb])
    | 5 => (limbs [0xd05a7c00306558bb,0xc001931a8af001df,0x71c7f000000359f,0xf000000ef1fc0000,0x11402bc000003887,0x1a])
    | 6 => (limbs [0x10727c0065c484af,0x40051b6a6bb001d1,0x3fa7f000b90d9af,0xb0000039017c0000,0x307faec00684558a,0xe])
    | 7 => (limbs [0x108aec00684584af,0xc004c7980b7000ab,0xe560be00025840a7,0x7000ea86daec0031,0xad88b3c0074f590b,0xeff5])
    | 8 => (limbs [0xc4b27c006da9faaf,0xc0000053e7f0007a,0x2f07f001a11faab,0xf001a101fabc0000,0xc8bfaf40076475a9,0x8])
    | 9 => (limbs [0x70127fbfe8446ecf,0xc0049f314b700191,0x77749b001e72ecab,0xf001b0622abc0072,0xfc2fa7c00000ae07,0x1d])
    | 10 => (limbs [0x2b21fc000000747f,0xc000009f67f00000,0xd967f001a1334ab,0xf0000001b9fc0000,0xfc34a5c00651634a,0x1d])
    | 11 => (limbs [0x241fc0000004c7f,0xfc9f7f6b0db00000,0x1860afeff5321833,0xb00197222a7c006c,0xdb1127f42512894e,0x1a])
    | 12 => (limbs [0x13a9fc0077fe4e9f,0xc0056b860af00000,0x646eaf000001419f,0xf000c18a3a7c004b,0xf51fc00720bc6a])
    | 13 => (limbs [0x24b9dc0075b6509f,0xc0054ca06ab00000,0x2622b700140e7f2e,0xf0018be65abc0041,0x2c21fc0000016e7])
    | 14 => (limbs [0x7c1fc00000c007f,0x4000002e67f00000,0xf2d2b700103988af,0xf001d126ca7c0017,0x11eaabc007203a69,0x1a])
    | 15 => (limbs [0x2289fc002f336abd,0xc0054ca1e9f00000,0xe0f0af001dfe81a6,0xf000001799fc0058,0xfef72bc000003967,0x1d])
    | 16 => (limbs [0x3ca9fc006840f0af,0xc0079ccf2af00000,0x981c9f0018892627,0xd001dfc0427c0042,0x5a1fc002dc314b])
    | 17 => (limbs [0x23f1fc0056b2feaf,0xc000002187f00000,0xf93097000000ed9f,0xf0019e5adabc0077,0xfd2b27c0061e860a,0x1d])
    | 18 => (limbs [0xe22bcc000000d27f,0xc0000021c7fd0946,0x20609fd08c456439,0xf001e939ea7c0062,0x10bfb3c005e328ea,0xe39a])
    | 19 => (limbs [0x3422bc0049f21eb7,0xc005501b6ab001d5,0x63269f0000001b1f,0xf000001159fc0075,0x6ce3bac0054c958a,0xd094])
    | 20 => (limbs [0x29e97c00000a727f,0xc002c22c4bd00000,0xc0c7f000002b19f,0xf000f898327c0000,0xfefca7c002f646ea,0x1d])
    | 21 => (limbs [0x22e1fc000000e87f,0xc000005b87f00000,0x4136a7000f54d2a7,0xf001a10bbabc0068,0x849ffbff74ad6c])
    | 22 => (limbs [0xcd2abc0077f3a69f,0xc0059e124af00129,0xe305f0019271127,0xf0000007d1fc0000,0x3c79fc005d92faa])
    | 23 => (limbs [0x2fb3c006846a2af,0xfbfd1b980d7effa1,0x188aaf000003271b,0xf001ea3422bc0065,0x7ca3ad800000e325,0x12])
    | 24 => (limbs [0xa5abc003aa622bd,0xc0024c3a69f001a1,0x5707f001d58dc27,0xf0019722527c0000,0x82f1a7c0077f9a89,0x1c])
    | 25 => (limbs [0x2189fc0073d89e9f,0xc000003e67b00000,0xc558bb001765262b,0xd001dd3422bc0079,0x1321fc0024c044b])
    | 26 => (limbs [0x223abc00000b367f,0xc0034a39c9f001a1,0x789c9f000000ca17,0xf000f1cdc27c0072,0x10ea2bc0077f47a9,0x1a])
    | 27 => (limbs [0xc7af4000004847f,0xc00000ca26f000b0,0xc622af001a58bfab,0xf0012624b2dc0055,0x6512adea624c46ec,0x13])
    | 28 => (limbs [0xb2e2bc0055c1b6ab,0xc00000ae86f001aa,0xf0889f001a133927,0xf001889a527c0077,0x128dbac0065c38e9,0xf51a])
    | 29 => (limbs [0xf8727c005e321ead,0xfbfd1b63cd7001d7,0xbf27fbdc894d2b9,0x70000005c9fc0000,0xc41ffbfb11590d])
    | 30 => (limbs [0x1ab27c00684612af,0xc000002867f001d1,0x6487f000003d39f,0xf001a106a2ac0000,0x79dd2ec0009b12c9,0x10])
    | 31 => (limbs [0xf69fc0000052e7f,0x40000082e7f00000,0xd707f0013696e2f,0xf00113cd2adc0000,0xc9642dc000004187,0x1c])
    | _ => 0
  | 11, j =>
    match j with
    | 0 => (limbs [0xe2fa5c003a52f4bb,0xc002ac550bb001df,0xd1369f0000036f9f,0xf001dff34a7c0073,0x3c41fc000000267])
    | 1 => (limbs [0x87adc000006d07f,0xf903e2326db00126,0x7447f001a125cab,0xbeffd12ae33c0000,0xcd82ec00503694b,0x14])
    | 2 => (limbs [0x22533c000004507f,0xc000005367feffa1,0x4c44af0000010e9f,0xd000d286a2bc0068,0x1612f4003d521e9,0x13])
    | 3 => (limbs [0xd5baec000009e07f,0xc001a526cbb00146,0x2d08cf001b568da7,0xb001e3e4fa5faff3,0x281fc0051b422b])
    | 4 => (limbs [0x9612f40067981caf,0xc000005b27f001cc,0x21a7f001c826d27,0xd001c70c9a7c0000,0x1dd2dc0077f4b49,0x13])
    | 5 => (limbs [0x2699fc000004e47f,0xc004305aabd00000,0x3326bb001261262d,0xf000000781f40035,0xc108af8000008987,0xa])
    | 6 => (limbs [0x44dabc000007547f,0x80000033e7f00184,0x1d87f000c45022f,0x7e89571a533c0000,0x45a52bc0075f930b,0x18])
    | 7 => (limbs [0xc9a7c00611498af,0xc007328a0b7001c6,0xb464d70000035a9f,0xe000000971f7bfd1,0x90d2a7c002b3498b,0x1c])
    | 8 => (limbs [0xc1823fbfd6b28ecf,0xc00000f407f00129,0xc67f000001ea9f,0x7e65a11a8bac0000,0x64a3abbbfd1b366d,0x17])
    | 9 => (limbs [0x2282dc0061139caf,0xc00679cb89f001d5,0xe63caf0015718f2b,0xfd099726d33c0064,0x1d99fc000005607])
    | 10 => (limbs [0x4bfabc0079cc22af,0xc0015725abd00176,0x465f000d44e727,0xf000000831fc0000,0xb02faec00000c047,0xa])
    | 11 => (limbs [0x1eaa3c0000005e7f,0xc007556669f001a1,0x43f6af000002511f,0xf001a10512bc0068,0x8cd2abc000004347,0x1a])
    | 12 => (limbs [0x1f01fc00000df87f,0xc00000cec7f00000,0x488acf0010c0482e,0xff27dfd2d377bfe8,0x6c4db8c000005207,0xd083])
    | 13 => (limbs [0xe62bc00498924b7,0x400503442bb001a1,0xaaa7f000bcce72f,0xff57dfeb5b3c0000,0x20d2adc0031e1a8a,0xb])
    | 14 => (limbs [0xd08abc00744e5e9f,0xfbfd1b34ad700129,0xb860eb0000029e1f,0xf001944a3abb4251,0x712633c000002907,0xd099])
    | 15 => (limbs [0x249fc00644bdcaf,0x4000006927f00000,0xf12c9f000b7108af,0xf000001d81fc0010,0xa212dc000000527,0x18])
    | 16 => (limbs [0x2519fc007568a49f,0xc0000069c7f00000,0x821eb50019e58d2b,0xf0015712627c0049,0x724fadc00000d9c7,0x1e])
    | 17 => (limbs [0xf5ca7c0077f5849f,0xc002c8558b3001df,0x64989f000002229f,0xf000001859fc0062,0xfe3ba7c000002f87,0x1d])
    | 18 => (limbs [0x8b9fc000003fe7d,0xc000006ca7f00000,0xf2969f001a10beab,0xf001a10502bc0077,0x79612f40075f1a8a,0xc])
    | 19 => (limbs [0x9a527c0031145cbd,0x7bfd1b018d700189,0x487f000b08a3af,0x90018bedbabc0000,0x941fd88aac2fef])
    | 20 => (limbs [0x58333c00756ca28f,0x40000050e7fd08c4,0x4747f0000012d1f,0xf000002219fc0000,0xc12633c0065a65aa,0xa990])
    | 21 => (limbs [0x2169fc0073da989f,0xc00732e389f00000,0xb307f0000015917,0xf00136969adc0000,0x10162bc000004e27,0x1a])
    | 22 => (limbs [0x26ba7c0037b11abb,0xc006844bcaf00153,0x2650bb000000059f,0xf000f55a527c003e,0xfe7ea7c004a781ca,0x1d])
    | 23 => (limbs [0xda1aec006222fe9f,0xc0000086e7f00146,0x8136b3eff46e6d35,0xf001dfe4fa5c0021,0x3cf1fc00679080a])
    | 24 => (limbs [0x8a3aec0065c07e9f,0xc00000ae46f000ea,0x14c9f001dd21827,0xf000930ea27c0043,0x23e9dc000005dc7])
    | 25 => (limbs [0xc492bfbfd7a018cf,0xc0073d7c49f0008d,0x7647f000001179f,0xb000001e29fc0000,0x6ecabc00509872b,0x1b])
    | 26 => (limbs [0xe4fadc000006a27f,0xc005ee980af001d7,0x1267f000001c79f,0xf001a10ec2bc0000,0x2321fc0077cd088])
    | 27 => (limbs [0xb422bc003112febd,0xc000004767f001aa,0x887f0019e7012b,0xf0000014e9fc0000,0x6512abc0000068c7,0x17])
    | 28 => (limbs [0x2db9fc004c0468bd,0xc0079befe9f00000,0x2c27f000002a11f,0xf001aef012bc0000,0x1717fbfd4c46ec])
    | 29 => (limbs [0x569ffbfc5f060d7,0xfbfd1b0d2d700000,0x1136a7000000ed1f,0xf000000639fc0037,0x2c1fc000002ae7])
    | 30 => (limbs [0x3b21fc0058746eaf,0xc00684158af00000,0x4274af0000002b1f,0xf0000004f1fc0068,0x6c1834c006517e0a,0x1b62])
    | 31 => (limbs [0x3b89fc005d92f4af,0xc005b7370af00000,0xa860d70000021a9f,0xf001c72a627fbfcd,0x2d98adc0067d6a2a,0x14])
    | _ => 0
  | 12, j =>
    match j with
    | 0 => (limbs [0x619fc00211366bb,0x4006119b4af00000,0x7ca2af000b08dc2f,0xf00194717abc007a,0x70bba7c000004727,0x1c])
    | 1 => (limbs [0x3162bc000007145f,0xc00684a24bb001a1,0x9a36af001d9793a7,0xf0019444da9c005d,0x60bfb5c007749589,0xe392])
    | 2 => (limbs [0xbf9fc00000d507f,0xc0034a3a29f00000,0xc13697000a013e27,0x7001cf4e727c0027,0x458cabc005152feb,0x19])
    | 3 => (limbs [0x1a29ec000001327f,0xc0000090e7f00000,0x8694b700129d172b,0x7000000dc9fc0049,0x1087ab4000000d47,0x1a])
    | 4 => (limbs [0x599a7c005e3314af,0xc000000f46f001cf,0xfa249f0014fdeaa7,0xf000000cb9fc0077,0x3751ff3cd4c694c])
    | 5 => (limbs [0x199abc0000041c7f,0xc007203149f00157,0x47eabb000001b31f,0xf001dd0bfa7c0068,0x2ff1fc00000c3e7])
    | 6 => (limbs [0xaecabc006842e8af,0xc004c0206b7001cc,0x4687d001261d52d,0xf00188a6027c0000,0x1d09fc007740609])
    | 7 => (limbs [0xe182bc000008f67f,0xc005e344aaf00155,0xa2e8bb000001169f,0xfd099702133c003a,0x72e27c004da5d6a,0x1b])
    | 8 => (limbs [0x9562ec000003507f,0xc0054c88aaf00103,0xf584bd000000d29f,0xf000000659fc0062,0xfe1827c0073d3a09,0x1d])
    | 9 => (limbs [0x4e72dc000001bc7f,0xc003f244abb00145,0x36e7f000000521f,0xf000000679fc0000,0x7f422bc0030639c9,0x1b])
    | 10 => (limbs [0x11bb3c0079af269f,0xc000007847fd0997,0x4de7f000003021f,0xf000001759fc0000,0x552627c0063b622a,0xf])
    | 11 => (limbs [0xd1ba7c00602ad6af,0xc003e26a2bb001c9,0xca36d7000001d69f,0xf001c3aa627fbfd4,0x919fc0056b46ea])
    | 12 => (limbs [0x80faf8006b5d08af,0xc0056b46caf00073,0x1c07f000003b71f,0xf0000024f9dc0000,0x3921ff4265c44ac])
    | 13 => (limbs [0xaae2bc000009967f,0xc006cdd829f00189,0xc507fe7b56912b3,0xd001260a3ad80000,0xff8e27c002d939cb,0x1d])
    | 14 => (limbs [0xe8db5c000000407f,0xc00000ef85ff39df,0x7d27f001dfd0727,0x3000bad72abc0000,0x599fc0049f1b6b])
    | 15 => (limbs [0xc4da7fbfd6ba36c7,0xfbff5fa36d7001c9,0x9267f0017b82fab,0xf000ea8bbaec0000,0x3c4b274002f65e29,0x4])
    | 16 => (limbs [0xa53abc0040e5d6af,0xf4251b498eb00180,0x393eb7eff039ab36,0xf0000000b9fc005e,0x74c9adfbfe8481cc,0x12])
    | 17 => (limbs [0xd99a7c000006185f,0xc0073d3269f001c7,0xe607f00146c9d2d,0xbbc6844c9bac0000,0x2819ef423e2326e])
    | 18 => (limbs [0x10727c007569809f,0x47f001ce,0xec47f00051c87af,0xf000002141fc0000,0x1c59fc000002947])
    | 19 => (limbs [0xbbfa7c000009067f,0xc00679888af001e6,0xfd08af00036c0626,0xf000001fd9fc006a,0xc6ae2bc00000cb46,0x1d])
    | 20 => (limbs [0xd79fc000005cc7f,0xc000007a87f00000,0xa5b8b90000013e17,0xf000000c59fc003b,0xad2623c006846aca,0x15])
    | 21 => (limbs [0xe1ca5c0065c13697,0xc00564860af001df,0x2a12bb001a122a2b,0x70000010a1fc0060,0xff9ff5dd4c860e])
    | 22 => (limbs [0x2c21bc000000947f,0xc0077f6f69f00000,0x94477001dd3a227,0x7001dfeffa7c0000,0x1001fc000008847])
    | 23 => (limbs [0x28d1fc003061d69f,0xc00503980bb00000,0x1326f9001766182b,0xf000003859fd6121,0x101f2bc00771ad4a,0x1a])
    | 24 => (limbs [0x66d2bc000000a27f,0xc004da660bb0019e,0xf8149f0015ac87ab,0xf001dff4223c0077,0xec9fc006c1c449])
    | 25 => (limbs [0xdb8a3d88adc590f5,0xc0056ba36af001df,0xd5c7f0015320327,0xf000003319fc0000,0x30d9fc0077fc5c9])
    | 26 => (limbs [0xe5ca7c0000034e5f,0x74265ca36cf001df,0x446eaf0010392c2f,0xd001cca8aadc0056,0xa5f12ec007444d0b,0x19])
    | 27 => (limbs [0x4a3adc000000a87f,0xc003f246ebb00145,0x410eaf00155d1bab,0xf000001bc1fc0068,0x55a539c0077f8129,0xd094])
    | 28 => (limbs [0x317a7e0731160cdd,0xc005e381caf001dd,0x75b89d00140c4dac,0xf001dfcc8a7c0072,0x69f12bc0077fad6a,0x1a])
    | 29 => (limbs [0xc52bc00756e649f,0x40000080a7f001a1,0x6307f00043c1fab,0xf001d779927c0000,0xffafa7c00000c766,0x1d])
    | 30 => (limbs [0xef1abc004942f4b7,0xc002b7326bb001d7,0xf3949f000001f71f,0xf001c2c87a740077,0x29d52ec007444b09,0x11])
    | 31 => (limbs [0x12e2bc002eb2feaf,0x400000e345f001a1,0x8447f21e17c1833,0xf000001139fc0000,0x6dab35c000003847,0xeff4])
    | _ => 0
  | 13, j =>
    match j with
    | 0 => (limbs [0x5f127c00000e387f,0xc000002807f001bf,0xf7c29feffa10a3b3,0xf001844a3ab80077,0x2269fc000002987])
    | 1 => (limbs [0xcbfbb40077fae48f,0xc0000029a7f622ba,0x4cc7f00176487ab,0xf00127ce72dc0000,0x3421bc00684ce48])
    | 2 => (limbs [0xeb5abc00401694bb,0xc004c012c9f001ae,0xa980d70019e58f2b,0xf000003779ffbfcd,0xac1fc0077f5d69])
    | 3 => (limbs [0xe87a7c000001767f,0xc000003b07f001df,0x5187f000000851f,0xf0019442fabc0000,0xfc4127c00000f4a7,0x1d])
    | 4 => (limbs [0x512adc00000df27f,0xc00147136b600143,0xe847f000000049f,0xf000003179fc0000,0xd31fc000004707])
    | 5 => (limbs [0x1231fc00000d027f,0xc000006207f00000,0xf7b09f000002881f,0xfeff46d08b6c0077,0x9b1ec00684498a])
    | 6 => (limbs [0x16e2de6d4c094ee7,0xc0033e422bb00130,0x4e7a9f00146e602d,0xf000003651fc0074,0x65e2dc0000097a7,0x1b])
    | 7 => (limbs [0x3919fc0079cab8af,0xc000df198b700000,0x3787f000001e81f,0x7001369562ec0000,0xf6ad27c0078f93eb,0x1c])
    | 8 => (limbs [0xdd8a7c000001107f,0xc004ac622be001df,0xb664cf0017ba252b,0xf001dff3b2bfbfd6,0xaa23adc007200be9,0x1a])
    | 9 => (limbs [0x1a8a7c006226809f,0xc0079a4989f001c8,0xfc449f0016744b27,0xf00140e562ec0062,0x11642dc0062fa06a,0x1a])
    | 10 => (limbs [0x1eaa7c0031110ebd,0xc005eb34aaf001a1,0xc9809f001c71f127,0xf001e72f1abc0065,0xd06da7c0075646e9,0x1d])
    | 11 => (limbs [0x588abc00696bb2af,0x4000006467f0019e,0x498eaf000f89612f,0xf001a12cf2bc0068,0xad992bc00000c687,0x15])
    | 12 => (limbs [0xec3a7c000007047f,0xf4265c0becf001df,0xe574bd00122c9d2d,0xf0015318327c0031,0x39e97c007a8cb89])
    | 13 => (limbs [0xb422bc00679a2aaf,0xc0034a6129f001a9,0xc9b4af000002049f,0xf0019730123c0055,0xcd12ec0000033c7,0x14])
    | 14 => (limbs [0x2e01bc003d543c9f,0x4000001ee7f00000,0x29c7f000b70bfaf,0xf000002661fc0000,0xc42fa3c0073dc049,0x1b])
    | 15 => (limbs [0x2689fc0052f980af,0xc001ce1a8af00000,0x76e7b000002b81b,0xbd0946c2fbac0000,0x70a3abc003ba63cb,0x15])
    | 16 => (limbs [0xa1e27c000008167f,0xc006445b8bd00188,0x9326af001cc9dd2e,0xf001dfee327c0067,0x991fc006845fca])
    | 17 => (limbs [0x3f1dc0075f558bb,0xc00749558bb00000,0xb81cd7001b981fa7,0xb000000489ffbfd1,0xcaf1abc003ba326b,0x1c])
    | 18 => (limbs [0xc6da7c004987c4b7,0xc005ee666af001c0,0x9ac7f001ac32e27,0xfeff46d88b5c0000,0x33c9fc00000f427])
    | 19 => (limbs [0x1823c0075f41c9f,0xc0035163cbb00157,0xa7e7f0000002b9f,0xf0012e52627c0000,0x974227c0000051c7,0x1a])
    | 20 => (limbs [0xe72dc006519b4af,0xc000007927f00126,0x47aa9f001b0728ab,0xf000003421fc0074,0x21e9fc0072ea369])
    | 21 => (limbs [0xf31fc006c146eaf,0xc0014707eae00000,0x239c9f001dfe86a7,0xf001b0665abc0073,0x442fabc000009827,0x18])
    | 22 => (limbs [0x1c21fc000003307f,0xca389b060d600000,0xc21ebd000003691f,0xf000000c79fc002d,0xc21dc0024c39c9])
    | 23 => 0xdf9fc000001ea7f
    | _ => 0
  | _, _ => 0
private def states6 (i : Nat) : Nat :=
  (states6Blocks (i / 256) (i / 8 % 32) >>> (42 * (i % 8))) &&& 0x3ffffffffff
private def jumps6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x3401800a,0x802c])
    | 1 => (limbs [0xc00500d000803a,0x3016c008])
    | 2 => (limbs [0x9017c058008,0x34802000c])
    | 3 => (limbs [0x9100000a0000030,0x27401c])
    | 4 => (limbs [0x200102d401801e,0x30028004])
    | 5 => (limbs [0xd70618000008002,0x10118000])
    | 6 => (limbs [0x800500800bc018,0x7a80e0000])
    | 7 => (limbs [0x88003000800001a,0x500b0004])
    | 8 => (limbs [0x7c00000a009c03c,0x8])
    | 9 => (limbs [0x2000400f8008002,0x400e0028])
    | 10 => (limbs [0x1000700c02b6004,0x400482ba])
    | 11 => (limbs [0x1e030007800017f,0x306cc000])
    | 12 => (limbs [0x9c00c0028000000,0x24081438e])
    | 13 => (limbs [0x5800c006,0x18005849a])
    | 14 => (limbs [0x100000040030008,0x240004])
    | 15 => (limbs [0x40152896c000040,0xf0080556])
    | 16 => (limbs [0x600e00e801c010,0x70080010])
    | 17 => (limbs [0x90030018000,0x90000004])
    | 18 => (limbs [0x1e16e805802007a,0x30048070])
    | 19 => (limbs [0x2fd0760bbc000000,0x1818168084])
    | 20 => (limbs [0x1a197801801831f,0xb0108004])
    | 21 => (limbs [0x21a28028138004,0xc])
    | 22 => (limbs [0x34f00b0080024024,0x10038000])
    | 23 => (limbs [0x4000004004c000,0x70040004])
    | 24 => (limbs [0x1b8805006c018,0x320008044])
    | 25 => (limbs [0xa00d0e3400000a,0x560fb4020])
    | 26 => (limbs [0x3a00000100c0016,0xe0008010])
    | 27 => (limbs [0x9004800400a,0x6107c000])
    | 28 => (limbs [0x8000003800443f,0xa002005c])
    | 29 => (limbs [0x2013005800449b,0x41134495e])
    | 30 => (limbs [0x1200b0010000000,0x3a00089e2])
    | 31 => (limbs [0x1601201009ea008,0x28124])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x2e2d18038a2e000,0x200018104])
    | 1 => (limbs [0xfe33382d800004e,0x111aa4080])
    | 2 => (limbs [0xa00400480a8000,0xd1aec008])
    | 3 => (limbs [0x3001000a0068008,0x10004802c])
    | 4 => (limbs [0x7e00f0010d82012,0xd1b14d86])
    | 5 => (limbs [0x180071b741a4006,0x10038058])
    | 6 => (limbs [0x200e001001000e,0x20000dee])
    | 7 => (limbs [0xe01800480e072b,0x7001007c])
    | 8 => (limbs [0x2a0870000e86000,0x40008028])
    | 9 => (limbs [0x740010128e9a02a,0xa0000008])
    | 10 => (limbs [0xc024002000003a,0x120ef6])
    | 11 => (limbs [0x10030024006,0x1e0c010])
    | 12 => (limbs [0x79f00a00d00c8026,0x25219c008])
    | 13 => (limbs [0x3a00100d8024016,0x3003802c])
    | 14 => (limbs [0x9200d00c0028000,0x500f0014])
    | 15 => (limbs [0x1c0060018000008,0x158000])
    | 16 => (limbs [0x5e01621dc1e0002,0x44680110fa])
    | 17 => (limbs [0x1000b001811c010,0x8600981d8])
    | 18 => (limbs [0x7e0360088050000,0x3015116a])
    | 19 => (limbs [0x200223cc128056,0x32484038])
    | 20 => (limbs [0xc4d7806004c02c,0x7003000c])
    | 21 => (limbs [0x70040000012,0x2600c8000])
    | 22 => (limbs [0x7e00100c803c086,0x560000010])
    | 23 => (limbs [0x300040320000000,0x90230050])
    | 24 => (limbs [0x9c90040010000036,0x7290401c])
    | 25 => (limbs [0x5800300e01a8006,0x40048038])
    | 26 => (limbs [0x198094000,0x55a8048000])
    | 27 => (limbs [0x5a0002b8418802e,0x3d00e0128])
    | 28 => (limbs [0x8e01a0028098000,0x2a0068000])
    | 29 => (limbs [0xe01f0000000b71,0x72dcc000])
    | 30 => (limbs [0x2e0002e7c11805a,0x2b0018000])
    | 31 => (limbs [0xbcb05100f8124000,0x130000000])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x34003000001c108,0xa52fa57a6])
    | 1 => (limbs [0x60aa00a0348000,0xb0038048])
    | 2 => (limbs [0x100140010000018,0x5007004c])
    | 3 => (limbs [0xc2b00c0021822002,0x22810c])
    | 4 => (limbs [0xc9701f0000010090,0x2d326c010])
    | 5 => (limbs [0x198008,0xab33b4004])
    | 6 => (limbs [0xc6dab655abe00e,0xa0069bb2])
    | 7 => (limbs [0x2003027801017e,0x637ec00c])
    | 8 => (limbs [0x240000018000004,0x1c0068180])
    | 9 => (limbs [0x5801a0018024000,0x460058000])
    | 10 => (limbs [0xe0300001800d8026,0x17103480f0])
    | 11 => (limbs [0x12a00438e4064e37,0x72c8059ca2])
    | 12 => (limbs [0xc0080000008028,0x10b39a4000])
    | 13 => (limbs [0xa0340010014004,0x1639e40b4])
    | 14 => (limbs [0x4202900800c0024,0x40099cfe])
    | 15 => (limbs [0xb029000800c,0x43aac004])
    | 16 => (limbs [0x17800700000c8008,0x30011dca])
    | 17 => (limbs [0xfb977d80881e4eeb,0x50078000])
    | 18 => (limbs [0xf3f1404004c,0x4054015c])
    | 19 => (limbs [0xfdb0d700b83bc00c,0x380008004])
    | 20 => (limbs [0x6410c17102d,0x5017817c])
    | 21 => (limbs [0x3200101c002c01a,0x170002096])
    | 22 => (limbs [0x6a86ac294008006,0x188000])
    | 23 => (limbs [0x3a0050700009103,0x520022216])
    | 24 => (limbs [0x1ee02c002229f123,0x100048004])
    | 25 => (limbs [0xc00d002c00a,0x1602c8000])
    | 26 => (limbs [0x9400000700b8014,0x622c2])
    | 27 => (limbs [0x60030080054000,0x14000c])
    | 28 => (limbs [0x16d055013802c000,0x40020001])
    | 29 => (limbs [0xe28e780e811c002,0x8fa8040000])
    | 30 => (limbs [0x8013484c044012,0xba00900b4])
    | 31 => (limbs [0x2005003019c000,0xc002242e])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x361130000000110,0x165000a44a])
    | 1 => (limbs [0x1406c013a48a09a,0x9400d8000])
    | 2 => (limbs [0x5903d000006c,0xe003000c])
    | 3 => (limbs [0x30065003252a01e,0x6002c003c])
    | 4 => (limbs [0x32301300225f6050,0x9a0ccb4075])
    | 5 => (limbs [0x489adcd64018016,0x4ecc200])
    | 6 => (limbs [0x3bb0460000014046,0x6000001d])
    | 7 => (limbs [0x600300e0064020,0xee024803c])
    | 8 => (limbs [0x80020018040000,0xb30000000])
    | 9 => (limbs [0x1e9ec82680300a4,0xb036802c])
    | 10 => (limbs [0x9a00b8286,0x4fa402c])
    | 11 => (limbs [0x3800d52641c01b6,0x2003817c])
    | 12 => (limbs [0xe200000c00002ca,0x3d0000000])
    | 13 => (limbs [0x4ada54800036002c,0x2800d800d])
    | 14 => (limbs [0xc00c009001425c,0x1d546c610])
    | 15 => (limbs [0x58e01803f00c000a,0x8548c2e4])
    | 16 => (limbs [0x186025009823401c,0xa9480e81c4])
    | 17 => (limbs [0x49000800d52b,0x900481a8])
    | 18 => (limbs [0x38048006,0x154dc0b8])
    | 19 => (limbs [0x2000551c080000,0x4f080001c])
    | 20 => (limbs [0x184004000002001c,0x2601d8044])
    | 21 => (limbs [0x3e05d018825c268,0x29001801c])
    | 22 => (limbs [0x20111002827c182,0x400e02c4])
    | 23 => (limbs [0x80120032ba6010,0xaf881f8044])
    | 24 => (limbs [0x1a1b406000d0000,0x102d001c])
    | 25 => (limbs [0xd002560d,0xbf0020170])
    | 26 => (limbs [0x6a1b48800ac72158,0x90001])
    | 27 => (limbs [0xc00000b00081da,0x3803181e0])
    | 28 => (limbs [0x17002ad4e006,0x335ac4060])
    | 29 => (limbs [0x465b84254004,0x10872e0e])
    | 30 => (limbs [0xb8b9e8170018044,0xdd00c8010])
    | 31 => (limbs [0xebed802af87791,0xb30000014])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x803110009807c002,0x2003800d])
    | 1 => (limbs [0x8112c1006037c00a,0x1d058030d])
    | 2 => (limbs [0x82101200202a0034,0xc3c8170005])
    | 3 => (limbs [0x1806c04a80041ec,0x500c0084])
    | 4 => (limbs [0x7202f621c060028,0x36264138])
    | 5 => (limbs [0x20050feb1da0de,0x1d905f0000])
    | 6 => (limbs [0xc8880985bc008,0x10200180])
    | 7 => (limbs [0xc00500200e1915,0x28647c050])
    | 8 => (limbs [0x1d612201db28a084,0xccde524008])
    | 9 => (limbs [0x38e000004336a0b8,0x20b0188024])
    | 10 => (limbs [0x177050028c2d2,0x1200a3372])
    | 11 => (limbs [0x39600800000059bd,0x42014002c])
    | 12 => (limbs [0x67c73b2070,0xe501000ac])
    | 13 => (limbs [0x308d8001a6d,0x16b4c014])
    | 14 => (limbs [0xae0400070008006,0x400235aa])
    | 15 => (limbs [0x20d8c80a3602002,0xd9fa028288])
    | 16 => (limbs [0x9a0ed01936ae076,0x40030000])
    | 17 => (limbs [0x1ae000007000000a,0x620000a98])
    | 18 => 0x40028060002
    | _ => 0
  | _, _ => 0
private def jumps6 (i : Nat) : Nat :=
  (jumps6Blocks (i / 256) (i / 8 % 32) >>> (13 * (i % 8))) &&& 0x1fff
private def states7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xf4224c578007987f,0xf860c797f0c0c9af,0x7fbfe8457c4a860b,0x98129d5fc9cd2a])
    | 1 => (limbs [0xe6d24c5fd1b980bf,0xf000628ffe8f012f,0xff0131e5f8008be7,0x9b50c17f30188a])
    | 2 => (limbs [0xf991a55ff7f3269f,0xf37026d6f368182f,0xff08a1157ec1060b,0x8f4ffdfd99a])
    | 3 => (limbs [0xce71a35f97f28ebf,0xf8607397f8bc2faf,0xfd9985f57800e387,0xe658097f8bcc9a])
    | 4 => (limbs [0xe81c305fe8481cbf,0xfd82d297fdd21827,0xfe183e25fc30666b,0x40cff53199a])
    | 5 => (limbs [0xc0044a3ff324a8bf,0xfc0546d7e000d09f,0xbfce6025f85f0b6b,0x9808957fbc82fa])
    | 6 => (limbs [0xf4205f5ffabefebf,0xf000030be9301827,0xf760a115fd1b366b,0x2fe0c17fd11262])
    | 7 => (limbs [0xfbf85f5f947252bf,0x763c51d7ef70e72f,0xfd888304fefa136b,0xefe51d7f80a1ca])
    | 8 => (limbs [0xf4209b539b8344bf,0xfc92c457e8dc4daf,0xffaf80f5fa11136b,0xa36845760002a9])
    | 9 => (limbs [0x46d8cb5de2f1b6bb,0xfa9836d7f12887af,0xfdb885f57f3246eb,0xefe9313ec4508a])
    | 10 => (limbs [0xce71475f8001687f,0xfa360c17ef886daf,0xff9905f5fbe2694b,0xa373016ec782fa])
    | 11 => (limbs [0xe603e25fa2523abf,0xfa36d297fcca272f,0xffbfb115f80031e7,0xc5f8897fce108a])
    | 12 => (limbs [0xcbf9475f44a44abf,0xfa070c177dfe8dad,0xfc000a73fe2f39cb,0xf38d297e000bd1])
    | 13 => (limbs [0xc007713fb1e28ebe,0xff35dfd7f927012f,0xffbfc4a4f80010e7,0x1694ff8bd88a])
    | 14 => (limbs [0xf9905f579470bebf,0xfc5ed297f46e072f,0xff991935f8002ae7,0xc4d5317fdffa22])
    | 15 => (limbs [0xc878f85ecda0e0bf,0xf0009c4ff1282fab,0x7cdc17f5fe842feb,0x1520ff038182])
    | 16 => (limbs [0xf8710f5f8006d07f,0xf001764dfb06182b,0xee2540e5fecb980b,0x81c8457a36c6ca])
    | 17 => (limbs [0xb42211578005ec7f,0xf3266357fe70a3af,0xff6085f57fa8d08a,0xb4cfe001f81])
    | 18 => (limbs [0xe6010f5fa25422bf,0xfd835317f12911af,0xf7901935f97f2dab,0x51cfcd2887a])
    | 19 => (limbs [0xd0210f5ed9e136b7,0xfbfe7397eccd1baf,0xffbf89b5ff7fe649,0xd085fd5e0006d9])
    | 20 => (limbs [0xddd1a55d8db0609b,0xf2fe5e97f1dc6daf,0xfe601935ff7f3709,0xed3d7d7faeea62])
    | 21 => (limbs [0xc0067937bc4666bf,0xff27dfd7fa101823,0x7fafbe25f8009167,0x66636d7fdfd99a])
    | 22 => (limbs [0xc001133fb1e136b7,0xf46e8857f128bfaf,0xffafcc05f947280b,0xd0871d5e002ae1])
    | 23 => (limbs [0xc006843f8004467f,0xfefe7397f302072f,0xfc878304e8008a47,0x8d417d5e8dca3a])
    | 24 => (limbs [0xd8f0db5ff7fc5ebf,0xf89451d7e8dc8b2f,0xff993e25f90f060b,0x81cc797ed28e72])
    | 25 => (limbs [0xc6d8305de2fc04af,0xfc055315fdfc1827,0xdc6d8c65ff4439cb,0x28e26d6f1284da])
    | 26 => (limbs [0xc4d8964ff5d666bf,0xf63c64d7fb0588af,0xfd9989b5ff9c980b,0xf3826d6e8dcc9a])
    | 27 => (limbs [0xc002ac3fac2326bf,0xea986e17fd1317af,0xde8d9b85f947280b,0x622b217fb044da])
    | 28 => (limbs [0xcfd8db5de8488abf,0xb1362597f3025caf,0xfd262355fe841b6a,0x86051d7f80a252])
    | 29 => (limbs [0xc000d43fc4a0bebf,0xf39c64d7e0033c9f,0xffafe845f800e5e7,0xa9146d7fd111ba])
    | 30 => (limbs [0xce709b5f80098e7f,0xf0006e0ff31d08af,0xff4244557b11326b,0xc04ccd7fe7188a])
    | 31 => (limbs [0xf424305fa4c44abf,0xfe88f897ec78c52f,0xff179475fc30498b,0xbacfe002279])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xda509b5ff446a6bf,0xf00043cfe36c612f,0xbe9fcc05fb4a39c9,0x6948957fa12602])
    | 1 => (limbs [0x588a375f800bf27f,0xfeffa111e43c85af,0x7fce6845fe8407ea,0xc5f5317e6e0182])
    | 2 => (limbs [0xfafa375fb1121ebd,0x7a9826d6e43c7c2f,0xffbfb4a4fcc034ab,0xc5e1117f5302fa])
    | 3 => (limbs [0x760b1e5ff9cebebf,0xf001530fe84487af,0xfc000001fedaa36b,0xc045fd7eccc70a])
    | 4 => (limbs [0xfce10f5eec1894bf,0xf9801e17e000319f,0xfda505f57cda0beb,0x4e217d5fe4f992])
    | 5 => (limbs [0xea62115fa11370bf,0xf0012e8fe001d51f,0xff422255feb6c5eb,0x44a26d7e17c182])
    | 6 => (limbs [0xc6d89b5b8009fa7f,0xfe89b057f3511baf,0xbd4009b5bf9c498b,0xa7f46d7e002ae1])
    | 7 => (limbs [0xc004983bf9c00cbf,0xd001678ffdfca3a7,0xdb1789b5be8421eb,0xebf5917e51c4da])
    | 8 => (limbs [0xc004c03fb1e1cebf,0xfeff8093fe70bfaf,0xfc003d52ff44422b,0xa985fd7fd7e6d2])
    | 9 => (limbs [0xc002dc3f8006107f,0xfd08ccd7e001ee1f,0x7f178305ff440bea,0x86026d6e43c182])
    | 10 => (limbs [0xd260db5da4c21ebf,0xff386e17fcc8e727,0xfc007a83fe2f9b4b,0xc0443d7b3686da])
    | 11 => (limbs [0xd340305fc0e7d6bf,0xe000018ff368d72f,0xfcc98db5ff1428eb,0x970fe0018d1])
    | 12 => (limbs [0xddd1a55f89b124bf,0xf001038fe0019f1f,0xfcbf89b5fc4a622b,0xa1accd7f03912a])
    | 13 => (limbs [0xcbf9775fb4a422bf,0xda3651d7d46d88af,0xfc006bb3fd4c21eb,0xa9851d7c002561])
    | 14 => (limbs [0xcd298a5ff051b6bf,0xd81cf8977d7ce9af,0xff4231157cc021eb,0x28e26d7c9304da])
    | 15 => (limbs [0xc6d85f57cda9aebf,0xf98026d6fe72a62b,0xfc001093f8001d67,0xa910397f368d2a])
    | 16 => (limbs [0xc004843f80041c7f,0xfeff5ad3fe70182f,0xfe073335f80006e7,0x9b11297fa132e2])
    | 17 => (limbs [0xc0016d3fe02136b7,0xfea9d117e0006c9f,0x7c007a53fc30694b,0xf39a115fdfd2c2])
    | 18 => (limbs [0xc0004a3fe849b4bf,0xd000bacdf8082faf,0xfc006513fac2326b,0xe889317f301942])
    | 19 => (limbs [0xe253335ff4421ebd,0xf21e26d6ec4575af,0xfce705f5ff7f1b6b,0x600897e000659])
    | 20 => (limbs [0xd8f10f5e80036a7f,0xf4985f57fa11212f,0xbea634a4f80046e7,0xa36c797f0c02fa])
    | 21 => (limbs [0xfbfd6b57ec11b6bb,0xff47e717ed2887af,0xffbfa375ff9c34ab,0x21e26d7e844a3a])
    | 22 => (limbs [0xd8f0304f9e20beaf,0xfd0864d5e17c2eaf,0xfc003ff3fa4c46eb,0xebf1297fe73a22])
    | 23 => (limbs [0xf012255fa250609f,0xfebf0397e000e99f,0xfc8790b5f80007e7,0xefe17d3fdfe182])
    | 24 => (limbs [0xf0105f57ec12febf,0xf44a6957e000129f,0xfc000c23f8db136b,0x600893fd7fa22])
    | 25 => (limbs [0xfcb4da5fd1b34abf,0xf40843d7f5328daf,0xfd8890f5ff5fd82b,0x46e6957eda0182])
    | 26 => (limbs [0xe5e1ce5f9470609e,0xb42226d6fb06182d,0xbf4210f57a371b6b,0xd828dd5f8be182])
    | 27 => (limbs [0xfce25c5fcda980bf,0xfe65a117fa106dae,0xf7cb77f4fb1160c9,0x5a68957f46c87a])
    | 28 => (limbs [0xea640e5f80099e7f,0xf81c36d770384dad,0xffaf9b85ff7f0bea,0xc5e6957ed298d2])
    | 29 => (limbs [0xf422115fe8428eae,0xfc053697e002f19f,0xfea62355fe8463ca,0x81c43d7bda7992])
    | 30 => (limbs [0xeec97f57a4c0beaf,0xf42282d7f8bf1127,0xff421475f602094b,0x34a17d7e003179])
    | 31 => (limbs [0xd8889b5bec128ebe,0xfeff0c13f8b1262f,0x7d4f1475fcc028eb,0x1c0fe000181])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xfa24da5f8007d67f,0xfd55a115f53031af,0xfc1802c4fa4c060b,0x9b48956fdfd8f2])
    | 1 => (limbs [0xfaf90f5ec0e622bd,0xfc057e17e001a89f,0xbc6d89b59800d827,0xa3626d6fa12072])
    | 2 => (limbs [0xc1801f4fa11060bf,0xfa3743d7f9458f2f,0xfc005033dcc094eb,0xe655317fdfcc9a])
    | 3 => (limbs [0xea61b55fd4c34abf,0xf66617d7e0002c1f,0xed088304fb4a31eb,0x908ff1286da])
    | 4 => (limbs [0xf4209b5be02622bf,0xfeffd113fdff422f,0xee6d1b85f89b11ab,0xc050c17e6946da])
    | 5 => (limbs [0xd1ba0b5fcc063cbf,0xf37036d7636c612e,0xfe071a55fb4a060b,0xbb25fd7e000291])
    | 6 => (limbs [0xf012115fcc0422bf,0xf0008d4fe001b89b,0xf90890f5f9470609,0xebe7397f300a3a])
    | 7 => (limbs [0xc004093f9a5344bf,0xd44a8857fdfcdc2f,0xbc879035f9b821eb,0xc047397fa126d2])
    | 8 => (limbs [0xdf13335ff9c28ebf,0xfe1c43d7ba111baf,0xfc180254ff9c0609,0x44a0c17f46d12a])
    | 9 => (limbs [0xd8f2095fa9e28ebe,0xe42236d773006dae,0xfcd28db5f9a528eb,0xc0443d7ecccc6a])
    | 10 => (limbs [0x6071b85f9ce060bf,0xf1b617d7e51c87af,0xf82f83047f442feb,0xebfa115e51c87a])
    | 11 => (limbs [0xdcb1475f0002687f,0xfebe43d7fb07012b,0xfe8dc4a5f8006f67,0xd095315e000d19])
    | 12 => (limbs [0xcbf90f5f800bf07f,0xf8948457fa101faf,0xffaf8305f80087c7,0x4226957fb07422])
    | 13 => (limbs [0xc003b13f947060be,0xfd8346d7e6e0daaf,0xf7bff325f9ce370b,0x924fe43c4da])
    | 14 => (limbs [0xc003d53fb3339cbf,0xf001878fec791baf,0xfc004303f8000ba7,0x3260c13f12887a])
    | 15 => (limbs [0xd8897f5f51b63cb7,0xf85ac457f8091baf,0xefbf89b4fec146eb,0x1c50fe36c2fa])
    | 16 => (limbs [0xefcd4c5fd1b28ebf,0xf000110ff128e72f,0xfe8d8304fa3744ab,0x28e4d17c003d19])
    | 17 => (limbs [0xe251475f611422bf,0xf001114fe002b21f,0xbe4210f5ff5f694b,0x9b532d7fd7c2fa])
    | 18 => (limbs [0xe183115fd1b498bf,0xf00017cff1298f2f,0xfe600304ff7181cb,0x7c40c17f46c87a])
    | 19 => (limbs [0xc007413f89b12c97,0xf001e58fe003cd1f,0xfd8897f5ff9c63cb,0xf273017e000a69])
    | 20 => (limbs [0xc0017f3ffa5c5ebf,0xfd8226d7e64ca3af,0xefaf9a55fd1b136b,0x6225fd7ac45562])
    | 21 => (limbs [0xce70304fc4a634bf,0xfd086e15fc9cd2af,0xdc0010f3e8003667,0xb4a36d7e0024f9])
    | 22 => (limbs [0xda505f5fe2f1b6bf,0xff388457e001089f,0xfcc99745f8002807,0xebf8097e000709])
    | 23 => (limbs [0xc001a53ff3239cbf,0xfe8851d7c36c6a2e,0xffd2f9c5f9e20beb,0x3705e97f46c34a])
    | 24 => (limbs [0xda524c5fc4a7c4bf,0xf52836d7e894dc2f,0xfe67c305fa112e8b,0x49843d7a8dcbfa])
    | 25 => (limbs [0xfa224c4fc8421ebd,0xf0015acdfb6b60af,0xf5261b85f800a1a7,0x7c48817e43c81a])
    | 26 => (limbs [0xfd475f5fd4c0609f,0x7f390397e6e087af,0xfe073115f89b0609,0x37051d7c7ec6da])
    | 27 => (limbs [0xf4210f5f947252be,0xf9b426d7e64c2fab,0xbc004cb3fe2f0bea,0x7b0d297fa128da])
    | 28 => (limbs [0xea63115f8006b67f,0xf6948397e6944dad,0xfc003c13fcc0498b,0xf3946d7fe7087a])
    | 29 => (limbs [0xea624c4f80053c7f,0xf00071cfe844bfaf,0x7d2605f5ff9c894b,0x28e43d7e0039e9])
    | 30 => (limbs [0xdf124c5fb4a1bebf,0xf0017b8fe17c2c2f,0xffcb77f5ff32136b,0x8606957ec7887a])
    | 31 => (limbs [0xc006cb3ff44666bf,0xdf387597e0007c1f,0xfcc985f5f8005b87,0x39c52d7f8bc4da])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xd089475f6d3c5ebf,0x7000758fe003131f,0xfcdc1935fc982feb,0xee90c17ed28bfa])
    | 1 => (limbs [0xc002323f8004127f,0xf4987397e0018f1f,0xfc003ba3f800e405,0x1e70fe001fd9])
    | 2 => (limbs [0xd8f3115f800a7e7f,0xf000704ffb07012f,0xdc005033fbe20609,0x62217d7e894d2a])
    | 3 => (limbs [0xcbf8304ff7f980bf,0xfa98c797ec78dc2f,0xffbfd4c5f9a521eb,0xc0451d7d12a172])
    | 4 => (limbs [0xe6ca4c5fa4c28ebe,0xfa365fd7fb04a3af,0xfc006843783003eb,0xe6436d7ecccd2a])
    | 5 => (limbs [0xf17b335fb1e634bf,0xf5ec6e17ed286daf,0xfe180db5d800e4e5,0x15acff0b6072])
    | 6 => (limbs [0xf17b1e5f90f060bd,0xf001004ffdffafa7,0xbc4d8875ba4c39c9,0xe8843d7e17c182])
    | 7 => (limbs [0xc000e73f8002527f,0xf0005dcfebbd1baf,0xfea642e5ff7f1b69,0xd828957f5311ba])
    | 8 => (limbs [0xfce35b5ff443a2bf,0xf001e4cfe0028d9f,0x3fd479c5f800c047,0x490ffa132e2])
    | 9 => (limbs [0xf011b85f6021b6bb,0xfd826957e000ee9f,0xfdd517f5ff5f136b,0x72c51d7fdc7afa])
    | 10 => (limbs [0xe2f8305ff5f4acbf,0xf34a5fd7efc18f2f,0xfcd290f5e9ce1b6b,0x1af8ffccb17a])
    | 11 => (limbs [0xf423e257c0e2febf,0xf0600a13ef882faf,0xf8001473f89b0bea,0x9b50397f300d2a])
    | 12 => (limbs [0xc000693f800e7a7f,0xf28e4d17fa10e3af,0xdfcd77f4fbe2136b,0x69451d7c0004d9])
    | 13 => (limbs [0xe072115fb4a662bf,0xf000810ff80a072f,0xfc003113fbe2326b,0xa9851d7e001d69])
    | 14 => (limbs [0xfbf9a55ff9c136bf,0xfa990c17f3691baf,0xdc001fb3fe8444aa,0xb8c51d7fdfe252])
    | 15 => (limbs [0xf011475f800c927f,0xf81c43d7fdfdf12f,0xfcbf90f5e80085c7,0x62251d7d369a52])
    | 16 => (limbs [0xc0065137cf9980bf,0xf0008b8ffe72a62f,0x5d888eb5fd4c980b,0x81c51d7fdfe8da])
    | 17 => (limbs [0xd8f2115fb1128ebf,0x70010b4ff8bdf12f,0xfa8da325f97f136b,0xc04f897f038a3a])
    | 18 => (limbs [0xfa251b5f9471b6bf,0xf28e43d78c446daf,0xfcc99625fa11412b,0x9b40c13e694c9a])
    | 19 => (limbs [0xc000962fe84a36bf,0x5762c797e001401f,0xffa244f5f90f136b,0x63c5fd7fb05a3a])
    | 20 => (limbs [0xc6d8305f800b6e7f,0xfeff8bd3ef88dc2f,0x7f994305fcc02feb,0x9806e17fc80c9a])
    | 21 => (limbs [0xd889b85ff4444abf,0xf66664d7f61c182f,0xff4210f56c4a46eb,0x6f626d6fd13992])
    | 22 => (limbs [0xf28b1e57800b0e7f,0xf000ab0f7d11a52f,0x54c21eb])
    | _ => 0
  | _, _ => 0
private def states7 (i : Nat) : Nat :=
  (states7Blocks (i / 256) (i / 8 % 32) >>> (31 * (i % 8))) &&& 0x7fffffff
private def jumps7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x88060040000000c,0x4018])
    | 1 => (limbs [0x728020500202c0cd,0x30])
    | 2 => (limbs [0x101600808802101,0x14000])
    | 3 => (limbs [0x413300c01094800,0x20010])
    | 4 => (limbs [0x19500c0f002004,0xa8])
    | 5 => (limbs [0x2407c038008d0800,0x80020])
    | 6 => (limbs [0x700a000008e5892,0x64000])
    | 7 => (limbs [0x380040280f80023f,0x88904])
    | 8 => (limbs [0x80040241012b804,0x4c2128])
    | 9 => (limbs [0x3f00a00007006018,0x4e2088])
    | 10 => (limbs [0x100a02c050020a6,0xa0278])
    | 11 => (limbs [0x800450e0013f802,0x18adc])
    | 12 => (limbs [0x60080101e05c,0x90028])
    | 13 => (limbs [0x39004028031aeb41,0x6be080])
    | 14 => (limbs [0xd01203c060001b0,0x5c2c0])
    | 15 => (limbs [0xbd82400006004020,0x1d1])
    | 16 => (limbs [0x33020044e7c0e00e,0x480f8])
    | 17 => (limbs [0x174291fd03de4ba9,0x24678])
    | 18 => (limbs [0x1f07c8a62e01a022,0x840e8])
    | 19 => (limbs [0x108d201a3082c,0x60010])
    | 20 => (limbs [0x458081791fc07080,0xa4062])
    | 21 => (limbs [0x3810a5b804a66800,0x9b60a0])
    | 22 => (limbs [0x4e500c19000000,0x90418])
    | 23 => (limbs [0x7b8080d830804000,0xd404a])
    | 24 => (limbs [0x1000a6a05028000,0xa96010])
    | 25 => (limbs [0x801a07c0683800e,0x43e0])
    | 26 => (limbs [0x1100801803800002,0x559c])
    | 27 => (limbs [0x960080800080f000,0x104000])
    | 28 => (limbs [0xc046050010c808a,0xc8])
    | 29 => (limbs [0x3e0217740310e,0xbca2c0])
    | 30 => (limbs [0x2500619c08800152,0x1804])
    | 31 => (limbs [0x6090000100d1c6,0x44010])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x18210c6a1e312836,0x10000])
    | 1 => (limbs [0xdc06c53815004,0x50000])
    | 2 => (limbs [0x33000c9e26803030,0x80d0])
    | 3 => (limbs [0x400ccce1b8e1653,0x26c048])
    | 4 => (limbs [0x4980a0000db4180e,0x150003])
    | 5 => (limbs [0x7b16e1a00e000338,0x679afc])
    | 6 => (limbs [0xd20ac00db940100a,0x6cc008])
    | 7 => 0x767e0ebf37eee7
    | _ => 0
  | _, _ => 0
private def jumps7 (i : Nat) : Nat :=
  (jumps7Blocks (i / 256) (i / 8 % 32) >>> (11 * (i % 8))) &&& 0x7ff
private def states8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xfa367f8607fc047f,0x7d6227fc5e7fd827,0x34a7f21e])
    | 1 => (limbs [0xe1367763c7f0be7f,0x5fd086ff387f28e7,0x2fe7f060])
    | 2 => (limbs [0xfd087f28e7f9807f,0x7f21e7f3707fa987,0x4227f46e])
    | 3 => (limbs [0xf0003f81c7f8947f,0x1b67])
    | _ => 0
  | _, _ => 0
private def states8 (i : Nat) : Nat :=
  (states8Blocks (i / 256) (i / 8 % 32) >>> (20 * (i % 8))) &&& 0xfffff
private def jumps8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x513111b0418080
    | 1 => 0x1a8c
    | _ => 0
  | _, _ => 0
private def jumps8 (i : Nat) : Nat :=
  (jumps8Blocks (i / 256) (i / 8 % 32) >>> (7 * (i % 8))) &&& 0x7f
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
  | 3 => 52
  | 4 => 320
  | 5 => 2155
  | 6 => 3514
  | 7 => 949
  | 8 => 28
  | 9 => 1
  | _ => 0
private def buckets : Nat → Nat
  | 3 => 18
  | 4 => 107
  | 5 => 719
  | 6 => 1172
  | 7 => 317
  | 8 => 10
  | 9 => 1
  | _ => 1

private def essPairs : List (Nat × Nat) := [(2, 3), (1, 3), (1, 5), (1, 9), (10, 26), (6, 38)]

private def pairs : List (Nat × Nat) := [(60, 9), (33, 3), (50, 26), (42, 14), (22, 38), (33, 49), (28, 30), (17, 21), (34, 35), (33, 41), (10, 26), (17, 49), (6, 14), (50, 54), (22, 23), (36, 38), (56, 58), (6, 38), (10, 3), (17, 9), (33, 37), (17, 19), (50, 49), (22, 26), (44, 45), (60, 38), (42, 58), (10, 14), (17, 5), (60, 26), (50, 58), (4, 5), (42, 38), (24, 25), (12, 14), (17, 25), (60, 5), (6, 3), (42, 26), (33, 5), (17, 3), (22, 54), (33, 35), (33, 9), (42, 9), (50, 38), (22, 14), (18, 3), (48, 49), (42, 46), (42, 43), (22, 30), (28, 26), (50, 19), (22, 5), (1, 9), (44, 38), (1, 3), (2, 3), (52, 38), (52, 49), (60, 61), (1, 5), (28, 13), (60, 49), (0, 3), (0, 5), (1, 11), (1, 13), (60, 14), (2, 19), (1, 21), (1, 25), (1, 35), (2, 35), (1, 37), (33, 38), (34, 38), (1, 41), (44, 46), (1, 49), (50, 51), (36, 5), (6, 7), (1, 19), (17, 26), (18, 26), (56, 26), (10, 35), (50, 35)]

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

private def symmetry : List (Nat × Nat) := [(67555025218437360, 4), (4294901760, 16)]

private def canonical (ws : List Nat) : List Nat :=
  let ys := ws.map (applyMoves symmetry)
  if hState ys < hState ws then ys else ws

private theorem canonical_run {s ws} (h : RunD dom_63 goal s ws) :
    RunD dom_63 goal s (canonical ws) := by
  by_cases hc : hState (ws.map (applyMoves symmetry)) < hState ws
  · have hh := applyMoves_runD symmetry (by decide +kernel) (by decide +kernel) (by decide +kernel) h
    simpa only [canonical, if_pos hc] using hh
  · simpa only [canonical, if_neg hc] using h
private def firstRows : List Nat := pairs.map Prod.fst
private def secondRows : List Nat := pairs.map Prod.snd
private def coverMask : Nat := maskP pairs.length

private def decorate (w : Nat) : Nat × Nat × Nat :=
  (w, projBit firstRows w, projBit secondRows w)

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
          (fun zs => unresolved s (zs.map Prod.fst))) = true := hb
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
private theorem check_3_0 : span (checkState 3) 52 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_0 : span (checkState 4) 64 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_64 : span (checkState 4) 64 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_128 : span (checkState 4) 64 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_192 : span (checkState 4) 64 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_256 : span (checkState 4) 64 256 = true := by decide +kernel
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
private theorem check_5_1408 : span (checkState 5) 64 1408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1472 : span (checkState 5) 64 1472 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1536 : span (checkState 5) 64 1536 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1600 : span (checkState 5) 64 1600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1664 : span (checkState 5) 64 1664 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1728 : span (checkState 5) 64 1728 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1792 : span (checkState 5) 64 1792 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1856 : span (checkState 5) 64 1856 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1920 : span (checkState 5) 64 1920 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_1984 : span (checkState 5) 64 1984 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_2048 : span (checkState 5) 64 2048 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_2112 : span (checkState 5) 43 2112 = true := by decide +kernel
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
private theorem check_6_2304 : span (checkState 6) 64 2304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2368 : span (checkState 6) 64 2368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2432 : span (checkState 6) 64 2432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2496 : span (checkState 6) 64 2496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2560 : span (checkState 6) 64 2560 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2624 : span (checkState 6) 64 2624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2688 : span (checkState 6) 64 2688 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2752 : span (checkState 6) 64 2752 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2816 : span (checkState 6) 64 2816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2880 : span (checkState 6) 64 2880 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_2944 : span (checkState 6) 64 2944 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_3008 : span (checkState 6) 64 3008 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_3072 : span (checkState 6) 64 3072 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_3136 : span (checkState 6) 64 3136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_3200 : span (checkState 6) 64 3200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_3264 : span (checkState 6) 64 3264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_3328 : span (checkState 6) 64 3328 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_3392 : span (checkState 6) 64 3392 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_3456 : span (checkState 6) 58 3456 = true := by decide +kernel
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
private theorem check_7_576 : span (checkState 7) 64 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_640 : span (checkState 7) 64 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_704 : span (checkState 7) 64 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_768 : span (checkState 7) 64 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_832 : span (checkState 7) 64 832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_896 : span (checkState 7) 53 896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_0 : span (checkState 8) 28 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_9_0 : span (checkState 9) 1 0 = true := by decide +kernel
private theorem band_3 (i : Nat) (hi : i < N 3) : checkState 3 i = true :=
  (fun i hlo hhi => span_ok check_3_0 i hlo hhi) i (Nat.zero_le _) hi
private theorem block_4_0_0 : ∀ i, 0 ≤ i → i < 128 → checkState 4 i = true :=
  range_split (mid := 64) (fun i hlo hhi => span_ok check_4_0 i hlo hhi) (fun i hlo hhi => span_ok check_4_64 i hlo hhi)
private theorem block_4_0_1 : ∀ i, 128 ≤ i → i < 256 → checkState 4 i = true :=
  range_split (mid := 192) (fun i hlo hhi => span_ok check_4_128 i hlo hhi) (fun i hlo hhi => span_ok check_4_192 i hlo hhi)
private theorem block_4_1_0 : ∀ i, 0 ≤ i → i < 256 → checkState 4 i = true :=
  range_split (mid := 128) block_4_0_0 block_4_0_1
private theorem block_4_2_0 : ∀ i, 0 ≤ i → i < 320 → checkState 4 i = true :=
  range_split (mid := 256) block_4_1_0 (fun i hlo hhi => span_ok check_4_256 i hlo hhi)
private theorem band_4 (i : Nat) (hi : i < N 4) : checkState 4 i = true :=
  block_4_2_0 i (Nat.zero_le _) hi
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
private theorem block_5_0_11 : ∀ i, 1408 ≤ i → i < 1536 → checkState 5 i = true :=
  range_split (mid := 1472) (fun i hlo hhi => span_ok check_5_1408 i hlo hhi) (fun i hlo hhi => span_ok check_5_1472 i hlo hhi)
private theorem block_5_0_12 : ∀ i, 1536 ≤ i → i < 1664 → checkState 5 i = true :=
  range_split (mid := 1600) (fun i hlo hhi => span_ok check_5_1536 i hlo hhi) (fun i hlo hhi => span_ok check_5_1600 i hlo hhi)
private theorem block_5_0_13 : ∀ i, 1664 ≤ i → i < 1792 → checkState 5 i = true :=
  range_split (mid := 1728) (fun i hlo hhi => span_ok check_5_1664 i hlo hhi) (fun i hlo hhi => span_ok check_5_1728 i hlo hhi)
private theorem block_5_0_14 : ∀ i, 1792 ≤ i → i < 1920 → checkState 5 i = true :=
  range_split (mid := 1856) (fun i hlo hhi => span_ok check_5_1792 i hlo hhi) (fun i hlo hhi => span_ok check_5_1856 i hlo hhi)
private theorem block_5_0_15 : ∀ i, 1920 ≤ i → i < 2048 → checkState 5 i = true :=
  range_split (mid := 1984) (fun i hlo hhi => span_ok check_5_1920 i hlo hhi) (fun i hlo hhi => span_ok check_5_1984 i hlo hhi)
private theorem block_5_0_16 : ∀ i, 2048 ≤ i → i < 2155 → checkState 5 i = true :=
  range_split (mid := 2112) (fun i hlo hhi => span_ok check_5_2048 i hlo hhi) (fun i hlo hhi => span_ok check_5_2112 i hlo hhi)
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
private theorem block_5_1_5 : ∀ i, 1280 ≤ i → i < 1536 → checkState 5 i = true :=
  range_split (mid := 1408) block_5_0_10 block_5_0_11
private theorem block_5_1_6 : ∀ i, 1536 ≤ i → i < 1792 → checkState 5 i = true :=
  range_split (mid := 1664) block_5_0_12 block_5_0_13
private theorem block_5_1_7 : ∀ i, 1792 ≤ i → i < 2048 → checkState 5 i = true :=
  range_split (mid := 1920) block_5_0_14 block_5_0_15
private theorem block_5_2_0 : ∀ i, 0 ≤ i → i < 512 → checkState 5 i = true :=
  range_split (mid := 256) block_5_1_0 block_5_1_1
private theorem block_5_2_1 : ∀ i, 512 ≤ i → i < 1024 → checkState 5 i = true :=
  range_split (mid := 768) block_5_1_2 block_5_1_3
private theorem block_5_2_2 : ∀ i, 1024 ≤ i → i < 1536 → checkState 5 i = true :=
  range_split (mid := 1280) block_5_1_4 block_5_1_5
private theorem block_5_2_3 : ∀ i, 1536 ≤ i → i < 2048 → checkState 5 i = true :=
  range_split (mid := 1792) block_5_1_6 block_5_1_7
private theorem block_5_3_0 : ∀ i, 0 ≤ i → i < 1024 → checkState 5 i = true :=
  range_split (mid := 512) block_5_2_0 block_5_2_1
private theorem block_5_3_1 : ∀ i, 1024 ≤ i → i < 2048 → checkState 5 i = true :=
  range_split (mid := 1536) block_5_2_2 block_5_2_3
private theorem block_5_4_0 : ∀ i, 0 ≤ i → i < 2048 → checkState 5 i = true :=
  range_split (mid := 1024) block_5_3_0 block_5_3_1
private theorem block_5_5_0 : ∀ i, 0 ≤ i → i < 2155 → checkState 5 i = true :=
  range_split (mid := 2048) block_5_4_0 block_5_0_16
private theorem band_5 (i : Nat) (hi : i < N 5) : checkState 5 i = true :=
  block_5_5_0 i (Nat.zero_le _) hi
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
private theorem block_6_0_18 : ∀ i, 2304 ≤ i → i < 2432 → checkState 6 i = true :=
  range_split (mid := 2368) (fun i hlo hhi => span_ok check_6_2304 i hlo hhi) (fun i hlo hhi => span_ok check_6_2368 i hlo hhi)
private theorem block_6_0_19 : ∀ i, 2432 ≤ i → i < 2560 → checkState 6 i = true :=
  range_split (mid := 2496) (fun i hlo hhi => span_ok check_6_2432 i hlo hhi) (fun i hlo hhi => span_ok check_6_2496 i hlo hhi)
private theorem block_6_0_20 : ∀ i, 2560 ≤ i → i < 2688 → checkState 6 i = true :=
  range_split (mid := 2624) (fun i hlo hhi => span_ok check_6_2560 i hlo hhi) (fun i hlo hhi => span_ok check_6_2624 i hlo hhi)
private theorem block_6_0_21 : ∀ i, 2688 ≤ i → i < 2816 → checkState 6 i = true :=
  range_split (mid := 2752) (fun i hlo hhi => span_ok check_6_2688 i hlo hhi) (fun i hlo hhi => span_ok check_6_2752 i hlo hhi)
private theorem block_6_0_22 : ∀ i, 2816 ≤ i → i < 2944 → checkState 6 i = true :=
  range_split (mid := 2880) (fun i hlo hhi => span_ok check_6_2816 i hlo hhi) (fun i hlo hhi => span_ok check_6_2880 i hlo hhi)
private theorem block_6_0_23 : ∀ i, 2944 ≤ i → i < 3072 → checkState 6 i = true :=
  range_split (mid := 3008) (fun i hlo hhi => span_ok check_6_2944 i hlo hhi) (fun i hlo hhi => span_ok check_6_3008 i hlo hhi)
private theorem block_6_0_24 : ∀ i, 3072 ≤ i → i < 3200 → checkState 6 i = true :=
  range_split (mid := 3136) (fun i hlo hhi => span_ok check_6_3072 i hlo hhi) (fun i hlo hhi => span_ok check_6_3136 i hlo hhi)
private theorem block_6_0_25 : ∀ i, 3200 ≤ i → i < 3328 → checkState 6 i = true :=
  range_split (mid := 3264) (fun i hlo hhi => span_ok check_6_3200 i hlo hhi) (fun i hlo hhi => span_ok check_6_3264 i hlo hhi)
private theorem block_6_0_26 : ∀ i, 3328 ≤ i → i < 3456 → checkState 6 i = true :=
  range_split (mid := 3392) (fun i hlo hhi => span_ok check_6_3328 i hlo hhi) (fun i hlo hhi => span_ok check_6_3392 i hlo hhi)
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
private theorem block_6_1_9 : ∀ i, 2304 ≤ i → i < 2560 → checkState 6 i = true :=
  range_split (mid := 2432) block_6_0_18 block_6_0_19
private theorem block_6_1_10 : ∀ i, 2560 ≤ i → i < 2816 → checkState 6 i = true :=
  range_split (mid := 2688) block_6_0_20 block_6_0_21
private theorem block_6_1_11 : ∀ i, 2816 ≤ i → i < 3072 → checkState 6 i = true :=
  range_split (mid := 2944) block_6_0_22 block_6_0_23
private theorem block_6_1_12 : ∀ i, 3072 ≤ i → i < 3328 → checkState 6 i = true :=
  range_split (mid := 3200) block_6_0_24 block_6_0_25
private theorem block_6_1_13 : ∀ i, 3328 ≤ i → i < 3514 → checkState 6 i = true :=
  range_split (mid := 3456) block_6_0_26 (fun i hlo hhi => span_ok check_6_3456 i hlo hhi)
private theorem block_6_2_0 : ∀ i, 0 ≤ i → i < 512 → checkState 6 i = true :=
  range_split (mid := 256) block_6_1_0 block_6_1_1
private theorem block_6_2_1 : ∀ i, 512 ≤ i → i < 1024 → checkState 6 i = true :=
  range_split (mid := 768) block_6_1_2 block_6_1_3
private theorem block_6_2_2 : ∀ i, 1024 ≤ i → i < 1536 → checkState 6 i = true :=
  range_split (mid := 1280) block_6_1_4 block_6_1_5
private theorem block_6_2_3 : ∀ i, 1536 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1792) block_6_1_6 block_6_1_7
private theorem block_6_2_4 : ∀ i, 2048 ≤ i → i < 2560 → checkState 6 i = true :=
  range_split (mid := 2304) block_6_1_8 block_6_1_9
private theorem block_6_2_5 : ∀ i, 2560 ≤ i → i < 3072 → checkState 6 i = true :=
  range_split (mid := 2816) block_6_1_10 block_6_1_11
private theorem block_6_2_6 : ∀ i, 3072 ≤ i → i < 3514 → checkState 6 i = true :=
  range_split (mid := 3328) block_6_1_12 block_6_1_13
private theorem block_6_3_0 : ∀ i, 0 ≤ i → i < 1024 → checkState 6 i = true :=
  range_split (mid := 512) block_6_2_0 block_6_2_1
private theorem block_6_3_1 : ∀ i, 1024 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1536) block_6_2_2 block_6_2_3
private theorem block_6_3_2 : ∀ i, 2048 ≤ i → i < 3072 → checkState 6 i = true :=
  range_split (mid := 2560) block_6_2_4 block_6_2_5
private theorem block_6_4_0 : ∀ i, 0 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1024) block_6_3_0 block_6_3_1
private theorem block_6_4_1 : ∀ i, 2048 ≤ i → i < 3514 → checkState 6 i = true :=
  range_split (mid := 3072) block_6_3_2 block_6_2_6
private theorem block_6_5_0 : ∀ i, 0 ≤ i → i < 3514 → checkState 6 i = true :=
  range_split (mid := 2048) block_6_4_0 block_6_4_1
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
private theorem block_7_0_4 : ∀ i, 512 ≤ i → i < 640 → checkState 7 i = true :=
  range_split (mid := 576) (fun i hlo hhi => span_ok check_7_512 i hlo hhi) (fun i hlo hhi => span_ok check_7_576 i hlo hhi)
private theorem block_7_0_5 : ∀ i, 640 ≤ i → i < 768 → checkState 7 i = true :=
  range_split (mid := 704) (fun i hlo hhi => span_ok check_7_640 i hlo hhi) (fun i hlo hhi => span_ok check_7_704 i hlo hhi)
private theorem block_7_0_6 : ∀ i, 768 ≤ i → i < 896 → checkState 7 i = true :=
  range_split (mid := 832) (fun i hlo hhi => span_ok check_7_768 i hlo hhi) (fun i hlo hhi => span_ok check_7_832 i hlo hhi)
private theorem block_7_1_0 : ∀ i, 0 ≤ i → i < 256 → checkState 7 i = true :=
  range_split (mid := 128) block_7_0_0 block_7_0_1
private theorem block_7_1_1 : ∀ i, 256 ≤ i → i < 512 → checkState 7 i = true :=
  range_split (mid := 384) block_7_0_2 block_7_0_3
private theorem block_7_1_2 : ∀ i, 512 ≤ i → i < 768 → checkState 7 i = true :=
  range_split (mid := 640) block_7_0_4 block_7_0_5
private theorem block_7_1_3 : ∀ i, 768 ≤ i → i < 949 → checkState 7 i = true :=
  range_split (mid := 896) block_7_0_6 (fun i hlo hhi => span_ok check_7_896 i hlo hhi)
private theorem block_7_2_0 : ∀ i, 0 ≤ i → i < 512 → checkState 7 i = true :=
  range_split (mid := 256) block_7_1_0 block_7_1_1
private theorem block_7_2_1 : ∀ i, 512 ≤ i → i < 949 → checkState 7 i = true :=
  range_split (mid := 768) block_7_1_2 block_7_1_3
private theorem block_7_3_0 : ∀ i, 0 ≤ i → i < 949 → checkState 7 i = true :=
  range_split (mid := 512) block_7_2_0 block_7_2_1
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
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [10, 14]⟩], 15⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_77359__k10_aux

theorem PEqualNP.Outside.V_meta_77359__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17215830811734502056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17215830811734502056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77359__k10_aux.upper, PEqualNP.Outside.V_meta_77359__k10_aux.lower⟩

