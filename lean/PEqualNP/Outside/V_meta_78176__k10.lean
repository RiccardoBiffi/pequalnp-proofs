import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78176__k10_aux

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

def ambStep (directed : Bool) (i c w : Nat) : Nat :=
  if c = 0 then 0 else if w.testBit i then c &&& w else if directed then c else c ^^^ (c &&& w)

def ambRows (D T : Nat) (directed : Bool) (i : Nat) (ws : List Nat) : Nat :=
  ws.foldl (ambStep directed i) (D ^^^ (T &&& D))

def ambCheck (D T : Nat) (rows : List Nat) (s : Nat) (ws : List Nat) : Bool :=
  rows.all fun i =>
    !(T &&& D).testBit i || ambRows D T (ws.length == s + 1) i ws == 0

lemma ambStep_test (directed : Bool) (i j c w : Nat) :
    (ambStep directed i c w).testBit j = true → c.testBit j = true ∧
      (if directed then w.testBit i ≤ w.testBit j else w.testBit i = w.testBit j) := by
  by_cases hc0 : c = 0
  · simp [ambStep, hc0]
  · cases directed <;> cases hi : w.testBit i <;> cases hj : w.testBit j <;>
      cases hc : c.testBit j <;> simp [ambStep, hc0, hi, hj, hc, Nat.testBit_and, Nat.testBit_xor]

lemma ambFold_test (directed : Bool) (i j : Nat) (ws : List Nat) (c : Nat) :
    (ws.foldl (ambStep directed i) c).testBit j = true → c.testBit j = true ∧
      ∀ w ∈ ws, (if directed then w.testBit i ≤ w.testBit j else w.testBit i = w.testBit j) := by
  induction ws generalizing c with
  | nil => simp
  | cons w ws ih =>
    intro h
    have htail := ih (ambStep directed i c w) h
    have hmain := ambStep_test directed i j c w htail.1
    refine ⟨hmain.1, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hmain.2, htail.2⟩

lemma ambCheck_ok {D T s : Nat} (hD : D &&& mask256 = D) (rows : List Nat) {ws : List Nat}
    (h : RunD D (T &&& D) s ws) : ambCheck D T rows s ws = true := by
  apply List.all_eq_true.2
  intro i _
  by_cases hi : (T &&& D).testBit i = true
  · simp only [hi, Bool.not_true, Bool.false_or]
    apply beq_iff_eq.2
    by_contra hc
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hc
    have hh := ambFold_test _ i j ws _ hj
    have hiD : D.testBit i = true := by
      have hbits : T.testBit i = true ∧ D.testBit i = true := by
        simpa only [Nat.testBit_and, Bool.and_eq_true] using hi
      exact hbits.2
    have hjD : D.testBit j = true := by
      cases hjD : D.testBit j
      · simp [Nat.testBit_xor, Nat.testBit_and, hjD] at hh
      · rfl
    have hjT : (T &&& D).testBit j = false := by
      cases hjT : (T &&& D).testBit j
      · rfl
      · simp [Nat.testBit_xor, hjD, hjT] at hh
    by_cases he : ws.length = s + 1
    · have hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j := by
        simpa [he] using hh.2
      have hle := runD_bits_le h he i j hiD hjD hw
      rw [hi, hjT] at hle
      exact (by decide : ¬true ≤ false) hle
    · have hw : ∀ w ∈ ws, w.testBit i = w.testBit j := by
        simpa [beq_iff_eq, he] using hh.2
      have hEq := runD_bits hD h i j hiD hjD hw
      simp [hi, hjT] at hEq
  · cases hc : (T &&& D).testBit i <;> simp_all

private def rejectState (d y : Nat) (rows : Nat → List Nat) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (idx : Nat → List Nat → Nat) (cut : Nat → Nat → List Nat → Bool)
    (s i : Nat) (zs : List Nat) : Bool :=
  if s = 0 then !(zs == [y]) else
  let ps := rows (2 * s + if zs.length = s + 1 then 1 else 0)
  !(ambCheck d y (ps.take 3) s zs) || cut s i zs || found S N idx s zs ||
    !(ambCheck d y (ps.drop 3) s zs)

private def verifyState (d y : Nat) (rows : Nat → List Nat) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (idx : Nat → List Nat → Nat) (cut : Nat → Nat → List Nat → Bool)
    (s i : Nat) : Bool :=
  match s with
  | 0 => !(S 0 i == [y])
  | k + 1 =>
    let ws := S (k + 1) i
    !(nextD d (k + 2 - ws.length) ws (fun zs => !(rejectState d y rows S N idx cut k i zs)))

private theorem verifyState_sound {d y : Nat} (hd : d &&& mask256 = d) (hy : y &&& d = y)
    {rows S N idx cut cap}
    (cut_no : ∀ s i zs, cut s i zs = true → ¬ RunD d y s zs)
    (checked : ∀ s ≤ cap, ∀ i < N s, verifyState d y rows S N idx cut s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD d y s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi h
    have hb := checked s hs i hi
    cases s with
    | zero => simp [verifyState, zero_done h rfl] at hb
    | succ s =>
      have hfun (zs : List Nat) (hz : RunD d y s zs) :
          Bool.not (rejectState d y rows S N idx cut s i zs) = true := by
        by_cases h0 : s = 0
        · subst s
          simp [rejectState, zero_done hz rfl]
        · have ha (ps : List Nat) : ambCheck d y ps s zs = true :=
            ambCheck_ok hd ps (by rwa [hy])
          have he : cut s i zs = false := by
            cases hc : cut s i zs with
            | false => rfl
            | true => exact (cut_no s i zs hc hz).elim
          have hf : found S N idx s zs = false := by
            cases he : found S N idx s zs with
            | false => rfl
            | true =>
              simp only [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at he
              exact absurd (Run.perm he.2 hz) (ih s (by omega) (by omega) _ he.1)
          simp [rejectState, h0, ha, he, hf]
      have hh := nextD_complete h s rfl _ (List.Perm.refl _) _ hfun
      simp only [verifyState, hh, Bool.not_true, Bool.false_eq_true] at hb

private theorem subrootsFull {d y s : Nat} {roots ws : List Nat} (hd : d &&& mask256 = d)
    (hy : y &&& d = y) (essPairs : List (Nat × Nat))
    (hf : (roots.sublists.filter fun zs => zs != roots).all (fun zs => !(unorientedCov essPairs zs)) = true)
    (hpc : essPairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(y &&& d).testBit p.1 && (y &&& d).testBit p.2) = true)
    (hsub : ws.Sublist roots) (h : RunD d y s ws) : ws = roots := by
  by_contra! hn
  have hm : ws ∈ roots.sublists.filter (fun zs => zs != roots) :=
    List.mem_filter.2 ⟨List.mem_sublists.2 hsub, bne_iff_ne.2 hn⟩
  have hs := List.all_eq_true.1 hf ws hm
  have ht := unorientedCov_ok hd essPairs hpc (by rwa [hy])
  simp [ht] at hs

private def dom_63 : Nat := 18446744073709551615
private def limbs : List Nat → Nat := List.foldr (fun w a => w + (a <<< 64)) 0
private def hWord (w : Nat) : Nat :=
  let x := ((w ^^^ (w >>> 30)) * 13787848793156543929) &&& dom_63
  let y := ((x ^^^ (x >>> 27)) * 10723151780598845931) &&& dom_63
  y ^^^ (y >>> 31)
private def hState (ws : List Nat) : Nat :=
  (ws.foldl (fun a w => a + hWord w) 0) &&& dom_63

private def target : Nat := 18374403540093173416
private def dB : Nat := 3689348814741910323
private def dD : Nat := 71777214294589695
private def rootsB : List Nat := [2459565876494606882, 3472328296227680304, 3674993371882992384, 3689292520605548544, 3689348813882916864]
private def rootsD : List Nat := [47851476196393130, 57421771435671756, 67555025218437360, 71776119077928960, 71777214277877760]
private def transpose : List (Nat × Nat) := [(57421771435671756, 6), (264913582878960, 12)]

namespace Cofactor
private def goal : Nat := 3617008573183308320
private def dom : Nat := 3689348814741910323
private def roots : List Nat := [2459565876494606882, 3472328296227680304, 3674993371882992384, 3689292520605548544, 3689348813882916864]
private def essPairs : List (Nat × Nat) := [(4, 5), (1, 5), (1, 9), (1, 17), (1, 33)]
private def trueRows : Nat → List Nat
  | 3 => [5, 9, 12]
  | 5 => [17, 52, 5, 33, 9, 12]
  | 6 => [17, 52, 5]
  | 7 => [17, 52, 12, 5, 33, 9, 28, 44]
  | 8 => [52, 17, 12, 33, 5, 9]
  | 9 => [52, 17, 12, 33, 5, 9, 28, 44, 57, 21, 37]
  | 10 => [52, 17, 12, 33, 9, 5, 28, 44, 57, 21, 37]
  | 11 => [52, 9, 12, 17, 33, 5, 28, 44]
  | 12 => [52, 17, 12, 33, 9, 5, 28, 44]
  | _ => []
private def wordWidth : Nat := 9
private def wordMask : Nat := 511
private def wireAtBlocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x3333,0x330033,0x3030303,0x11111111,0x22222222,0x30303030,0x33003300,0x33330000])
    | 1 => (limbs [0x33333333,0x3300000033,0x30300000303,0x111100001111,0x222200002222,0x303000003030,0x330000003300,0x330033003300])
    | 2 => (limbs [0x333300000000,0x333300003333,0x333333333333,0x3000300030003,0x11001100110011,0x22002200220022,0x30003000300030,0x33000000330000])
    | 3 => (limbs [0x33000033330000,0x33003300000000,0x33003300330033,0x33003333333333,0x33333300000000,0x33333300333333,0x101010101010101,0x202020202020202])
    | 4 => (limbs [0x222022202220222,0x300030003000300,0x303000003030000,0x303030300000000,0x303030303030303,0x303030333333333,0x303333303033333,0x333000003330000])
    | 5 => (limbs [0x333033300000000,0x333033303330333,0x1010101010101010,0x1010101030303030,0x1010303010103030,0x1030103010301030,0x1100110011001100,0x1100110033003300])
    | 6 => (limbs [0x1100330011003300,0x1111000011110000,0x1111000033330000,0x1111111100000000,0x1111111111111111,0x1111111133333333,0x1111333300000000,0x1111333311113333])
    | 7 => (limbs [0x1133000011330000,0x1133113300000000,0x1133113311331133,0x1300130013001300,0x1313000013130000,0x1313131300000000,0x1313131313131313,0x2000200020002000])
    | 8 => (limbs [0x2020000020200000,0x2020202000000000,0x2020202020202020,0x2200000022000000,0x2200220000000000,0x2200220022002200,0x2220222022202220,0x2222000000000000])
    | 9 => (limbs [0x2222000022220000,0x2222202022222020,0x2222220022222200,0x2222222200000000,0x2222222220202020,0x2222222222002200,0x2222222222220000,0x2222222233333333])
    | 10 => (limbs [0x2222333322223333,0x2233000022330000,0x2233223300000000,0x2233223322332233,0x2323232323232323,0x3000000030000000,0x3000300000000000,0x3000300030003000])
    | 11 => (limbs [0x3000300033003300,0x3000330030003300,0x3020302030203020,0x3030000000000000,0x3030000030300000,0x3030000033330000,0x3030202030302020,0x3030300030303000])
    | 12 => (limbs [0x3030302030303020,0x3030303000000000,0x3030303020202020,0x3030303030003000,0x3030303030203020,0x3030303030300000,0x3030303033333333,0x3030333300000000])
    | 13 => (limbs [0x3030333330303333,0x3033000030330000,0x3033303300000000,0x3033303330333033,0x3131313131313131,0x3200320032003200,0x3222222232222222,0x3222322222222222])
    | 14 => (limbs [0x3222322232223222,0x3230303032303030,0x3230323030303030,0x3230323032303230,0x3232000022220000,0x3232000032320000,0x3232222200000000,0x3232222222222222])
    | 15 => (limbs [0x3232222232322222,0x3232303030303030,0x3232303032323030,0x3232320032323200,0x3232323032323230,0x3232323200000000,0x3232323222222222,0x3232323230303030])
    | 16 => (limbs [0x3232323232003200,0x3232323232303230,0x3232323232323030,0x3232323232323232,0x3300000000000000,0x3300000033000000,0x3300220033002200,0x3300300033003000])
    | 17 => (limbs [0x3300320033003200,0x3300330000000000,0x3300330022002200,0x3300330030003000,0x3300330032003200,0x3300330033000000,0x3300330033333333,0x3300333333003333])
    | 18 => (limbs [0x3301330133013301,0x3303330033033300,0x3303330333003300,0x3303330333033303,0x3311331133113311,0x3320330033203300,0x3320332033003300,0x3320332033203320])
    | 19 => (limbs [0x3322000033220000,0x3322222233222222,0x3322330033003300,0x3322330033223300,0x3322332033223320,0x3322332200000000,0x3322332222222222,0x3322332233003300])
    | 20 => (limbs [0x3322332233203320,0x3322332233223300,0x3322332233223322,0x3330000033300000,0x3330303033303030,0x3330330033003300,0x3330330033303300,0x3330333000000000])
    | 21 => (limbs [0x3330333030303030,0x3330333033003300,0x3330333033303330,0x3332000033320000,0x3332330033223300,0x3332330033323300,0x3332332233003300,0x3332333200000000])
    | 22 => (limbs [0x3332333233003300,0x3332333233323332,0x3333000000000000,0x3333000000330000,0x3333000003030000,0x3333000022220000,0x3333000030300000,0x3333000032320000])
    | 23 => (limbs [0x3333000033000000,0x3333000033220000,0x3333000033331111,0x3333000033333030,0x3333000033333300,0x3333000033333333,0x3333003300000000,0x3333003333330033])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x3333010133330101,0x3333030033330300,0x3333030300000000,0x3333030333330000,0x3333030333330303,0x3333110033331100,0x3333111133331111,0x3333200033332000])
    | 1 => (limbs [0x3333202033330000,0x3333202033332020,0x3333220033330000,0x3333220033332200,0x3333222033332220,0x3333222200000000,0x3333222222220000,0x3333222222222222])
    | 2 => (limbs [0x3333222233002200,0x3333222233330000,0x3333222233332020,0x3333222233332200,0x3333222233332222,0x3333300033330000,0x3333300033333000,0x3333302033333020])
    | 3 => (limbs [0x3333303000000000,0x3333303030303030,0x3333303033330000,0x3333303033333030,0x3333320033333200,0x3333323200000000,0x3333323233333232,0x3333330000000000])
    | 4 => (limbs [0x3333330022222200,0x3333330033003300,0x3333330033033300,0x3333330033223300,0x3333330033330000,0x3333330033332200,0x3333330033333000,0x3333330033333300])
    | 5 => (limbs [0x3333330333003300,0x3333332033333320,0x3333332200000000,0x3333332233003300,0x3333332233223300,0x3333332233330000,0x3333332233333300,0x3333332233333322])
    | 6 => (limbs [0x3333333033333330,0x3333333300001111,0x3333333300003030,0x3333333300003300,0x3333333300003333,0x3333333300330033,0x3333333301010101,0x3333333303000300])
    | 7 => (limbs [0x3333333303030000,0x3333333303030303,0x3333333311001100,0x3333333311111111,0x3333333320002000,0x3333333320200000,0x3333333320202020,0x3333333322000000])
    | 8 => (limbs [0x3333333322002200,0x3333333322202220,0x3333333322220000,0x3333333322222020,0x3333333322222200,0x3333333322222222,0x3333333330000000,0x3333333330003000])
    | 9 => (limbs [0x3333333330203020,0x3333333330300000,0x3333333330303030,0x3333333332003200,0x3333333332323232,0x3333333333000000,0x3333333333002200,0x3333333333003000])
    | 10 => (limbs [0x3333333333003300,0x3333333333203320,0x3333333333220000,0x3333333333223300,0x3333333333223322,0x3333333333303330,0x3333333333330000,0x3333333333332222])
    | 11 => (limbs [0x3333333333333030,0x3333333333333300])
    | _ => 0
  | _, _ => 0
private def wireAt (i : Nat) : Nat :=
  (wireAtBlocks (i / 192) (i / 8 % 24) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states2Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xe9078cfe83c28241,0x7611f59])
    | _ => 0
  | _, _ => 0
private def states2 (i : Nat) : Nat :=
  (states2Blocks (i / 192) (i / 8 % 24) >>> (25 * (i % 8))) &&& 0x1ffffff
private def jumps2Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x30
    | _ => 0
  | _, _ => 0
private def jumps2 (i : Nat) : Nat :=
  (jumps2Blocks (i / 192) (i / 8 % 24) >>> (3 * (i % 8))) &&& 0x7
private def states3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x11671a180204e343,0x849c860085b710c0,0x3228c41b65f61003,0x94008439d0c00e7,0x42ce])
    | 1 => (limbs [0xeb6da180000eb2b,0x2dce86008b2950c0,0x3e308016a7f45004,0x46600883590e20e7,0x1c])
    | 2 => (limbs [0x1106ba18022ce143,0xe9ce860066a6d0c0,0x31b0801c2d143003,0x9507739c18a14e7,0x440e])
    | 3 => (limbs [0xf02fb080214e343,0x61c286000038cce2,0x382900000ae2b004,0x8600399c16000e7,0x39d6])
    | 4 => (limbs [0x11030248022c7746,0x8c96860059209140,0x73a1801967052003,0xc400813850c0107,0x88358e])
    | 5 => (limbs [0xb54fa180232e143,0x9cc0c20073a010c0,0x40b080220ad43883,0x48a0075b9d0e20e7,0x334f])
    | 6 => (limbs [0xe739b0c41ce7f61,0x418a86006e1c14a2,0x6e21801c27f49004,0x68710739c1880110,0x440f])
    | 7 => (limbs [0x100382500220e943,0x9cc8c200003a0ac0,0x68a1801c27a51883,0xc860087b9d0c00eb,0x441d])
    | 8 => (limbs [0xb250a18022ceb43,0x45ce860089b9d0c0,0x71a180000ce27004,0x8600773ad0c0110,0x3ac9])
    | 9 => (limbs [0x5619c41ce7a61,0x41cc860089b8d0c0,0x74a1c55ce6361004,0x8839d0c0111])
    | _ => 0
  | _, _ => 0
private def states3 (i : Nat) : Nat :=
  (states3Blocks (i / 192) (i / 8 % 24) >>> (35 * (i % 8))) &&& 0x7ffffffff
private def jumps3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x2e02400000802e,0x800600])
    | 1 => (limbs [0x2000000201c000,0xe01400])
    | 2 => (limbs [0x800a03407c050022,0x9a08242])
    | 3 => 0x1c01ee4c
    | _ => 0
  | _, _ => 0
private def jumps3 (i : Nat) : Nat :=
  (jumps3Blocks (i / 192) (i / 8 % 24) >>> (12 * (i % 8))) &&& 0xfff
private def states4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x169e801fce747,0x1ca6e00883594c0,0x2fa580204b247000,0xe8e00591fd340110,0x465b])
    | 1 => (limbs [0x1c1b80220b947,0x1906e0000334bc0,0x4a180000672f000,0x48e007727d4c0110,0x4616])
    | 2 => (limbs [0x5f1780220814d,0x9d26a600000d8bc0,0x36a9801ce7053003,0xec60000434bc00dc,0x88415c])
    | 3 => (limbs [0x559b800fa6d4b,0x2065e0000324dc0,0x3fac80000f32f000,0x5e0073a894c009f,0x1f])
    | 4 => (limbs [0x11064a3801ce8753,0x936960000160ec0,0x3e2a80001072f004,0xc960068a7d4c00e7,0x441a])
    | 5 => (limbs [0x719980000dd2f,0x3e008815d2c0,0x5c23c5a20e763000,0x66f10739858c0116,0x16])
    | 6 => (limbs [0x2c9d8020ee753,0xc936a600689fd540,0x619b802202e4b002,0x9c00881c1680000,0x41ce])
    | 7 => (limbs [0x1103d2680000203e,0x12c76008cac91c0,0xb1801fcc947000,0x46f107397d8e20e7,0x1a])
    | 8 => (limbs [0x721b800e66d59,0x85b6a60000270ec0,0x2bb500000522f003,0x48e00001e8f62070,0x3456])
    | 9 => (limbs [0x4b9dc41ce5c63,0xe8eaaa00001fcf40,0x5d9b80001102f001,0xec600811e9340000,0x8a441c])
    | 10 => (limbs [0x1102d25800010f2f,0x9c8ac6000031cdc0,0x472580220d647883,0x76008239d1c0110,0x12])
    | 11 => (limbs [0xe74ba9800010e2f,0x1027a008b3850c0,0x4da580000a03b000,0xea60073b351c0110,0x39d3])
    | 12 => (limbs [0x1104fa5801d4e747,0x505e0073a2d4c0,0x391e801d6cd4b000,0xa600883590c0000,0x3849])
    | 13 => (limbs [0x789780000b02f,0x9c48c60000190f40,0x2e2a801967355883,0xa8e0073aa54c007a,0x4096])
    | 14 => (limbs [0x411e801929753,0x9c10c7105120da80,0x891780000762f883,0x89aaa5120de00000,0x440c])
    | 15 => (limbs [0x1e1b801ac7056,0x6d9a8e0000328dc0,0x41ac801649f4b003,0xec600859b52c0097,0x8839ca])
    | 16 => (limbs [0xe73faa801ce7a55,0x41cec71670ac98c0,0x719d8000017378cc,0x4c6008039d1c0000,0x8839d4])
    | 17 => (limbs [0xe75c3180228e753,0x1227600881b52e2,0x49a5c41ce8963000,0x68f077395d8c0110,0x441a])
    | 18 => (limbs [0xe726b180000a53b,0x1845e007f25d2e2,0x8597801d6d44b000,0xc5e004d9e9640000,0x20])
    | 19 => (limbs [0x10568a3800007437,0x1d6560074a5d4c0,0x6a2380000883b000,0xc8e003995d640102,0x2c89])
    | 20 => (limbs [0x5a9b80001022f,0xe69a0038115680,0x65a380000733d004,0xa6f107398d8c0100,0xe])
    | 21 => (limbs [0x1107223c41ceaa63,0x15e5e0000444bc0,0x7b17801fc834d000,0x2c600001b8f80000,0x8839c2])
    | 22 => (limbs [0xe71a3100000802f,0xee7c008822d2e2,0x3829002200e4b000,0x25e007398d4c00e7,0x20])
    | 23 => (limbs [0xe704b1800003237,0x1fe5f10738698e2,0x731b802269b4b000,0x86e0000410bc0000,0x19])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x11670a380000fe2f,0x35ce8e00000c0ec0,0x41b9002201747004,0x696000009cddcea2,0x3849])
    | 1 => (limbs [0xe7302a801a87a55,0x567b1077b9d8c0,0x2ba9801447359000,0x68e0000064bc00cb,0x4419])
    | 2 => (limbs [0x1195c2380000e937,0x9d64c600003acec0,0x3c9e80000ba37883,0x86f1073a158c0000,0x16])
    | 3 => (limbs [0x349b80000923b,0x44c28e00003c8bc0,0x569b80000d537003,0xa8e00000e4bc0000,0x1f4e])
    | 4 => (limbs [0x9b2e298022cb547,0x29c29600883451c0,0x4da9801ce1947004,0x2760073a3d4c00e7,0x14])
    | 5 => (limbs [0x719bc41ce4b63,0xf66e00001f0f40,0x70b180000703e000,0x8c200739694e20e7,0x8839c4])
    | 6 => (limbs [0x10773a18022ccd47,0x14fe9b1073b6d8c0,0x73a980220a24b004,0xeaa00738050c0110,0x3c0b])
    | 7 => (limbs [0x1103825001a89b53,0x2005e00551c1680,0x329800003d2f000,0x5e00739f51c00e7,0x1a])
    | 8 => (limbs [0xe72ba9c41ce4a63,0x12a760068b351c0,0x5aa980000b937000,0x86e008015d2c00e3,0x1b])
    | 9 => (limbs [0xd62bb180000713d,0xd45e00001bcfa2,0x7d17802207547000,0xa6e008839d1c0000,0x18])
    | 10 => (limbs [0xe739aa801ce6d53,0x1dac8e008139d1c0,0x31a6802207f4d004,0x6e0000304dc0115,0x1c])
    | 11 => (limbs [0x739b80222974b,0x1dce971073b7d8c0,0x30a680000c037004,0xab400883bd2c007f,0x1c0d])
    | 12 => (limbs [0x1054fa5801b65f55,0x34908e005a92d1c0,0x3825800009b3b003,0x67600001b4ec0110,0x7])
    | 13 => (limbs [0x10a5aa3c41e0e763,0x16e6e00002f0dc0,0x43a580001132f000,0xe8e0000174dc0110,0x41dc])
    | 14 => (limbs [0x1104ba5800002f3b,0xa26e000003cec0,0x73a580220e14b000,0x4971073a0d8c0110,0x4014])
    | 15 => (limbs [0x10571a9800321747,0x9c90c6008b3852c0,0x30a580220e743883,0x87a00003f0bc009f,0x5])
    | 16 => (limbs [0xe76a31c41ce3463,0x1fa5e000034cde2,0x3ea68022c5b47000,0x9c008b33d1c007f,0x440e])
    | 17 => (limbs [0xe7382d001ce2e53,0xd4daa600882d51c0,0x70a980000ee37001,0xec600739c15800e7,0x8ac41c])
    | 18 => (limbs [0x659b801647a55,0x1d65ee73815dc80,0x31a680000603d000,0x85e0000420bc010a,0x3])
    | 19 => (limbs [0x709d80000f72f,0x1ae6e0000230ec0,0x3e978022cdf47000,0x2a6008b2c91c0000,0x459c])
    | 20 => (limbs [0x769b80220734d,0x414c960000358dc0,0x5129800009a3b004,0x88e0064a0d5400cb,0x408b])
    | 21 => (limbs [0x751780000d137,0x29cec60000060dc0,0x4f9dc41ce4263884])
    | _ => 0
  | _, _ => 0
private def states4 (i : Nat) : Nat :=
  (states4Blocks (i / 192) (i / 8 % 24) >>> (35 * (i % 8))) &&& 0x7ffffffff
private def jumps4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x60180000000a,0x4018])
    | 1 => (limbs [0x800c0000300902d,0x1c030])
    | 2 => (limbs [0x20080400203a,0x4008])
    | 3 => (limbs [0x104d0380000601c,0x18000])
    | 4 => (limbs [0x40020180003b087,0x90040])
    | 5 => (limbs [0x200001704b822,0x4c000])
    | 6 => (limbs [0xbd1520305180c,0x13434c])
    | 7 => (limbs [0x21311c603800042,0x8030])
    | 8 => (limbs [0x917f0085a47a078,0xf8000])
    | 9 => (limbs [0x3200a05c6ec2007a,0x3b273c])
    | 10 => (limbs [0x8060683b88c1db,0xc009])
    | 11 => (limbs [0x940081801901e,0x103d0])
    | 12 => (limbs [0x150860a44e049020,0x46e850])
    | 13 => (limbs [0x3281805c041279d8,0x9cf71])
    | 14 => (limbs [0x1401002037049000,0x8e0010])
    | 15 => 0x5020
    | _ => 0
  | _, _ => 0
private def jumps4 (i : Nat) : Nat :=
  (jumps4Blocks (i / 192) (i / 8 % 24) >>> (11 * (i % 8))) &&& 0x7ff
private def states5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x33f00074fc00623f,0x1073f3f92d7400a,0x4fc001137003ecfc,0x46])
    | 1 => (limbs [0x93f00214fc00983f,0x10c3f0d0652c000,0x8fc00343f00004fc,0x23])
    | 2 => (limbs [0x34f881853c00833f,0x353f00368fe208,0x4fc00243f7395d6c,0x23])
    | 3 => (limbs [0x1470012cfc003a3f,0x204b4f00138fe201,0xfdceaa5700228fe,0x25])
    | 4 => (limbs [0xf57001c0f9ce0857,0xa23f001b4edce5,0xd3c3417530039cfc,0x8818])
    | 5 => (limbs [0x35700178fc01102f,0xd13700334bdce8,0xcfce6455d00000fc,0x10])
    | 6 => (limbs [0x84b8809134006b3f,0x2cd45700358fc340,0x15c00113f0027cfe,0x73b5])
    | 7 => (limbs [0x257088211c00343e,0x20344e73a895d924,0x4fc009b3f6d9715e,0x2d])
    | 8 => (limbs [0xd3f4b9096c00933f,0x973f00334fc006,0xfc01173f001e0fc,0x13])
    | 9 => (limbs [0x84f0037cfc00123f,0x413f8b39d5e200,0x4fc01003f659155c,0x43])
    | 10 => (limbs [0x157739095cf4485d,0x15054f00344fdce1,0xcfc003e3f00400be,0x11])
    | 11 => (limbs [0x7537395d4c00423f,0x483f0022cfe20e,0xfc68084e8b1853c,0x2e])
    | 12 => (limbs [0xa3f0021cfe14835d,0x341153739715c007,0x13e2cb24f00194fc,0x8cc4])
    | 13 => (limbs [0x3f00094fc00733f,0x66d5b00034fc001,0x4fdceb25700384fd,0x3e])
    | 14 => (limbs [0x937880053c000b3f,0x20344f00390dc00c,0x92e20574b8839d2e,0x8828])
    | 15 => (limbs [0x257811213c01023f,0x4a3f00134fe2cb,0x53dce34563092d3c,0x8518])
    | 16 => (limbs [0x63f6a1215c00443f,0xce2457003bcfc004,0xf544455b0d0653d,0x9])
    | 17 => (limbs [0xa4b0001cfcb84857,0x675575515d6e201,0x4fc00503f0000cfd,0x5])
    | 18 => (limbs [0x13f0008cfc00f53f,0xd6378839d0c003,0x8fd644b4f003f8bc,0x45])
    | 19 => (limbs [0xf3f0032cde20574f,0xb13f00350fc00c,0x8fe32e7570007cfc,0x16])
    | 20 => (limbs [0x95700078fc00e13b,0x163f0013cfdc88,0x4dc00001f8ac413c,0x2d])
    | 21 => (limbs [0x23f00184fc00db3f,0x5f3f002a0fc002,0x4fe14b24f00310fc,0x1d])
    | 22 => (limbs [0x63f00414fc00fe3f,0x553f6a3353c002,0x8fdcedb57883513c,0x42])
    | 23 => (limbs [0x15500010fc002e3f,0xce09570004cfc481,0x55800893f003d0fd,0x1a04])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x25b002c8fc00733d,0xa93f00114fdcea,0x15dce485773a894c,0x5912])
    | 1 => (limbs [0x54f00378fe14e757,0x2a3f739295e2d0,0x13e0e574f882253c,0x882e])
    | 2 => (limbs [0xd2f552896c00333f,0x83f4f92d6c010,0xcec00563f82ad55c,0x27])
    | 3 => (limbs [0x72f00024dc008f37,0x143f00324fc010,0x53c00573f001f4fc,0x86a1])
    | 4 => (limbs [0x24f00014fd06425d,0x7e3f70ac96e204,0x4dc00543f00008fc,0x1d])
    | 5 => (limbs [0xb570029cfc00703f,0x1143f002d8fdce4,0x8fce0575e1a09170,0x3])
    | 6 => (limbs [0x63f738211dce8557,0x7d2f8b1715c006,0xcfc009e3f881713c,0x18])
    | 7 => (limbs [0x74f738694c01103f,0xac575700068fe20e,0xd3c00a43f00064fd,0x8836])
    | 8 => (limbs [0xf3f00004bc003f3f,0x2d104f8815d6c00b,0x13400063f7839d5e,0x1202])
    | 9 => (limbs [0x757882893da24b57,0x21054f0025cee0ae,0xfc008e2f7389156,0x3c])
    | 10 => (limbs [0xb3f739855c681a5a,0x20484f8839d1c005,0x8ec00993f882153e,0x6])
    | 11 => (limbs [0x44f882896c00683f,0x1183f884293e202,0xd5c007a3d8839d6c,0x8839])
    | 12 => (limbs [0x247001fcfc00d93f,0xb6b25700030fe2cb,0xcfc00863f00318fd,0x32])
    | 13 => (limbs [0x93f882c93dce1a57,0xdee75700210fc004,0xcf6204d4f1206965,0x1f])
    | 14 => (limbs [0x63f00064bc001b3f,0xb6835d00170fc00a,0x16e20aa4f000dcfd,0x4d92])
    | 15 => (limbs [0x957001b0fe0a4b4f,0x173700084fdce8,0x53dce345700454fc,0x8811])
    | 16 => (limbs [0x73f0023cfc00d83f,0x1022f5120d78001,0x15c00293f00390fc,0x6db5])
    | 17 => (limbs [0xd3f00100fdce5757,0x3417578a4413c00b,0xced067d4f880693c,0x26])
    | 18 => (limbs [0x5570039cdc00533f,0xcedf577f1093dce4,0x8fe20114f00424fd,0x2a])
    | 19 => (limbs [0xa3f00020bcae455b,0x9d3f801153c000,0x5520d74])
    | _ => 0
  | _, _ => 0
private def states5 (i : Nat) : Nat :=
  (states5Blocks (i / 192) (i / 8 % 24) >>> (26 * (i % 8))) &&& 0x3ffffff
private def jumps5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x600d00600a006,0x400a00])
    | 1 => (limbs [0x280150fa028000,0x4a00400])
    | 2 => (limbs [0xc00201e00c000032,0x1803c02])
    | 3 => (limbs [0x40c002c00e000077,0x1800000])
    | 4 => (limbs [0x6000000010000008,0x207601])
    | 5 => (limbs [0x202605000402a010,0x140eb01])
    | 6 => (limbs [0x117704017100a10f,0xc18])
    | 7 => (limbs [0xe06400008a070144,0x921a306])
    | 8 => (limbs [0xa0381dd0ae020006,0xde00204])
    | 9 => (limbs [0xe00600e00a0020d0,0x1e303c00])
    | 10 => (limbs [0xb1f9002000062016,0x5a0001f])
    | 11 => (limbs [0xd02c00002600402c,0x1a0a41f])
    | 12 => (limbs [0x20005220140060f4,0xc201001])
    | 13 => (limbs [0x2000a0600c018000,0x1c403814])
    | 14 => 0x29500020d472004
    | _ => 0
  | _, _ => 0
private def jumps5 (i : Nat) : Nat :=
  (jumps5Blocks (i / 192) (i / 8 % 24) >>> (12 * (i % 8))) &&& 0xfff
private def states6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xa1f39cdc347e1a3b,0x9bb6cfda87e243d1,0x8])
    | 1 => (limbs [0x29fc28fc105e343f,0x9f890fcae7eb23f4,0x30])
    | 2 => (limbs [0x817a88fc907eaa3f,0x9f970fc967f053f8,0x41])
    | 3 => (limbs [0x41fb9cfd127e423f,0x9fc58fc8a7e001f0,0x8])
    | 4 => 0x1103f
    | _ => 0
  | _, _ => 0
private def states6 (i : Nat) : Nat :=
  (states6Blocks (i / 192) (i / 8 % 24) >>> (17 * (i % 8))) &&& 0x1ffff
private def jumps6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0xa0040004054941a
    | 1 => 0x2580168
    | _ => 0
  | _, _ => 0
private def jumps6 (i : Nat) : Nat :=
  (jumps6Blocks (i / 192) (i / 8 % 24) >>> (9 * (i % 8))) &&& 0x1ff
private def states7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x1f
    | _ => 0
  | _, _ => 0
private def states7 (i : Nat) : Nat :=
  (states7Blocks (i / 192) (i / 8 % 24) >>> (5 * (i % 8))) &&& 0x1f
private def jumps7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | _ => 0
  | _, _ => 0
private def jumps7 (i : Nat) : Nat :=
  (jumps7Blocks (i / 192) (i / 8 % 24) >>> (1 * (i % 8))) &&& 0x1
private def dataAt : Nat → Nat → Nat
  | 2 => states2
  | 3 => states3
  | 4 => states4
  | 5 => states5
  | 6 => states6
  | 7 => states7
  | _ => fun _ => 0
private def jumpAt : Nat → Nat → Nat
  | 2 => jumps2
  | 3 => jumps3
  | 4 => jumps4
  | 5 => jumps5
  | 6 => jumps6
  | 7 => jumps7
  | _ => fun _ => 0
private def N : Nat → Nat
  | 2 => 4
  | 3 => 79
  | 4 => 366
  | 5 => 350
  | 6 => 33
  | 7 => 1
  | _ => 0
private def buckets : Nat → Nat
  | 2 => 2
  | 3 => 27
  | 4 => 122
  | 5 => 117
  | 6 => 11
  | 7 => 1
  | _ => 1
private def decodeWords : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => wireAt (w &&& wordMask) :: decodeWords n (w >>> wordWidth)

private def S (s i : Nat) : List Nat :=
  let w := dataAt s i
  let ir := List.range 5 |>.filter (fun j => w.testBit j)
  (ir.map fun j => roots.getD j 0) ++ decodeWords ((w >>> 5) &&& 7) (w >>> 8)

private def idx (s : Nat) (ws : List Nat) : Nat :=
  let h := hState ws
  let u := jumpAt s (h % buckets s)
  if u.testBit 0 then u >>> 1 else
    (((((h ^^^ ((u >>> 1) * 2654435761)) * 7640891576956012809) &&& dom_63) >>> 32) % N s)

private def cut (_ _ : Nat) (_ : List Nat) : Bool := false

private theorem cut_no (s i : Nat) (zs : List Nat) (h : cut s i zs = true) :
    ¬ RunD dom goal s zs := by contradiction

private def checkState := verifyState dom goal trueRows S N idx cut
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_2_0 : span (checkState 2) 4 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_0 : span (checkState 3) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_16 : span (checkState 3) 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_32 : span (checkState 3) 16 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_48 : span (checkState 3) 16 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_64 : span (checkState 3) 15 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_0 : span (checkState 4) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_16 : span (checkState 4) 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_32 : span (checkState 4) 16 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_48 : span (checkState 4) 16 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_64 : span (checkState 4) 16 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_80 : span (checkState 4) 16 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_96 : span (checkState 4) 16 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_112 : span (checkState 4) 16 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_128 : span (checkState 4) 16 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_144 : span (checkState 4) 16 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_160 : span (checkState 4) 16 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_176 : span (checkState 4) 16 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_192 : span (checkState 4) 16 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_208 : span (checkState 4) 16 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_224 : span (checkState 4) 16 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_240 : span (checkState 4) 16 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_256 : span (checkState 4) 16 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_272 : span (checkState 4) 16 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_288 : span (checkState 4) 16 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_304 : span (checkState 4) 16 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_320 : span (checkState 4) 16 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_336 : span (checkState 4) 16 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_352 : span (checkState 4) 14 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_0 : span (checkState 5) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_16 : span (checkState 5) 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_32 : span (checkState 5) 16 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_48 : span (checkState 5) 16 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_64 : span (checkState 5) 16 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_80 : span (checkState 5) 16 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_96 : span (checkState 5) 16 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_112 : span (checkState 5) 16 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_128 : span (checkState 5) 16 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_144 : span (checkState 5) 16 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_160 : span (checkState 5) 16 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_176 : span (checkState 5) 16 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_192 : span (checkState 5) 16 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_208 : span (checkState 5) 16 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_224 : span (checkState 5) 16 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_240 : span (checkState 5) 16 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_256 : span (checkState 5) 16 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_272 : span (checkState 5) 16 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_288 : span (checkState 5) 16 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_304 : span (checkState 5) 16 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_320 : span (checkState 5) 16 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_336 : span (checkState 5) 14 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_0 : span (checkState 6) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_16 : span (checkState 6) 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_32 : span (checkState 6) 1 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_0 : span (checkState 7) 1 0 = true := by decide +kernel
private theorem level_2 : ∀ i, 0 ≤ i → i < 4 → checkState 2 i = true :=
  (span_ok check_2_0)
private theorem level_3 : ∀ i, 0 ≤ i → i < 79 → checkState 3 i = true :=
  (range_split (range_split (span_ok check_3_0)
    (span_ok check_3_16))
    (range_split (span_ok check_3_32)
    (range_split (span_ok check_3_48)
    (span_ok check_3_64))))
private theorem level_4 : ∀ i, 0 ≤ i → i < 366 → checkState 4 i = true :=
  (range_split (range_split (range_split (range_split (span_ok check_4_0)
    (span_ok check_4_16))
    (range_split (span_ok check_4_32)
    (range_split (span_ok check_4_48)
    (span_ok check_4_64))))
    (range_split (range_split (span_ok check_4_80)
    (range_split (span_ok check_4_96)
    (span_ok check_4_112)))
    (range_split (span_ok check_4_128)
    (range_split (span_ok check_4_144)
    (span_ok check_4_160)))))
    (range_split (range_split (range_split (span_ok check_4_176)
    (range_split (span_ok check_4_192)
    (span_ok check_4_208)))
    (range_split (span_ok check_4_224)
    (range_split (span_ok check_4_240)
    (span_ok check_4_256))))
    (range_split (range_split (span_ok check_4_272)
    (range_split (span_ok check_4_288)
    (span_ok check_4_304)))
    (range_split (span_ok check_4_320)
    (range_split (span_ok check_4_336)
    (span_ok check_4_352))))))
private theorem level_5 : ∀ i, 0 ≤ i → i < 350 → checkState 5 i = true :=
  (range_split (range_split (range_split (range_split (span_ok check_5_0)
    (span_ok check_5_16))
    (range_split (span_ok check_5_32)
    (range_split (span_ok check_5_48)
    (span_ok check_5_64))))
    (range_split (range_split (span_ok check_5_80)
    (range_split (span_ok check_5_96)
    (span_ok check_5_112)))
    (range_split (span_ok check_5_128)
    (range_split (span_ok check_5_144)
    (span_ok check_5_160)))))
    (range_split (range_split (range_split (span_ok check_5_176)
    (span_ok check_5_192))
    (range_split (span_ok check_5_208)
    (range_split (span_ok check_5_224)
    (span_ok check_5_240))))
    (range_split (range_split (span_ok check_5_256)
    (range_split (span_ok check_5_272)
    (span_ok check_5_288)))
    (range_split (span_ok check_5_304)
    (range_split (span_ok check_5_320)
    (span_ok check_5_336))))))
private theorem level_6 : ∀ i, 0 ≤ i → i < 33 → checkState 6 i = true :=
  (range_split (span_ok check_6_0)
    (range_split (span_ok check_6_16)
    (span_ok check_6_32)))
private theorem level_7 : ∀ i, 0 ≤ i → i < 1 → checkState 7 i = true :=
  (span_ok check_7_0)
private theorem checked : ∀ s ≤ 7, ∀ i < N s, checkState s i = true := by
  intro s hs i hi
  interval_cases s
  · simp [N] at hi
  · simp [N] at hi
  · exact level_2 i (Nat.zero_le i) hi
  · exact level_3 i (Nat.zero_le i) hi
  · exact level_4 i (Nat.zero_le i) hi
  · exact level_5 i (Nat.zero_le i) hi
  · exact level_6 i (Nat.zero_le i) hi
  · exact level_7 i (Nat.zero_le i) hi
private theorem low : Lower dom roots goal 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom goal := by
    have hb : isConstB dom goal = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at hb; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  let zs := roots.filter (fun x => decide (x ∈ ws))
  have hsub : zs.Sublist roots := List.filter_sublist
  have hpz : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : roots.Nodup))).2 ?_
    intro x; simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  have e : goal &&& dom = goal := by decide +kernel
  rw [e] at hrun
  have hzs := Run.perm hpz hrun
  have he := subrootsFull (by decide +kernel) e essPairs (by decide +kernel) (by decide +kernel) hsub hzs
  rw [he] at hzs
  have hmin : 4 ≤ s := by have := run_len hzs; change 5 ≤ s + 1 at this; omega
  have hs : s ≤ 7 := by omega
  have hf : found S N idx s roots = true := by
    interval_cases s <;> decide +kernel
  simp only [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
  exact verifyState_sound (by decide +kernel) e cut_no checked s hs _ hf.1 (Run.perm hf.2 hzs)

theorem lowerB : Lower dB rootsB target 8 := by
  intro k bank hR hA
  have e : target &&& dB = goal &&& dB := by decide +kernel
  exact low k bank hR (avail_of_eq e hA)
end Cofactor

private theorem lowerD : Lower dD rootsD target 8 :=
  lower_iso transpose (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Cofactor.lowerB

namespace Full
private def goal : Nat := 18374403540093173416
private def dom : Nat := 18446744073709551615
private def roots : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
private def essPairs : List (Nat × Nat) := [(2, 3), (1, 3), (1, 5), (1, 9), (1, 17), (1, 33)]
private def trueRows : Nat → List Nat
  | 3 => [10, 33, 3, 9, 5, 17]
  | 5 => [10, 3, 9, 5, 17, 52]
  | 7 => [12, 5, 18, 17, 33, 3, 9, 10, 52]
  | 8 => [12, 5, 18, 17, 33]
  | 9 => [18, 12, 5, 17, 33, 52, 3, 9, 22, 28, 10]
  | 10 => [18, 33, 12, 5, 17, 52, 10, 22, 28, 3, 9, 7, 14, 25, 26]
  | 11 => [18, 12, 33, 17, 52, 5, 42, 3, 9, 22, 28, 37, 44, 49, 50, 10, 21]
  | 12 => [52, 33, 12, 18, 5, 42, 17, 22, 28, 3, 9, 44, 50, 37, 49, 21]
  | 13 => [52, 33, 12, 18, 5, 9, 3, 17, 42, 22, 28, 44, 50, 21, 37, 49]
  | 14 => [52, 33, 12, 18, 5, 42, 17, 22, 28, 3, 9, 21, 37, 44, 49, 50]
  | 16 => [52, 33, 12, 17, 18, 5, 42, 3, 9, 22, 28]
  | _ => []
private def wordWidth : Nat := 10
private def wordMask : Nat := 1023
private def wireAtBlocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xf0f,0x5555,0xaaaa,0xf0f0,0xffff,0xff0000,0x5050505,0xa0a0a0a])
    | 1 => (limbs [0xf0f0000,0xf0f0f0f,0xf0fffff,0x30303030,0x50505050,0x55550000,0x55555555,0x5555ffff])
    | 2 => (limbs [0x5f5f5f5f,0xa0a0a0a0,0xaaaa0000,0xaaaaaaaa,0xf0f00000,0xf0f0f0f0,0xfafafafa,0xffff0000])
    | 3 => (limbs [0xffffaaaa,0xfffff0f0,0xffffffff,0x5500ff00ff,0xff00000000,0xff00ff00ff,0x50500000505,0xa0a00000a0a])
    | 4 => (limbs [0xf0f00000000,0xf0f00000f0f,0xf0f0000ffff,0xf0f0f0f0f0f,0xf0fffffffff,0x505000005050,0x555500000000,0x555500005555])
    | 5 => (limbs [0x55550000ffff,0x555555555555,0x5555ffffffff,0x5f5f00005f5f,0xa0a00000a0a0,0xaaaa00000000,0xaaaa0000aaaa,0xaaaaaaaaaaaa])
    | 6 => (limbs [0xf0f000000000,0xf0f00000f0f0,0xf0f0f0f0f0f0,0xfafa0000fafa,0xffff00000000,0xffff0000aaaa,0xffff0000f0f0,0xffff0000ffff])
    | 7 => (limbs [0xffff0f0fffff,0xffff5555ffff,0xffffffffffff,0x55000000550000,0x55000000ff0000,0x55005500000000,0x55005500ff00ff,0x5500ff00000000])
    | 8 => (limbs [0x5500ff005500ff,0x5f0000005f0000,0x5f005f00000000,0x5f005f005f005f,0x101010133333333,0x303030300000000,0x303030333333333,0x505000005050000])
    | 9 => (limbs [0x505050500000000,0x505050505050505,0x50505050f0f0f0f,0x505050555555555,0x5050505ffffffff,0x5050f0f05050f0f,0x505555505055555,0x505ffff0505ffff])
    | 10 => (limbs [0xa0a00000a0a0000,0xa0a0a0a00000000,0xa0a0a0a0a0a0a0a,0xa0a0a0aaaaaaaaa,0xa0aaaaa0a0aaaaa,0xa0aaaaaaaaaaaaa,0xf0f000000000000,0xf0f00000f0f0000])
    | 11 => (limbs [0xf0f0000ffff0000,0xf0f0a0a0f0f0a0a,0xf0f0f0f00000000,0xf0f0f0f0a0a0a0a,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xf0f0f0f0f0fffff,0xf0f0f0f5f5f5f5f])
    | 12 => (limbs [0xf0f0f0fffffffff,0xf0f5f5f0f0f5f5f,0xf0fffff00000000,0xf0fffff0f0fffff,0xf0fffffffffffff,0x1010101010101010,0x1010101030303030,0x1010303010103030])
    | 13 => (limbs [0x1111111100000000,0x1111111133333333,0x1111333300000000,0x1111333311113333,0x1313131300000000,0x1313131313131313,0x5050000050500000,0x5050505000000000])
    | 14 => (limbs [0x5050505050505050,0x505050505050f0f0,0x50505050f0f0f0f0,0x5050f0f05050f0f0,0x5050f0f0f0f0f0f0,0x5555000000000000,0x5555000055550000,0x555500005f5f0000])
    | 15 => (limbs [0x55550000ffff0000,0x5555505055555050,0x5555555500000000,0x5555555550505050,0x5555555555550000,0x5555555555555555,0x555555555555ffff,0x555555555f5f5f5f])
    | 16 => (limbs [0x55555555ffffffff,0x55555f5f00000000,0x55555f5f55555f5f,0x5555ffff00000000,0x5555ffff5555ffff,0x5555ffffffffffff,0x5f5f00005f5f0000,0x5f5f0000ffff0000])
    | 17 => (limbs [0x5f5f5f5f00000000,0x5f5f5f5f5f5f5f5f,0x5f5f5f5fffffffff,0x5f5fffff00000000,0x5f5fffff5f5fffff,0xa0a0000000000000,0xa0a00000a0a00000,0xa0a0a0a000000000])
    | 18 => (limbs [0xa0a0a0a0a0a00000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0aaaaaaaa,0xa0a0a0a0f0f0f0f0,0xa0a0a0a0ffffffff,0xa0a0aaaaa0a0aaaa,0xa0a0f0f0a0a0f0f0,0xa0a0ffffa0a0ffff])
    | 19 => (limbs [0xa8a8a8a888888888,0xaaaa000000000000,0xaaaa0000a0a00000,0xaaaa0000aaaa0000,0xaaaa0000aaaaaaaa,0xaaaa0000ffff0000,0xaaaa0000ffffffff,0xaaaa0a0aaaaa0a0a])
    | 20 => (limbs [0xaaaaa0a000000000,0xaaaaa0a0a0a0a0a0,0xaaaaa0a0aaaa0000,0xaaaaa0a0aaaaa0a0,0xaaaaaa00aa00aa00,0xaaaaaaaa00000000,0xaaaaaaaa0000aaaa,0xaaaaaaaa0a0a0a0a])
    | 21 => (limbs [0xaaaaaaaa88888888,0xaaaaaaaaa0a00000,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaa0a0,0xaaaaaaaaaaaaffff,0xaaaaaaaaafafafaf])
    | 22 => (limbs [0xaaaaaaaafafafafa,0xaaaaaaaaffffaaaa,0xaaaaaaaaffffffff,0xaaaaafafaaaaafaf,0xaaaafafaaaaafafa,0xaaaaffff00000000,0xaaaaffff0000ffff,0xaaaaffffaaaaaaaa])
    | 23 => (limbs [0xaaaaffffaaaaffff,0xaaaaffffffffffff,0xafaf0000afaf0000,0xafaf0f0fafaf0f0f,0xafafaaaaafafaaaa,0xafafafaf00000000,0xafafafaf0f0f0f0f,0xafafafafaaaaaaaa])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xafafafafafafafaf,0xafafafafffffffff,0xafafffffafafffff,0xccccccccccccfcfc,0xccccccccecececec,0xcccccccceeeecccc,0xccccccffcccccccc,0xccccdcdcccccdcdc])
    | 1 => (limbs [0xccccececccccecec,0xcccceeeecccccccc,0xccccfcfccccccccc,0xccccfcfcccccfcfc,0xcececccccececccc,0xcececececccccccc,0xdcdcdcdccccccccc,0xe0e0c0c0e0e0c0c0])
    | 2 => (limbs [0xe0e0e0e0c0c0c0c0,0xecec0000ecec0000,0xececcccccccccccc,0xececccccececcccc,0xecececec00000000,0xececececcccccccc,0xececececececcccc,0xecececececececec])
    | 3 => (limbs [0xececfcfcececfcfc,0xeeee0000cccc0000,0xeeeecccc00000000,0xeeeecccccccccccc,0xeeeeccccececcccc,0xeeeecccceeeecccc,0xeeeeececcccccccc,0xeeeeecececececec])
    | 4 => (limbs [0xeeeeececeeeecccc,0xeeeeececeeeeecec,0xeeeeeecceecceecc,0xeeeeeeeecccccccc,0xeeeeeeeeececcccc,0xeeeeeeeeecececec,0xeeeeeeeeeecceecc,0xeeeeeeeeeeeecccc])
    | 5 => (limbs [0xeeeeeeeeeeeeecec,0xf0a0f000f0a0f000,0xf0a0f0a0f000f000,0xf0f0000000000000,0xf0f00000a0a00000,0xf0f00000f0f00000,0xf0f00000f0f0f0f0,0xf0f00000ffff0000])
    | 6 => (limbs [0xf0f00000ffffffff,0xf0f05050f0f05050,0xf0f05050f0f0f0f0,0xf0f0a0a000000000,0xf0f0a0a0a0a0a0a0,0xf0f0a0a0f0f00000,0xf0f0a0a0f0f0a0a0,0xf0f0f000f000f000])
    | 7 => (limbs [0xf0f0f0a0f000f000,0xf0f0f0a0f0a0f0a0,0xf0f0f0a0f0f0f0a0,0xf0f0f0f000000000,0xf0f0f0f00000f0f0,0xf0f0f0f050505050,0xf0f0f0f05050f0f0,0xf0f0f0f0a0a00000])
    | 8 => (limbs [0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f0a0f0a0,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0a0a0,0xf0f0f0f0f0f0ffff,0xf0f0f0f0f5f5f5f5,0xf0f0f0f0fafaf0f0])
    | 9 => (limbs [0xf0f0f0f0fafafafa,0xf0f0f0f0fffff0f0,0xf0f0f0f0ffffffff,0xf0f0f0fff0f0f0f0,0xf0f0f5f5f0f0f5f5,0xf0f0fafa00000000,0xf0f0fafaf0f0f0f0,0xf0f0fafaf0f0fafa])
    | 10 => (limbs [0xf0f0ffff00000000,0xf0f0ffff0000ffff,0xf0f0fffff0f0f0f0,0xf0f0fffff0f0ffff,0xf0f0ffffffffffff,0xf5f50000f5f50000,0xf5f50000ffff0000,0xf5f55555f5f55555])
    | 11 => (limbs [0xf5f5f0f0f5f5f0f0,0xf5f5f5f500000000,0xf5f5f5f555555555,0xf5f5f5f5f0f0f0f0,0xf5f5f5f5f5f5f5f5,0xf5f5f5f5ffffffff,0xf5f5ffff00000000,0xf5f5fffff5f5ffff])
    | 12 => (limbs [0xfafa000000000000,0xfafa0000aaaa0000,0xfafa0000f0f00000,0xfafa0000fafa0000,0xfafaaaaa00000000,0xfafaaaaaaaaaaaaa,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa])
    | 13 => (limbs [0xfafaf0f000000000,0xfafaf0f0aaaa0000,0xfafaf0f0f0f0f0f0,0xfafaf0f0fafaf0f0,0xfafafaaafaaafaaa,0xfafafaf0faf0faf0,0xfafafafa00000000,0xfafafafaa0a0a0a0])
    | 14 => (limbs [0xfafafafaaaaa0000,0xfafafafaaaaaaaaa,0xfafafafaf0f0f0f0,0xfafafafaf8f8f8f8,0xfafafafafaa0faa0,0xfafafafafaf0faf0,0xfafafafafafa0000,0xfafafafafafaaaaa])
    | 15 => (limbs [0xfafafafafafaf0f0,0xfafafafafafafafa,0xfafafafaffffffff,0xfafaffff00000000,0xfafafffffafaffff,0xfcecfcccfcecfccc,0xfcecfcecfcccfccc,0xfcfc0000cccc0000])
    | 16 => (limbs [0xfcfccccccccccccc,0xfcfcccccececcccc,0xfcfcececcccccccc,0xfcfcecececececec,0xfcfcfcccfcccfccc,0xfcfcfcecfcccfccc,0xfcfcfcecfcecfcec,0xfcfcfcfccccccccc])
    | 17 => (limbs [0xfcfcfcfcccccfcfc,0xfcfcfcfcececcccc,0xfcfcfcfcecececec,0xfcfcfcfcfcecfcec,0xfcfcfefecccccccc,0xfefe0000cccc0000,0xfefe0000eeee0000,0xfefe0000fefe0000])
    | 18 => (limbs [0xfefeaaaaeeeeaaaa,0xfefecccccccccccc,0xfefecccceeeecccc,0xfefeeeeecccccccc,0xfefef0f0fcfcf0f0,0xfefefcfccccccccc,0xfefefcfceeeecccc,0xfefefcfcf0f0f0f0])
    | 19 => (limbs [0xfefefcfcfcfcfcfc,0xfefefcfcfefefcfc,0xfefefefe00000000,0xfefefefecccccccc,0xfefefefeecececec,0xfefefefeeeeecccc,0xfefefefeeeeeeeee,0xfefefefef0f0f0f0])
    | 20 => (limbs [0xfefefefefcfcfcfc,0xfefefefefeecfeec,0xfefefefefefefcfc,0xff00ff00ff0fff00,0xff00ff00ffa0ffa0,0xff00ff00ffaaff00,0xff00ffa0ff00ffa0,0xff00ffaaff00ff00])
    | 21 => (limbs [0xff03ff03ff00ff00,0xff05ff00ff05ff00,0xff0aff00ff0aff00,0xff0aff0aff00ff00,0xff0fff00ff00ff00,0xff0fff00ff0fff00,0xff55ff00ff00ff00,0xffa00000ffa00000])
    | 22 => (limbs [0xffa0ff00ff00ff00,0xffa0ff00ffa0ff00,0xffa0ffa000000000,0xffa0ffa0ff00ff00,0xffa0ffa0ffa0ff00,0xffa0ffa0ffa0ffa0,0xffa8ffa8ff88ff88,0xffaa0000ff000000])
    | 23 => (limbs [0xffaaff0000000000,0xffaaff00ff00ff00,0xffaaff00ffa0ff00,0xffaaff00ffaaff00,0xffaaffa0ff00ff00,0xffaaffa0ffa0ffa0,0xffaaffa0ffaaff00,0xffaaffa0ffaaffa0])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xffaaffaaff00ff00,0xffaaffaaff88ff88,0xffaaffaaffa0ff00,0xffaaffaaffa0ffa0,0xffaaffaaffaaff00,0xffaaffaaffaaffa0,0xffafff00ffafff00,0xffecff00ffecff00])
    | 1 => (limbs [0xffeeff00ffccff00,0xfff0ff00ff00ff00,0xfff0ff00ffa0ff00,0xfff0ffa0ff00ff00,0xfff0ffa0ffa0ffa0,0xfffaff00ff00ff00,0xfffaff00ffaaff00,0xfffaffaaff00ff00])
    | 2 => (limbs [0xfffafff0fffafff0,0xfffafffa00000000,0xfffafffaff00ff00,0xfffafffafff0fff0,0xfffcff00ffccff00,0xfffeff00ffccff00,0xfffeff00ffeeff00,0xffff000000000000])
    | 3 => (limbs [0xffff00000f0f0000,0xffff000055550000,0xffff00005f5f0000,0xffff0000a0a00000,0xffff0000aaaa0000,0xffff0000eeee0000,0xffff0000f0f00000,0xffff0000fafa0000])
    | 4 => (limbs [0xffff0000ff000000,0xffff0000ffff0f0f,0xffff0000ffff5555,0xffff0000ffffa0a0,0xffff0000ffffaaaa,0xffff0000fffff0f0,0xffff0000ffffffff,0xffff0303ffff0000])
    | 5 => (limbs [0xffff0505ffff0505,0xffff0a0a00000000,0xffff0a0affff0000,0xffff0a0affff0a0a,0xffff0f0f00000000,0xffff0f0f0f0f0f0f,0xffff0f0fffff0000,0xffff0f0fffff0f0f])
    | 6 => (limbs [0xffff0f0fffffffff,0xffff5050ffff5050,0xffff555500000000,0xffff555555555555,0xffff5555ffff0000,0xffff5555ffff5555,0xffff5555ffffffff,0xffff5f5f00000000])
    | 7 => (limbs [0xffff5f5fffff5f5f,0xffffa0a000000000,0xffffa0a0a0a0a0a0,0xffffa0a0ffff0000,0xffffa0a0ffffa0a0,0xffffa8a8ffff8888,0xffffaaaa00000000,0xffffaaaaa0a0a0a0])
    | 8 => (limbs [0xffffaaaaaaaa0000,0xffffaaaaaaaaaaaa,0xffffaaaaeeee8888,0xffffaaaaf0f0a0a0,0xffffaaaafafaaaaa,0xffffaaaaffff0000,0xffffaaaaffff8888,0xffffaaaaffffa0a0])
    | 9 => (limbs [0xffffaaaaffffaa00,0xffffaaaaffffaaaa,0xffffaaaaffffffff,0xffffafaf00000000,0xffffafafffffafaf,0xffffececffffecec,0xffffeeee00000000,0xffffeeeecccccccc])
    | 10 => (limbs [0xffffeeeeffffcccc,0xfffff0a0fffff000,0xfffff0f000000000,0xfffff0f0aaaaa0a0,0xfffff0f0f0f0f0f0,0xfffff0f0fafaf0f0,0xfffff0f0ffff0000,0xfffff0f0ffffa0a0])
    | 11 => (limbs [0xfffff0f0fffff0f0,0xfffff0f0ffffffff,0xfffff5f5fffff5f5,0xfffffafa00000000,0xfffffafaaaaaaaaa,0xfffffafaf0f0f0f0,0xfffffafafafafafa,0xfffffafaffff0000])
    | 12 => (limbs [0xfffffafaffffaaaa,0xfffffafafffff0f0,0xfffffafafffffafa,0xfffffcfcffffcccc,0xfffffefeffffcccc,0xffffff00ff00ff00,0xffffff00ff0fff00,0xffffff00ffa0ff00])
    | 13 => (limbs [0xffffff00ffaaff00,0xffffff00ffeeff00,0xffffff0aff00ff00,0xffffffa0ff00ff00,0xffffffa0ffa0ffa0,0xffffffa0ffff0000,0xffffffa0ffffff00,0xffffffa0ffffffa0])
    | 14 => (limbs [0xffffffaa00000000,0xffffffaaff00ff00,0xffffffaaffa0ffa0,0xffffffaaffaaff00,0xffffffaaffaaffaa,0xffffffaaffeeff88,0xffffffaaffff0000,0xffffffaaffffff00])
    | 15 => (limbs [0xffffffaaffffffa0,0xfffffff0fff0fff0,0xfffffffafff0fff0,0xffffffff00000505,0xffffffff00000f0f,0xffffffff00005050,0xffffffff00005555,0xffffffff0000a0a0])
    | 16 => (limbs [0xffffffff0000aaaa,0xffffffff0000f0f0,0xffffffff0000ffff,0xffffffff05050000,0xffffffff05050505,0xffffffff05055555,0xffffffff0a0a0000,0xffffffff0a0a0a0a])
    | 17 => (limbs [0xffffffff0f0f0000,0xffffffff0f0f0f0f,0xffffffff0f0fffff,0xffffffff50505050,0xffffffff55550000,0xffffffff55555555,0xffffffff5555ffff,0xffffffff5f5f5f5f])
    | 18 => (limbs [0xffffffffa0a00000,0xffffffffa0a0a0a0,0xffffffffa0a0f0f0,0xffffffffaaaa0000,0xffffffffaaaaa0a0,0xffffffffaaaaaaaa,0xffffffffaaaaffff,0xffffffffafaf0000])
    | 19 => (limbs [0xffffffffafafafaf,0xffffffffccccfcfc,0xffffffffe0e0c0c0,0xffffffffecec0000,0xffffffffececcccc,0xffffffffecececec,0xffffffffeeeecccc,0xffffffffeeeeecec])
    | 20 => (limbs [0xfffffffff0a0f000,0xfffffffff0f00000,0xfffffffff0f0a0a0,0xfffffffff0f0f0f0,0xfffffffff0f0ffff,0xfffffffff5f5f5f5,0xfffffffffafa0000,0xfffffffffafaaaaa])
    | 21 => (limbs [0xfffffffffafaf0f0,0xfffffffffafafafa,0xffffffffff0fff00,0xffffffffffa00000,0xffffffffffa0ff00,0xffffffffffa0ffa0,0xffffffffffaaff00,0xffffffffffaaffa0])
    | 22 => (limbs [0xfffffffffff0fff0,0xffffffffffff0000,0xffffffffffff0f0f,0xffffffffffff5555,0xffffffffffffa0a0,0xffffffffffffaaaa,0xffffffffffffcccc,0xfffffffffffff0f0])
    | 23 => 0xfffffffffffffafa
    | _ => 0
  | _, _ => 0
private def wireAt (i : Nat) : Nat :=
  (wireAtBlocks (i / 192) (i / 8 % 24) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states2Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x81f7ac281fba8c81,0xb281cb2c081f4ac4,0xfc29681faa])
    | _ => 0
  | _, _ => 0
private def states2 (i : Nat) : Nat :=
  (states2Blocks (i / 192) (i / 8 % 24) >>> (28 * (i % 8))) &&& 0xfffffff
private def jumps2Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x8
    | _ => 0
  | _, _ => 0
private def jumps2 (i : Nat) : Nat :=
  (jumps2Blocks (i / 192) (i / 8 % 24) >>> (2 * (i % 8))) &&& 0x3
private def cut1At2Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x60470589450c1600,0x9364412544060073,0x64595010d6009711,0x81450416009260c4,0x304c0600294dc615,0x1056009261845455,0x9111d3749950])
    | _ => 0
  | _, _ => 0
private def cut1At2 (i : Nat) : Nat :=
  (cut1At2Blocks (i / 192) (i / 8 % 24) >>> (72 * (i % 8))) &&& (limbs [0xffffffffffffffff,0xff])
private def cut2At2Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x60572181450c1600,0x8454d52048060063,0x74595010d6009161,0x85450816009311d2,0x154c0600381c9705,0x10960097119264c1,0x91608464d950])
    | _ => 0
  | _, _ => 0
private def cut2At2 (i : Nat) : Nat :=
  (cut2At2Blocks (i / 192) (i / 8 % 24) >>> (72 * (i % 8))) &&& (limbs [0xffffffffffffffff,0xff])
private def states3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xd56148800fba8a85,0x92200384aca24005,0xf7a96a1001f151,0xea5b04007a4e7428,0x1f84090716bd])
    | 1 => (limbs [0xdd2c4343cf4ab2c1,0x542002c0a7224007,0xcaac091001e956,0xe9a20c0067562448,0x1f73e506003d])
    | 2 => (limbs [0x81504c000c1a9691,0x50a0032cada14005,0x1f537])
    | _ => 0
  | _, _ => 0
private def states3 (i : Nat) : Nat :=
  (states3Blocks (i / 192) (i / 8 % 24) >>> (39 * (i % 8))) &&& 0x7fffffffff
private def jumps3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x5c8ac0200008280b
    | _ => 0
  | _, _ => 0
private def jumps3 (i : Nat) : Nat :=
  (jumps3Blocks (i / 192) (i / 8 % 24) >>> (9 * (i % 8))) &&& 0x1ff
private def cut1At3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x1cd71189450c1500,0xc464412544050000,0x5455304c05000021,0x89450c1500002184,0x2544050000204705,0x10d50000204464d9,0x500002097311950,0x204464d92544,0x9111d37499501056])
    | 1 => (limbs [0x20973115154c0500,0x171189450c160000,0x1581450415007360,0x15154c0500000dc6,0x4504150000209731,0x10d500000a136185,0x6000020c4645950,0x97119364412544,0x7360470589450c16])
    | 2 => (limbs [0x2044749950105500,0x1361854504150000,0x7181450415000020,0x15304c0500000a13,0x209761])
    | _ => 0
  | _, _ => 0
private def cut1At3 (i : Nat) : Nat :=
  (cut1At3Blocks (i / 192) (i / 8 % 24) >>> (72 * (i % 8))) &&& (limbs [0xffffffffffffffff,0xff])
private def cut2At3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x18d71588450c1500,0x5761152048050000,0x64c1154c06000020,0x81450c1500971192,0x3548050000205721,0x10d5000020572115,0x5000020c4745950,0x205721153548,0x208464d9501095])
    | 1 => (limbs [0x20c46499154c0500,0xd70588450c150000,0x585450816000018,0x99154c0500381c97,0x450815000020c464,0x10d600000dc72585,0x5009311d2745950,0x218454d52048,0x18d72181450c15])
    | 2 => (limbs [0x2057211950109500,0xc725854508160000,0x58545081500904d,0xc1154c0500000e07,0x21c464])
    | _ => 0
  | _, _ => 0
private def cut2At3 (i : Nat) : Nat :=
  (cut2At3Blocks (i / 192) (i / 8 % 24) >>> (72 * (i % 8))) &&& (limbs [0xffffffffffffffff,0xff])
private def states4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x954658800e2a808d,0xcae002f6ada54007,0xadaa09c000007c,0xa3a640071547468,0x1754d126002c])
    | 1 => (limbs [0xd9e543800ce9ce8d,0x594003cae3a1c007,0x3e457851c94e,0x6e2a1de571532618,0x1c656d1a003e])
    | 2 => (limbs [0x6d2a4c800baab695,0xd4a00310b02c4005,0xc7aa6950019651,0xe9924c007c5424a8,0x7dd8051d8a0031])
    | 3 => (limbs [0xc5254b45abaa96d1,0x592003e2dda1c007,0xceab2a98799d56,0x68124c0054d254e0,0x1f17450e0030])
    | 4 => (limbs [0x355b4a800ada6499,0x5a2003eefa21c006,0xf2a70938797b56,0xf895c00875604c8,0x1534c9320000])
    | 5 => (limbs [0x1d4746c3ce4ab2c9,0x534003d071a54007,0xe2b16870013249,0xaada5400794e74a8,0x1804952c003c])
    | 6 => (limbs [0xf15b46aeaada72d1,0x9a20028e9c264006,0xe2e2a64c36015b4c,0x29625800879624cb,0x16851d2a003e])
    | 7 => (limbs [0xa1c543be2e4a56c3,0x94716bde8130c007,0x46f2a88d1001ef40,0xa96348007c53249c,0x15b5391b11bc])
    | 8 => (limbs [0x1d3268800c49c695,0x926002c0ada65805,0xc02b695001e54c,0xef8a1c00708dd468,0x18f4952c003e])
    | 9 => (limbs [0x158943c62ca28ec5,0xd2a003ee9f294007,0xe2e29c6c50018156,0xa997400545324cb,0x1894c9260000])
    | 10 => (limbs [0x14e362800ae26499,0x54a003e26ba55e57,0xc028095001e937,0x6aa2663154147660,0x16053532002b])
    | 11 => (limbs [0x29324c800ada5699,0x10e00000c795c005,0x78ada72c9001f73e,0xe6bb15f1724dd62b,0x15b4953916bd])
    | 12 => (limbs [0x15c2e800e2ab68d,0x10e0045cfba1c000,0x92bfa72e2001f172,0xaa9a34007dde543b,0x19556d2a0038])
    | 13 => (limbs [0xc4f949800b02a699,0x932f2ac071b44007,0xf9b9287001474c,0xaa12340056c0b4c8,0x12538d380038])
    | 14 => (limbs [0x158f43c3cf49bac5,0xd2a003e2a3a54007,0xada66990018351,0x60aa64005815e4c8,0x1f10150e002b])
    | 15 => (limbs [0x71394cb8aada64c9,0x52a002bea3a64005,0xa026499001e539,0xaa5ac61e5654f648,0x72539385d0002e])
    | 16 => (limbs [0xc4e34a800f8b8a87,0xda2e2b00a3b14007,0xf8a6a937953238,0xa92a38007c52b498,0x21f565320038])
    | 17 => (limbs [0xc5454a800f882e87,0x10e003ca63254007,0xada7099001f16f,0xae2a1c000014c2e8,0x1f76490e003c])
    | 18 => (limbs [0x1ea2b800f89ba95,0x4ba0031a9924c000,0x2b65d0000057,0xef7a1c008b5f8438,0x18451d2a0045])
    | 19 => (limbs [0xdd8f43800f89cc95,0xd0e003ca85a4c007,0xe2a948d001f171,0x9924c006014a4a8,0x8b5ef4e586003d])
    | 20 => (limbs [0x3d604cc5af79f4c3,0x9920034ea3a34007,0x715474c])
    | _ => 0
  | _, _ => 0
private def states4 (i : Nat) : Nat :=
  (states4Blocks (i / 192) (i / 8 % 24) >>> (39 * (i % 8))) &&& 0x7fffffffff
private def jumps4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x78180040780f006,0x34058])
    | 1 => (limbs [0x1300400001000000,0xd80f8])
    | 2 => (limbs [0x1a00a0140d01185e,0x180d0])
    | 3 => (limbs [0x8d020000000ca060,0x130])
    | 4 => (limbs [0x1805115c0d06a045,0xe0010])
    | 5 => (limbs [0x10020950307b816,0x1290])
    | 6 => 0x3213d27600003000
    | _ => 0
  | _, _ => 0
private def jumps4 (i : Nat) : Nat :=
  (jumps4Blocks (i / 192) (i / 8 % 24) >>> (11 * (i % 8))) &&& 0x7ff
private def cut1At4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x470c435500400,0x1c46054943100,0x450993004140,0x8651c304953014,0x704d8450414,0x400001d443504305,0x1400007159541100,0x871191049510])
    | 1 => (limbs [0x731195010d400,0x8351c6054943140,0x209430d95010550,0x485c0314c11054,0x40219470c1254405,0x5008250c35455401,0x5002097610135500,0xdd6011410])
    | 2 => (limbs [0x4704125440400,0x1c53611410500,0x274d41550040,0x9d361414110,0x27518504c44,0x5000018961114305,0x10009d71518504c4,0xd94109540])
    | 3 => (limbs [0x7111925440400,0x625c16111430540,0x18937584450c150,0x1cc454553010,0x73115154c04,0x500001c146141311,0x5402044749950105,0x385c46251430])
    | 4 => (limbs [0x4505940041400,0x9d3611410500,0x1cd70589450c150,0x115154953010,0x617010d5250c5,0x5000011916540415,0x1002094701935002,0x1c54614131])
    | 5 => (limbs [0x45455304c0400,0xdd6010541100,0x7258c4050040,0x804d8615141054,0x18d27584450c15,0x400001c043549431,0x1400007250c45041,0x8051c3109540])
    | 6 => (limbs [0x4704125440400,0x11c104d510100,0x175804350440,0x118254554010,0x209470d5155005,0x5000011916540435,0x10020171189450c1,0x9d4615641])
    | 7 => (limbs [0x209470c1154c0500,0x825cc404d540140,0x204464d92544050,0x81119364951014,0x4000071189431054,0x5008251416500305,0x5002017118943105,0xdc6051410])
    | 8 => (limbs [0x2751831100400,0x1042545540100,0x755041550040,0x8250c651051054,0x45099400414,0x500001d8454c1301,0x140219430d925500,0x275c14614131])
    | 9 => (limbs [0x4349935104400,0x2851c310d540140,0x365842550040,0x9d601141050,0x72518355004,0x400000d861514105,0x1400004719430441,0x2851c3105540])
    | 10 => (limbs [0x7610115500400,0x1c9430d540100,0x725183044040,0x1c9631153010,0x470c4255004,0x4000010d604d4411,0x500000714d845041,0xd86151410])
    | 11 => (limbs [0x4505930041400,0x1c44045540100,0xa1471943044150,0x735c4625143054,0x47041354404,0x400001c9460c1301,0x500000464d925440,0x1c13611410])
    | 12 => (limbs [0x450d940041400,0x1d54604110100,0x11d374995010d50,0x385c0625143054,0x400a1700c5304415,0x400835d56250c401,0x50000037518504c4,0x9d3611410])
    | 13 => (limbs [0x71518504c4400,0x811c16251430540,0x7250c1550040,0x1d4415041050,0x219470c1254c05,0x4000005c66914105,0x10000063584450c1,0x1c1460c440])
    | 14 => (limbs [0x7258c454c0400,0x3749d4614131140,0x72514410c140,0x9d601054110,0x17580450414,0x4000018560514105,0x5400001719a45041,0x381de6251430])
    | 15 => (limbs [0x460d515500400,0x1d54604110100,0x715185050440,0x1c9431404150,0x470c4155004,0x400000d845455301,0x5000007111925440,0x1c0314c110])
    | 16 => (limbs [0x209450d9400c1500,0x1c94510030500,0x410d52550040,0x1c9430554010,0x4006170189450c15,0x5008251c30455301,0x50018d70584450c1,0x1191654031])
    | 17 => (limbs [0xe066989450c1500,0x1c46251430500,0x4719a5250c40,0x8251c604d51014,0x470595010d4,0x5000011c16414339,0x14021443589430c1,0x3659d4109540])
    | 18 => (limbs [0x72518304c0400,0x8251c3641411940,0xa1361854504150,0x1d9450c01050,0x4000047019150024,0x500474dd26540415,0x10011d37499500c5,0x9d6010d41])
    | 19 => (limbs [0x70189450c1400,0x3849d4614131140,0x614719a5250c50,0x8251c365404154,0x71101355004,0x500001c440495401,0x1402097310115500,0x464d91049510])
    | 20 => (limbs [0x119710d925440500,0x1d54305540100,0x375185590440,0x104354554010])
    | _ => 0
  | _, _ => 0
private def cut1At4 (i : Nat) : Nat :=
  (cut1At4Blocks (i / 192) (i / 8 % 24) >>> (62 * (i % 8))) &&& 0x3fffffffffffffff
private def cut2At4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x205470c835500500,0x1c56214143100,0x715143008140,0x1d5460c13010,0x4020137185450815,0x5008510d61508305,0x1002097558542100,0x1d84548120])
    | 1 => (limbs [0x20c474595010d500,0x1cd4614143100,0x430d95010940,0x485c0324c12054,0x75518304804,0x4000010c35495401,0x5400007610135500,0x385c06151420])
    | 2 => (limbs [0x7151820480400,0x824d86151420540,0x360991550040,0xdc605454210,0x71518504c84,0x400001c562114305,0x10000072518504c8,0xd56150840])
    | 3 => (limbs [0x7158845480400,0x1c16211430500,0x37588450c140,0x83119264553014,0x4020c46499154c05,0x400715c146141321,0x5000007211950109,0xdd6211430])
    | 4 => (limbs [0x2054509940081500,0xd86151420500,0x63581450c140,0x119264553010,0x40000275804350c4,0x4004749d16540425,0x1400004701935002,0x725c54614132])
    | 5 => (limbs [0x119264c1154c0500,0x385c04254542140,0x731011550040,0x804d8625142054,0x63588450c14,0x4000005d6010d431,0x1000004318545081,0x1c1460c840])
    | 6 => (limbs [0x7151820480400,0x8151c204d520140,0xa17010d5150850,0x1c5460954010,0x40000470d5255004,0x4004749d16540435,0x10000070588450c1,0x11c6694542])
    | 7 => (limbs [0x470c1254c0400,0x1cc404d540100,0x721153548040,0x1c8454d52010,0x71588431094,0x4000011426500305,0x5400007058843109,0x381c16151420])
    | 8 => (limbs [0x470c815500400,0x1c54209540100,0x219420991550050,0x10c651092050,0x4000071514400814,0x4008711930455301,0x1000007550c35500,0x1c14614132])
    | 9 => (limbs [0x434d851508400,0x11c320d540100,0x355855210040,0x1c0615142050,0x40000470d5155004,0x500814d862514205,0x1002054719430481,0x11c3209540])
    | 10 => (limbs [0x2057610125500500,0x10c3545540100,0x470c11548040,0x1cc464553010,0x4000071518321004,0x500435c136145421,0x5402093718545081,0x371c96151420])
    | 11 => (limbs [0x2054509930081500,0x815c84049540140,0x471943048140,0x18d621143050,0x20547081354805,0x4000011c30455301,0x540000454d515480,0x804d86151420])
    | 12 => (limbs [0x205450d940081500,0x8651c2045520140,0x464d95010d40,0xdd601143050,0x700c9304814,0x500001cd6550c401,0x5000dd71518504c8,0xdc6151420])
    | 13 => (limbs [0x20971518504c8500,0x1c86051430500,0x430991550040,0x85109615082054,0x4000075518304c04,0x500281de61514205,0x14018d71588450c1,0x8051c3205540])
    | 14 => (limbs [0x73119154c0400,0xdd4614132100,0x45185420c140,0x1c0425454210,0x400a170185450815,0x500725c161514205,0x5000a06698545081,0xdc6691430])
    | 15 => (limbs [0x205460d525500500,0x8651c2045520140,0x209471815150850,0x10c165404250,0x40205470c8255005,0x4003711926455301,0x5400007158845480,0x185c0324c120])
    | 16 => (limbs [0x450d9400c1400,0x1141650030500,0x715083550040,0x10c254554010,0x27580450c14,0x5000011c30495301,0x54018d70588450c1,0x4749d1654032])
    | 17 => (limbs [0x3719a450c1400,0x1c56211430500,0x175185590c40,0x11c604d52010,0x40205470995010d5,0x4008151c26414339,0x1000007510d430c1,0xd55650840])
    | 18 => (limbs [0x470c1154c0400,0x11c3641422900,0x361894508140,0x87514164c02054,0x20547019250025,0x4000011936540425,0x100000464d9500c9,0x1c04354542])
    | 19 => (limbs [0x17580450c1400,0xdd4614132100,0x275185590c40,0x11c365404250,0x20572101355005,0x400001c562101401,0x1000007310125500,0x1153548120])
    | 20 => (limbs [0x4558835480400,0x8650c2645540140,0xe14719a5150850,0x81508354954014])
    | _ => 0
  | _, _ => 0
private def cut2At4 (i : Nat) : Nat :=
  (cut2At4Blocks (i / 192) (i / 8 % 24) >>> (62 * (i % 8))) &&& 0x3fffffffffffffff
private def states5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xf18053800dd9aead,0xdb2002ea95acc006,0xe2b08a74e52e35,0x9217c00001e63b8,0x1472a93a0000])
    | 1 => (limbs [0x1c0b5c8011bbca97,0xd4e0042ae2a3c005,0xf2b8a87001bb5c,0xe9727400001673b8,0x15438d720028])
    | 2 => (limbs [0x882f8000030677,0xbe003e27b25c000,0x116bdea7000004c,0x673a7400000723d8,0x324fa001f])
    | 3 => (limbs [0xed3259800f5b78a7,0xd3600376a3ab4005,0x10c6f001394b,0xc95a6d974c8e36c8,0x1c54ad560037])
    | 4 => (limbs [0x44e34e800ce9baad,0xd3ac02647db4c008,0xf89e6970015b3e,0x23ea5c0071547568,0x2116012e003e])
    | 5 => (limbs [0x74675c800e2a8e8d,0xd36f8b8adf31c003,0x108a729b002144a,0xa51f40084ce34e8,0x15a38d3a0000])
    | 6 => (limbs [0x1d3955800001065f,0xd3a00376baa9c007,0xc6a5c97001be38,0x6f425e135ed2b698,0x84dc94ad960042])
    | 7 => (limbs [0xacd35c800de264ab,0xcfa00000709f4004,0xf29c6950000032,0x6992cc007a1c9538,0x1e57152e002e])
    | 8 => (limbs [0x2172f800bca54b3,0x18ef8b924db1c000,0xf883697715be60,0xec1a5c006f0d3568,0x590ee0032])
    | 9 => (limbs [0xf9804b800fc306a7,0x4ee002646aae4006,0x1098e69b0000063,0xeb6a9c004b9254f0,0x22151d3a0035])
    | 10 => (limbs [0xa8db5c800c01b6b5,0x8ee0045ebfa5c004,0xf8b7c970000063,0x6f9f4007c4914b8,0x1926012e0000])
    | 11 => (limbs [0x6c5d4c800f895697,0x5cb0f3926eb34005,0x76996b97257b37,0xb19de15580e36c8,0x16239d720000])
    | 12 => (limbs [0x60db5c8010f1ce9d,0x572000007f1ec005,0xf282ea70013938,0x2c1a5c00000d73e8,0x1894956c0042])
    | 13 => (limbs [0x1843b8006e8e6b9,0xd2e003ca1a25c000,0x972549b001f126,0x619f4007157b538,0x2145fd2e0000])
    | 14 => (limbs [0x18c3bab2a79bae9,0xd5a00312a02d4000,0xf2a56b3001c939,0x49736400795c5538,0x1892952eada6])
    | 15 => (limbs [0x44dd4e800f894a97,0xd3a0027272ae4008,0x21c7b0015b51,0xe2d27400879595c8,0x7dd803ed8e0028])
    | 16 => (limbs [0x6d4d4eb8ab01c6e9,0x8ee0040265a74005,0xa382ab90000062,0xb99dc0084d714b8,0x328fa0000])
    | 17 => (limbs [0x1c344e800002f277,0x936003e2cba5c005,0x2a991c6d9001324b,0xe4b1c0051c454ec,0x17b4b92ef8bb])
    | 18 => (limbs [0xf9254f000bd8eca7,0x56a000009c1ec006,0xe39f68f0017b4f,0xa6bad40051cac4e8,0x8792b375b2003c])
    | 19 => (limbs [0x6d396cbeec0264e3,0x166002b63ea72235,0x1ce7d001751c,0xe39bc00001893b8,0x1f17952e0000])
    | 20 => (limbs [0x14fb47c62e4a8ecd,0x14e00000be1dc007,0xf2a6497001bb60,0xf29dd6056d2e6c8,0x1323ed360000])
    | 21 => (limbs [0x48e34ebcacba64d3,0x93600000721f4007,0xdda64ab001321e,0x89caac0061cd75a8,0x1c73955a0037])
    | 22 => (limbs [0xddf143b00a39f6d5,0xcf60042ac225c007,0xbd9c6b5000001c,0x2ec25de538ca56a8,0x12b36d72003e])
    | 23 => (limbs [0xf0dd5680118ab69d,0x4fa002b6992e4006,0x2ac0264d30000050,0x10917c00795475ac,0x21f3853a0000])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x4de54b800ad9da9d,0x5d2000008817c008,0xad9509d7255937,0x29734c004e4cb5c8,0x1bc4ad56baa7])
    | 1 => (limbs [0x216d4b800951bab9,0x12e00446ada74008,0x926e86eec002237a,0x671ad5e57159763b,0x15b1753a002e])
    | 2 => (limbs [0xf17563800004105f,0xd9a00378a3ab62d6,0x3aba9aed57159738,0xbda5c0084d844bc,0x1ed5d54e0044])
    | 3 => (limbs [0xc4ed4b800991b6b9,0x93b11b829cb68007,0x108b8a8f0021152,0xe48b1c007c4fb4b8,0x1f06012f16bd])
    | 4 => (limbs [0x94dd5a80108a8e9d,0x15a0027073ae4007,0x418e69b000e31e,0xe0d365c53ece3668,0x7bd753e9c711a8])
    | 5 => (limbs [0xc45d49800c21ceb5,0xd1e0038ae0a3c007,0x1025f001c765,0x671ab400851394d8,0x370fa0037])
    | 6 => (limbs [0x2042f800ec2b69d,0x53c003eef8a5c000,0x22de2eac70012529,0xc031c00610fb4bc,0x13240136fbbe])
    | 7 => (limbs [0x6c914eab69ca64d9,0xd4e00000fd97c005,0xf2a5c97001c55c,0x2bfa9c00000de3e8,0x79cee0039])
    | 8 => (limbs [0xe03e800aaa56b9,0x92e0037ca3a74000,0x8e991f6d9001f106,0x671b54008754a4ea,0x1f14e52ec01f])
    | 9 => (limbs [0x953259801082e297,0x93a00300392cc007,0xe2b7c8f001514b,0xada74005d4e35a8,0x1f11752e002c])
    | 10 => (limbs [0xec3b53c26bd9bad5,0xd3a00000a41f4005,0x20e7b0021336,0x6e2a3c00001532e8,0x2317c52e0042])
    | 11 => (limbs [0xd23e800002b67d,0xd0e0037870ab4000,0x31e770022d7b,0x680a7400885404e8,0x51d32295b2002b])
    | 12 => (limbs [0x45e74b800c027cb5,0xd1e00392ada74008,0x19a7d001be05,0x298b38005e532598,0x855f76018f18b9])
    | 13 => (limbs [0xc4dd5a800991bab9,0x956b02b471b64005,0xa394ad5001c74c,0x66eb55754e4d778b,0x1803556b172f])
    | 14 => (limbs [0x64e15c80104a649b,0x52e00000641f4005,0x10a3788f001804c,0x26bb65d856d396c8,0x21335d3b08a7])
    | 15 => (limbs [0x8d4a4e800f414a97,0xd2e0039c71a74008,0xc7a4e97001be5e,0x9d97c00749804b8,0xd71c1720000])
    | 16 => (limbs [0xc9314d800c028e95,0xd3a003debfa9c004,0x1089aa9d0010038,0x621f40071579538,0x354fa0000])
    | 17 => (limbs [0x941a63800002927d,0x572cbb009934e317,0x6e8ecad0016039,0xc29dc00864cb4e8,0x1752194e0000])
    | 18 => (limbs [0xb8e34eaf6959baf1,0x16c00000d19bc004,0x109af297001e54b,0x671a74005cd475a8,0x17b51d6a001d])
    | 19 => (limbs [0xc8e55c800c19f697,0x52e0038a9223c004,0x118a8e9d0022379,0xf41ddf765d80638,0x6dcbe0000])
    | 20 => (limbs [0x20e35a800e28f48f,0x13af8b8a52b1c006,0xe2b808f0015b48,0x741f4004b92b4d8,0x7bd754e5c60000])
    | 21 => (limbs [0xd4d76a80114ab69d,0x12e000010817e2d5,0x109a709b001c160,0xcc5a5c006f17f538,0x2097151e0037])
    | 22 => (limbs [0x5cdd5c800de0e0ab,0x52e0038edf23c005,0x3d677002135d,0xa5525e116f0d7668,0x6f17535dca003c])
    | 23 => (limbs [0xf0d556800a514a9d,0x52e001ba41a74006,0xb01c6f10022b5d,0xe992640071d8353b,0x12a38d720028])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xc5c9638007d9ca9d,0xd9a002f271ad5f77,0xf89f097875bc35,0x452b4c005ccd55a8,0x1800f52ef2a6])
    | 1 => (limbs [0x12e4b800e4b08a7,0x91e002a676a74006,0x118b1297001c54b,0x23826c00885894b8,0x21351d3a0042])
    | 2 => (limbs [0x24e34e800e49c2ad,0x53a003ca5625c008,0xbb28eb50019739,0x26dad400809804b8,0x1f47c52e002f])
    | 3 => (limbs [0xd9474e800990f0ab,0x11e0046292a78008,0x62f2b92c7001c567,0xa172f000000db3ec,0x21cde001b])
    | 4 => (limbs [0x743d800002547b,0x996002da76a9c000,0xf29b6b5715974c,0x64da7400714d7568,0x7959738daa002b])
    | 5 => (limbs [0xb9e84b800001ba7d,0xd4e00000a89f4008,0xa9a489d001bc5c,0xb89dc005d532598,0x8b9c95ed8e0000])
    | 6 => (limbs [0x2142faf6ac9baf1,0xd1a00000661f4000,0x1082f6970015b0d,0xbd1dc007252b558,0x15b38d3a0000])
    | 7 => (limbs [0xd4d55a8000025c5f,0x51e0042272a74005,0xba9a6b5001c54c,0x71b56137257b638,0x1c536d5b0ab0])
    | 8 => (limbs [0x1753b800e29d68f,0xd36000f0392ac000,0x118a809d001323a,0x46ea7400001743b8,0x5a4ee0043])
    | 9 => (limbs [0xc5c54b800f2b78a7,0xcfa004206ea74007,0x1c67d0000051,0x6392e400671324d8,0x1f17892e001c])
    | 10 => (limbs [0x1a92f80108b768f,0x14e0028e99274000,0x1165f001d160,0x1e29c00002012f8,0x15b0693a0030])
    | 11 => (limbs [0xfd2b59a647d9c6d9,0x5960042a9926c005,0x116bde97845bc4e,0x2eea5c0056d234e8,0x1f10a92e003e])
    | 12 => (limbs [0xece36c800002807d,0x16a0042069a75603,0xbda54b3001e551,0xa9932c00001563e8,0x84cbf0ab8])
    | 13 => (limbs [0x4cd34ec3cac9bad9,0x56c001c63d274008,0x92a489e001e549,0x8b8a9c0077d5b4e8,0x458de0037])
    | 14 => (limbs [0x1323d800e79c69d,0x12e0042269a74000,0x1043928f001e507,0xdd9bc00000c53e8,0x56d39245b20000])
    | 15 => (limbs [0x16e3b8000031e57,0xd3a002fe9cacc000,0x9c25c9b0015a51,0x8bda9c0084dc9478,0x1c53755a0037])
    | 16 => (limbs [0xd5396980116b0697,0xef09b926eb362d5,0x971ba9d000007b,0xaa3a740056c374e8,0x22e6112e0041])
    | 17 => (limbs [0x95405a800b89aeb5,0x966001ba35274007,0x2d677001753e,0x22ebc8005d441538,0x1974c936baa7])
    | 18 => (limbs [0xc1e54b800002fa77,0xee002c0ada64007,0xdf3768f000005b,0xa73a74007c4274b8,0x1834c9660042])
    | 19 => (limbs [0xe0fb4d800f886e87,0x1360042af8a5c004,0xb99aeb5001974e,0x2e2a9c00794e35a8,0x6f8be003e])
    | 20 => (limbs [0x4d494e800baa04b3,0xcfa002b652a74008,0x78baa72e30000031,0x6262755b4c8a56cb,0x15e56d3a002b])
    | 21 => (limbs [0xf93265b92df2f6c7,0x936000000d95dc56,0xf886e97002114c,0xe432b400529395c8,0x1e256d3a001a])
    | 22 => (limbs [0x19a37800df1ba9d,0xd9a00000a19f4000,0xa3a64b9715473e,0x49226d804c8e3788,0x1752212e0026])
    | 23 => (limbs [0x1475a8011abe297,0x91ee2b009938c006,0xa79baad0008821,0xe32ae5c54c92e658,0x54cfa001a])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xf8e366c2ae2b00c7,0x166003b6e2a3dc56,0x2e077001844e,0x669ad40056d324e8,0x1fa7c52e002f])
    | 1 => (limbs [0x16d3b800df3788f,0x5aa002fe70ad4000,0x118a949d8797b37,0x66bad623794f7698,0x715472959a002f])
    | 2 => (limbs [0xdcea53800003786f,0x56a0037cbaa5c007,0xf2a5ab30017937,0x665ae40038c665c8,0x2234953c0022])
    | 3 => (limbs [0x94f9598010a3928f,0xd3a003b69926c007,0xfbbe2a70020238,0x6f8a5c00855c7478,0x2115cd2e0044])
    | 4 => (limbs [0xe4a375000e29cead,0xdb200000c01ddc94,0xf06f8795926,0x49926c000011e2f8,0x5ecee0040])
    | 5 => (limbs [0x457b4b80108ae297,0x4bee2b007db1c008,0x1152da970000081,0xe76a5c0051d2b5c8,0x434be0031])
    | 6 => (limbs [0xac834d800b89a6b5,0xd3a0046ea3a74004,0xc8b0097001e456,0x791ec00000d83e8,0x15349d3a0000])
    | 7 => (limbs [0xc1e54bc46f2a72d3,0xdb2002649026c008,0x316778753935,0xa11f4004b8d74e8,0x7c5c97158e0000])
    | 8 => (limbs [0x25c04780106bca97,0xd3a000010197c007,0xf280aa70021c34,0xe017c00000553f0,0x1c565d1e0000])
    | 9 => (limbs [0x2112f8000037e5f,0x9360042295a6c000,0xcbb0897001d24c,0x695b4c00001823b8,0x1c138d3b172f])
    | 10 => (limbs [0x64dd6c8010ab0697,0xcbe0030672ad6135,0x10890c8f0000072,0x2df31c005ec834b8,0x2104ad36fbbe])
    | 11 => (limbs [0xe372c46a3a72d9,0x53a00446a0275f76,0x92bda56e30014029,0x8a3ad4004b8154db,0x7158038dca0032])
    | 12 => (limbs [0xd5475a800c4a8eb5,0xd6a0042a72a74005,0x64971c6d90018035,0x4e2a3c0035c6c4ea,0x2136f11e003a])
    | 13 => (limbs [0x14a563800e29e68f,0x93200000c31dde57,0xb8a56b30015b4c,0xd617c00705324d8,0x2136012e0000])
    | 14 => (limbs [0xbd7563800dd9aaad,0xd3a00446c4a5e2d7,0x718d09d001c551,0xa2125c00714d5568,0x6f13935dd2002e])
    | 15 => (limbs [0x79594e800df2849d,0x53c00422f2a5c008,0xee6f0022149,0x673a74006f12e478,0x2217952e0042])
    | 16 => (limbs [0x150047800e4a70ab,0x12e00000fe97c007,0x958ecab0020960,0x871ab400600eb4b8,0x34cfa0037])
    | 17 => (limbs [0xd4dd5ab8a991f6cb,0x12e00000ff17c005,0xe2aeaa70018f49,0x9797dc96f8dd668,0x2317a12e0000])
    | 18 => (limbs [0xacdd6c800002b65d,0x13a002646bae6134,0xdea8ead0015b11,0x670ae4004acd75c8,0x845754e5a60025])
    | 19 => (limbs [0x80d95c800001ca7d,0x12e003e2c025c005,0x989c69d001f168,0xa3af000794e25a8,0x1804ad66002a])
    | 20 => (limbs [0x1f13b800df2649b,0x532003003c29c000,0xf8b8a870021e56,0x295acc005ec3f4b8,0x1804a966002f])
    | 21 => (limbs [0x74dd66800003e257,0x52e0028092af21e6,0x62f8b92c7001f170,0xa71b356056d396cc,0x22c5c52f0ab8])
    | 22 => (limbs [0x40d74ec22f7aeac7,0x4fc0026497a6c008,0x3b65f0000049,0x6ead400841754b8,0x1e54c9260030])
    | 23 => (limbs [0x442e800002ca77,0x8ee00404e2a3c000,0x3546f000005a,0xa392ac005d52e4b8,0x65d6038db20038])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0xc8e374800003fe5f,0x91f08aea6bb55c54,0xf2b7c97002131d,0x6b1f400001663b8,0x1f76114e0000])
    | 1 => (limbs [0x17f3b800a3a4abc,0xd3a0033871a74000,0x109a649b001be35,0x69cacc007952a598,0x21556d3a0030])
    | 2 => (limbs [0x3947568010e9ca9d,0xdaa00000aa9f4005,0x2fc7765d8038,0x870a740065d5b4e8,0x16056d720042])
    | 3 => (limbs [0x6c494e80108b8e8f,0xd3a0038a9c2ac005,0xf88fa960021b35,0x959ec00671804b8,0x6f1394b9960000])
    | 4 => (limbs [0x4d2a4d800e4adaa7,0xd6a0038a952ac008,0xf72e6a70017b36,0x66eba400000713d8,0x2106f11ee4a5])
    | 5 => (limbs [0xd4525b000cb9ce9d,0x12e0025671ae4005,0xada629d0018040,0xa2d25e3151d3f668,0x548fa003c])
    | 6 => (limbs [0x5394d800ada5c9d,0x13ac02649734c008,0xbd8e6b3000d722,0xa8134dc96f92b658,0x2154e13716ae])
    | 7 => (limbs [0xce3eb8acbb00c7,0x53af7aea6bb94000,0x38a6f0015b1f,0x10317c006007a4b8,0x1bc2211e0000])
    | _ => 0
  | _, _ => 0
private def states5 (i : Nat) : Nat :=
  (states5Blocks (i / 192) (i / 8 % 24) >>> (39 * (i % 8))) &&& 0x7fffffffff
private def jumps5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x182600200003000,0x8403c])
    | 1 => (limbs [0x700202c0a80300c,0x4007c])
    | 2 => 0x2681e00c0f402004
    | 3 => (limbs [0x20240042940600a,0x28068])
    | 4 => (limbs [0x7681408801000000,0x441c8])
    | 5 => (limbs [0x200402c1a01702e,0x3c028])
    | 6 => (limbs [0x160000102d000,0x242000])
    | 7 => (limbs [0x140380180e800002,0x268018])
    | 8 => (limbs [0x1c2ee56c05016,0x28088])
    | 9 => (limbs [0xd0804008028c481c,0x80030])
    | 10 => (limbs [0x200c3ae01813000,0x4020])
    | 11 => (limbs [0x100801c0b0ed930,0x20000])
    | 12 => (limbs [0x1a09e01c1006a096,0x1c784])
    | 13 => (limbs [0x10220888b43f042,0x2ca04])
    | 14 => (limbs [0x120280a001006044,0x128])
    | 15 => (limbs [0x3c012008050002c3,0x68000])
    | 16 => (limbs [0x43050270b2c0003c,0xac000])
    | 17 => (limbs [0x40241216d802,0x124000])
    | 18 => (limbs [0x1b31b0280118ab0f,0x7c000])
    | 19 => (limbs [0x870080a00280d028,0xbce34])
    | 20 => (limbs [0xe6806000001e3bbf,0xd8029])
    | 21 => (limbs [0x370640dc0d00903e,0x48])
    | 22 => (limbs [0xa0580000180e3eb,0x68])
    | 23 => (limbs [0x108080580f02f026,0x4182])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x290b41245e218924,0x4240])
    | 1 => (limbs [0x448120000982123c,0x7d35e])
    | 2 => (limbs [0x1d0e600c08863004,0x53c5])
    | 3 => (limbs [0xacd4300c0002601e,0xb8672])
    | 4 => (limbs [0xa0000e0000012cc,0x180030])
    | 5 => (limbs [0x6c03603564c00002,0x219])
    | 6 => (limbs [0xb0a88a,0x270000])
    | 7 => (limbs [0x902c0000003f000,0xe8292])
    | 8 => (limbs [0x230100010e800000,0x1198])
    | 9 => (limbs [0x1012801a3a61f,0x360000])
    | 10 => 0x56678980992b036
    | _ => 0
  | _, _ => 0
private def jumps5 (i : Nat) : Nat :=
  (jumps5Blocks (i / 192) (i / 8 % 24) >>> (11 * (i % 8))) &&& 0x7ff
private def cut1At5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x200000d945040300,0x51010013a801aa20,0x30208806005d3009,0x2758035500400002,0x500392c622a23200,0x2a086011c650c110,0x3008])
    | 1 => (limbs [0x18045589430c5400,0x1305000002c2ac82,0x328a080801d44350,0x7250c355004006c9,0x4c013aac19c80200,0xa200600004510410,0xb26])
    | 2 => (limbs [0x2006750025440400,0x430500238ac88c01,0x3260082801c94514,0x464d925440400ea2,0xc00b8aca2401200,0x7200600006010d41,0x2b06])
    | 3 => (limbs [0x2007251835440400,0x410c00ba8012a60,0x828a880800003654,0x3715911802400ce0,0x100000860aa80180,0xa9808011c3045530,0x6ea002])
    | 4 => (limbs [0x1800018c454c0300,0x5401000008022a20,0x2882082601042545,0x62584450c1400002,0x900000821aa80180,0xa880801c9460c100,0x4ea008])
    | 5 => (limbs [0x1800010435500300,0x4305000002c2ac60,0x2a9808018d6251,0x76105404414008eb,0xc00008022a60180,0xaa00600006550410,0x2302])
    | 6 => (limbs [0xa004715933802400,0x5101001bac020a20,0x2880182600dd4509,0x274d845041400002,0x10022a4a8aa60200,0xa980801c96311530,0x60a2a2])
    | 7 => (limbs [0x1801750035440400,0x100c00002a8a860,0x346a88c60000564c,0x18943100300003,0x100392c620260a00,0xaa00800552645440,0xe4a186])
    | 8 => (limbs [0x20026459450c0400,0x13010023a6c02a23,0xaa4aa00801c9460c,0x77989450c14008e1,0x5000006a9a820180,0x90808010c2654041,0x4eab08])
    | 9 => (limbs [0xa003749950105400,0x4400c02284ca0060,0x306a082800001545,0x45458558c04004ea,0x9003826c22820a00,0xa988600d5264d411,0x2088])
    | 10 => (limbs [0x180000d425500300,0x315000002ca2860,0xb0a0a088011d2654,0x72518355004004e9,0xc03928c18220200,0xaa00800006014543,0xcea084])
    | 11 => (limbs [0x98070189450c1400,0x1300c00008a08c20,0x824a98060000454c,0x58558c4300001,0x5000002aa0280180,0x21a6009d3615641,0xb2a])
    | 12 => (limbs [0x180001195010d300,0x6301000002ca2860,0x62882601c44655,0x371125250c400003,0x100000c00aa01180,0xa1888009d6011510,0x4cb028])
    | 13 => (limbs [0x20000058558c0300,0x43390033a8012a60,0x3060980801c94311,0x714d845041400e4a,0x4c01ba8012a60200,0x18a800001615643,0x8c932a])
    | 14 => (limbs [0x200000d8154c0300,0x4310c013ac228286,0x86982600002651,0x7250c154c0400003,0x4c0392861aa80200,0x2200800006151410,0x4ea306])
    | 15 => (limbs [0x18072514400c1400,0x5104c00006022a20,0x2a82200600006010,0x1755833900400003,0x8c00008a8aa60180,0xaa00800004111411,0x6ca084])
    | 16 => (limbs [0x9800005535500300,0x4338c00006c22820,0xb062202800004645,0x58449043004ea,0x10022a4c8a860200,0x72086009d6510010,0x2b06])
    | 17 => (limbs [0x18027594400c0400,0xc305000008c19c82,0xb280082801c94510,0x101155003008a0,0x5000008c2ac82180,0x82801c9450c530,0x8a1326])
    | 18 => (limbs [0xa00274c035002400,0x510500382c222860,0x84a980601d4464c,0x3758041504400003,0xc0000c021a82180,0xa980600006250c10,0x22a2])
    | 19 => (limbs [0x9803749515500400,0x1008c00008a20a20,0x802a004800004604,0x159400c03004e8,0x10013aca20862200,0x62008019d400d510,0xeab128])
    | 20 => (limbs [0xa000010d410c1300,0x5401003a886a0860,0xb22a2008009d650c,0x7250c155004004a9,0x500000c2a2820980,0x2082801c96311430,0xea20a8])
    | 21 => (limbs [0x1807250c15500400,0x5310c00008c18a80,0x8a004800006011,0x154d9151004002ea,0x5000004c9a820180,0x20a601d8314c110,0x1b2a])
    | 22 => (limbs [0xa000010425500300,0xd4050039ac4a2860,0xb2670048009d6010,0x100254c03002e2,0x500000c4a1880180,0xa980601c9450c530,0x2282])
    | 23 => (limbs [0x1800010d45041300,0x4104c0000601aa20,0xb062202600006151,0x4049515500400002,0x900000c4a1882180,0x18a6011d1601533,0x232a])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x2000011431041300,0x4119003928622a60,0xaa609806011c668d,0x18045041300000,0x1000002c19c20980,0xa8808011c1049510,0x2eb006])
    | 1 => (limbs [0x20000059450c0300,0x5104c02324c9a823,0x9882a02800004510,0xce304c0300e4a,0xc0392861aa80200,0x3082600002645440,0x2282])
    | 2 => (limbs [0x2007610d45446400,0x5100c02326a92a20,0x186aa0060000410d,0x11525440300002,0x10013ac022a60200,0xa8808011d6109530,0x6ea304])
    | 3 => (limbs [0xa00000d415500300,0x5105003928a18860,0x88a880601c14310,0x3750045440400003,0x1003928a20860a00,0xaa00801193649510,0x8e1b24])
    | 4 => (limbs [0x1800010445440300,0x434c0000c4a1860,0xb0ab200600001654,0x46058558c0400001,0xc0000821aa80180,0xa880800004490541,0xe21b24])
    | 5 => (limbs [0xa00000995010d300,0x4305003928a08c60,0xb2a020a8018d6051,0x4719a500c5400861,0xc023ac018a20a00,0x2980600003645440,0x3288])
    | 6 => (limbs [0x2000011431441300,0x43050023aac08c01,0x3062200801cd6251,0x454d525440400e0a,0x10013ac021a82200,0xaa008011c3649540,0xe22022])
    | 7 => (limbs [0x1800018545041300,0x5105000008c08220,0x322a2008011d668d,0x7250c450414006a9,0x500000ca18a80180,0xa8808009d600c530,0xe4b188])
    | 8 => (limbs [0x18000118154c0300,0x4304c0000c01aa82,0x128a182800004510,0x10415500300893,0xc00008ca8880980,0x882800004109540,0xe4a306])
    | 9 => (limbs [0x2004649935040400,0x640100392860aa80,0xb08a082600951615,0x450d9400c1400001,0x4c00008012a20180,0x3182800006151410,0xe4a282])
    | 10 => (limbs [0x20000115254c0300,0x5338c01b8cd12a60,0x2a8a180600006111,0x17558448c0400002,0x1000008c28262180,0x6982800dd6011530,0xe4a288])
    | 11 => (limbs [0x1800019541100300,0x5100c00008c1a820,0xb24a88080000600d,0x27518504c44008c9,0x4c00008aa2862180,0xaa00600006111410,0x2082])
    | 12 => (limbs [0x2000018425500300,0x1104c0392c622a20,0x348a18280000450c,0x158119003006e3,0x50013a6a0aa80200,0xaa008010d6050430,0x6ca024])
    | 13 => (limbs [0x18000059400c0300,0x5400c00004c8a860,0x2aa00800004605,0x104255003006eb,0xc00002092a20180,0xa200600004649530,0x12a2])
    | 14 => (limbs [0x9804759a15500400,0xe100c00002ca8062,0x84aa0080000560c,0x4758035440400e0a,0xc00008a18a20980,0x80600001051510,0x2326])
    | 15 => (limbs [0x9807258c40500400,0x5400c0000a220a80,0x824a98080000460d,0x27518504c44008e1,0x5002386292a80200,0xa0046011c564ce10,0x802])
    | 16 => (limbs [0xa000010425500300,0x3150030ac0a2820,0x880a00600dd2654,0x11545040300003,0xc01aa4c9a880200,0x80600005611210,0x3288])
    | 17 => (limbs [0x20000184454c0300,0x54010022486a9286,0xb2a020a6010c2545,0xc035002300000,0x5000008c8a867180,0xb0808009d6011531,0x4a9b0a])
    | 18 => (limbs [0x98000095154c0300,0x2101000008a20020,0x8a4a18800dd5611,0x45499450c0400e0b,0xc00004ca8082180,0xa98060000460c440,0x2084])
    | 19 => (limbs [0x1802758041504400,0x131100000c00aa80,0x30a620a800dd4614,0x11935504300e4a,0x1002186c92a80200,0xb080801d94309530,0x8e1b2a])
    | 20 => (limbs [0x1803750045002400,0x5401000004c9a880,0xb08a082601c9460d,0x7610135500400001,0x4c02282c98020a00,0xa880800006011531,0x6c8824])
    | 21 => (limbs [0x1800011545041300,0x5101000008c92a20,0x184aa00801d84351,0x17580454c0400e0a,0x50013ac01aa20200,0xaa008009d6111430,0x8e88c6])
    | 22 => (limbs [0x1803744015002400,0x415000002ca2860,0x804a8808011c3654,0x72518354404008e9,0x5000008a9aa20180,0xa880601c94314041,0x1aa4])
    | 23 => (limbs [0x1800018440500300,0x6300c00008a1aa20,0xb04a880800004615,0x55255003008e9,0xc01b24ca8082a00,0xa200600004105540,0xb26])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xa000018041504300,0x4400c039ac4a2860,0x2a6a88060000264d,0x71189450c1400002,0x1000004ca2820180,0xaa00801c94305540,0x8e3344])
    | 1 => (limbs [0xa0027580434c1400,0x1310c02284ca0020,0xb280082800004614,0x43499450c44008a1,0x90022a4ca2862200,0xa9806011d1005400,0x2088])
    | 2 => (limbs [0x18000180314c1300,0x9431000008c88c80,0x18a020a601c04354,0x9950104300002,0xc023a6712a80200,0xa182800002651430,0xe0b128])
    | 3 => (limbs [0x180154d855900400,0x4311000008c9aa82,0x26aa008010d6051,0x43589430c1400e62,0xc0000ca20060180,0xa080800000615630,0x6e3348])
    | 4 => (limbs [0x2007151835041400,0x4119000b8cd22860,0xaa2aa00800c4264d,0x1495010c300861,0x4c00006ca0020180,0x620060000450c010,0x3128])
    | 5 => (limbs [0xa000018035402300,0x4104c023ac4a9880,0x286a88080000460d,0x118504c43004ea,0x1000ba8012a20200,0xa9808009d650c010,0x8c9824])
    | 6 => (limbs [0x20000055254c0300,0x6300c023ac01aa20,0x9c8a082600005604,0x25519150c0400001,0x1003a86298220a00,0x22006009d6510530,0x32a8])
    | 7 => (limbs [0x1804701915002400,0x5100c00008a12a20,0x86aa00800006011,0xd425440300e0a,0xc01828a92a60200,0xa200600004049540,0x1aa6])
    | 8 => (limbs [0x200470c435500400,0x64010013ac00aa01,0x882aa00800d81615,0x10d450c43008e1,0xc013aca21a20200,0xb082800004645430,0x4e9b0a])
    | 9 => (limbs [0xa007250c35440400,0x4300c031ac4a2860,0x88a082600004645,0x18045402300003,0xc0398808aa80200,0x2982800001615640,0xe4a28a])
    | 10 => (limbs [0x200454d945040400,0x5400c02386c82823,0x84aa00800004105,0x4719a350404006eb,0x10023acd1aa23200,0xa082600dc6689540,0x2248])
    | 11 => (limbs [0x2000010415500300,0x11050013ac00aa60,0x2a6a880801d44150,0x464d92544040020a,0x5000008a1a820980,0xa182801896151430,0xcd3128])
    | 12 => (limbs [0x18000194410c4300,0x4100c0000820aa80,0x8a4a1860000464d,0x17514254c0400003,0x100000caa0860180,0xa804801013545540,0x8eb006])
    | 13 => (limbs [0x18000115154c0300,0x4008c00008a8a860,0x2a2218800004011,0x70518504c4400a4b,0x1000006ca2820980,0xb200800d5264d410,0x6e0b2a])
    | 14 => (limbs [0x2000019543100300,0x4100c00bac022a01,0x34a4a1880000454d,0x474d8118c14008e3,0x100000ac22460180,0x880601d8434d510,0x2302])
    | 15 => (limbs [0x20027518504c4400,0x51050013a8c1a801,0x30a0a086009d600c,0x470595010d400002,0x1003b086a0260a00,0x1806009d300d510,0x1b28])
    | 16 => (limbs [0x2004749950105400,0x5300c02322092a20,0x184a880800003051,0x11430041300eca,0x8c00006722820980,0x21a800004111500,0x8e932a])
    | 17 => (limbs [0x1800009935040300,0x6300c0000a4a8886,0xb24a880800004615,0x2755811900400e21,0x1001b8cd12a20200,0x2882800461049510,0x863288])
    | 18 => (limbs [0x200275805150c400,0x4104c0238c0a9286,0x306a08c800006151,0x37584450c14004ea,0x4c03928a2ac60a00,0xaa00800006010d40,0x4eb002])
    | 19 => (limbs [0x20072514338c1400,0x1305000bac021a82,0x86a18801c94510,0x99450403002eb,0x500000c4a1880180,0xa0048018d6251430,0x8e0326])
    | 20 => (limbs [0x1807111925440400,0x104c0000c222a60,0xb0ab182600004510,0x104d525440400000,0x4c00008c0aa80180,0xa082600006691410,0x3028])
    | 21 => (limbs [0x200470c1254c0400,0x4305002386a8aa80,0x8a880801de6251,0x72514338c14002eb,0xc0000c220220980,0xa882600003615610,0x2286])
    | 22 => (limbs [0x20000118304c0300,0x1430c03988caac20,0x86aa00600006114,0x10415500300002,0x1000004a8aa80180,0xb080801c54614131,0x4aa30a])
    | 23 => (limbs [0x18045589450c1400,0x5401000008212a80,0xb0ab080800d52545,0xd8154c03008c1,0xc02306a8aa80200,0x988600001615610,0x230a])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x180404d525500400,0x5401000008c1aa80,0xb2a021a8011c614d,0x27518350404004c8,0xc0000c2a2820980,0xa182800002545430,0xe2b128])
    | 1 => (limbs [0x2004718135440400,0x314c013aca18a23,0x2a4a980600002654,0x10d51101300002,0xc0388c4a1882a00,0xaa0060000264c010,0x2086])
    | 2 => (limbs [0x2003758015402400,0x5101001b2c212a80,0x328a1806011c3049,0x175805250c400001,0x8c00002c2ac80180,0xa188800001545433,0x82b028])
    | 3 => (limbs [0x20047580314c1400,0x540100388c0a9286,0x32672006011c3645,0x73589450c1400002,0x5001bac020a80a00,0xa080801c94510530,0x8a9328])
    | 4 => (limbs [0xa000018035500300,0x5009003806298220,0x2a2a9806009d6011,0x3715944802400002,0x1002382caac60200,0xa8048011d3385540,0x4eb006])
    | 5 => (limbs [0x2004549935040400,0x54010013a6022a20,0x34a0988801043549,0x47499350464008eb,0x100000820aa60180,0xa19c8009d4614131,0x8e0b20])
    | 6 => (limbs [0x2000009935040300,0x4314c00aa8c2ac60,0xb28a082600004550,0x4718525500400001,0x1000002c02a67180,0x988601c43655640,0x230a])
    | 7 => (limbs [0x2007250c41441400,0x41050023ac2a9286,0x2a20880600d86151,0x27518510c1400002,0x4c00008c08220180,0xa182800004614430,0xc6b128])
    | 8 => (limbs [0x2007250c45402400,0x61050033860a2a60,0x326a0806011d3615,0x3719a5250c400002,0x100038cd22862200,0x61828019c3051530,0xea21a8])
    | 9 => (limbs [0x200670c145440400,0x51010023ac00aa01,0x8a2aa008005d3011,0x275804350c4008e1,0x10013ac022a62200,0x62006011d2545530,0x3028])
    | 10 => (limbs [0x1802758041501400,0x414c00002aa2a60,0xb223182800002654,0x454d8558404008e2,0x50012a8c2ac60200,0xa180801cd6251430,0x2aa322])
    | 11 => (limbs [0x1800010541041300,0x4310c00006c92a80,0x3062200600004151,0x30495154c0400002,0xc00b8cd22820a00,0xaa0060000264d441,0x1aa4])
    | 12 => (limbs [0x1800009935104300,0x5404c00008212a20,0x3280080600006010,0x11815500300001,0x1000008c2ac20180,0xa8808011c314d540,0x8e9806])
    | 13 => (limbs [0x20063584450c1400,0x511900392861aa80,0xa8a0826009d3601,0x15499150c0400003,0x900382860aa80200,0xa9808011c3651411,0x4ea008])
    | 14 => (limbs [0x200000d945040300,0x4311002326c92a20,0x86aa00601052651,0x11855900300002,0x1000006a8a880180,0xa8806011c6689510,0x826])
    | 15 => (limbs [0x18000184450c1300,0x5101000008a8aa60,0x28a188801c94311,0x3719a501054008ab,0xc0238209aa20200,0xa988800006011530,0xe4a188])
    | 16 => (limbs [0x20017580434c1400,0x630500388809aa80,0x8c4aa008011d1615,0x174c0350024008e8,0xc02386212a80200,0x8060000400d510,0x3286])
    | 17 => (limbs [0x180410d515500400,0xe009000006012a20,0x30a09888011d560c,0x37500254404004ea,0x1000008c18260180,0x6a028019c1051510,0xe4a988])
    | 18 => (limbs [0x1800019541100300,0x100c00008a8aa60,0x348a082600001650,0xd950104300003,0xc00002c98020180,0xa880800006005530,0x20a2a4])
    | 19 => (limbs [0x1800015940040300,0x5401000006a0aa80,0x128a182801d94309,0x18141100300e63,0xc0000c029286180,0xa98080000604d441,0x4ea002])
    | 20 => (limbs [0x20045059400c1400,0x6401003b28612a80,0x2a2a980600953615,0x63589450c1400002,0x100238cd12a60200,0xaa008009d4505530,0x2e9a84])
    | 21 => (limbs [0x1807650c25500400,0x4310c0000c622a60,0x28a182800006051,0x72514434c1400c4b,0xc0000c2a2820980,0xa08080000404d540,0x8e9326])
    | 22 => (limbs [0x1803651525440400,0x5401000008c9a820,0x306a082801d84045,0x4719530441400e0a,0xc023a6a12a20200,0xaa00800002650030,0xe4a182])
    | 23 => (limbs [0x98027558448c0400,0x540100000cd22820,0xb0231808011d668d,0x37558119004004ea,0x1002382092a20200,0xaa00600d51615640,0x2182])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x1804755833840400,0x5100c00006a8aa80,0x806a004800004549,0x45189430c14008e9,0xc013aac19c20200,0x21a800006510d10,0x6e932a])
    | 1 => (limbs [0x2000018135104300,0x1400c033a6012a20,0x3060880600006310,0x17500454c0400002,0x5002922ca8086200,0x8826009d6010510,0x2288])
    | 2 => (limbs [0x1800011950105300,0x5300c00006c28282,0x184aa00600004605,0x2758035504400002,0x4c00008622820980,0xa082600004654031,0x30a8])
    | 3 => (limbs [0x9803758045440400,0x5401000008a2ac20,0x326a0806005d600d,0x7251830402400002,0x9003988092a80200,0xa8808005d600d500,0x8e0826])
    | 4 => (limbs [0x200274d8118c1400,0x44010022a2ca2860,0x284a980600d5164d,0x3749945040400002,0xc00b8cd28086a00,0xa080800003045530,0x6aa326])
    | 5 => (limbs [0x200001804350c300,0x5300c012a0c2ac20,0x24aa00800004005,0x18145041300e22,0x900000869a882180,0xa08601c94311411,0x1b0a])
    | 6 => (limbs [0xa000011815500300,0x54010023a2c19c20,0x30ab080601182545,0x25458558c0400002,0x100238608aa60200,0x6a02801c44649510,0x2eb008])
    | 7 => (limbs [0x180430d525500400,0x5100c00008c0a801,0x3020804600003649,0x3758045402400002,0x10013a8022801200,0xb0808011d5604630,0x6aa30a])
    | _ => 0
  | _, _ => 0
private def cut1At5 (i : Nat) : Nat :=
  (cut1At5Blocks (i / 192) (i / 8 % 24) >>> (51 * (i % 8))) &&& 0x7ffffffffffff
private def cut2At5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x1803751415480400,0x200c0000801aa40,0x22a90080000264c,0x180355003008e1,0x500000c622a45180,0x2a108011c650c120,0xe0212a])
    | 1 => (limbs [0x20000115430c9300,0x130500138cd28a84,0xb28a100601d44350,0x10c35500300001,0x500000ac19c80180,0xaa00801146150820,0x4e9b02])
    | 2 => (limbs [0x2000015940080300,0x8304c0238ac91401,0x3260102800004514,0x11535480300ea2,0x100138aca2401200,0x72008005d6010d42,0x2eab06])
    | 3 => (limbs [0x1800011835480300,0x421000004ca0060,0x28a900801453654,0x3715922802400ce1,0x1002184a8aa80200,0xa9808011c3049530,0x6ea004])
    | 4 => (limbs [0x20073119154c0400,0x5400c00ba8022a40,0x2884102800004209,0x188450c1300e2a,0x8c038a841aa80200,0xa90060000460c100,0x2008])
    | 5 => (limbs [0x2007150835500400,0x4304c0138cd0aa60,0x4a980800006351,0x76109404814008eb,0x1000ba8022a60200,0xaa00801d94205520,0x8e1322])
    | 6 => (limbs [0xa004715933802400,0x4200c01bac021240,0xb280182800003651,0xd8450813008a0,0xc00008a92a60180,0xa980800006311530,0x60a2a4])
    | 7 => (limbs [0x2002750035480400,0x52010012a2c92860,0x346a9148019d3005,0x10c155003002eb,0xc0000c620260980,0xaa00600002549440,0x2186])
    | 8 => (limbs [0x20000099450c0300,0x1300c023a6c02a45,0x306aa0060000460c,0x19a450c1300002,0x4c01aa2c9a840200,0x9100600004314042,0x2b08])
    | 9 => (limbs [0x980000d950109300,0x4401000008a20060,0x306a102600951649,0x45498558c0400002,0x8c03826c22840a00,0xa99080000354d422,0xe2a108])
    | 10 => (limbs [0x2000005935100300,0x324c01322ca2860,0xb0a0a10600004654,0x11835500300001,0x1000008c18240180,0x42006005d6014943,0x2b28])
    | 11 => (limbs [0xa0000180450c1300,0x53010038a8a11440,0x822a980601193045,0x17498558c8400001,0x4c0132808aa80200,0x21a800003615642,0x4e8b2a])
    | 12 => (limbs [0x200474595010d400,0x63010013a2ca2860,0x64902801c84655,0xd84490c3002eb,0xc00bac012a01200,0xa190600006011520,0x3028])
    | 13 => (limbs [0x18015498558c0400,0x4338c0000aca0060,0x3060980600004311,0x724d845081400002,0x5000006ca0060180,0x1926005d2615643,0x232a])
    | 14 => (limbs [0x18037099154c0400,0x4320c0000c428286,0x86982800006151,0x10c254c03002eb,0x500000861aa80180,0x4200601896151420,0x2306])
    | 15 => (limbs [0x20000114400c1300,0x9205000ba6022a40,0xa842008005d6010,0x2755833900400eab,0x9002324c8aa60200,0x4200601c54211422,0x1aa8])
    | 16 => (limbs [0xa00264d515500400,0x4339001b8c2a2840,0xb064202601191649,0x2711251508400002,0xc00008a92860180,0x7210800006510020,0x2eab06])
    | 17 => (limbs [0x20000194400c0300,0xc304c02386728a84,0x3280102800004510,0x40495155004008a1,0x4c0238cd28a84200,0x10260000450c930,0x2286])
    | 18 => (limbs [0xa00000c035002300,0x920500382c422860,0xaa4180601d4464c,0x3758042508400003,0xc038086a8a84200,0xa980800004305520,0x8c92a2])
    | 19 => (limbs [0xa00000d525500300,0x10090038a8a21240,0x4a004601c54608,0x67500154c0400001,0x100000ca21064180,0x62006019d400d520,0x32a8])
    | 20 => (limbs [0xa0043585420c1400,0x9400c03a886a1060,0xb24a20060000650c,0x10c25500300001,0x4c0392c2a2840a00,0x4102800006311430,0xea2128])
    | 21 => (limbs [0x2000010c25500300,0x532100238648aa80,0x8a0048005d6011,0x254d9251004004ea,0x5000006c0aa40180,0x212801d8324c120,0x6c8b2a])
    | 22 => (limbs [0x9800018542100300,0xd404c0000c6a2860,0xb267004800006010,0x59400c03004e2,0x4c0000860aa80180,0xa98080000450c930,0x2ea284])
    | 23 => (limbs [0x2004358545081400,0x4205000ba601aa40,0xb064202801896151,0x10125500300e2a,0x9000008628a84180,0x1928011d2601533,0x8e8b2a])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x1807151432081400,0x4229000008622a60,0x822a9808011c668d,0x70185450814004c9,0xc00ba4c19c40a00,0xa900800004608120,0x4eb006])
    | 1 => (limbs [0x18027514154c0400,0x9205000008c9a845,0x9884a02601c54510,0x338c1154c0400002,0xc0000861aa80180,0x5102800002505540,0xe2a284])
    | 2 => (limbs [0x1807610d4548a400,0x5201000008a9aa40,0xaa2aa00801c5420d,0x11915480300861,0xc0000c022a60180,0xa100600004654830,0x1b28])
    | 3 => (limbs [0x980174d425500400,0x9205000008a19060,0x108a900801c14310,0x3750045480400e2b,0xc00008a21060980,0xaa0060000454d520,0x2306])
    | 4 => (limbs [0x1807150845480400,0x43500000860aa60,0xb0ab200800991654,0x46098558c04002a9,0x1002106a8aa80200,0xa900601124254542,0x3106])
    | 5 => (limbs [0x980000595010d300,0x4305000008a11460,0xb2a02128018d6051,0x4719a500c9400861,0x10023ac019240a00,0x4980800dd2505540,0x2eb288])
    | 6 => (limbs [0x2007151432481400,0x4304c023aac11401,0x3064200800006351,0x11535480300e0a,0xc0000c021a84180,0xaa0080000460d540,0xe42024])
    | 7 => (limbs [0x2006258545081400,0x52050038a8c10240,0xaa4a2006011d668d,0x10c45081300001,0x4c00baca19280200,0xa90060000600c930,0x3188])
    | 8 => (limbs [0x20071518254c0400,0x8305000bac01aa84,0x248a182601146150,0x7150825500400002,0xc023ac2a9080a00,0x902600004205540,0x2306])
    | 9 => (limbs [0x1800011935080300,0x6400c00008612a80,0xb08a102800002615,0x450d9400c1400e29,0x5000002ca0040180,0x5182601c96151420,0x2284])
    | 10 => (limbs [0x18000115154c0300,0x5339000006c2ac60,0xb28a180801c56211,0x27558448c04008a8,0x10038a8c28264200,0x6982600dd6011530,0x2288])
    | 11 => (limbs [0x2007650815500400,0x5201000ba8c1a840,0x2a6a9006005d600d,0x118504c8300002,0x50022ac2a2864200,0xaa00801c86151420,0xe2a104])
    | 12 => (limbs [0x1800018552100300,0x120500000c622a40,0x348a182801c5450c,0x17558229004006e3,0x5000006a12a80180,0xa006010d6050830,0x1aa8])
    | 13 => (limbs [0x18027500154c0400,0x5401000004a0aa60,0x4aa008011c2645,0x185421003006eb,0xc0000408aa40180,0xa200600004545530,0xb24])
    | 14 => (limbs [0xa004759a25500400,0xe2010013a2ca8064,0x2842006005d560c,0x4758035480400003,0x10038a8a19240a00,0xa900800814545520,0x8e9802])
    | 15 => (limbs [0xa000018c40500300,0x54010038aa421280,0x30609806011c3645,0x118504c8300002,0x5000008c19280180,0xa0048011c564ce20,0x2e9004])
    | 16 => (limbs [0xa000018542100300,0x324c0312c0a2840,0x22aa00800003654,0x4545945080400e42,0x1000006a9a880180,0x1008005d5611220,0x2eb288])
    | 17 => (limbs [0x18071588454c0400,0x5400c00008921a86,0xb2a0212800004309,0x174c0350024004e8,0x4c023a2c92867200,0xb100600006011532,0x1b0a])
    | 18 => (limbs [0xa0000095154c0300,0x2201002282ca0040,0x2a4218600dd5611,0x115450c0300003,0x100000a2a8084180,0x41806011c3205540,0x30a8])
    | 19 => (limbs [0x2000018042508300,0x1321000bac012a80,0x30a6212600dd4614,0x474d551508400002,0xc0000861aa80180,0xb100800006550c30,0x8e1b2a])
    | 20 => (limbs [0x1803750045002400,0x5400c00006c0aa80,0xa8a10280000460d,0x76101355004006c3,0x5002284c98040a00,0x9006005d6011532,0x1aa4])
    | 21 => (limbs [0x1804558545081400,0x5201000008a8aa40,0x286200601d84351,0x27580454c0400003,0x4c0000c01aa40180,0xaa00800006211430,0x8e9146])
    | 22 => (limbs [0x2003748025002400,0x4250013a8c0aa60,0x32601006011c3654,0x11835480300002,0x4c022a6a8aa40200,0xa900600004314042,0x1aa2])
    | 23 => (limbs [0x2007158840500400,0x6301000ba8a1aa40,0x326a100600554615,0x9915500300002,0x1000006ca8084980,0xaa00801c54209540,0x4e9a82])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x9801758042508400,0x5400c0000c6a2860,0xaa2a900800003505,0x188450c13008c9,0xc00002ca2840180,0xb200600004309540,0x230a])
    | 1 => (limbs [0x98000180434c1300,0x1321000008a20040,0xb280102801c54614,0x10d450c83008a1,0x9000008aa2864180,0xa9808011d2009400,0xe2a108])
    | 2 => (limbs [0x20017580324c1400,0xd430c023a450aa80,0xb2a0212800006010,0x18051508300860,0xc00008c99c80180,0xa182600001651430,0x3028])
    | 3 => (limbs [0x200254d855900400,0x43210023a6ca8a84,0x26aa008010d6051,0x10d430c1300e62,0x1000baca20060200,0xa100800550615630,0x6e3348])
    | 4 => (limbs [0x2007251835081400,0x4228c0138cd22860,0xaa4aa0080000320d,0x595010c300861,0x5001ba800aa40200,0xaa00601c5450c020,0x2182])
    | 5 => (limbs [0x9801758035402400,0x4205000008ca9880,0x286a900601c5460d,0x71518504c8400002,0xc00004ca0040180,0x98060000650c020,0x22a6])
    | 6 => (limbs [0x20000099154c0300,0xa3010023ac01aa40,0xa8a1028005d5608,0x119250c0300673,0xc03a86498240a00,0xaa00800006510930,0xeca102])
    | 7 => (limbs [0x1804701925002400,0x5201000002ca2840,0x106aa008005d6011,0x5935080300e0a,0xc000060a2a60180,0xa200800004045540,0x6a8b26])
    | 8 => (limbs [0x180470c835500400,0x640100000c012a01,0x904aa00800d82615,0x43585450c84008e1,0x100000ca21a40180,0xb1026011d2605530,0x1b0a])
    | 9 => (limbs [0x9800010c35480300,0x530100000c6a2860,0x108a1028011d2505,0x1758045402400e2b,0x1003988092a80200,0x4982600552615640,0x228a])
    | 10 => (limbs [0x200454d945080400,0x5401002386c82845,0xb2a4200601c54209,0x4719a35080400001,0xc023acd1aa45200,0xa102800003615640,0x8930a8])
    | 11 => (limbs [0x1804209515500400,0x120500000c012a60,0x2a6a900801d44250,0x1153548030040a,0x4c038a8a1a840a00,0xa182600006251430,0x3348])
    | 12 => (limbs [0x20071594420c8400,0x4201002104c8aa80,0xaa421860119164d,0x99450c0300003,0x1003b2840aa60200,0xa804801013549540,0x8eb006])
    | 13 => (limbs [0x20046499154c0400,0x40090022a2c92860,0x2a42186005d4011,0x70518504c8400003,0xc01b2c2a2840a00,0xb20080000354d420,0x6e132a])
    | 14 => (limbs [0x2007650c15500400,0x42010013ac022a01,0x30ab21860115164d,0x474d8228c1400002,0x1000baac22460200,0x900801d8434d520,0xe2a304])
    | 15 => (limbs [0x18000118504c8300,0x9204c00008c1a801,0x2a2a1080000600c,0x470995010d4008e3,0xc03b086a0260a00,0xa98080000300d520,0x6ea002])
    | 16 => (limbs [0x1800011950109300,0x5301000008a90240,0x2a86100600c14545,0x4505930081400003,0x90019cc2a2840a00,0x21a601c54211500,0x232a])
    | 17 => (limbs [0x180000d415480300,0x530100000c2a9086,0x106a9006011c6685,0x15822900300003,0xc00006c2ac40180,0x4902800002288120,0x863288])
    | 18 => (limbs [0x180001805250c300,0x4205000008c28286,0x306a114601c96151,0x37588450c1400002,0x5000008a2ac60980,0xaa006005d6010d40,0x3004])
    | 19 => (limbs [0x20000114338c1300,0x1304c013ac021a84,0x86a18800004510,0x114154803004eb,0x4c0000860aa80180,0xa004800006351430,0x8e0326])
    | 20 => (limbs [0x2000018845480300,0x2050038ac422a60,0x30ab182801c54510,0x81354803002e9,0x50038a8c12a80200,0xa1028019a6151420,0xe0b0a8])
    | 21 => (limbs [0x20000118304c0300,0x4304c02386a92a80,0x8a900800006691,0x114338c13004eb,0x10038ac420240a00,0xa902800553615620,0xe2a286])
    | 22 => (limbs [0x200470c1154c0400,0x1431003988caac40,0x106aa00801c56214,0x7150825500400e2a,0x1000004a8aa80180,0xb100601c94614132,0x230a])
    | 23 => (limbs [0x18000115450c1300,0x5400c0000c2a1080,0xb0ab100800003549,0x37099154c04008c1,0x1002306a92a80200,0x9908009c6685520,0xe2a30a])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x2000010135500300,0x5401002386a8aa80,0x32a021a6011c624d,0x11835080300001,0xc0312c2a2840a00,0xa182600001649430,0x3128])
    | 1 => (limbs [0x1804718135480400,0x324c0000ca19245,0x322a980600001654,0x4358552101400002,0xc0000c421884980,0xaa00800003005520,0xe2a106])
    | 2 => (limbs [0x1803758025402400,0x1200c00006aa9080,0x282a98060000460c,0x995010c300002,0x900138cd0aa80200,0xa190800951649433,0x84b028])
    | 3 => (limbs [0x18047580324c1400,0x540100000c428286,0x9c2aa008011c3649,0x18d450c13008e9,0x4c01bac021280a00,0xa100600004510930,0x22a8])
    | 4 => (limbs [0xa001758035500400,0x5008c03806498240,0x322a980800006011,0x37159448024008c9,0x1002384caac60200,0xa8046011d3389540,0x3006])
    | 5 => (limbs [0x1800011535080300,0x5400c00006022a40,0x34a099080000420d,0x1193508a3008eb,0xc038a8412a60200,0xa19c800004614132,0x8e1320])
    | 6 => (limbs [0x2000005935080300,0x83250012a8c2ac60,0xa8a102801156150,0x118525003006eb,0x1000ba4c02a67200,0x990801c83655640,0xe2a30a])
    | 7 => (limbs [0x1800010c42481300,0x4205000008ca9286,0x22a900800d86251,0x118520c13008c9,0x500238408aa40200,0xa182601c54614830,0x31a8])
    | 8 => (limbs [0x2000010c45402300,0x62050033860a2a60,0xb26a1008011d3615,0xd85590c3008e8,0x100038cd22864200,0x61828019c3051530,0xea21a8])
    | 9 => (limbs [0x200670c145480400,0x52010023ac012a01,0x924aa008009d3011,0x1804350c3008e1,0xc0000c022a64180,0xaa00800004549530,0xe0a182])
    | 10 => (limbs [0x2000018042501300,0x424c01328a8aa60,0xb245182800001654,0x454d8558804008e2,0x4c00008c2ac60180,0xa180800006351430,0x4aa324])
    | 11 => (limbs [0x1804258542081400,0x4321000006a8aa80,0x3064200801096151,0xc1254c0300e2a,0xc0138cd22840a00,0xaa00600003614542,0x1aa2])
    | 12 => (limbs [0x180000d451508300,0x940500000c2a1040,0x2a9006005d6010,0x4709515500400002,0x100238cd0aa40200,0xa9008011c324d540,0x8e9806])
    | 13 => (limbs [0x18063588450c1400,0x5228c0000861aa80,0xa8a102800003601,0x95250c0300c4b,0x9003828612a80200,0xa9806011c3651422,0x2008])
    | 14 => (limbs [0x1803645945080400,0x4320c00008a9aa40,0x106aa00800004251,0x4719a15500400e2a,0xc01aa2c92880200,0xa900800004615620,0x409aa2])
    | 15 => (limbs [0x20071588450c1400,0x5200c02324c8aa60,0x28a190800004311,0x3719a501094008ab,0x100238409aa40200,0xa9906005d6011530,0x2188])
    | 16 => (limbs [0x20027580434c1400,0x630500390809aa80,0x32452006011d2615,0x274c035002400002,0x1000008c19080180,0x1008005d400d520,0x2eb286])
    | 17 => (limbs [0x180420d525500400,0xe009000002c98040,0x30a09906011d560c,0xd940080300002,0x100238608aa60200,0x6a026019c2051520,0x2988])
    | 18 => (limbs [0x2007650815500400,0x52010022a4a8aa60,0xa8a1028009d4005,0x3758051508400ef3,0x10013a600aa40200,0xa9006005d6009530,0x1028])
    | 19 => (limbs [0x2006750015480400,0xc400c01b04c8aa80,0x188a182600006550,0x7050815500400003,0x1000002ca8086180,0xa980601c13614542,0x2004])
    | 20 => (limbs [0x18045099400c1400,0x6400c0000caa1880,0x322a980800003615,0x18d450c13008c9,0xc00008c2ac60180,0xa200600004509530,0x1326])
    | 21 => (limbs [0x2000019543100300,0x4321003988c8aa60,0x28a182601856051,0x114434c1300003,0x100392c2a2840a00,0xa100601013545540,0x2326])
    | 22 => (limbs [0x200000d545480300,0x54010023a6a0aa40,0x306a102801d84049,0x4719530481400e0a,0xc00008c9a840180,0xaa00600004005530,0x2184])
    | 23 => (limbs [0xa0000158448c0300,0x5401003bcc2a2840,0xb0451806011d668d,0x3755822900400002,0x1000008c10240180,0xaa00800d52615640,0x861322])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x2004755833880400,0x5200c01aa4a8aa80,0x806a004800004545,0x114430c13008e9,0x100000ac19c40180,0x21a6005d6510d20,0x1b2a])
    | 1 => (limbs [0x180704d451508400,0x540100000ac98040,0x822a900801cc4045,0x27500454c04008e1,0x4c00004ca8086180,0x902800006010920,0xe2a288])
    | 2 => (limbs [0x2004745950109400,0x5301001b8c0a8a84,0x182aa00601c54609,0x18035508300002,0x500218c2a2840a00,0xa102801191654032,0xe4b0a8])
    | 3 => (limbs [0xa003758045480400,0x54010038a8a2ac40,0xb02a9008009d600d,0x118304023008e9,0x900000c620280180,0xa9008009d600d500,0x8e1026])
    | 4 => (limbs [0x200000d8228c1300,0x44010022a4ca2860,0xb28a180600d5264d,0xd945080300000,0x100138cd28086a00,0xa100800c12545530,0x6aa326])
    | 5 => (limbs [0x180175804350c400,0x5301000000c2ac40,0x1080a006005d4009,0x6158145081400003,0x8c021a6c28a84200,0xa10800004311422,0xe29b0a])
    | 6 => (limbs [0xa007151825500400,0x5400c023a4c19c40,0x30ab100800004609,0x98558c03002aa,0xc02386092a60200,0x6a02800006211520,0x4eb008])
    | 7 => (limbs [0x2000010c35500300,0x5200c00ba8c12801,0x3040804800003545,0x3758045402400e2a,0x1000008022801180,0xb1008011d5608a30,0x6aa30a])
    | _ => 0
  | _, _ => 0
private def cut2At5 (i : Nat) : Nat :=
  (cut2At5Blocks (i / 192) (i / 8 % 24) >>> (51 * (i % 8))) &&& 0x7ffffffffffff
private def states6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xc92e5d80111c129f,0x57a00000729f4004,0x2507f0013937,0x2432bc0038c1a5e8,0x2102393e0012])
    | 1 => (limbs [0xd48f5b800003bc7f,0xd7ce29f652b3c005,0xfa3cab70021549,0x6c02dc00000c13f8,0x1c56f91e0032])
    | 2 => (limbs [0x23f800003c27f,0xd3e003582ea7c000,0x1020929f002313e,0x891fc005ec1a4b8,0x2316016e0000])
    | 3 => (limbs [0xef3f800de0baaf,0x96e00001069fc000,0x6c7f001803a,0xec029c006f9974f8,0x12b0dd76003e])
    | 4 => (limbs [0xed3f800e29daaf,0xcfe004222ea6c000,0xd7b589f0000048,0xc2ea6c00000183f8,0x1d86f93e0037])
    | 5 => (limbs [0x753f8004d85cbe,0x8f6000002f1fc000,0x6b912bd0000012,0xbc9dc006f0d7568,0x1ef5d54e0000])
    | 6 => (limbs [0xa33f800000127f,0xd3e003b0bfadc000,0x3b07f002133f,0x10997c008c5c5578,0x580e3295f20000])
    | 7 => (limbs [0x5d2b5d800ff04e9f,0xd6a001aa52af4006,0xe4958af0017535,0x67dadc004b9234f8,0x118fa002f])
    | 8 => (limbs [0x943a5b8010aa649b,0xd5e00000121fc007,0x8adf14acf001bb23,0x129fc007145d55b,0xe323d7a0000])
    | 9 => (limbs [0x5be4f800718bab9,0x56e0038a992ec007,0x10aa56bb001e524,0x6de2bc00002213f8,0x841cd760044])
    | 10 => (limbs [0xf08e57800002567f,0x56e000004b9fc006,0x769babd0017b1f,0x9c1ec00845bc478,0x2bcfe0000])
    | 11 => (limbs [0x2d3fa729925cdb,0x53e00000ee1fc000,0xb26e936f90021584,0x252a7c00002313fa,0x48fe0038])
    | 12 => (limbs [0x1313f800a391ebd,0x15e0042276a7c000,0x6991cbd001c967,0xc76a7c00854e35e8,0x1323ed360025])
    | 13 => (limbs [0x89be4f800bd9bab5,0x17a002ea0d2dc007,0xc0034970014726,0x7f9fc0051c915e8,0x17b1f56c0000])
    | 14 => (limbs [0x2223f8000002e7f,0xde00000421fc000,0xfc7f000001e,0x43eaec00789db4f8,0x1be3b53e0026])
    | 15 => (limbs [0x803f800002527f,0x8be000010417c000,0xb69ca5cdd000007f,0xdd1fc0084cac4fa,0x21535d7a0000])
    | 16 => (limbs [0xc5e55b8010abcab7,0x8fe000005b9fc008,0x6b936bd0000068,0xee927c00002253f8,0x17b1756e0046])
    | 17 => (limbs [0xf037578008e0e0bb,0x93f0f1ba4db74006,0x95946bb001e24b,0x652abc006f07d578,0x1753ed6e0037])
    | 18 => (limbs [0x55c9678010aa649f,0x1760046ee4abe318,0xa39dabd002314e,0x4a1fdc9715be678,0x440be0000])
    | 19 => (limbs [0x162f800bda72b7,0x56e004220827c000,0x3ae7f001751f,0x24cadc00785325d8,0x1c94c57c002f])
    | 20 => (limbs [0x20e3f800000967f,0xd4e004470127c000,0x470aa72db001800d,0x9b9fc006f8a54fc,0x6ccfe0000])
    | 21 => (limbs [0x1532578010994a9f,0x8fe003ca0d25c007,0x12c7f0000089,0x789fd392445d7d0,0x912213e0000])
    | 22 => (limbs [0xd4ed5b8006e94abd,0xd7a003ca7dadc005,0x1022729f001c938,0xa9cadc00724dd568,0x724fe003c])
    | 23 => (limbs [0x61135d800001207f,0xd7a001c63eaf0007,0xc00fab7001d038,0x81fc0065d324d8,0x1db7613e0000])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x1323f8000017a7f,0x8fe0038a3eabc000,0x1067f000002b,0x64daf4005ec405b8,0x1393d976001c])
    | 1 => (limbs [0x95976b80069922bd,0x57a00000781fe237,0x10a3b09f001474e,0x66caf4004e4155d8,0x12b1f576001c])
    | 2 => (limbs [0x6d2e4e800000987f,0x8f600000151fc005,0x4287f000004a,0x244a7c000002b378,0x1be26d3e0042])
    | 3 => (limbs [0x4d2b5d8000037c5f,0x5ba00000dd9bc008,0x2067f854e329,0x62ea6c004ac1a5d8,0x2e8fe0042])
    | 4 => (limbs [0xc52e4f800000a27f,0x97a002f64cadc008,0x8014a9f000d723,0x6e2abc007dd805b8,0x23138d7a0044])
    | 5 => (limbs [0x5c344f800f8b7cb7,0x53e002641baec006,0x95922bb0021372,0x149fc0084c1a4f8,0x84d7b26dae0000])
    | 6 => (limbs [0x94a45b800c0264b7,0xd4e001da2babc007,0x7d9aabd001c95e,0xe29bc0056d395e8,0x2213ed3e0000])
    | 7 => (limbs [0x8d2b5d800df0549f,0x5ae0028e302f4008,0x109b928f600fb29,0xd59fc004b9204f8,0x2237053e0000])
    | 8 => (limbs [0xe4fb6d8000016c6f,0x13e0042648a7e234,0xbaa72b70023140,0x739f4003745d5c8,0x1bc5d54e0000])
    | 9 => (limbs [0x14a3e80111b2e9f,0xd3e00000bf9dc000,0xf67194add001c565,0x399fc0049d244f9,0x2235d56e0000])
    | 10 => (limbs [0x61c55780108aea97,0xd5e0043c6ea74007,0xe2e4b7cd7001c53e,0xd09fc007141a57b,0xdd2457a0000])
    | 11 => (limbs [0xc03f800002747f,0x95e002ea1badc000,0x528e4bb001c72a,0xa1badc00856134f8,0x1c526d5e003c])
    | 12 => (limbs [0x8cd05e800bd9dab7,0x95e00000349f4003,0xc006eb7001bc06,0x1051fc00624ed5b8,0x74ee0000])
    | 13 => (limbs [0x60e15e800de11eaf,0x1760014a3c2bc007,0x118b829f000911c,0x64daf5d84e52e6d8,0x480fe001a])
    | 14 => (limbs [0x14ac578000010a7f,0xfe00001191fc007,0xde0baab0000017,0xa0d23c003b4d75e8,0x1bc0ad5e0038])
    | 15 => (limbs [0x8e3f801089369f,0xcfeec392df33c000,0xbaa72b6000003e,0xe5627c000002b3f8,0x2317954e0032])
    | 16 => (limbs [0x213f8000036a7f,0xfe001ba1bab4000,0xf2932b70000022,0xe71a74004b84c4f8,0xeb2953e0032])
    | 17 => (limbs [0xd3f800003e277,0xfe00000861fc000,0xa07f0000075,0xa52a5c00600fb4b8,0x2135ed2e003c])
    | 18 => (limbs [0x9cac5e800ba8fab6,0x1760024876a7c003,0x2a7f0013947,0x6a3a7631795976b8,0x12b3757a0044])
    | 19 => (limbs [0x749b7680109b389f,0xd7600000539fdc93,0x26c7f0012b48,0xed1fc0051c5d5e8,0x21538d3a0000])
    | 20 => (limbs [0x4d2b4f800e4a56ab,0x5ba0026447aec008,0x44e7f51cfb29,0x591fc000008c3f8,0x1be1753e0000])
    | 21 => (limbs [0x35974faea9c922f3,0x13e0042076a7c008,0x10891e9f0021376,0x634af400000613f8,0x1975e56e001c])
    | 22 => (limbs [0x83f80099094bb,0xd7a001c61bab4000,0x959bab90023139,0x648adc00000863f8,0x2e0fe002e])
    | 23 => (limbs [0xa8a55d800d78aeaf,0x93e003004cadc004,0xec35eaf002316f,0xa2eacc0088d835b8,0x2117613e002d])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x5d7b5b8000006a7f,0x55e00462a3a74006,0xb67f0021571,0xff1fc00845bc578,0x2348453e0000])
    | 1 => (limbs [0xb4e35e8fa1b834ce,0x96e0028e0d2f4003,0xa01dabd0017b06,0x191fc007252b578,0x17f28d6e0000])
    | 2 => (limbs [0x1133f8000004e7f,0x53e0026252a7c000,0x9295936eb0021583,0xd21fc000006d3eb,0x801e15e0000])
    | 3 => (limbs [0xf8374f800001ea7f,0x56e0037c1ba3c006,0x1088fa9f001803b,0x844abc00580e35c8,0x2022953e0037])
    | 4 => (limbs [0xf1755b8000000e7f,0x4ee00000311fc006,0x33e7f000005b,0x7dadc00795d85b8,0x8e0fe0030])
    | 5 => (limbs [0x45bc4fb92bd936e7,0x5560044675a7c008,0xe4aeab7001bc4e,0x29727c000013c3f8,0xd0fe0045])
    | 6 => (limbs [0x55755b800001147f,0x53c004623b2bc008,0x8e7f0012e1f,0x48a7c004e4315d8,0x158fe0042])
    | 7 => (limbs [0x8c7d5e800001285f,0xd6e000001517c003,0x111a009f001905e,0xa2eacc006f81a4f8,0x2317493e003c])
    | 8 => (limbs [0x4d974f800001e67f,0x53e002644caec008,0x6586ebd0012e1f,0x371fc0071597478,0x47cfe0000])
    | 9 => (limbs [0x1b93f800c007cb7,0x8fe0037c3ea7c000,0x1267f0000013,0xa2eadd97600a56b8,0x490fe003c])
    | 10 => (limbs [0x4ced4f8008502abb,0x8fe000004e9fc008,0x2547f000002f,0x2992ec00002113f8,0x21d35d7a0027])
    | 11 => (limbs [0x40374f8000035e7f,0x8fe003ca7badc004,0x10986e8f000006b,0xa7da3c00002083f8,0x12b265760038])
    | 12 => (limbs [0x543f8000022e7f,0x53e000008a1fc000,0x1008629f0012e24,0xe2eae400001383f8,0x17b17566001a])
    | 13 => (limbs [0x54b25f00108b929f,0x14e0025c7da7c008,0x108b369f001c560,0xee9fc00001d93f8,0x1712396e0000])
    | 14 => (limbs [0xc4ed5b800ec1aebd,0x57600000181fc005,0x927f000ed0c,0x61ba9c00000143f8,0x2114e536002f])
    | 15 => (limbs [0x29005e800929f6be,0x16e003ca76adc005,0x52826be001c560,0xdc1fc00845755b8,0x180fe0000])
    | 16 => (limbs [0x2003f800b99f6b7,0xd6e0037c48a7c000,0x118aeab7001805d,0xe7db74000006f3f8,0x4acf718a8])
    | 17 => (limbs [0x85974f8011ba72bb,0x55e00000509fc008,0x62cb834cf001bc6e,0x652af4002c8135f4,0xe30dd7a001b])
    | 18 => (limbs [0x1e83b800e2900af,0x95e0041252a7c000,0x99100bb0008921,0x6d9f4004c89b5d8,0x6b0be0000])
    | 19 => (limbs [0x5d475e8010ab00b7,0xbe00000d69fc006,0x2087f0000085,0x2e4a5c008447d4f0,0x2111753e003e])
    | 20 => (limbs [0x1f3f800c0034b7,0x8ee00000ea9fc000,0xec256bb000000f,0x797c0084c994f8,0x498fe0000])
    | 21 => (limbs [0xc85d5d800a3936bd,0x93e000003f9fc004,0x111c229f002356f,0xe21fc00000182f8,0x12a265760000])
    | 22 => (limbs [0x1983f800ec0ecaf,0x976003b0baadc000,0x3b67f001974c,0xe952ec00760705d8,0x278be0032])
    | 23 => (limbs [0x1c73f800e29c6ad,0x93e0028e52af4000,0xac9bab9001dd6f,0xca3af4000015b3e8,0x1750dd4e002b])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x80e35e800003767f,0xcfe000011b9fc005,0xf66e936f50000081,0x6f2adc00000793fa,0xd723d7a0044])
    | 1 => (limbs [0xe49b5b8010886e9f,0xd7a004630127c005,0xa38fabc0022335,0xa2eacc0036c995e8,0x698fe002e])
    | 2 => (limbs [0xe4aa5d8007d9c6bd,0x4fe00000079fc004,0x10981e9f0000022,0x652aec00000be3d8,0x17b4ad6e0025])
    | 3 => (limbs [0xa5738006a91ebd,0x976000008d9fdf76,0x4307f0012b23,0x63d27c008545a4f8,0x1c8fe0044])
    | 4 => (limbs [0x1db2f800003687f,0x59e00000a01f4000,0x1089aebd845bc24,0x879fc0080437478,0x1321f5740000])
    | 5 => (limbs [0xd1bc57800000507f,0x4f600300402dc008,0x36c7f0000013,0xe2eae4000009b3f8,0xd71f57a0028])
    | 6 => (limbs [0x2c3756800b68bab7,0x536001f65527c003,0x92df136cf0012e17,0xe1bab4004e4d75cb,0x1c951d7a001a])
    | 7 => (limbs [0xf0a557800ec300b7,0x55e0030071ad4006,0xe29c6bd001c517,0x6a9f4004c837558,0x23765d3e0000])
    | 8 => (limbs [0x94a55b800400e4bb,0xd7a00446852ec007,0x1089f69f000ed34,0xe3eaf40035cd45e8,0x1130c5760028])
    | 9 => (limbs [0xb5755ba566e936f9,0xd72002f6472dc008,0x99034bb0013238,0xf895c0051ca54e8,0x1e51f56c0000])
    | 10 => (limbs [0x483f800de32eaf,0x93e0043c6eaf4000,0xeb392af002112a,0xce2dc005cca55b8,0x2d4fe003d])
    | 11 => (limbs [0xc5a6578000005e7f,0xd3e00000e61fc008,0xe49aebd0020d3e,0x292f8005cc8f5b8,0x624ee0018])
    | 12 => (limbs [0x8f3f8fa2e834da,0x97a0034c0babc000,0xdf2729f0015b4b,0x6a3af400000113f8,0x21428d3e0044])
    | 13 => (limbs [0x5c916e800d60ba9b,0x53e0025676aee113,0xe2b2eaf001db72,0x161fc00001843b8,0x84539245b60000])
    | 14 => (limbs [0xb8374f800f2936b7,0x8fe0030048adc004,0x2727f000002a,0x5a1fc0078d475e8,0x2315ed6e0000])
    | 15 => (limbs [0x612e4f801040ae9f,0x4fe00122292f8007,0xcba649f000002a,0xabaa5c006f87d4f0,0x2f0fe0045])
    | 16 => (limbs [0x43f801099babd,0xcfe000011a1fc000,0x78ba922e70000070,0xc13a7c00001193fb,0x13238d7a0037])
    | 17 => (limbs [0x5d396d800004667f,0x96e00001079fe236,0x111a5c9f001832a,0xcc9fc00001103f8,0x1712456e0000])
    | 18 => (limbs [0x24b85f000bd922b7,0x576000001d1fc007,0x1fa7f001d44e,0xd81fc00002093f8,0x12e1753e0000])
    | 19 => (limbs [0x2042f800002007f,0x576003004dadc000,0x17e7f000fb05,0x841fc00001d23f8,0x15b4e53a0000])
    | 20 => (limbs [0x245a4f800e69aebd,0x93e003b69ca7c008,0x118c229f001972a,0x452b6c0065d804b8,0xdd1f5790aa6])
    | 21 => (limbs [0x95c95b8000004c7f,0xd7a00446e927c007,0xcba80bd0019736,0x251fc000011a3f8,0x100ee0000])
    | 22 => (limbs [0x8d475c8000001c7f,0x57a00462992ec008,0x1c27d0015937,0x275a7c00000433b8,0xdd0693a0044])
    | 23 => (limbs [0x1253f800cba4abe,0x15e0046275a7c000,0x147f002156f,0x271af4005d4895b8,0x474fe0027])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x74da5e8010e9ae9d,0x4ff11a8e7db74003,0x1088349f0000048,0x889fc00000c23f8,0x17b2116e0000])
    | 1 => (limbs [0x941d5b80098a5c9f,0x13e0033852a7c007,0xf286ea70022367,0x80d23c004ac4d5d8,0x278fe0037])
    | 2 => (limbs [0x55804b800958faba,0xd6e00000061fc008,0xe0a72be0017510,0x452a7c00725c5578,0x804be003a])
    | 3 => (limbs [0x409b4f800000f07f,0xd3e00000d29fc008,0x33c7f0009b20,0xa4dadc005d45d5b8,0x1323ed76002e])
    | 4 => (limbs [0x94ed5f00111a629f,0x5760036a3b2bc004,0x8ac014ae70012b17,0xe98af40084d7b5bb,0x728fe0028])
    | 5 => (limbs [0xf13957801010689f,0x57a004626eaf4006,0x5c7f000e324,0x652be40084dc9578,0x2114e576991c])
    | 6 => (limbs [0x1153f800de1ecaf,0xfe003786baf4000,0xf0b8aaf0000016,0xca3af400001ac3f8,0x8c5c93ed9e003a])
    | 7 => (limbs [0x25be67800970349f,0x53e00000321fe317,0xcba5c9f002134e,0xd41fc0051c465e8,0x2311e93e0000])
    | 8 => (limbs [0xd56f5b800001587f,0x8fe0028e75af4005,0xbd86eb70000016,0xae0adc0035c375e8,0x34cfa003c])
    | 9 => (limbs [0xc8fb4f8000020a7f,0x8fe00000e29fc004,0xf67f0000007,0xc7b27c0000028378,0x3b8fe0037])
    | 10 => (limbs [0x8637800004487f,0xdae001f65627c000,0x1065f8b97b26,0x1081fdd872539758,0xdd33d7a0000])
    | 11 => (limbs [0x8dc757800fcbcab7,0xcfede27248bac008,0x1227f0000018,0xce1fc00001d33f8,0xd70693a0000])
    | 12 => (limbs [0x8ca56e800ec1babd,0x95e00446992ed973,0x929d6be001c56f,0xa142bc0036c9b5e8,0x758fe0038])
    | 13 => (limbs [0x1e23f80111b7c9f,0xde716aea48b5c000,0x9a7f5ed2b26,0xe39bc00000703f8,0xfb1693e0000])
    | 14 => (limbs [0x8c805e801040ba9b,0xcfe000001c9fc003,0x6b8dabd000002e,0x24db3c002947a4f8,0x1973757b09b9])
    | 15 => (limbs [0x1d3f5e8006e932bd,0xd5f11a729736c005,0xba83497001c905,0x1021fc00854aa4f8,0x1bb3ed5e0000])
    | 16 => (limbs [0x5cd75eb786b922ed,0x96ef7aea48b9c006,0xe29f69f001755c,0xae2a3c0088cdd5e8,0x12e2953e0042])
    | 17 => (limbs [0x745d5e800002e277,0x59e003127dadc003,0x10aa5c9f7159729,0xe48bd400000cb3e8,0x2378553eba9a])
    | 18 => (limbs [0x882f800001727f,0x17a003929727c000,0x67f000dd21,0x1c1fc00000a03f8,0x704fe0000])
    | 19 => (limbs [0x1c1a4e8008806e8f,0x17600000411fc005,0xe47b001382b,0xec02dc00000533f8,0x4c92e295b60032])
    | 20 => (limbs [0x1395b8009c946bb,0xd5e0037c7da7c006,0x7194af5001c948,0x26eaf0008a2134fb,0x855c52959e0039])
    | 21 => (limbs [0x573f800a386ebd,0x93e000002f9fc000,0xec264bb0019716,0xa3af4000011c3f8,0x1bc28d5e003b])
    | 22 => (limbs [0x203f8006e86ebd,0x8fe00392c02dc000,0x10ab8a9f0000005,0xcbdadc000004c2f8,0x4c8fb295b60045])
    | 23 => (limbs [0xf63f8009c980be,0x53e0037876abc000,0x5c05cbe0012e12,0x66ea74004e4d75e8,0x2157a16e0042])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0x12e2f8006b9a2bd,0x93e003784dabc000,0xe29eaaf0021123,0x60d26c000009c3f8,0x1bc1f55c0025])
    | 1 => (limbs [0x1bc378006b8fabc,0x96e00000971fc000,0xcbaeab70017523,0x24427c00886154f8,0xfb3757a0011])
    | 2 => (limbs [0xc8915d8007d8689f,0xd6e00000511fc004,0xde272bb001893a,0x10b1fc00000eb3f8,0x1324b9360000])
    | 3 => (limbs [0xdc1a65800e2932af,0xcff0ab0052b5c5d0,0x9ca00bb0000066,0xc19dc0088d7b5b8,0x1842b16e0000])
    | 4 => (limbs [0x8c995e800004047f,0x95e00001119fc003,0x111b00b70009b1d,0x9fc0035c5d5e8,0x3b0fe0000])
    | 5 => (limbs [0x8e134f800421069f,0x4fe0039295aec008,0xcb9c6bd000008d,0x452b6c000020b3f8,0x1d838d7acba6])
    | 6 => (limbs [0x54915ebcacb94ad7,0x53e000004a9fc003,0xbda56b30023182,0x652adc0088ce55e8,0x1c915d5e002f])
    | 7 => (limbs [0x4c8e4f800003787f,0x4fe0037c79a7c008,0x8a9914aeb000006c,0x67da7c0088c705db,0x84cfe0042])
    | 8 => (limbs [0x1c3756800004187f,0x4fe000007a1fc005,0x65862bd0000026,0xabdadc000009f3f8,0x1bc3ed5e0042])
    | 9 => (limbs [0xb63fc2a52834de,0x56e000003b1fc000,0x718349d0019762,0x2eadc005d4a55b8,0x22338d7a0030])
    | 10 => (limbs [0xb13f801089ae9d,0xdb600446f2a5c000,0xf8b92b784d2b26,0xe48be40084d2b4d8,0x12e26d3e9c9a])
    | 11 => (limbs [0xc5bc57800e2b7c9f,0xd3e004102ea7c008,0x1068f49f002130d,0x10a9fc004ac845d8,0x1792956e0000])
    | 12 => (limbs [0xad285d80108a009f,0xd6e0038a3eab8004,0x1347f001d85e,0xe0d2f4004c8ed5d8,0x1f16f92e001a])
    | 13 => (limbs [0x1973f800f7aeab7,0x8fe0038a1babc000,0x1098ba9f0000014,0xa6eaf4006ec91578,0x1804c9660042])
    | 14 => (limbs [0x8ca5768007d9aebd,0xd3e001ba472f5c53,0x1099089f0023184,0x10817c00724dd5e8,0x2154c9760000])
    | 15 => (limbs [0xb03fc62e4b2ecf,0x566001c251af4000,0x10aa94bd001754e,0x911fc008a12b5d8,0xe31757a0000])
    | 16 => (limbs [0x333fc3a6b922dd,0xbe00000359f4000,0xe2a64ab0000004,0x68827c000010a3f8,0x494fc0022])
    | 17 => (limbs [0xc5314f800003be7f,0x16e00000529fc008,0x10a9589f001e575,0x3ead800725325d8,0x1e51f56e0030])
    | 18 => (limbs [0x749b6e800cb82eaf,0x96e0042adf27e133,0x627f001e506,0xa2badc00000063f8,0x1322a976002d])
    | 19 => (limbs [0x4c7d4f000001667f,0xd3e00000531fc008,0x4507f002010d,0x849fc000007c3f8,0x4e52e245b60000])
    | 20 => (limbs [0x1323d8010aa8ebd,0xd6ee49361bbb8000,0x108b2e9f001c95e,0x452bcc008c5845b8,0x7f0fec026])
    | 21 => (limbs [0xc52b5d80072954bd,0xcf600462f2a5c008,0xbdaf0b7000001c,0xe7da7c00002112f8,0x4cfe0046])
    | 22 => (limbs [0x2293f800959f6bb,0x4fe003b0de2bc000,0x6e834bd000002b,0xc9fc008c4d75e8,0x1df4b93e0000])
    | 23 => (limbs [0x44a54f800e4b78af,0xd7600000f01fc008,0x24e7f0009b1c,0x251abc00725b5578,0x1324b93e0039])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0xd4916b800002307f,0x8fe000004b9be115,0x1767b0000008,0xb99dc004b837478,0x132069360000])
    | 1 => (limbs [0xece34e8006e8d6bd,0xbe003fce4a7c003,0x20c7f0000049,0x60d36c00002013f8,0x18023d6f119f])
    | 2 => (limbs [0x54344f80099244bb,0xdd400000df1fc008,0xf29d6b71f45d0d,0x491fc006005d598,0x17b3a56e0000])
    | 3 => (limbs [0x148f5780095136bb,0xd7a002561baac007,0x6b94abd001403a,0x279fc00500fb5e8,0x8cfe0000])
    | 4 => (limbs [0x15b2e800001f87f,0xd6e00000469fc000,0x9ca56bb0017126,0xd91fc00845394f8,0x1c54e55e0000])
    | 5 => (limbs [0x149157801172f697,0x53e004221ba3c007,0x118a8ebd002131f,0xa3eaf4008c59c4f8,0xfe001b])
    | 6 => 0x593f800000f47f
    | _ => 0
  | _, _ => 0
private def states6 (i : Nat) : Nat :=
  (states6Blocks (i / 192) (i / 8 % 24) >>> (39 * (i % 8))) &&& 0x7fffffffff
private def jumps6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x900c00000600c008,0xe01403])
    | 1 => (limbs [0x604e014016046,0x407])
    | 2 => (limbs [0x800c000053000006,0x3800802])
    | 3 => (limbs [0x9008080034008016,0x180ab06])
    | 4 => (limbs [0xb100008a000006,0xa400000])
    | 5 => (limbs [0x808a062034008002,0x4604407])
    | 6 => (limbs [0x20020140d30c3000,0x1200600])
    | 7 => (limbs [0x200800202400c117,0x6000201])
    | 8 => (limbs [0x6000004000008044,0xc12900])
    | 9 => (limbs [0x217f00000000000a,0x7206002])
    | 10 => (limbs [0x601c002026,0x1930a400])
    | 11 => (limbs [0xc00219b078020,0x200])
    | 12 => (limbs [0xa04c02800c00c060,0x1a101008])
    | 13 => (limbs [0x200006e002042000,0x201a01])
    | 14 => (limbs [0x7202a014008004,0xc08800])
    | 15 => (limbs [0x20040040440041ab,0x1f700200])
    | 16 => (limbs [0x300000001607600a,0x9c01020])
    | 17 => (limbs [0x6225000219066209,0x600a04])
    | 18 => (limbs [0xa00426104a23b002,0x1003e00])
    | 19 => (limbs [0xd01200000029101a,0x2200034])
    | 20 => (limbs [0xa002012180000000,0x600000])
    | 21 => (limbs [0x35500601400e,0x1400000])
    | 22 => (limbs [0x12002016000026,0x200])
    | 23 => (limbs [0x600800236107204c,0xa1de0b])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x905e02a044022042,0x600036])
    | 1 => (limbs [0x8016002000002010,0x4400808])
    | 2 => (limbs [0x242f0060440003a7,0xa01e00])
    | 3 => (limbs [0x403c43100200401a,0x4c00002])
    | 4 => (limbs [0x4004006000445000,0x45f00006])
    | 5 => (limbs [0xc07201801e064080,0x203202])
    | 6 => (limbs [0x80420000b204c,0x5c02003])
    | 7 => (limbs [0xc25a00000203201a,0x320080a])
    | 8 => (limbs [0x201c00001409a51f,0x11c01200])
    | 9 => (limbs [0xf00052701c0421c2,0x1f057b55])
    | 10 => (limbs [0x900c1e600602a601,0x63961f61])
    | 11 => (limbs [0x501e01200264f058,0x600046a])
    | 12 => (limbs [0x800c040030,0x8005])
    | 13 => (limbs [0x400000600006e052,0xa200000])
    | 14 => (limbs [0x20ca06e008000002,0x603015])
    | 15 => (limbs [0x200e6f76cb6b7100,0x4204])
    | 16 => (limbs [0xa2400000000f25de,0x40e810])
    | 17 => (limbs [0xe29a35008e000000,0x47650d])
    | 18 => (limbs [0xce00601c0f200e,0x7d200401])
    | 19 => (limbs [0xe0980dc124194000,0x1a220a21])
    | 20 => (limbs [0x277300000e1fa,0x2f800616])
    | 21 => (limbs [0x80100007b702a05e,0xfabc400])
    | 22 => (limbs [0x83704e03482f811,0x91506807])
    | 23 => (limbs [0xe0a8000022012016,0x4405844])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x256a00000200800c,0xc02201])
    | 1 => (limbs [0xc05601a02201094b,0x860c407])
    | 2 => 0xe
    | _ => 0
  | _, _ => 0
private def jumps6 (i : Nat) : Nat :=
  (jumps6Blocks (i / 192) (i / 8 % 24) >>> (12 * (i % 8))) &&& 0xfff
private def cut1At6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x826010545446300,0x1404148030a8a,0x54c0300001802090,0xc000089200401181,0x9a82018036156100,0x8c])
    | 1 => (limbs [0x8806019543041300,0x410d5400c02284a,0x250c300c09888098,0xc0032ab208601815,0xa286098061495400,0xc6])
    | 2 => (limbs [0x21a600d915500300,0x460d5118c0030ab,0x58413008c9aa8218,0xc02244a980601195,0x92a8018016514338,0x86])
    | 3 => (limbs [0xa246004635440300,0x65500008c01b02a,0x3905300c212a8018,0xc022886182601583,0xaa6018036495400,0x67])
    | 4 => (limbs [0x82600c435500300,0x11915100c03086a,0x54463006c0aa6018,0xc02b089182601183,0x18a6098045046304,0x8a])
    | 5 => (limbs [0x460018558c0300,0x66944434c02306a,0x5840200cd0aa8018,0xc00006a880400005,0x92a2018026514300,0x6c])
    | 6 => (limbs [0x8806015844846300,0x26540314c03006a,0x5440300c222a6018,0xc032886982601853,0xaa801006510d404])
    | 7 => (limbs [0x98060119558c1300,0x54400802182a,0x34c13000012a2010,0xc02286a082601804,0x2ac8210041095300])
    | 8 => (limbs [0xa186010115500300,0x66914314c02aca4,0x55003006ca282018,0xc008c6aa00601183,0xa88010016156304])
    | 9 => (limbs [0x1826000011900200,0x35455400c03028a,0x54c0300c4a182018,0xc032886a0a601011,0x2ac60180414d5100,0x2c])
    | 10 => (limbs [0x806019431441300,0x564ce100c01aa6a,0x10c02004c9800118,0xc022a6a880600003,0xaac8298016540434,0xc])
    | 11 => (limbs [0x2006018545041300,0x60514314c02b067,0x54c0200c0a2a2018,0xc031a8a980600001,0x224601806050c400,0xac])
    | 12 => (limbs [0x8826000050104200,0x31115100c032880,0x5040200c62026098,0xc000080a00400003,0xaa80180450c4104,0x82])
    | 13 => (limbs [0x98260000254c0200,0x44895100c0228a2,0x5500300002808210,0xc000082080401122,0x9800118061115300,0x4c])
    | 14 => (limbs [0x1826019a454ce300,0x564ce008c0232a2,0x10d3006c2ac8018,0xc02306a8826019a5,0x1886098016500008,0x8a])
    | 15 => (limbs [0x460195410c0300,0x464d4118c02b289,0x50412008caac6098,0xc03008a980600004,0x202201006550c100])
    | 16 => (limbs [0xa186018943101300,0x6514338c021aa4,0x402006caac8098,0xc02322a804600003,0x12a6018045514314,0x23])
    | 17 => (limbs [0x8806005515002300,0x1153008019c6a,0x54c03008a1aa2098,0xc01b220004601801,0x12a2018036454400,0x82])
    | 18 => (limbs [0x9826010115500300,0x464c5304c021a80,0x10c42002ca808698,0xc031a8a182600004,0xaa6718056512100,0x8c])
    | 19 => (limbs [0x826009930041300,0x66915100c02b089,0x11013004c8800118,0xc01b22aa00600d95,0xa086098026514300,0xc0])
    | 20 => (limbs [0x1806019a50504300,0x464ce414c0232ab,0x4413006712a8018,0xc022880182601054,0xa180118060544434,0xca])
    | 21 => (limbs [0xa0060100454c0300,0x44949430c01aa2a,0x54ce3008c9a82098,0xc008c20880600580,0x2ac20180610d5008,0x8c])
    | 22 => (limbs [0x88060000400c0200,0x6250c410c01884a,0x5841300002006090,0xc000060980401195,0x9a8011806250c104,0xc])
    | 23 => (limbs [0x18a6019443440300,0x100008800b267,0x2300001aa8010,0xc02182aa00600994,0x2826298066915100,0x8c])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x8826011805446300,0x36500008c032882,0x58c03000caac8698,0x803344a980601185,0x1822098000100300,0xc2])
    | 1 => (limbs [0x20a6000035040200,0x56512310c031286,0xc5300002082090,0x800b089082601195,0x98001180000d4400,0x2c])
    | 2 => (limbs [0x824019a45041300,0x66914304c00008a,0xc53002ca286018,0xc03346a880601195,0x1826018045556100,0x8c])
    | 3 => (limbs [0x9806011835500300,0x36514100c022a2a,0x54c4300002028010,0xc02242a980601844,0x2a2318011915300,0x6c])
    | 4 => (limbs [0x826015811900300,0x45095300c021a8a,0x500300001a82010,0xc01b24aa00601844,0x21a80100414d5400])
    | 5 => (limbs [0x19c60189450c1300,0x33855400c02188a,0x4030060a2a6018,0xc02248a980600593,0x92a6018066941430,0x8a])
    | 6 => (limbs [0xa186009515500300,0x310d4118c0300a4,0x1042006092a6018,0xc00008a082400005,0x22a621806510d304,0x82])
    | 7 => (limbs [0x9806019a450c1300,0x1564108020a2a,0x54c03008212a8018,0xc01b08a082600c14,0xa188298036414118,0xc0])
    | 8 => (limbs [0x826015933900300,0x464c0100c020a82,0x544030086a888098,0x8000023180400412,0x92a2018000140434,0x6a])
    | 9 => (limbs [0x2024011853105300,0x26540314c0000a2,0x1100200861aa8018,0xc0230a0988600004,0x92a2018016156300,0x82])
    | 10 => (limbs [0xa006011525440300,0x1153008018a6a,0x50c1300821aa8018,0xc02246aa00601894,0x1802010036556414])
    | 11 => (limbs [0x46015944841300,0x33895100c03342a,0x59003006ca808298,0xc03028a980600585,0xa00601806250c338,0x6c])
    | 12 => (limbs [0x200400c4254c0300,0x156400800002a,0x5500300891aa2018,0xc01328a188600ce2,0x2928618046556310,0xcd])
    | 13 => (limbs [0x18a4011435440300,0x36156400c0000a0,0x50c300200a80118,0x80228628826010d5,0x1a82098000054300,0x8c])
    | 14 => (limbs [0xa006019a450c0300,0x464d5118c03006a,0x5440300ca21a2318,0xc000062080400463,0x1aa20180448d5400,0xcd])
    | 15 => (limbs [0x80600c045440300,0x450c5304c032860,0x5440300c22282098,0xc03346a880600412,0xa92861806010d430,0x86])
    | 16 => (limbs [0x8c6019530002300,0xce300802b067,0x10c3008c2ac2018,0x803348a082601495,0x188801800010c400,0x8c])
    | 17 => (limbs [0x20260189450c1300,0x16556304c01b0ab,0x18c0300ca20a6298,0xc02084aa00601581,0x92a601806250c400,0x8a])
    | 18 => (limbs [0x21a4009910002300,0x46141310c0000a0,0x5446300208aa0118,0x8021aa4a186019a4,0xaa6010000105410])
    | 19 => (limbs [0x9804018c454c0300,0x60115118c000060,0x3441300c29a82098,0xc00008208c401944,0x2028010036455008])
    | 20 => (limbs [0x980600c1154c0300,0x15454400c022a2a,0x1101300002088010,0xc03346a080601593,0x8c6098066914008,0x8a])
    | 21 => (limbs [0x8046004125440300,0x46540310c02188a,0x504030062a2a6018,0x80334a2182601154,0xa808618000156400,0x4c])
    | 22 => (limbs [0x20a6019a15500300,0xce400801b0ab,0x54c0200002808690,0xc01b0ab080600001,0x1a80118026514100,0xcd])
    | 23 => (limbs [0x200600d535046300,0x35095400c00b26a,0x54463008a21a6098,0xc0132a020a600c53,0xa2a20180264d4118,0x62])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x9806015833901300,0x10d410802184a,0x1901300809aa8018,0xc022a6a880601581,0xa2a2018046556304,0xc6])
    | 1 => (limbs [0x2004011233802300,0x1124108000062,0x50c42008912a6018,0xc01822a980600004,0xa806298016156430,0x4c])
    | 2 => (limbs [0x8c6015833802300,0x60504400c03346a,0x54c030080a2a0118,0xc0000ab080400c11,0x2ac8018036414448,0x6c])
    | 3 => (limbs [0x1826018435500300,0x450ce304c022867,0x23006212a8018,0xc00002aa00401191,0x99c8018035556100,0x8c])
    | 4 => (limbs [0x8806001855905300,0x46156310c01aa4a,0x54413004c9a82318,0xc03128618a6018c4,0x9aa2098041095400,0x8c])
    | 5 => (limbs [0x880600c1254c0300,0x41514310c022a6a,0x5440300209aa2018,0xc02b267082600c12,0x21a6718045514104,0xca])
    | 6 => (limbs [0x8806019a45040300,0x434d4008c02024a,0x58413008c0820118,0xc00b067082600d85,0x1a823180464d4100,0x8c])
    | 7 => (limbs [0x44015944840300,0x66914304c000080,0x1501300c292a6018,0xc02248a182601444,0x21a629806250c118,0x8a])
    | 8 => (limbs [0x98060118510c1300,0x35055400c02188a,0x50ce2008c0820118,0xc02186aa00600001,0xaac6018036054008,0x2c])
    | 9 => (limbs [0x8806019a25500300,0x460c1008c02306a,0x5512300cd2826218,0xc02184aa00600580,0x282621806250c118,0x8c])
    | 10 => (limbs [0x9806005515112300,0x36015448c01888a,0x50c0300ac88c8018,0xc032882a02600594,0x22a2010016500104])
    | 11 => (limbs [0x99c6019531046300,0x61149430c02302a,0x54c03006ca282318,0xc02326a08c600ce4,0xaa60180410d5400,0x8a])
    | 12 => (limbs [0x1886019531002300,0x16556430c0030ab,0x50ce3008c0822018,0x800b2a021a601191,0x12a6018000046100,0x23])
    | 13 => (limbs [0x202600c145440300,0x45104104c003289,0x54403006a92a8018,0xc02b28918a6018c4,0x9a82018061514304,0x4c])
    | 14 => (limbs [0x1886000031440200,0x560ce410c0132a0,0x18023002c2ac6218,0xc02b089188601581,0xa2a2018033895300,0x20])
    | 15 => (limbs [0x2024018135104300,0x6250c310c0000a2,0x59003006a92a8018,0xc022a4a880600185,0xa242318036556100,0xac])
    | 16 => (limbs [0x19c6009950104300,0x460c1100c02320a,0x54403006c12a8018,0x802302a0046010d2,0x18a209800010d410,0xca])
    | 17 => (limbs [0x9886011931441300,0x60145430c02188a,0x350c3008c1aa2018,0x8002a0a224601124,0x19c80100000d4400])
    | 18 => (limbs [0x202600d555900300,0x46446400c0312a6,0x59003006c2ac2018,0x800b280180600555,0x1aa2318000114300,0x8c])
    | 19 => (limbs [0x2084010125500300,0x6550c118c000086,0x54c13008ca806298,0xc023220004601844,0x22a2018062514304,0x23])
    | 20 => (limbs [0x18a6011225500300,0x6154c404c0030ab,0x1441300cd12a8018,0xc022a8a180601943,0x9888018066915300,0xca])
    | 21 => (limbs [0xa0060000410c0200,0x66940414c008c2a,0x54403008aa286098,0xc02b089182601854,0xa28601806054c414,0x2c])
    | 22 => (limbs [0x88c600c535002300,0x31495100c03188a,0x5441300860aa8018,0xc018a2a004601183,0xa246018016540430,0xac])
    | 23 => (limbs [0x20a6000035500200,0x104400801b2a0,0x54c0200c2a286098,0x800008a082400001,0x12a2018000141410,0x67])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xa00400d945040300,0x65505314c00002a,0x54c02008c8282318,0xc032862804600002,0x228201006250c414])
    | 1 => (limbs [0x180600ce45440300,0x43515338c01328a,0x10022000020a2010,0xc00008a180400004,0x2286718011895100,0xcd])
    | 2 => (limbs [0x8826000041100200,0x66915300c030082,0x54c0300ac88c0118,0xc02b2232006019a4,0x8aa6018040055300,0x4a])
    | 3 => (limbs [0xa006000045040200,0x16514008c01b24a,0x19013002a8a86018,0xc023023202601591,0x2ac8018041514008,0x2c])
    | 4 => (limbs [0x882600d945002300,0x114310802306a,0x54402008a9aa2018,0xc02322a19c600004,0xa000118016414338,0x2c])
    | 5 => (limbs [0x8806019a35500300,0x25556400c02326a,0x5900300cd0aa6018,0x803006a804600d95,0x800110000104118])
    | 6 => (limbs [0x19c4009935046300,0x60105410c00002a,0x4c03008a08c2098,0x8000020880401183,0x20860900000ce100])
    | 7 => (limbs [0x880600c525500300,0x95400802006a,0x5500200231aa8018,0x8019c2aa00600003,0xa186298000114100,0x8a])
    | 8 => (limbs [0x2006005855900300,0x16512414c031286,0x5440300002806210,0x800008a080401044,0x8a86718000104008,0x2a])
    | 9 => (limbs [0x88060000154c0200,0x25454300c02324a,0x5500300000aa8010,0xc000082200401121,0xa180118062514304,0xc4])
    | 10 => (limbs [0x826010c35440300,0x11530080230ab,0x10c1300c022a2018,0xc01322a200600d94,0x2a671806254c404,0x8c])
    | 11 => (limbs [0x21a600185590c300,0x56446304c01b289,0x4402008222a0118,0xc01328a080600003,0xa286218005414118,0x4c])
    | 12 => (limbs [0x806011211802300,0x354d4448c032880,0x441300002282090,0x802b089080601183,0xa806298000105410,0x8c])
    | 13 => (limbs [0x8804011835446300,0x31055300c00008a,0x55003008c28a6098,0xc0132a021a6010c3,0xa2a20180560ce100,0x20])
    | 14 => (limbs [0x8260189430c0300,0x26500100c019c8a,0x5002300c022a2018,0xc00006aa08400191,0x92a6018006454338,0x86])
    | 15 => (limbs [0x8826011935046300,0x6156100c022862,0x5500300c022a6218,0xc0230608046010c1,0x9a82318046495100,0xc])
    | 16 => (limbs [0x19c60000454c0200,0x464d5100c02b089,0x5440300ca20a6098,0xc02302a804600d52,0xaa8010045156304])
    | 17 => (limbs [0x8826011935402300,0x46556100c021882,0x14413004ca808298,0xc02302a99c601144,0x9a82018063115008,0x4c])
    | 18 => (limbs [0x1826009930040300,0x56512338c003267,0x5402300c2a182098,0xc032a8208c601844,0x8c2098036556410,0x8a])
    | 19 => (limbs [0x826018445440300,0x26500300c0232ab,0x50463002c2ac8218,0xc02306aa08600194,0x2282090016414448])
    | 20 => (limbs [0x8c6000035440200,0x460d5104c022a8a,0x5440300862808298,0xc02184aa006010d4,0x1800110040455400])
    | 21 => (limbs [0x18260118558c1300,0x45105314c031286,0x110c200002808610,0xc032a82004600005,0x12a6018066855400,0xcd])
    | 22 => (limbs [0xa084015844802300,0x43455400c000082,0xc5200000aa6010,0xc03344a880600005,0x2246010045514310])
    | 23 => (limbs [0x188601815110c300,0x43514310c03028a,0x54c4300809aa2018,0x8012aab0806019a4,0xaac8018000100104,0x2c])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x1804000045440200,0x105410800008a,0x54403006c2828218,0xc0032ab188601124,0xaac60180564ce410,0x4a])
    | 1 => (limbs [0xa186018145041300,0x63101400c0334a4,0x30ce300a620a8098,0xc03342a980601894,0xa2460180448d5100,0xac])
    | 2 => (limbs [0xa006005930002300,0x16156404c02024a,0x3041300cd12a2018,0xc01b280182601814,0x8a867180460c5400,0x8c])
    | 3 => (limbs [0x180600d855900300,0x36454448c02322a,0x54c43008c2ac6018,0xc008c4a8806018c4,0xaa8018030095100,0x82])
    | 4 => (limbs [0x1886010550504300,0x354d4008c03028a,0x5500300230aa6018,0x8022a4a980600d52,0xa246098000141410,0xac])
    | 5 => (limbs [0x88060115450ce300,0x10d300800826a,0x5402300002002010,0x801828a9806019a3,0xa2a2018000055400,0x20])
    | 6 => (limbs [0x8046018435440300,0xd5100801b02a,0x55003006c2ac8218,0x802306a88c601853,0xa0860980000d5410,0x86])
    | 7 => (limbs [0x9826011245041300,0x66914310c022886,0x50413008c9802098,0xc0000ab2084010c4,0xa280118036556104,0x86])
    | 8 => (limbs [0x88060180454c0300,0xd4410801b04a,0x54c0300ca20a2318,0xc000067080400ce2,0x1a82010052541430])
    | 9 => (limbs [0xa00600595590d300,0x6510d304c02082a,0x1402300cd1aa2098,0xc03346aa00601944,0x1aa8918045144304,0xc2])
    | 10 => (limbs [0x806015933905300,0x6010d410c01b0ab,0x58c03008c92a6018,0xc018a60882601185,0xa860100464d4100])
    | 11 => (limbs [0x20a601855250c300,0x104d5100c01b2a0,0x5402300ac99c2318,0xc02b062a02601801,0x2242010063115300])
    | 12 => (limbs [0x20040000314c0200,0x65105104c000086,0x50c4300c6a286098,0xc00008a180401814,0x21a62980668d5400,0xca])
    | 13 => (limbs [0x88260114414c1300,0x46495100c032a60,0x54c03004a8aa6018,0xc0328208046019a1,0x2282318036540414,0x82])
    | 14 => (limbs [0x2004011935046300,0x6694c404c0000ab,0x5840200ac88c6018,0xc02008a004600005,0x2186010030515300])
    | 15 => (limbs [0x20840000450c0200,0x45105104c00006a,0x54403006c2246098,0xc030082a02601122,0xa808218046556104,0x6c])
    | 16 => (limbs [0x804000035440200,0x36495100c000086,0x55003008c12a2018,0xc000082980401043,0x20020980404d5400,0x8a])
    | 17 => (limbs [0x1804009935040300,0x264d4410c000023,0x441300861aa8018,0x800002a19c401144,0x98a8098000095100,0x8c])
    | 18 => (limbs [0x80600195590c300,0x450c1104c0230ab,0x590d300002ac6010,0xc032862a00600585,0x202609806694c414,0xca])
    | 19 => (limbs [0x20840118154ce300,0x66940314c000089,0x59003002ca808698,0xc0030ab208600585,0xaa8018043095400,0x8c])
    | 20 => (limbs [0x826018031441300,0x45104304c013280,0x55002006a1822098,0x8030a8a980600002,0x9aa80180000c1300,0x80])
    | 21 => (limbs [0x88c6000033904200,0x66944404c032862,0x5500300862282318,0x8032a20004600c51,0x1aa2018000104314,0xc0])
    | 22 => (limbs [0x18a60000338c0200,0x26500304c0230ab,0x5500300ac2242098,0xc03348a082601013,0xaa8018046495300,0x82])
    | 23 => (limbs [0x8806001911841300,0x310d5100c03086a,0x50ce3008a2ac2098,0x8000020880400150,0xa988098000115300,0xc4])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0xa006000035040200,0x300d5100c02302a,0x55003008a9a82018,0xc03006aa24601843,0x8800118044855300,0x6c])
    | 1 => (limbs [0x9826000010002200,0x46055400c032862,0x54403006a12a2018,0xc0232622026010c2,0x2086010046156100])
    | 2 => (limbs [0x806011833904300,0x600d5410c00b280,0x54403004ca286218,0xc032882188600413,0xa2820980564ce404,0xc2])
    | 3 => (limbs [0x8c600d535100300,0x40495400c022467,0x441300c622a2018,0xc020a4a980601844,0xa808698026540414,0x4c])
    | 4 => (limbs [0x20040195430ce300,0x61515100c00006a,0x5500300601a80118,0xc000023080401052,0x1888098066915304,0xac])
    | 5 => (limbs [0x98060118558c0300,0x30455300c020a8a,0x3100200caa026098,0xc02322a004600004,0x18a8010043055400])
    | 6 => (limbs [0x804018943100300,0x60055338c00008a,0x54c030086a2a2318,0xc0000a020a400951,0x8c6098040095300,0x6c])
    | 7 => (limbs [0x18060194314c1300,0x61114304c022a2a,0x55003006c8a80118,0xc020a2a004600d51,0x21a8098041115300,0xca])
    | 8 => (limbs [0x2084011935002300,0x61141430c000067,0x50ce200ca2006018,0xc03006a88c600001,0x1aa2018040495300,0x82])
    | 9 => (limbs [0x2006011240500300,0x650c1008c02b267,0x49002004ca888618,0xc02004a880600004,0x20a8010011895400])
    | 10 => (limbs [0x2246000045440200,0x6250c414c00326a,0x50c13008a8aa6018,0x8022a2a980601894,0x1802098000041100,0x8a])
    | 11 => (limbs [0x8806018d450c1300,0x464d4118c021a6a,0x50023006722a6018,0xc00aaab180601154,0x9a88018006514008,0x4c])
    | 12 => (limbs [0x9806018445440300,0x36500008c02302a,0x14c03006292a6018,0x801882aa00601944,0xa286098000112100,0xc4])
    | 13 => (limbs [0x182600d925440300,0x338d5400c03188a,0x54c0300cd0aa0118,0x801b28a080600464,0x8aa8018000101300,0x4a])
    | 14 => (limbs [0xa004000041040200,0x54300800006a,0x58c0300c6a2a6018,0xc000060980401155,0x8aa80180464d4100,0x80])
    | 15 => (limbs [0x2246010d430c1300,0x140314800322a,0x11012002092a2018,0xc02322a980600005,0x8c8010036055400])
    | 16 => (limbs [0x826000045440200,0x156300802b067,0x5500300cd22a2018,0xc03348a08c600d51,0xa286218046055338,0xc0])
    | 17 => (limbs [0xa08600d945041300,0x60115008c021aa0,0x3501300a4a8a8618,0xc00b280182601804,0xa180118026500008,0xc4])
    | 18 => (limbs [0x980400d85590c300,0x45101304c00008a,0x5446300892928618,0xc03348a8826019a3,0xaa80180264d4118,0xc0])
    | 19 => (limbs [0x460019558c5300,0x60115338c023260,0x54c03008c8a86718,0xc032886804601191,0x8220180164d4448,0x8c])
    | 20 => (limbs [0x8826000041101200,0x338c1300c032882,0x54403006092a6018,0xc0132a021a6010c4,0xaac6298025455400,0x8c])
    | 21 => (limbs [0x9806000050105200,0x43549430c021a2a,0x54c03002c2ac6018,0xc032882a02601182,0x22a0118045504314,0xcd])
    | 22 => (limbs [0x88260104154c0300,0x614d5100c032a80,0x48c0200c022a6298,0xc000086880400004,0xa282098056112314,0x6c])
    | 23 => (limbs [0x8806018135440300,0x56504304c02008a,0x4413002c2ac6018,0xc01826a804601943,0xa2820980600c5304,0xc2])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0x8806005935002300,0x564ce100c022a4a,0x18c0300cd1aa8218,0xc019c8a082601591,0xaa8018026514100,0x89])
    | 1 => (limbs [0x20040000558c0200,0x46556304c000082,0x59013008c2826218,0xc02322a19c600595,0x8a88018044905410,0x4a])
    | 2 => (limbs [0x202600d815500300,0x460d5400c023067,0x110c3006708c0118,0xc008c4aa00601495,0x12a6018060055448,0xc2])
    | 3 => (limbs [0x20060059450c0300,0x33855300c01aa2a,0x40200002286210,0xc00006a208400004,0x28a86180668d4104,0xcd])
    | 4 => (limbs [0x8240184454ce300,0x460d4100c00008a,0x413004c8a86018,0xc00828a880600593,0xa0020980460d5008,0x6c])
    | 5 => (limbs [0x8060119254c0300,0x33915100c01b280,0x35042008c9800118,0x8029886a02600004,0x22a62980000c0008,0xcd])
    | 6 => (limbs [0x1826019440402300,0x2b023])
    | _ => 0
  | _, _ => 0
private def cut1At6 (i : Nat) : Nat :=
  (cut1At6Blocks (i / 192) (i / 8 % 24) >>> (41 * (i % 8))) &&& 0x1ffffffffff
private def cut2At6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x102601094548a300,0x16540424c03128a,0x54c03002c9804098,0xc02242aa00601182,0x9a84018036156200,0x8c])
    | 1 => (limbs [0x1004019543081300,0x420d5400c00008a,0x50c200c09908098,0x80032ab210600005,0xa286098000149400,0xc6])
    | 2 => (limbs [0x21a600d925500300,0x460d5228c0030ab,0x58813008c9aa8418,0xc000089180401195,0x21a8010026514338])
    | 3 => (limbs [0xa246008a35480300,0x65500008c01b04a,0x3909300002908010,0x8022886182601583,0x12a60180000d5400,0x67])
    | 4 => (limbs [0x102600c835500300,0x22915200c03106a,0x548a3006c12a6018,0xc02b089182601183,0x192609804508a304,0x8a])
    | 5 => (limbs [0x460018558c0300,0x66948434c02306a,0x5880300cd12a8018,0x801aa2a900600555,0x1aa4010000114300])
    | 6 => (limbs [0x900601584488a300,0x140324803006a,0x5480300c422a6018,0xc032886982601893,0x8aa801806510d404,0x4c])
    | 7 => (limbs [0x98060119558c1300,0x16494400c02184a,0x34c1300000aa4010,0x802286a102601804,0x28a8418000108300,0xcd])
    | 8 => (limbs [0x2184010125500300,0x66914324c0000ab,0x55003006ca284018,0xc01146aa00601183,0xaa8018026156304,0x4a])
    | 9 => (limbs [0x1826008a15500300,0x35495400c03028a,0x54c0300002184010,0xc032886a12601012,0x2ac60180424d5200,0x4c])
    | 10 => (limbs [0x1006019432481300,0x564ce200c01aa6a,0x54c0300001800110,0xc022a6a900600c81,0xaac8498026540434,0xc])
    | 11 => (limbs [0x2006018945081300,0x60514324c02b067,0x54c0300c0a2a4018,0xc031a8a980600991,0x224601806050c400,0xac])
    | 12 => (limbs [0x9026014550108300,0x32115200c032880,0x5080300c62026098,0xc02022aa00600593,0x12a80180450c8204,0x84])
    | 13 => (limbs [0x98260000154c0200,0x11220080228a4,0x4900200c028a8418,0xc030a84100600004,0x1800110062115300])
    | 14 => (limbs [0x1826019a454ce300,0x564ce008c0232a4,0x10d3006c2ac8018,0xc02306a9026019a5,0x1906098026500008,0x8a])
    | 15 => (limbs [0x460195420c0300,0x464d4228c02b289,0x50813008caac6098,0xc03008a980601854,0x8aa401806550c200,0x80])
    | 16 => (limbs [0xa184000043101200,0x6514338c000086,0x54803006caac8098,0xc02324a804600c01,0x1146010045514324])
    | 17 => (limbs [0x9006009525002300,0x46455300c019c6a,0x54c03008a1aa4098,0xc01b240004601802,0x2104010036494400])
    | 18 => (limbs [0x9826010125500300,0x464c9304c021a80,0x20c83004ca808698,0xc031a8a182601854,0x12a6718056512200,0x8c])
    | 19 => (limbs [0x1026000030081200,0x66915200c02b089,0x2101300001000110,0x801b24aa00600d95,0xa106098000114300,0xc0])
    | 20 => (limbs [0x1806019a50508300,0x464ce424c0232ab,0x4813000019c8010,0xc022880182601094,0xa180118060548434,0xca])
    | 21 => (limbs [0xa0060100454c0300,0x112430801aa4a,0x54ce3008c9a84098,0xc011440900600980,0x2ac40180620d5008,0x8c])
    | 22 => (limbs [0x10040100154c0300,0x10c4208000064,0x58813002ca006098,0x801822a980601195,0x9a8011800010c204,0xc])
    | 23 => (limbs [0x1926019443480300,0x16500008c013267,0x22006c8aa8018,0xc02184aa00600004,0x2826498066915200,0x8c])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x902601180548a300,0x36500008c032884,0x58c03000caac8698,0xc0000ab180401185,0x1824098016500300,0xc4])
    | 1 => (limbs [0x2124005935080300,0x56512320c000086,0xc9300c2a104098,0xc013089102601195,0x9800118036055400,0x4c])
    | 2 => (limbs [0x1026019a45081300,0x66914304c030a8a,0xc93004ca286018,0xc03346a900601195,0x1826018045556200,0x8c])
    | 3 => (limbs [0x9806011835500300,0x36514200c022a4a,0x54c8300808aa8018,0xc02244a980601884,0x2a4518022915300,0x6c])
    | 4 => (limbs [0x1026015822900300,0x1143008021a8a,0x5003006a0aa4018,0xc00006aa00401884,0x8aa80180424d5400,0x86])
    | 5 => (limbs [0x19c60000450c1200,0x33895400c02188a,0x8030060a2a6018,0xc02248a980600993,0x22a6010066941430])
    | 6 => (limbs [0x2184000025500200,0x320d4228c0000a0,0x108300001826010,0xc030a8a102600595,0x22a641806510d304,0x84])
    | 7 => (limbs [0x9806019a450c1300,0x55945420c02124a,0x54c0300002108010,0xc01b08a102600c14,0xa188498036414228,0xc0])
    | 8 => (limbs [0x1026015933900300,0x464c0200c021284,0x48020086a908098,0xc01142a980600002,0x1aa4010016540434])
    | 9 => (limbs [0x2026011853109300,0x1403248030aa4,0x5500300861aa8018,0xc0230a0990601081,0x2124010026156300])
    | 10 => (limbs [0xa006000045480200,0x46455300c01926a,0x50c1200841aa8018,0xc02246aa00600004,0x9804018036556424,0x2c])
    | 11 => (limbs [0x46015944881300,0xce200803344a,0x59003006ca808498,0x803028a980600985,0xa00601800010c338,0x6c])
    | 12 => (limbs [0xa0060000320c0200,0x66855400c01302a,0x3900200891aa4018,0xc00008a190400003,0x2ac8610046556320])
    | 13 => (limbs [0x1926011435480300,0x36156400c00b2a0,0x50c300401280118,0xc0228649026010d5,0x1a84098016494300,0x8c])
    | 14 => (limbs [0xa006019a450c0300,0x464d5228c03006a,0x5480300ca21a4518,0xc01902a9006008a3,0x1aa40180448d5400,0xcd])
    | 15 => (limbs [0x100600c045480300,0x450c9304c032860,0x480200c42284098,0xc03346a900600002,0x21a861006010d430])
    | 16 => (limbs [0x1146019530002300,0x33855300c02b067,0x10c2008c2ac4018,0xc03348a102600005,0x1908018043055400,0x8c])
    | 17 => (limbs [0x20260000450c1200,0x26556304c01b0ab,0x28c0300ca2126498,0x8000084200401582,0x22a601000010c400])
    | 18 => (limbs [0x21a6000020002200,0x46141320c00b2a0,0x548a3004092a0118,0xc000086a184019a4,0x8aa6018042545420,0x4a])
    | 19 => (limbs [0x9806018c454c0300,0x60115228c01822a,0x3481300c49a84098,0xc030a84114601944,0x8aa8018036495008,0x80])
    | 20 => (limbs [0x980600c1254c0300,0x25494400c022a4a,0x2101300c2a108018,0xc03346a100601593,0x1146098066914008,0x8a])
    | 21 => (limbs [0x8046000020480200,0x46540320c02188a,0x508030064a2a6018,0xc0334a4182601154,0x2808610066855400])
    | 22 => (limbs [0x2126019a25500300,0x33855400c01b0ab,0x54c03002ca808698,0x801b0ab100600951,0x1a80118000114200,0xcd])
    | 23 => (limbs [0x200600d53508a300,0xd4400801326a,0x548a3008a21a6098,0x80000a0212400c93,0xa2a40180000d4228,0x64])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x1804015833901300,0x43545420c000086,0x2901300809aa8018,0xc022a6a900601582,0xa2a4018046556304,0xc6])
    | 1 => (limbs [0xa006011233802300,0x44945420c01902a,0x50c8300002246010,0xc01824a980601854,0x2806490026156430])
    | 2 => (limbs [0x1146015833802300,0x60508400c03346a,0x54c030080a2a0118,0xc03342a900600c12,0x2ac8018036414448,0x6c])
    | 3 => (limbs [0x1826018835500300,0x450ce304c022867,0x2300001908010,0xc01322aa00601192,0x99c8018035556200,0x8c])
    | 4 => (limbs [0x9004001855909300,0x46156320c00006a,0x5481300001a84510,0x80000861924018c4,0x9aa4098000108400,0x8c])
    | 5 => (limbs [0x90060000304c0200,0x42514320c022a6a,0x480200409aa4018,0xc02b267102600003,0x21a6718045514204,0xca])
    | 6 => (limbs [0x9004019a45080300,0x434d4008c000080,0x58813008c1020118,0xc013067102600d85,0x1a845180464d4200,0x8c])
    | 7 => (limbs [0x46015944880300,0x66914304c00b280,0x2501300002926010,0x802248a182601484,0x21a649800010c228,0x8a])
    | 8 => (limbs [0x98060118520c1300,0x35095400c02188a,0x50ce3008c1020118,0xc02186aa00600592,0xaac6018036094008,0x4c])
    | 9 => (limbs [0x9006000055900200,0x460c1008c02306a,0x5512300cd2826418,0x8000086200400980,0x282641800010c228,0x8c])
    | 10 => (limbs [0x9806009525112300,0x36015448c01908a,0x50c0300ac9148018,0xc032884a02600994,0x8aa4018026500204,0x8c])
    | 11 => (limbs [0x99c601953208a300,0x148430802304a,0x54c03006ca284518,0xc02326a114600ce4,0x12a60180420d5400,0x8a])
    | 12 => (limbs [0x1906019532002300,0x26556430c0030ab,0x50ce3008c1024018,0xc0132a021a601192,0x1146010022855200])
    | 13 => (limbs [0x202600c145480300,0x45108204c003289,0x5480300001aa8010,0xc02b2891926018c4,0x1a84010062514304])
    | 14 => (limbs [0x190400c915480300,0x560ce420c0000a0,0x28023004c2ac6418,0x802b089190601582,0xa2a40180000ce300,0x40])
    | 15 => (limbs [0x2026018135108300,0x10c3208030aa4,0x5900300001aa8010,0xc00008a900400185,0xa244518036556200,0xac])
    | 16 => (limbs [0x19c6000050108200,0x460c1200c02320a,0x3480200001a88010,0xc02304a004600004,0x1924098043545420,0xca])
    | 17 => (limbs [0x9906011932481300,0x60149430c02188a,0x350c3008c1aa4018,0xc002a0a224601124,0xaa80180164d4400,0x67])
    | 18 => (limbs [0x202400d555900300,0x4648a400c0000a6,0x59003006c2ac4018,0xc013280180600955,0x1aa4518016514300,0x8c])
    | 19 => (limbs [0xa106000040500200,0x6550c228c0218a2,0x54c13008ca806498,0x8023240004601884,0x22a4018000114304,0x45])
    | 20 => (limbs [0x1926000044900200,0x6254c404c0030ab,0x2481300002ac8010,0xc022a8a180601943,0x9908018066915300,0xca])
    | 21 => (limbs [0xa0060185420c0300,0x66940424c01144a,0x54803008aa286098,0xc02b089182601894,0xa28601806054c424,0x4c])
    | 22 => (limbs [0x914600c935002300,0xc9200803188a,0x54813008612a8018,0xc01924a004601183,0xa246018026540430,0xac])
    | 23 => (limbs [0x212600d515500300,0x61508400c01b2a0,0x54c0300c4a286098,0xc030a8a102600991,0x19c4010060545420])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xa00600d945080300,0x65509324c01322a,0x54c02008c8284518,0x8032864804600001,0xaa401800010c424,0x8a])
    | 1 => (limbs [0x180400ce45480300,0x43515338c00008a,0x2002300848aa4018,0x800b28a180601854,0x228671800008a200,0xcd])
    | 2 => (limbs [0x9026010815500300,0x66915300c030084,0x54c0300ac9140118,0xc02b2452006019a4,0x12a6010040095300])
    | 3 => (limbs [0xa004005945080300,0x26514008c00006a,0x29013004a9286018,0xc023045202601592,0x2ac8018042514008,0x4c])
    | 4 => (limbs [0x902600d945002300,0x61514320c02306a,0x54803008a9aa4018,0xc02324a19c601151,0xa000118026414338,0x4c])
    | 5 => (limbs [0x9006019a35500300,0x156400802326a,0x5900300cd12a6018,0xc03006a804600d95,0x9000118061508228,0x2c])
    | 6 => (limbs [0x19c600003508a200,0x60109420c00b24a,0x4c03008a1144098,0xc01022a900601183,0xa106098033855200,0xc2])
    | 7 => (limbs [0x9006000032500200,0x55400802006a,0x5500300451aa8018,0xc019c4aa00600d51,0xa186498016514200,0x8a])
    | 8 => (limbs [0x2004009855900300,0x26512424c000086,0x54803002ca806418,0xc02302a900601084,0x9286718061508008,0x4a])
    | 9 => (limbs [0x90040095154c0300,0x94300800008a,0x55003004a8aa8018,0x8030a84200601122,0x2180110000114304])
    | 10 => (limbs [0x1026010c35480300,0x46455300c0230ab,0x20c1300c022a4018,0x800004a200400d94,0x2a671800014c404,0x8c])
    | 11 => (limbs [0x21a600185590c300,0x5648a304c01b289,0x54803008422a0118,0xc00008a100400c11,0x2286410005414228])
    | 12 => (limbs [0x1006011222802300,0x354d4448c032880,0x481300c2a284098,0xc02b089100601183,0xa806498042545420,0x8c])
    | 13 => (limbs [0x900601183548a300,0x32095300c022a2a,0x55003008c2926098,0xc0000a021a4010c3,0xa2a40180560ce200,0x40])
    | 14 => (limbs [0x10260000430c0200,0x1002008019c8a,0x5002300c022a4018,0xc01b2a2a10600192,0x21a6010006494338])
    | 15 => (limbs [0x902601193508a300,0x6156200c022864,0x5500300c022a6418,0x80230608046010c2,0x9a84518000115200,0xc])
    | 16 => (limbs [0x19c60115154c0300,0x464d5200c02b089,0x5480200ca2126098,0xc02304a804600003,0x8aa8018045156304,0x4a])
    | 17 => (limbs [0x9026011935402300,0x46556200c021884,0x2481300002808490,0xc02304a99c601144,0x1a84010063115008])
    | 18 => (limbs [0x1826000030080200,0x56512338c003267,0x5402300c4a184098,0xc032a84114601884,0x1144098036556420,0x8a])
    | 19 => (limbs [0x1026018845480300,0x10030080232ab,0x508a3004c2ac8418,0xc02306aa10600194,0xa284098026414448,0xc2])
    | 20 => (limbs [0x114600d915480300,0x460d5204c022a8a,0x5480300862808498,0xc0000862004010d4,0x9800118040495400,0x2c])
    | 21 => (limbs [0x18240118558c1300,0x45109324c000086,0x210c3002ca808618,0xc032a84004601855,0x2ac6010066895400])
    | 22 => (limbs [0xa106015844802300,0x43495400c0212a2,0xc93004c8aa6018,0xc0000ab100400595,0xaa6018045514320,0x89])
    | 23 => (limbs [0x190601815210c300,0x43514320c03028a,0x54c8300809aa4018,0xc0000ab1004019a4,0xaac8018016500204,0x4c])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0x9806011915480300,0x42545420c02302a,0x54803006c2828418,0xc0032ab190601124,0x2ac60100564ce420])
    | 1 => (limbs [0x2184018145081300,0x63101400c0000ab,0x30ce200a62128098,0xc03344a980600004,0xa2460180448d5200,0xac])
    | 2 => (limbs [0xa004009930002300,0x26156404c000080,0x3081300002ac4010,0xc01b280182601814,0x92867180460c9400,0x8c])
    | 3 => (limbs [0x180600d855900300,0x36494448c02324a,0x54c83008c2ac6018,0x80000451004018c4,0x12a80180000c0200,0x84])
    | 4 => (limbs [0x1906010950508300,0x354d4008c03028a,0x55002004512a6018,0xc00008a980400003,0xa246098051541420,0xac])
    | 5 => (limbs [0x90060115450ce300,0x43455300c01026a,0x54023002ca004018,0xc01828a9806019a3,0xa2a4018025455400,0x40])
    | 6 => (limbs [0x8046018835480300,0x35455200c01b04a,0x55003006c2ac8418,0xc02306a914601893,0xa106098035545420,0x86])
    | 7 => (limbs [0x9826011245081300,0x66914320c022886,0x50813008c9804098,0xc0334a2a106010c4,0xa280118036556204,0x86])
    | 8 => (limbs [0x10040180454c0300,0x35145420c00006a,0x38c0200ca2124518,0x8019c2a900600003,0x9a84018000141430,0x2c])
    | 9 => (limbs [0xa00600995590d300,0x6510d304c02104a,0x2402300cd1aa4098,0xc03346aa00601944,0x1aa8918045148304,0xc4])
    | 10 => (limbs [0x1006015933909300,0x6010d420c01b0ab,0x58c03000022a6010,0xc019260902601185,0xaa60180464d4200,0x4c])
    | 11 => (limbs [0x212600005250c200,0x204d5200c01b2a0,0x5402300ac99c4518,0xc02b064a02601802,0xaa4018063115300,0x89])
    | 12 => (limbs [0xa00600c9154c0300,0x65109204c02182a,0x50c8300c6a286098,0xc00b28a180601814,0x21a64980668d5400,0xca])
    | 13 => (limbs [0x90260114424c1300,0x1152008032a60,0x54c03000012a6010,0xc0328408046019a2,0x2284518036540424,0x84])
    | 14 => (limbs [0x200601193508a300,0x6694c404c00aaab,0x5480300ac9146018,0xc02008a0046019a1,0xaa6018030515300,0x86])
    | 15 => (limbs [0xa1060114154c0300,0x45109204c01b0a2,0x48802006c2246098,0xc030084a02600004,0xa808418046556204,0x6c])
    | 16 => (limbs [0x900600d515480300,0xd5200802182a,0x5500300002284010,0xc02122a980601083,0x20040980404d5400,0x8a])
    | 17 => (limbs [0x9806000035080200,0xd4420801142a,0x481300861aa8018,0x800b24a19c601144,0x9928098000055200,0x8c])
    | 18 => (limbs [0x100600195590c300,0x450c1204c0230ab,0x590d3002aaac6018,0xc032864a00600985,0x202609806694c424,0xca])
    | 19 => (limbs [0xa1060118254ce300,0x66940324c0224a2,0x59003004ca808698,0x80030ab210600985,0x12a801800010c400,0x8c])
    | 20 => (limbs [0x1024018032481300,0x45108304c000080,0x55002006a1824098,0xc03128a980600001,0x9aa8018030455300,0x80])
    | 21 => (limbs [0x914600ce51508300,0x66948404c032864,0x5500300862284518,0xc032a40004600c92,0x1aa4018061508324,0xc0])
    | 22 => (limbs [0x192600ce154c0300,0x10030480230ab,0x5500300ac2244098,0x803348a102601013,0x12a8018000115300,0x84])
    | 23 => (limbs [0x9006001922881300,0x320d5200c03106a,0x50ce3008a2ac4098,0xc01022a900600150,0x2988090045455300])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0xa00600d815480300,0x300d5200c02304a,0x55003008a9a84018,0xc03006aa24601883,0x9000118044895300,0x6c])
    | 1 => (limbs [0x9826005920002300,0x46095400c032864,0x3080200001a84010,0xc023264202600004,0xaa6018046156200,0x84])
    | 2 => (limbs [0x1006011833908300,0x600d5420c013280,0x5480300002286410,0xc032884190600813,0xa2840980564ce404,0xc4])
    | 3 => (limbs [0x114600d535100300,0x1014008022467,0x481300c622a4018,0x8000084980401884,0x2808690000140424])
    | 4 => (limbs [0xa0060195430ce300,0x62515200c01a82a,0x2500200601a80118,0xc01142a900600004,0x1908098066915304,0xac])
    | 5 => (limbs [0x98060118558c0300,0x30495300c02128a,0x5500300caa026098,0xc02324a0046010c1,0x8aa8018043095400,0x64])
    | 6 => (limbs [0x1006000043100200,0x60095338c00b28a,0x54c020086a2a4518,0x800b2a0212600002,0x1146098000100300,0x6c])
    | 7 => (limbs [0x18060194324c1300,0x62114304c022a4a,0x55003006c9280118,0xc02124a004600d52,0x21a8098042115300,0xca])
    | 8 => (limbs [0xa106011935002300,0x62141430c019ca2,0x50ce300ca2006018,0x803006a914600592,0x1aa4018000101300,0x84])
    | 9 => (limbs [0x2006011240500300,0x650c1008c02b267,0x5500300002908610,0x8000080100401121,0x8aa801800008a400,0x84])
    | 10 => (limbs [0x2246011515480300,0x10c424800326a,0x50c12008a92a6018,0xc022a4a980600004,0x1804098020455200,0x8a])
    | 11 => (limbs [0x9006018d450c1300,0x464d4228c021a6a,0x50023006722a6018,0xc012aab180601154,0x1a88010006514008])
    | 12 => (limbs [0x9806018845480300,0x36500008c02304a,0x24c0300001926010,0xc01904aa00601944,0x2286090044855200])
    | 13 => (limbs [0x1826000035480200,0x338d5400c03188a,0x54c0300cd12a0118,0xc01b28a1006008a4,0x12a8010040455300])
    | 14 => (limbs [0xa006010815480300,0x25055300c01aa2a,0x58c0300c6a2a6018,0xc01822a980601155,0x92a80180464d4200,0x80])
    | 15 => (limbs [0x2246010d430c1300,0x16540324c00324a,0x2101300001024010,0xc02324a980601855,0xaa8018036095400,0x45])
    | 16 => (limbs [0x1026011915480300,0x66855300c02b067,0x5500300cd22a4018,0xc03348a114600d52,0xa286418046095338,0xc0])
    | 17 => (limbs [0xa10600d945081300,0x60115008c021aa0,0x3501300002928610,0x8013280182601804,0x2180110000100008])
    | 18 => (limbs [0x980600d85590c300,0x45101304c022a2a,0x548a300002248610,0x803348a9026019a3,0x12a80180000d4228,0xc0])
    | 19 => (limbs [0x460019558c9300,0x60115338c023260,0x54c03008c9286718,0xc032886804601192,0x10240180264d4448,0x8c])
    | 20 => (limbs [0x9026018542101300,0x338c1300c032884,0x5480300001826010,0x80000a021a4010c4,0xaac6498000095400,0x8c])
    | 21 => (limbs [0x9806005950109300,0x10d4308021a4a,0x50c02004c2ac6018,0xc032884a02600004,0x22a0118045508324,0xcd])
    | 22 => (limbs [0x90260108254c0300,0x624d5200c032a80,0x54c0300c022a6498,0xc021a2a900601121,0xa284098056112324,0x6c])
    | 23 => (limbs [0x9006018135480300,0x56508304c02008a,0x4813004c2ac6018,0xc01826a804601943,0xa2840980600c9304,0xc4])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0x9004009935002300,0x564ce200c00008a,0x28c0300cd1aa8418,0x8019c8a102601592,0x12a8018000114200,0x89])
    | 1 => (limbs [0xa006019a154c0300,0x46556304c02102a,0x59013008c2826418,0xc02324a19c600995,0x1288010044909420])
    | 2 => (limbs [0x202600d825500300,0x460d5400c023067,0x210c200671140118,0xc000045200400005,0x2906010060095448])
    | 3 => (limbs [0x20060099450c0300,0x33895300c01aa4a,0x5480300c2a286418,0xc030a6a210601001,0x29286180668d4204,0xcd])
    | 4 => (limbs [0x10260188454ce300,0x460d4200c030a8a,0x81300001286010,0xc01028a900600993,0xa0040980460d5008,0x6c])
    | 5 => (limbs [0x10060000454c0200,0x33915200c01b280,0x15083008c9800118,0xc029886a026010d5,0x22a64980164c0008,0xcd])
    | 6 => (limbs [0x1826019440402300,0x2b045])
    | _ => 0
  | _, _ => 0
private def cut2At6 (i : Nat) : Nat :=
  (cut2At6Blocks (i / 192) (i / 8 % 24) >>> (41 * (i % 8))) &&& 0x1ffffffffff
private def states7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xfc004c8fe4886ebf,0xabf44c3757b923ea,0x4dafdc92957f119d,0x4c8a55fc46])
    | 1 => (limbs [0xfdd80697e004127f,0x87f244895fa722ea,0xdf2fdd82957e003a,0x8547d5fb92])
    | 2 => (limbs [0xfc7d1757c2e8a4bb,0xeaf001033f8003b1,0x1bafe3188d7f18b2,0x2447d5f0fa])
    | 3 => (limbs [0x7cfb2953f119f6bb,0xabf0010a3fc46cba,0xe91fdd83b55e768f,0x1f4375f000])
    | 4 => (limbs [0xdca51757e2e8349b,0x2bf294995f800ba9,0x48afd971757e9c92,0x4e4915f42a])
    | 5 => (limbs [0xfdd81f57f08922bf,0x4be001473ec6b0aa,0xce1fcfb23d7e3e83,0x854375f800])
    | 6 => (limbs [0xfd972657e528fabf,0xbf38ca55ec460d2,0xe4afd32295771bbb,0x7603757c62])
    | 7 => (limbs [0xfda60697f0a936bf,0x2bf000dd3e800959,0x7dafe230693ecb92,0x6bc5d5da62])
    | 8 => (limbs [0xfd3948d7ecb936bf,0xeaf000843fb9276a,0x52abc000e8fe7686,0x7a3fb8a])
    | 9 => (limbs [0x7c008dcfe2e8349f,0xebf068154fc627da,0xd2fced26d7f18b2,0xe3f8ba])
    | 10 => (limbs [0xbced1f57cf1392bf,0x2bf001273f9701ba,0xde1fca50697e1b86,0x573f800])
    | 11 => (limbs [0xbc9b0693ecba72bf,0x6bd3b4635fbb0e4a,0x18afca523d7e6e93,0x3b4eb5fc6f])
    | 12 => (limbs [0xfc5d0dd56ec146bf,0xabf88c375fc2a072,0x1bafcc01757e9c9d,0x68134fb2e])
    | 13 => (limbs [0xbd7b26d6e001587f,0xcbf000893f86e172,0x7dafc9b1f57f11b3,0x8c5c957c46])
    | 14 => (limbs [0xbda60693e000927f,0x65f4e4495fc621ba,0x9cafc008d4fe0042,0x68155fbb0])
    | 15 => (limbs [0x7c7d1c17e000687f,0xcbe174575fb2e52a,0x76afd970697e3e8e,0x1be2fc2a])
    | 16 => (limbs [0xbcfb0693e488349f,0x2bf4e52e5fa721ba,0x48afdc165d7f1ab9,0x26c1a5fbb0])
    | 17 => (limbs [0xfd473ed7ae4a72bf,0x6bf760375f9da0d2,0x4da7daf1757ee493,0x789d85fc26])
    | 18 => (limbs [0xfcfb0dd7f1194abf,0x49f8c45d5f800519,0x991ecd72457a5283,0x1803b800])
    | 19 => (limbs [0xbdd83b57e4886eaf,0xabb88d395db2e1ba,0xd2fe312b17e488b,0x173fc2a])
    | 20 => (limbs [0xfc5d1497e7d8babf,0xebf854fb5fbb0e4a,0x3eafc7d1d97ee484,0x2448f5fb2e])
    | 21 => (limbs [0xee0d1f57ce48babf,0x2bf068135fb922ea,0x109fe157617f1ac6,0x7247d5f001])
    | 22 => (limbs [0xfe2988d7e003786f,0x4bf8c6154fc122ea,0xcbafd2b26d76cb87,0x855395fba8])
    | 23 => (limbs [0xfc00678fe001707f,0x47f000273f9361ba,0xaafd130dd7e000b,0x68175fc63])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xfdd81757f048babb,0x47f8c45d5d800e29,0x3eafc911757e003c,0x17b3ba38])
    | 1 => (limbs [0xfcfb2457eec32ebf,0x6bf3ec9b5fbb04da,0x7dafc1a05d3e5293,0x760fb5fa72])
    | 2 => (limbs [0xfa237617eeb1f6bf,0x67d3eced5fbb03ea,0x1babd973b57e001c,0x844914f94a])
    | 3 => (limbs [0x7c001c0fe9c834bf,0x6be0012b3dc470aa,0x382f9972957ee493,0x8541a4f8fa])
    | 4 => (limbs [0xbc9b0dd5e7d8c0bf,0xc7f001233fc461ba,0x1a2fd97175760037,0x3eceb5f86e])
    | 5 => (limbs [0xfc008a4fe003827f,0xc7f0008e3fb921ba,0x2eaed3926d7e0025,0x313f94a])
    | 6 => (limbs [0xfa310dd7f11c2abf,0xebf84c9b5fc463ea,0xd2fe151757e5286,0x3b45d5fb92])
    | 7 => (limbs [0xec370695ef2b2eb7,0xabe1f45d5fc462ea,0x301fd3917576da8f,0x7249b57800])
    | 8 => (limbs [0xf8004c4ff18a06bf,0x4bb760215fa723ea,0x109fc0004cfe2e8b,0x2113f800])
    | 9 => (limbs [0xfe311f57f18834bf,0x6bf2c81a4f9f60d2,0x472fc7d175751bc4,0x2e3f922])
    | 10 => (limbs [0xf85d06976de122af,0x69f8547d5f1363ea,0x402fe313b57f119f,0x4707d5f14a])
    | 11 => (limbs [0xfcfb2957e1b8349f,0xa6f0011c3f801069,0x1babe0d1f57e0038,0xeb3f8fa])
    | 12 => (limbs [0xfd971f57cec1dabb,0x25f000f63f8ba1ba,0xd2fd394b93e0042,0x600a55b922])
    | 13 => (limbs [0xfd273b57e7694abf,0x8bf8a6155f8fa0d2,0x48afced0693f0ab3,0x2133fc62])
    | 14 => (limbs [0xfa230257e52922bf,0xcbf174375794a3ea,0x3eaf8006bcfe4d91,0x88c915f9f6])
    | 15 => (limbs [0xfa020dd5ef1272bf,0x2bf4e4915dc623ea,0xe92fdc93d97f11a7,0x26c5d5fbb0])
    | 16 => (limbs [0xedc93ed7e4d8babb,0x2bb000153f9802ea,0xd2fc0018cfeec27,0x2c81a5f86e])
    | 17 => (limbs [0xfe314e57e1b868af,0x49e3b4375fc46e4a,0x48adcfb0dd5e3e83,0x1f437572ea])
    | 18 => (limbs [0xfd973ad7e002267f,0xbf4281a5f800049,0x52afc00264ff0aa0,0x1745a5fa72])
    | 19 => (limbs [0xde232a97e0011e7f,0x2bf1f47a5f800f29,0x3eafcb80dd7ee492,0x4281a4fa72])
    | 20 => (limbs [0xfc00758ff0a8babb,0x6bf0012e2f9da48a,0xcba7e152957d1893,0x523fc62])
    | 21 => (limbs [0xf6020dd7eda8fabf,0x49f0dc1a478006b9,0x76afdc52957eec03,0x3b45d5dc42])
    | 22 => (limbs [0xfc00300fee4b2ebf,0xbf6f0915f800da9,0x21fd973ed7f18bb,0x4e41a4f800])
    | 23 => (limbs [0xed390dd7f189f6bf,0x7f725be4f9f62ea,0x2baee2365d7e0010,0x854a55f8ba])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xfc002c8ff118fabf,0xabf1f45d5dc462ea,0x52a7e1565d7e488f,0x1f47a5f42a])
    | 1 => (limbs [0xfe312957ee48349f,0xabb8543757a564da,0x48afc00808feec0b,0x8c4045f936])
    | 2 => (limbs [0xfc00698fe001547f,0x2bf65c1a4f9f63ea,0x801fdc90dd5f0ab9,0x8a5395f800])
    | 3 => (limbs [0xfc9b2657e7691cbf,0xcbf8c41a4f936422,0x1baec7d0693e1b85,0xdc31578ba])
    | _ => 0
  | _, _ => 0
private def states7 (i : Nat) : Nat :=
  (states7Blocks (i / 192) (i / 8 % 24) >>> (29 * (i % 8))) &&& 0x1fffffff
private def jumps7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x2000000ac2201806,0x5])
    | 1 => (limbs [0xbe2b0040b804,0x80])
    | 2 => (limbs [0x201004000000200c,0x1581])
    | 3 => (limbs [0x10001381a01004,0x480])
    | 4 => (limbs [0x2184001984707816,0x2080])
    | 5 => (limbs [0xa028981002c0680a,0xb00])
    | 6 => (limbs [0x61a43a0000a1b800,0x2640])
    | 7 => (limbs [0x63c8020208a5700a,0x400])
    | 8 => (limbs [0x26855900802068d3,0x900])
    | 9 => (limbs [0x884603050260600a,0x2400])
    | 10 => (limbs [0x21c2230206217284,0x8980])
    | 11 => (limbs [0x91d0000185401a2d,0x224])
    | 12 => (limbs [0x2030001001e00800,0x68d])
    | 13 => (limbs [0x200044ba01e9ae20,0x9b40])
    | 14 => (limbs [0xc0185c498000b289,0x9])
    | 15 => (limbs [0xc0400aadc06082ad,0xb652])
    | 16 => (limbs [0x873814c2c2c08906,0x4107])
    | 17 => 0x27600000
    | _ => 0
  | _, _ => 0
private def jumps7 (i : Nat) : Nat :=
  (jumps7Blocks (i / 192) (i / 8 % 24) >>> (10 * (i % 8))) &&& 0x3ff
private def cut1At7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xaa8010033840200,0x2a99c400c100880,0x20060900414c420,0x2aa00401053008])
    | 1 => (limbs [0x2246290045446200,0xab0804004610480,0x18a801005150c20,0x80804401143048])
    | 2 => (limbs [0x8c0110005046200,0xa221a400d400880,0x21a829004350c20,0x20004400ce0088])
    | 3 => (limbs [0x2088010041504200,0x2aa244010c41480,0x18a621003100220,0x67004401143148])
    | 4 => (limbs [0x8c8010044846200,0x6a2004009510080,0x218231001044020,0x20880401011008])
    | 5 => (limbs [0x18a0110045440200,0x2082014d40480,0x280821004480220,0x672024014c4048])
    | 6 => (limbs [0x2808610040002200,0x2002011241480,0xaa80100454c520,0x6718a4010d3048])
    | 7 => (limbs [0x1aa89100404c0200,0x1802005530080,0x224829004304020,0x6a88c401414108])
    | 8 => (limbs [0x1a820900430c0200,0xab180400c430480,0x2ac86100338c420,0x8a004400d54008])
    | 9 => (limbs [0x22a6290044846200,0x2a2244010d41080,0x188601004350c20,0xab202401121188])
    | 10 => (limbs [0x18801100514c1200,0xa09884001533880,0x22480100150ce20,0x6a08c400d51008])
    | 11 => (limbs [0x2246010043041200,0xab188400c530480,0xa880100000c010,0x8a188401454348])
    | 12 => (limbs [0x19c23100500c5200,0x6720a4015640480,0x2a231003104120,0xa2244010c3388])
    | 13 => (limbs [0x12a601005010d200,0xab0804001433880,0x180011005310520,0x86982401054108])
    | 14 => (limbs [0x1aa8910055841200,0xab0824010d33880,0x22a60900454c020,0x2a224400c51048])
    | 15 => (limbs [0xa801100450ce200,0x6a08c4010c40080,0x224861003500220,0x8a182400c44048])
    | 16 => (limbs [0x2248210044840200,0x8a082400ce10480,0x28286100454c120,0x89180400c51008])
    | 17 => (limbs [0x8208030441200,0x6718a4011231080,0x1aa23100304c020,0xa098a401153008])
    | 18 => (limbs [0x19c8210041500200,0x8688c4014031480,0x200804490020,0x4aa00400554008])
    | 19 => (limbs [0x18a6210033840200,0x828824010c33880,0x280869001184020,0x6a224401124048])
    | 20 => (limbs [0x282310041046200,0x82202400c530480,0x1a801100558c120,0x8a0804010c0088])
    | 21 => (limbs [0x22a01100118c1200,0xa2244004630480,0x18a809005050d20,0x60804401153108])
    | 22 => (limbs [0x2828290035440200,0x86a024011511880,0xaa601005590c20,0x80882401454308])
    | 23 => (limbs [0x29882900054ce200,0xab182400ce30080,0xaa671004504620,0x6a2244010d4048])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x18a2310045446200,0x8688c400d540080,0x8c201003544120,0x4a980400550088])
    | 1 => (limbs [0x20820100430c5200,0x82180400c530080,0x1a889100400c020,0x8218a401041048])
    | 2 => (limbs [0x20a6290035504200,0x82188400c500880,0x218621000010010,0x8a880400ce4008])
    | 3 => (limbs [0xa80110044841200,0x2a9804010540480,0x21880100304c020,0x89202400540088])
    | 4 => (limbs [0x19c6010055904200,0x6a082400ce41480,0x21823100450c120,0x6a208401143388])
    | 5 => (limbs [0x22a209005050c200,0x6a080400ce30480,0x180209004504120,0x2a19c400464008])
    | 6 => (limbs [0x21a6710041501200,0x8a9804010500880,0x8c809003390020,0x6208c401123048])
    | 7 => (limbs [0x224671005250c200,0x230044010511880,0x8c209003540220,0x60980401564108])
    | 8 => (limbs [0x282821005110d200,0xab18a4004100880,0x28891004504620,0x8a880401563148])
    | 9 => (limbs [0x21a011004490d200,0xaa244011241080,0x8c011005350520,0xa19c400d41008])
    | 10 => (limbs [0x2242310035440200,0x80804400c000880,0x21a621004150420,0x2a804401564008])
    | 11 => (limbs [0x20880100448ce200,0x2a8044011500880,0x22a011003550020,0x8a188400ce0088])
    | 12 => (limbs [0x21801100314c4200,0xa2182400ce11880,0x228209004544020,0x4aa00401121008])
    | 13 => (limbs [0x2826210031100200,0xa2a024011200880,0x224621005310120,0x8a9804010d1008])
    | 14 => (limbs [0x2ac8290040040200,0x6708c4010000880,0x1aa23100150c020,0x82880401040088])
    | 15 => (limbs [0x22a6710035441200,0x208804010d00880,0x288609004144120,0x23180401143148])
    | 16 => (limbs [0x20860900118c0200,0x2a2244001511880,0x2ac621003144120,0xaa24401123388])
    | 17 => (limbs [0x21a20900450ce200,0x671884010530480,0x19c821004480220,0x67004400951008])
    | 18 => (limbs [0x28886100154ce200,0x2aa244015641480,0x228601005110120,0x8a08c401001048])
    | 19 => (limbs [0x2808290045040200,0x8a0044014943080,0x2a671003044020,0x2aa24400410088])
    | 20 => (limbs [0x1aa8210011901200,0x8a082400c410080,0x20280100434c020,0xa08c4010d4308])
    | 21 => (limbs [0x22a6710035402200,0x8919c4000010040,0x1aa80100448c520,0x6208c401153108])
    | 22 => (limbs [0x2a23100430c1200,0x6a880400d500880,0x21882100434c520,0x89082401564348])
    | 23 => (limbs [0x19c2090043504200,0x8a1824010411880,0x218829005590020,0x80a00400d41188])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x2a8910041402200,0x230044010511880,0x218809001000220,0x8a004401014008])
    | 1 => (limbs [0x21a80100448c1200,0x672024005530080,0x22a671003144620,0xab21a400c01008])
    | 2 => (limbs [0x1aa8910050105200,0x892184010400880,0x19c60900404c120,0x8a882401444048])
    | 3 => (limbs [0x22860100500c4200,0x8921a4015630080,0x22401100050ce20,0x2a19c400ce1188])
    | _ => 0
  | _, _ => 0
private def cut1At7 (i : Nat) : Nat :=
  (cut1At7Blocks (i / 192) (i / 8 % 24) >>> (31 * (i % 8))) &&& 0x7fffffff
private def cut2At7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x12a8010033880200,0x4a99c400c100880,0x20060900424c820,0x4aa00401093008])
    | 1 => (limbs [0x224649004548a200,0xab1004008a20480,0x192801005250c20,0x80804401143048])
    | 2 => (limbs [0x114011000508a200,0xa421a400d400880,0x21a849004350c20,0x40004400ce0088])
    | 3 => (limbs [0x2108010042508200,0x4aa244010c42480,0x192641003200220,0x67004401143248])
    | 4 => (limbs [0x114801004488a200,0x6a2004000020040,0x218451002048020,0x40900401012008])
    | 5 => (limbs [0x1920110045480200,0xa2a104014d40480,0x280841004480220,0x672024014c4048])
    | 6 => (limbs [0x2808610040002200,0x2aa004011242480,0x12a80100454c920,0x671924010d3048])
    | 7 => (limbs [0x1aa89100404c0200,0x2a9804009530080,0x224849004308020,0x6a914401414208])
    | 8 => (limbs [0x1a840900430c0200,0xab180400c830480,0x2ac86100338c820,0x8a004400d54008])
    | 9 => (limbs [0x22a649004488a200,0x4a2244010d42080,0x190601004350c20,0xab202401122288])
    | 10 => (limbs [0x19001100524c1200,0xa09904001533880,0x22480100250ce20,0x6a114400d52008])
    | 11 => (limbs [0x2246010043081200,0xab190400c930480,0x12880100154c020,0x8a190401494348])
    | 12 => (limbs [0x19c45100500c9200,0x672124015640480,0x2a451003208120,0xa2244010c3388])
    | 13 => (limbs [0x600805010d200,0xab1004001433880,0x180011005310920,0x86982401094208])
    | 14 => (limbs [0x1aa8910055881200,0xab1024010d33880,0x22a60900454c020,0x4a224400c92048])
    | 15 => (limbs [0x12801100450ce200,0x6a1144010c40080,0x224861003500220,0x8a182400c84048])
    | 16 => (limbs [0x2248410044880200,0x8a102400ce20480,0x28286100454c120,0x89180400c92008])
    | 17 => (limbs [0x28a8410030481200,0x671924011232080,0x1aa45100304c020,0xa0992401153008])
    | 18 => (limbs [0x19c8410042500200,0x869144014032480,0xaa401004490020,0x200200954008])
    | 19 => (limbs [0x1926410033880200,0x849024010c33880,0x280869002288020,0x6a224401124048])
    | 20 => (limbs [0x28451004208a200,0x84202400c930480,0x1a801100558c120,0x8a1004010c0088])
    | 21 => (limbs [0x22a01100228c1200,0xa2244008a30480,0x192809005050d20,0x60804401153208])
    | 22 => (limbs [0x2828490035480200,0x86a024011522880,0x12a601005590c20,0x80902401494308])
    | 23 => (limbs [0x29884900054ce200,0xab182400ce30080,0x12a671004508a20,0x6a2244010d4048])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x192451004548a200,0x86914400d540080,0x114401003548120,0x180200950088])
    | 1 => (limbs [0x21040100430c9200,0x84180400c930080,0x1a889100400c020,0x84192401082048])
    | 2 => (limbs [0x2126490035508200,0x84190400c900880,0x218641001550020,0x8a900400ce4008])
    | 3 => (limbs [0x1280110044881200,0x4a9804010940480,0x21880100304c020,0x89202400940088])
    | 4 => (limbs [0x19c6010055908200,0x6a102400ce42480,0x21845100450c120,0x6a210401143388])
    | 5 => (limbs [0x22a409005050c200,0x6a100400ce30480,0x180409004508120,0x4a19c4008a4008])
    | 6 => (limbs [0x21a6710042501200,0x8a9804010900880,0x114809003390020,0x64114401123048])
    | 7 => (limbs [0x224671000010c100,0x450044010922880,0x114409003540220,0x60980401564208])
    | 8 => (limbs [0x282841005210d200,0xab1924008100880,0x28891004508a20,0x8a900401563248])
    | 9 => (limbs [0x21a011004490d200,0xaa244011242080,0x114011005350920,0xa19c400d42008])
    | 10 => (limbs [0x2244510035480200,0x80804400c000880,0x21a641004250820,0x4a804401564008])
    | 11 => (limbs [0x21080100448ce200,0x4a8044011500880,0x22a011003550020,0x8a190400ce0088])
    | 12 => (limbs [0x21801100324c8200,0xa4182400ce22880,0x228409004548020,0x200201122008])
    | 13 => (limbs [0x2826410032100200,0xa4a024011200880,0x224641005310120,0x8a9804010d2008])
    | 14 => (limbs [0x2ac8490040080200,0x671144010000880,0x1aa45100250c020,0x84900401080088])
    | 15 => (limbs [0x22a6710035481200,0x409004010d00880,0x290609004248120,0x45180401143248])
    | 16 => (limbs [0x21060900228c0200,0x4a2244001522880,0x2ac641003248120,0xaa24401123388])
    | 17 => (limbs [0x21a40900450ce200,0x671904010930480,0x19c841004480220,0x67004400002004])
    | 18 => (limbs [0x29086100254ce200,0x4aa244015642480,0x228601005210120,0x8a114401002048])
    | 19 => (limbs [0x2808490045080200,0x8a0044000043040,0x2a671003048020,0x4aa24400810088])
    | 20 => (limbs [0x1aa8410022901200,0x8a102400c820080,0x20280100434c020,0xa1144010d4308])
    | 21 => (limbs [0x22a6710035402200,0x8919c4005520080,0x1aa80100448c920,0x64114401153208])
    | 22 => (limbs [0x2a45100430c1200,0x6a900400d500880,0x21884100434c920,0x89102401564348])
    | 23 => (limbs [0x19c4090043508200,0x8a1824010822880,0x218849005590020,0x80a00400d42288])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x2a8910042402200,0x450044010922880,0x218809002000220,0x8a004401014008])
    | 1 => (limbs [0x21a80100448c1200,0x672024009530080,0x22a671003248a20,0xab21a400c02008])
    | 2 => (limbs [0x1aa8910050109200,0x892184010800880,0x19c60900404c120,0x8a902401484048])
    | 3 => (limbs [0x22860100500c8200,0x8921a4015630080,0x22401100050ce20,0x4a19c400ce2288])
    | _ => 0
  | _, _ => 0
private def cut2At7 (i : Nat) : Nat :=
  (cut2At7Blocks (i / 192) (i / 8 % 24) >>> (31 * (i % 8))) &&& 0x7fffffff
private def states8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xfe3e9f8fb3f8fa7f,0xb9bc373f9da7f8c4,0x244fe1])
    | 1 => (limbs [0xff0a9fc1a3fc467f,0x49fc5d3f8ba7b4e4,0x65cfee])
    | 2 => (limbs [0xfeec1fca53f8345f,0x26c])
    | _ => 0
  | _, _ => 0
private def states8 (i : Nat) : Nat :=
  (states8Blocks (i / 192) (i / 8 % 24) >>> (19 * (i % 8))) &&& 0x7ffff
private def jumps8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xa00000018080380e,0x2a])
    | _ => 0
  | _, _ => 0
private def jumps8 (i : Nat) : Nat :=
  (jumps8Blocks (i / 192) (i / 8 % 24) >>> (10 * (i % 8))) &&& 0x3ff
private def cut1At8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x84020820002100,0x19c200c410086880,0x2008033840])
    | 1 => (limbs [0x4044022420105100,0x8c2004610020880,0x8608030440])
    | 2 => (limbs [0x3144020020112100,0x60080])
    | _ => 0
  | _, _ => 0
private def cut1At8 (i : Nat) : Nat :=
  (cut1At8Blocks (i / 192) (i / 8 % 24) >>> (21 * (i % 8))) &&& 0x1fffff
private def cut2At8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x84021020002100,0x19c200c810086880,0x4008033840])
    | 1 => (limbs [0x4044022420109100,0x1142008a10040880,0x8608030440])
    | 2 => (limbs [0x3244020020112100,0x60080])
    | _ => 0
  | _, _ => 0
private def cut2At8 (i : Nat) : Nat :=
  (cut2At8Blocks (i / 192) (i / 8 % 24) >>> (21 * (i % 8))) &&& 0x1fffff
private def states9Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x3f
    | _ => 0
  | _, _ => 0
private def states9 (i : Nat) : Nat :=
  (states9Blocks (i / 192) (i / 8 % 24) >>> (6 * (i % 8))) &&& 0x3f
private def jumps9Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | _ => 0
  | _, _ => 0
private def jumps9 (i : Nat) : Nat :=
  (jumps9Blocks (i / 192) (i / 8 % 24) >>> (1 * (i % 8))) &&& 0x1
private def cut1At9Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | _ => 0
  | _, _ => 0
private def cut1At9 (i : Nat) : Nat :=
  (cut1At9Blocks (i / 192) (i / 8 % 24) >>> (1 * (i % 8))) &&& 0x1
private def cut2At9Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | _ => 0
  | _, _ => 0
private def cut2At9 (i : Nat) : Nat :=
  (cut2At9Blocks (i / 192) (i / 8 % 24) >>> (1 * (i % 8))) &&& 0x1
private def dataAt : Nat → Nat → Nat
  | 2 => states2
  | 3 => states3
  | 4 => states4
  | 5 => states5
  | 6 => states6
  | 7 => states7
  | 8 => states8
  | 9 => states9
  | _ => fun _ => 0
private def jumpAt : Nat → Nat → Nat
  | 2 => jumps2
  | 3 => jumps3
  | 4 => jumps4
  | 5 => jumps5
  | 6 => jumps6
  | 7 => jumps7
  | 8 => jumps8
  | 9 => jumps9
  | _ => fun _ => 0
private def cut1At : Nat → Nat → Nat
  | 2 => cut1At2
  | 3 => cut1At3
  | 4 => cut1At4
  | 5 => cut1At5
  | 6 => cut1At6
  | 7 => cut1At7
  | 8 => cut1At8
  | 9 => cut1At9
  | _ => fun _ => 0
private def cut2At : Nat → Nat → Nat
  | 2 => cut2At2
  | 3 => cut2At3
  | 4 => cut2At4
  | 5 => cut2At5
  | 6 => cut2At6
  | 7 => cut2At7
  | 8 => cut2At8
  | 9 => cut2At9
  | _ => fun _ => 0
private def N : Nat → Nat
  | 2 => 6
  | 3 => 20
  | 4 => 164
  | 5 => 832
  | 6 => 1202
  | 7 => 416
  | 8 => 20
  | 9 => 1
  | _ => 0
private def buckets : Nat → Nat
  | 2 => 2
  | 3 => 7
  | 4 => 55
  | 5 => 278
  | 6 => 401
  | 7 => 139
  | 8 => 7
  | 9 => 1
  | _ => 1
private def decodeWords : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => wireAt (w &&& wordMask) :: decodeWords n (w >>> wordWidth)

private def S (s i : Nat) : List Nat :=
  let w := dataAt s i
  let ir := List.range 6 |>.filter (fun j => w.testBit j)
  (ir.map fun j => roots.getD j 0) ++ decodeWords ((w >>> 6) &&& 7) (w >>> 9)

private def idx (s : Nat) (ws : List Nat) : Nat :=
  let h := hState ws
  let u := jumpAt s (h % buckets s)
  if u.testBit 0 then u >>> 1 else
    (((((h ^^^ ((u >>> 1) * 2654435761)) * 7640891576956012809) &&& dom_63) >>> 32) % N s)

private def cut (s i : Nat) (zs : List Nat) : Bool :=
  checkCutEntry dB rootsB 8 s zs (cut1At (s + 1) i) ||
    checkCutEntry dD rootsD 8 s zs (cut2At (s + 1) i)

private theorem cut_no (s i : Nat) (zs : List Nat) (h : cut s i zs = true) :
    ¬ RunD dom goal s zs := by
  intro hr
  have hr' : RunD dom (goal &&& dom) s zs := by
    have e : goal &&& dom = goal := by decide +kernel
    rw [e]
    exact hr
  simp only [cut, Bool.or_eq_true] at h
  rcases h with hB | hD
  · exact checkCutEntry_sound (dSub := dB) (TSub := target)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Cofactor.lowerB _ hB hr'
  · exact checkCutEntry_sound (dSub := dD) (TSub := target)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      lowerD _ hD hr'

private def checkState := verifyState dom goal trueRows S N idx cut
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_2_0 : span (checkState 2) 6 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_0 : span (checkState 3) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_16 : span (checkState 3) 4 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_0 : span (checkState 4) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_16 : span (checkState 4) 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_32 : span (checkState 4) 16 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_48 : span (checkState 4) 16 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_64 : span (checkState 4) 16 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_80 : span (checkState 4) 16 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_96 : span (checkState 4) 16 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_112 : span (checkState 4) 16 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_128 : span (checkState 4) 16 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_144 : span (checkState 4) 16 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_160 : span (checkState 4) 4 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_0 : span (checkState 5) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_16 : span (checkState 5) 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_32 : span (checkState 5) 16 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_48 : span (checkState 5) 16 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_64 : span (checkState 5) 16 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_80 : span (checkState 5) 16 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_96 : span (checkState 5) 16 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_112 : span (checkState 5) 16 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_128 : span (checkState 5) 16 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_144 : span (checkState 5) 16 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_160 : span (checkState 5) 16 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_176 : span (checkState 5) 16 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_192 : span (checkState 5) 16 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_208 : span (checkState 5) 16 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_224 : span (checkState 5) 16 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_240 : span (checkState 5) 16 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_256 : span (checkState 5) 16 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_272 : span (checkState 5) 16 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_288 : span (checkState 5) 16 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_304 : span (checkState 5) 16 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_320 : span (checkState 5) 16 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_336 : span (checkState 5) 16 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_352 : span (checkState 5) 16 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_368 : span (checkState 5) 16 368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_384 : span (checkState 5) 16 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_400 : span (checkState 5) 16 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_416 : span (checkState 5) 16 416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_432 : span (checkState 5) 16 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_448 : span (checkState 5) 16 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_464 : span (checkState 5) 16 464 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_480 : span (checkState 5) 16 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_496 : span (checkState 5) 16 496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_512 : span (checkState 5) 16 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_528 : span (checkState 5) 16 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_544 : span (checkState 5) 16 544 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_560 : span (checkState 5) 16 560 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_576 : span (checkState 5) 16 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_592 : span (checkState 5) 16 592 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_608 : span (checkState 5) 16 608 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_624 : span (checkState 5) 16 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_640 : span (checkState 5) 16 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_656 : span (checkState 5) 16 656 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_672 : span (checkState 5) 16 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_688 : span (checkState 5) 16 688 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_704 : span (checkState 5) 16 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_720 : span (checkState 5) 16 720 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_736 : span (checkState 5) 16 736 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_752 : span (checkState 5) 16 752 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_768 : span (checkState 5) 16 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_784 : span (checkState 5) 16 784 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_800 : span (checkState 5) 16 800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_816 : span (checkState 5) 16 816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_0 : span (checkState 6) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_16 : span (checkState 6) 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_32 : span (checkState 6) 16 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_48 : span (checkState 6) 16 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_64 : span (checkState 6) 16 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_80 : span (checkState 6) 16 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_96 : span (checkState 6) 16 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_112 : span (checkState 6) 16 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_128 : span (checkState 6) 16 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_144 : span (checkState 6) 16 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_160 : span (checkState 6) 16 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_176 : span (checkState 6) 16 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_192 : span (checkState 6) 16 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_208 : span (checkState 6) 16 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_224 : span (checkState 6) 16 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_240 : span (checkState 6) 16 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_256 : span (checkState 6) 16 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_272 : span (checkState 6) 16 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_288 : span (checkState 6) 16 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_304 : span (checkState 6) 16 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_320 : span (checkState 6) 16 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_336 : span (checkState 6) 16 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_352 : span (checkState 6) 16 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_368 : span (checkState 6) 16 368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_384 : span (checkState 6) 16 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_400 : span (checkState 6) 16 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_416 : span (checkState 6) 16 416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_432 : span (checkState 6) 16 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_448 : span (checkState 6) 16 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_464 : span (checkState 6) 16 464 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_480 : span (checkState 6) 16 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_496 : span (checkState 6) 16 496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_512 : span (checkState 6) 16 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_528 : span (checkState 6) 16 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_544 : span (checkState 6) 16 544 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_560 : span (checkState 6) 16 560 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_576 : span (checkState 6) 16 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_592 : span (checkState 6) 16 592 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_608 : span (checkState 6) 16 608 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_624 : span (checkState 6) 16 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_640 : span (checkState 6) 16 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_656 : span (checkState 6) 16 656 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_672 : span (checkState 6) 16 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_688 : span (checkState 6) 16 688 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_704 : span (checkState 6) 16 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_720 : span (checkState 6) 16 720 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_736 : span (checkState 6) 16 736 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_752 : span (checkState 6) 16 752 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_768 : span (checkState 6) 16 768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_784 : span (checkState 6) 16 784 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_800 : span (checkState 6) 16 800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_816 : span (checkState 6) 16 816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_832 : span (checkState 6) 16 832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_848 : span (checkState 6) 16 848 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_864 : span (checkState 6) 16 864 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_880 : span (checkState 6) 16 880 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_896 : span (checkState 6) 16 896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_912 : span (checkState 6) 16 912 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_928 : span (checkState 6) 16 928 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_944 : span (checkState 6) 16 944 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_960 : span (checkState 6) 16 960 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_976 : span (checkState 6) 16 976 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_992 : span (checkState 6) 16 992 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1008 : span (checkState 6) 16 1008 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1024 : span (checkState 6) 16 1024 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1040 : span (checkState 6) 16 1040 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1056 : span (checkState 6) 16 1056 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1072 : span (checkState 6) 16 1072 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1088 : span (checkState 6) 16 1088 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1104 : span (checkState 6) 16 1104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1120 : span (checkState 6) 16 1120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1136 : span (checkState 6) 16 1136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1152 : span (checkState 6) 16 1152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1168 : span (checkState 6) 16 1168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1184 : span (checkState 6) 16 1184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_6_1200 : span (checkState 6) 2 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_0 : span (checkState 7) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_16 : span (checkState 7) 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_32 : span (checkState 7) 16 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_48 : span (checkState 7) 16 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_64 : span (checkState 7) 16 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_80 : span (checkState 7) 16 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_96 : span (checkState 7) 16 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_112 : span (checkState 7) 16 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_128 : span (checkState 7) 16 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_144 : span (checkState 7) 16 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_160 : span (checkState 7) 16 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_176 : span (checkState 7) 16 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_192 : span (checkState 7) 16 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_208 : span (checkState 7) 16 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_224 : span (checkState 7) 16 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_240 : span (checkState 7) 16 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_256 : span (checkState 7) 16 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_272 : span (checkState 7) 16 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_288 : span (checkState 7) 16 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_304 : span (checkState 7) 16 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_320 : span (checkState 7) 16 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_336 : span (checkState 7) 16 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_352 : span (checkState 7) 16 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_368 : span (checkState 7) 16 368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_384 : span (checkState 7) 16 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_7_400 : span (checkState 7) 16 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_0 : span (checkState 8) 16 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_16 : span (checkState 8) 4 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_9_0 : span (checkState 9) 1 0 = true := by decide +kernel
private theorem level_2 : ∀ i, 0 ≤ i → i < 6 → checkState 2 i = true :=
  (span_ok check_2_0)
private theorem level_3 : ∀ i, 0 ≤ i → i < 20 → checkState 3 i = true :=
  (range_split (span_ok check_3_0)
    (span_ok check_3_16))
private theorem level_4 : ∀ i, 0 ≤ i → i < 164 → checkState 4 i = true :=
  (range_split (range_split (range_split (span_ok check_4_0)
    (span_ok check_4_16))
    (range_split (span_ok check_4_32)
    (range_split (span_ok check_4_48)
    (span_ok check_4_64))))
    (range_split (range_split (span_ok check_4_80)
    (range_split (span_ok check_4_96)
    (span_ok check_4_112)))
    (range_split (span_ok check_4_128)
    (range_split (span_ok check_4_144)
    (span_ok check_4_160)))))
private theorem level_5 : ∀ i, 0 ≤ i → i < 832 → checkState 5 i = true :=
  (range_split (range_split (range_split (range_split (range_split (span_ok check_5_0)
    (range_split (span_ok check_5_16)
    (span_ok check_5_32)))
    (range_split (span_ok check_5_48)
    (range_split (span_ok check_5_64)
    (span_ok check_5_80))))
    (range_split (range_split (span_ok check_5_96)
    (range_split (span_ok check_5_112)
    (span_ok check_5_128)))
    (range_split (range_split (span_ok check_5_144)
    (span_ok check_5_160))
    (range_split (span_ok check_5_176)
    (span_ok check_5_192)))))
    (range_split (range_split (range_split (span_ok check_5_208)
    (range_split (span_ok check_5_224)
    (span_ok check_5_240)))
    (range_split (span_ok check_5_256)
    (range_split (span_ok check_5_272)
    (span_ok check_5_288))))
    (range_split (range_split (span_ok check_5_304)
    (range_split (span_ok check_5_320)
    (span_ok check_5_336)))
    (range_split (range_split (span_ok check_5_352)
    (span_ok check_5_368))
    (range_split (span_ok check_5_384)
    (span_ok check_5_400))))))
    (range_split (range_split (range_split (range_split (span_ok check_5_416)
    (range_split (span_ok check_5_432)
    (span_ok check_5_448)))
    (range_split (span_ok check_5_464)
    (range_split (span_ok check_5_480)
    (span_ok check_5_496))))
    (range_split (range_split (span_ok check_5_512)
    (range_split (span_ok check_5_528)
    (span_ok check_5_544)))
    (range_split (range_split (span_ok check_5_560)
    (span_ok check_5_576))
    (range_split (span_ok check_5_592)
    (span_ok check_5_608)))))
    (range_split (range_split (range_split (span_ok check_5_624)
    (range_split (span_ok check_5_640)
    (span_ok check_5_656)))
    (range_split (span_ok check_5_672)
    (range_split (span_ok check_5_688)
    (span_ok check_5_704))))
    (range_split (range_split (span_ok check_5_720)
    (range_split (span_ok check_5_736)
    (span_ok check_5_752)))
    (range_split (range_split (span_ok check_5_768)
    (span_ok check_5_784))
    (range_split (span_ok check_5_800)
    (span_ok check_5_816)))))))
private theorem level_6 : ∀ i, 0 ≤ i → i < 1202 → checkState 6 i = true :=
  (range_split (range_split (range_split (range_split (range_split (range_split (span_ok check_6_0)
    (span_ok check_6_16))
    (range_split (span_ok check_6_32)
    (span_ok check_6_48)))
    (range_split (range_split (span_ok check_6_64)
    (span_ok check_6_80))
    (range_split (span_ok check_6_96)
    (range_split (span_ok check_6_112)
    (span_ok check_6_128)))))
    (range_split (range_split (range_split (span_ok check_6_144)
    (span_ok check_6_160))
    (range_split (span_ok check_6_176)
    (range_split (span_ok check_6_192)
    (span_ok check_6_208))))
    (range_split (range_split (span_ok check_6_224)
    (span_ok check_6_240))
    (range_split (span_ok check_6_256)
    (range_split (span_ok check_6_272)
    (span_ok check_6_288))))))
    (range_split (range_split (range_split (range_split (span_ok check_6_304)
    (span_ok check_6_320))
    (range_split (span_ok check_6_336)
    (span_ok check_6_352)))
    (range_split (range_split (span_ok check_6_368)
    (span_ok check_6_384))
    (range_split (span_ok check_6_400)
    (range_split (span_ok check_6_416)
    (span_ok check_6_432)))))
    (range_split (range_split (range_split (span_ok check_6_448)
    (span_ok check_6_464))
    (range_split (span_ok check_6_480)
    (range_split (span_ok check_6_496)
    (span_ok check_6_512))))
    (range_split (range_split (span_ok check_6_528)
    (span_ok check_6_544))
    (range_split (span_ok check_6_560)
    (range_split (span_ok check_6_576)
    (span_ok check_6_592)))))))
    (range_split (range_split (range_split (range_split (range_split (span_ok check_6_608)
    (span_ok check_6_624))
    (range_split (span_ok check_6_640)
    (span_ok check_6_656)))
    (range_split (range_split (span_ok check_6_672)
    (span_ok check_6_688))
    (range_split (span_ok check_6_704)
    (range_split (span_ok check_6_720)
    (span_ok check_6_736)))))
    (range_split (range_split (range_split (span_ok check_6_752)
    (span_ok check_6_768))
    (range_split (span_ok check_6_784)
    (range_split (span_ok check_6_800)
    (span_ok check_6_816))))
    (range_split (range_split (span_ok check_6_832)
    (span_ok check_6_848))
    (range_split (span_ok check_6_864)
    (range_split (span_ok check_6_880)
    (span_ok check_6_896))))))
    (range_split (range_split (range_split (range_split (span_ok check_6_912)
    (span_ok check_6_928))
    (range_split (span_ok check_6_944)
    (span_ok check_6_960)))
    (range_split (range_split (span_ok check_6_976)
    (span_ok check_6_992))
    (range_split (span_ok check_6_1008)
    (range_split (span_ok check_6_1024)
    (span_ok check_6_1040)))))
    (range_split (range_split (range_split (span_ok check_6_1056)
    (span_ok check_6_1072))
    (range_split (span_ok check_6_1088)
    (range_split (span_ok check_6_1104)
    (span_ok check_6_1120))))
    (range_split (range_split (span_ok check_6_1136)
    (span_ok check_6_1152))
    (range_split (span_ok check_6_1168)
    (range_split (span_ok check_6_1184)
    (span_ok check_6_1200))))))))
private theorem level_7 : ∀ i, 0 ≤ i → i < 416 → checkState 7 i = true :=
  (range_split (range_split (range_split (range_split (span_ok check_7_0)
    (range_split (span_ok check_7_16)
    (span_ok check_7_32)))
    (range_split (span_ok check_7_48)
    (range_split (span_ok check_7_64)
    (span_ok check_7_80))))
    (range_split (range_split (span_ok check_7_96)
    (range_split (span_ok check_7_112)
    (span_ok check_7_128)))
    (range_split (range_split (span_ok check_7_144)
    (span_ok check_7_160))
    (range_split (span_ok check_7_176)
    (span_ok check_7_192)))))
    (range_split (range_split (range_split (span_ok check_7_208)
    (range_split (span_ok check_7_224)
    (span_ok check_7_240)))
    (range_split (span_ok check_7_256)
    (range_split (span_ok check_7_272)
    (span_ok check_7_288))))
    (range_split (range_split (span_ok check_7_304)
    (range_split (span_ok check_7_320)
    (span_ok check_7_336)))
    (range_split (range_split (span_ok check_7_352)
    (span_ok check_7_368))
    (range_split (span_ok check_7_384)
    (span_ok check_7_400))))))
private theorem level_8 : ∀ i, 0 ≤ i → i < 20 → checkState 8 i = true :=
  (range_split (span_ok check_8_0)
    (span_ok check_8_16))
private theorem level_9 : ∀ i, 0 ≤ i → i < 1 → checkState 9 i = true :=
  (span_ok check_9_0)
private theorem checked : ∀ s ≤ 9, ∀ i < N s, checkState s i = true := by
  intro s hs i hi
  interval_cases s
  · simp [N] at hi
  · simp [N] at hi
  · exact level_2 i (Nat.zero_le i) hi
  · exact level_3 i (Nat.zero_le i) hi
  · exact level_4 i (Nat.zero_le i) hi
  · exact level_5 i (Nat.zero_le i) hi
  · exact level_6 i (Nat.zero_le i) hi
  · exact level_7 i (Nat.zero_le i) hi
  · exact level_8 i (Nat.zero_le i) hi
  · exact level_9 i (Nat.zero_le i) hi
private theorem low : Lower dom roots goal 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom goal := by
    have hb : isConstB dom goal = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at hb; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  let zs := roots.filter (fun x => decide (x ∈ ws))
  have hsub : zs.Sublist roots := List.filter_sublist
  have hpz : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : roots.Nodup))).2 ?_
    intro x; simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  have e : goal &&& dom = goal := by decide +kernel
  rw [e] at hrun
  have hzs := Run.perm hpz hrun
  have he := subrootsFull (by decide +kernel) e essPairs (by decide +kernel) (by decide +kernel) hsub hzs
  rw [he] at hzs
  have hmin : 5 ≤ s := by have := run_len hzs; change 6 ≤ s + 1 at this; omega
  have hs : s ≤ 9 := by omega
  have heq : s = 9 := by
    by_contra hne
    have hcut : checkCutEntry dB rootsB 8 s roots 0 = true := by
      interval_cases s <;> first | contradiction | decide +kernel
    exact checkCutEntry_sound (d := dom) (T := goal) (dSub := dB) (TSub := target)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Cofactor.lowerB 0 hcut (by rwa [e])
  have hf : found S N idx s roots = true := by
    rw [heq]; decide +kernel
  simp only [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
  exact verifyState_sound (by decide +kernel) e cut_no checked s hs _ hf.1 (Run.perm hf.2 hzs)

theorem bound : Lower dom_63 roots target 10 := low
end Full

def roots_63 : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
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

def fn (x : Fin 6 → Bool) : Bool := target.testBit (tableIndex x)

theorem lower : ∀ t : ℕ, HasCircuitSize 6 fn t → 10 ≤ t :=
  lower_to_circuit6 fn target 10 (by decide +kernel) (by unfold IsConst; decide +kernel) Full.bound

theorem upper : HasCircuitSize 6 fn 10 := by
  let C : Circuit :=
    ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [0, 8]⟩,
      ⟨.or, [6, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [4, 12]⟩,
      ⟨.or, [11, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩
  exact ⟨C, by simp [C, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78176__k10_aux

theorem PEqualNP.Outside.V_meta_78176__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403540093173416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403540093173416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78176__k10_aux.upper, PEqualNP.Outside.V_meta_78176__k10_aux.lower⟩
