import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77974__k10_aux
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

private def goal : Nat := 16909583563102922888
private def dom_63 : Nat := 18446744073709551615
private def roots_63 : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
private def limbs : List Nat → Nat := List.foldr (fun w a => w + (a <<< 64)) 0
private def wordWidth : Nat := 11
private def wordMask : Nat := 2047

private def wireAtBlocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xf0f,0x3333,0x5555,0xaaaa,0xcccc,0xff00,0xffff,0x330033])
    | 1 => (limbs [0xaa00aa,0xcc00cc,0xf000f0,0xff00ff,0xffffff,0xc0c0c0c,0xf0f0f0f,0xf0fffff])
    | 2 => (limbs [0xfff0fff,0x11111111,0x22222222,0x30303030,0x33003300,0x3333ffff,0x33ff33ff,0x44444444])
    | 3 => (limbs [0x55005500,0x5555ffff,0x77777777,0xaaaa0000,0xaaaaaaaa,0xc0c0c0c0,0xcc00cc00,0xcccccccc])
    | 4 => (limbs [0xeeeeeeee,0xf000f000,0xf0f0f0f0,0xfcfcfcfc,0xff000000,0xff00ff00,0xffaaffaa,0xffccffcc])
    | 5 => (limbs [0xfff0fff0,0xffff0000,0xffffaaaa,0xffffcccc,0xffffff00,0xffffffff,0xf0000000f,0x3300000033])
    | 6 => (limbs [0x5500000055,0xaa000000aa,0xf0000000f0,0xff00000000,0xff000000ff,0xff00ff00ff,0xffffffffff,0x50500000505])
    | 7 => (limbs [0xf0f00000000,0xf0f00000f0f,0xf0f0000ffff,0xf0fffffffff,0x333300000000,0x333300003333,0x333333333333,0x33ff000033ff])
    | 8 => (limbs [0x550000005500,0x555500000000,0x555500005555,0x555555555555,0x55ff000055ff,0x5f5f00005f5f,0x777700007777,0x888800008888])
    | 9 => (limbs [0xa0a00000a0a0,0xaa000000aa00,0xaaaa0000aaaa,0xaaaaaaaaaaaa,0xcccc00000000,0xcccc0000cccc,0xcccccccccccc,0xeeee0000eeee])
    | 10 => (limbs [0xf0f00000f0f0,0xf0f0f0f0f0f0,0xff0000000000,0xff000000ff00,0xffaa0000ffaa,0xffff00000000,0xffff0000ff00,0xffff0000ffff])
    | 11 => (limbs [0xffff00ffffff,0xffff3333ffff,0xffff5555ffff,0xffffffffffff,0x3000300030003,0x5000500050005,0xa000a000a000a,0xc000c000c000c])
    | 12 => (limbs [0xf000f00000000,0xf000f000f000f,0xf000f00ff00ff,0xf00ff000f00ff,0xfffff000fffff,0x30003000300030,0x33003300000000,0x33003300330033])
    | 13 => (limbs [0x33003300ff00ff,0x33003333333333,0x3300ff003300ff,0x33333300333333,0x33ffff00000000,0x44004400440044,0x50005000500050,0x55005500000000])
    | 14 => (limbs [0x55005500550055,0x55005500ff00ff,0x550055ffffffff,0x55ffff0055ffff,0x77007700770077,0xa000a000a000a0,0xaa000000aa0000,0xaa00aa00aa00aa])
    | 15 => (limbs [0xaa00aaaaaaaaaa,0xaaaaaa00aaaaaa,0xc000c000c000c0,0xcc00cc00000000,0xcc00cc00cc00cc,0xcc00cccccccccc,0xee00ee00ee00ee,0xf0000000f00000])
    | 16 => (limbs [0xf000f000000000,0xf000f000f000f0,0xf000f0f0f0f0f0,0xf0f0f000f0f0f0,0xff000000000000,0xff000000ff0000,0xff00aa00ff00aa,0xff00cc00ff00cc])
    | 17 => (limbs [0xff00f000ff00f0,0xff00ff00000000,0xff00ff00aa00aa,0xff00ff00ff0000,0xff00ff00ff00ff,0xff00ff0fff0fff,0xff00ff33ff33ff,0xff00ff55ff55ff])
    | 18 => (limbs [0xff0fff00ff0fff,0xff33ff00ff33ff,0xff55ff00000000,0xffffff00000000,0xffffff00ffffff,0xffffffffffffff,0x101010101010101,0x202020202020202])
    | 19 => (limbs [0x303030300000000,0x3030303ffffffff,0x303ffff0303ffff,0x30f030f030f030f,0x333033303330333,0x3ff03ff03ff03ff,0x505050500000000,0x505050505050505])
    | 20 => (limbs [0x50505050f0f0f0f,0x505050555555555,0x5050505ffffffff,0x5050f0f05050f0f,0x505555505055555,0x505ffff0505ffff,0x50f050f050f050f,0x555055505550555])
    | 21 => (limbs [0x5ff05ff05ff05ff,0x808080808080808,0xa0a00000a0a0000,0xa0a0a0a0a0a0a0a,0xaaa0aaa0aaa0aaa,0xc0c0c0c00000000,0xc0c0c0c0c0c0c0c,0xc0c0c0ccccccccc])
    | 22 => (limbs [0xccc0ccc0ccc0ccc,0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0f00000f0f0000,0xf0f0000ffff0000,0xf0f0c0c0f0f0c0c])
    | 23 => (limbs [0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xf0f0f0f0f0fffff,0xf0f0f0f0fff0fff,0xf0f0f0f5f5f5f5f,0xf0f0f0fffffffff])
    | 24 => (limbs [0xf0fffff00000000,0xf0fffff0f0fffff,0xf5f0f5f0f5f0f5f,0xfff00000fff0000,0xfff0000ffff0000,0xfff0fff0fff0fff,0xfffffff0fffffff,0x1100110011001100])
    | 25 => (limbs [0x1111000011110000,0x1111111111111111,0x1111111133333333,0x11111111ffffffff,0x1111555511115555,0x1111ffff1111ffff,0x1133113311331133,0x11ff11ff11ff11ff])
    | 26 => (limbs [0x1515151515151515,0x1f1f1f1f1f1f1f1f,0x2200220022002200,0x2222000022220000,0x2222222222222222,0x2222aaaa2222aaaa,0x2a2a2a2a2a2a2a2a,0x3000300030003000])
    | 27 => (limbs [0x3030303000000000,0x3030303030303030,0x30f030f030f030f0,0x3300330000000000,0x3300330033003300,0x33003300ff00ff00,0x3300ff003300ff00,0x3322332233223322])
    | 28 => (limbs [0x3330333033303330,0x3333000000000000,0x3333000033330000,0x3333000077770000,0x3333330033333300,0x3333333300000000,0x3333333322222222,0x3333333333003300])
    | 29 => (limbs [0x3333333333330000,0x3333333333333333,0x333333333333ffff,0x3333333333ff33ff,0x3333333377777777,0x33333333ffffffff,0x333333ff333333ff,0x3333ffff00000000])
    | 30 => (limbs [0x3333ffff3333ffff,0x3333ffffffffffff,0x333f333f333f333f,0x3377337733773377,0x33ff000033ff0000,0x33ff33ff33ff33ff,0x33ff33ffffffffff,0x33ffffff00000000])
    | 31 => (limbs [0x33ffffff33ffffff,0x3737373737373737,0x3f3f00003f3f0000,0x3f3f3f3f3f3f3f3f,0x3f3fffff00000000,0x3fff3fff3fff3fff,0x4400440044004400,0x4444000044440000])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x4444444444444444,0x4444cccc4444cccc,0x4444cccccccccccc,0x4c4c4c4c4c4c4c4c,0x4c4c4c4ccccccccc,0x4ccc4ccc4ccc4ccc,0x5000500050005000,0x5050505000000000])
    | 1 => (limbs [0x5050505050505050,0x5050f0f05050f0f0,0x50f050f050f050f0,0x50f0f0f050f0f0f0,0x5454545454545454,0x5500550000000000,0x5500550055005500,0x5500550077007700])
    | 2 => (limbs [0x55005500ff00ff00,0x5500ff005500ff00,0x5500ff00ff00ff00,0x5550555055505550,0x5555000000000000,0x5555000055550000,0x55550000ffff0000,0x5555505055555050])
    | 3 => (limbs [0x5555550055555500,0x5555555500000000,0x5555555544444444,0x5555555555550000,0x5555555555555555,0x555555555555ffff,0x5555555555ff55ff,0x555555555f5f5f5f])
    | 4 => (limbs [0x55555555ffffffff,0x5555777755557777,0x5555ffff5555ffff,0x5555ffffffffffff,0x555f555f555f555f,0x5577557700000000,0x55ff55ff00000000,0x55ff55ff55ff55ff])
    | 5 => (limbs [0x55ff55ffffffffff,0x55ffffff00000000,0x55ffffff55ffffff,0x5757575757575757,0x5f5f00005f5f0000,0x5f5f5f5f00000000,0x5f5f5f5f5f5f5f5f,0x5fff5fff00000000])
    | 6 => (limbs [0x5fff5fff5fff5fff,0x7070707070707070,0x70707070f0f0f0f0,0x7070f0f07070f0f0,0x70f070f070f070f0,0x7700770077007700,0x7777000077770000,0x7777777700000000])
    | 7 => (limbs [0x7777777777777777,0x7777ffff00000000,0x7777ffff7777ffff,0x77ff77ff77ff77ff,0x7f7f00007f7f0000,0x7f7f7f7f00000000,0x8000800080008000,0x8080808080808080])
    | 8 => (limbs [0x8800000088000000,0x8800880000000000,0x8800880088008800,0x8880888088808880,0x8888000000000000,0x8888000088880000,0x8888808088888080,0x8888880088888800])
    | 9 => (limbs [0x8888888800000000,0x8888888888880000,0x8888888888888888,0x88888888aaaaaaaa,0x88888888ffffffff,0x8888cccc8888cccc,0x88ff88ff88ff88ff,0x8a8a8a8a8a8a8a8a])
    | 10 => (limbs [0x8c8c8c8c8c8c8c8c,0x8f8f8f8f8f8f8f8f,0xa000a00000000000,0xa000a000a000a000,0xa080a080a080a080,0xa0a0000000000000,0xa0a00000a0a00000,0xa0a0a000a0a0a000])
    | 11 => (limbs [0xa0a0a0a000000000,0xa0a0a0a080808080,0xa0a0a0a0a000a000,0xa0a0a0a0a0a00000,0xa0a0a0a0a0a0a0a0,0xa0a0aaaaa0a0aaaa,0xa0a0ffffa0a0ffff,0xa0aaa0aaa0aaa0aa])
    | 12 => (limbs [0xa0f0a0f0a0f0a0f0,0xa2a2a2a2a2a2a2a2,0xa888a888a888a888,0xa8a88888a8a88888,0xa8a8a0a0a8a8a0a0,0xa8a8a8a888888888,0xa8a8a8a8a0a0a0a0,0xa8a8a8a8a8a8a8a8])
    | 13 => (limbs [0xaa000000aa000000,0xaa00aa0000000000,0xaa00aa0088008800,0xaa00aa00aa00aa00,0xaa00aa00ff00ff00,0xaa00aa00ffffffff,0xaa00aaaaaa00aaaa,0xaa00ff00aa00ff00])
    | 14 => (limbs [0xaa00ffffaa00ffff,0xaa80aa80aa80aa80,0xaa880000aa880000,0xaa88aa8800000000,0xaa88aa88aa88aa88,0xaaa00000aaa00000,0xaaa0aa00aaa0aa00,0xaaa0aaa0aa00aa00])
    | 15 => (limbs [0xaaa0aaa0aaa0aaa0,0xaaa8aaa8aaa8aaa8,0xaaaa000000000000,0xaaaa000088880000,0xaaaa0000a0a00000,0xaaaa0000aa000000,0xaaaa0000aaaa0000,0xaaaa0000aaaaaaaa])
    | 16 => (limbs [0xaaaa0000fafa0000,0xaaaa0000ffaa0000,0xaaaa0000ffff0000,0xaaaa0000ffffffff,0xaaaa00aaaaaa00aa,0xaaaa0a0aaaaa0a0a,0xaaaa8800aaaa8800,0xaaaa888888888888])
    | 17 => (limbs [0xaaaa8888aaaa0000,0xaaaa8888aaaa8888,0xaaaaa000aaaaa000,0xaaaaa0a000000000,0xaaaaa0a0a0a0a0a0,0xaaaaa0a0aaaa0000,0xaaaaa0a0aaaaa0a0,0xaaaaa8a8aaaaa8a8])
    | 18 => (limbs [0xaaaaaa00aaaa0000,0xaaaaaa88aaaaaa88,0xaaaaaaa0aaaaaaa0,0xaaaaaaaa00000000,0xaaaaaaaa22222222,0xaaaaaaaa88008800,0xaaaaaaaa88888888,0xaaaaaaaaa0a0a0a0])
    | 19 => (limbs [0xaaaaaaaaaa00aa00,0xaaaaaaaaaa88aa88,0xaaaaaaaaaaa8aaa8,0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaa8888,0xaaaaaaaaaaaaa0a0,0xaaaaaaaaaaaaa8a8,0xaaaaaaaaaaaaffff])
    | 20 => (limbs [0xaaaaaaaaaabbaabb,0xaaaaaaaaaaffaaff,0xaaaaaaaaeeeeeeee,0xaaaaaaaaffaaffaa,0xaaaaaaaaffffffff,0xaaaaaaffaaaaaaff,0xaaaabbbbaaaabbbb,0xaaaaeeee00000000])
    | 21 => (limbs [0xaaaaffaaaaaaffaa,0xaaaaffff00000000,0xaaaaffffaaaaaaaa,0xaaaaffffaaaaffff,0xaaaaffffffffffff,0xaaafaaafaaafaaaf,0xaafaaafaaafaaafa,0xaaff00ffaaff00ff])
    | 22 => (limbs [0xaaffaaaaaaffaaaa,0xaaffaaffaaaaaaaa,0xaaffaaffaaffaaff,0xaaffaaffffffffff,0xaaffffffaaffffff,0xabababababababab,0xaeaeaeaeaeaeaeae,0xaf0faf0faf0faf0f])
    | 23 => (limbs [0xafaf0000afaf0000,0xafaf0000ffff0000,0xafaf0f0fafaf0f0f,0xafafafaf00000000,0xafafafafafafafaf,0xafafffff00000000,0xafffafffafffafff,0xbb00bb00bb00bb00])
    | 24 => (limbs [0xbb33bb33bb33bb33,0xbbaabbaabbaabbaa,0xbbbbaaaabbbbaaaa,0xbbbbbbbb00000000,0xbbbbbbbb33333333,0xbbbbbbbbbbbbbbbb,0xbbbbffff00000000,0xbbbbffffbbbbffff])
    | 25 => (limbs [0xbfbfbfbfbfbfbfbf,0xc0000000c0000000,0xc000c000c000c000,0xc000c000ff00ff00,0xc080c080c080c080,0xc0c0000000000000,0xc0c00000c0c00000,0xc0c08080c0c08080])
    | 26 => (limbs [0xc0c0c000c0c0c000,0xc0c0c0c000000000,0xc0c0c0c080808080,0xc0c0c0c0c0c0c0c0,0xc0c0ccccc0c0cccc,0xc0c0cccccccccccc,0xc0c0f0f0c0c0f0f0,0xc0c0f0f0f0f0f0f0])
    | 27 => (limbs [0xc0c0ffffc0c0ffff,0xc0ccc0ccc0ccc0cc,0xc0f0c0f0c0f0c0f0,0xc4c4c4c4c4c4c4c4,0xc800c800c800c800,0xc888c888c888c888,0xc8c80000c8c80000,0xc8c8c0c0c8c8c0c0])
    | 28 => (limbs [0xc8c8c8c800000000,0xc8c8c8c8c0c0c0c0,0xc8c8c8c8c888c888,0xc8c8c8c8c8c8c8c8,0xc8c8c8c8cccccccc,0xc8c8ccccc8c8cccc,0xc8ccc8ccc8ccc8cc,0xcc000000cc000000])
    | 29 => (limbs [0xcc00c000cc00c000,0xcc00cc0000000000,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xcc00cc00ee00ee00,0xcc00cc00ff00ff00,0xcc00cccccc00cccc,0xcc00ff00cc00ff00])
    | 30 => (limbs [0xcc00ffffcc00ffff,0xcc0ccc0ccc0ccc0c,0xcc0ccc0ccccccccc,0xcc80cc80cc80cc80,0xcc880000cc880000,0xcc888888cc888888,0xcc88c888cc88c888,0xcc88cc8800000000])
    | 31 => (limbs [0xcc88cc8888888888,0xcc88cc88c888c888,0xcc88cc88cc00cc00,0xcc88cc88cc888888,0xcc88cc88cc88cc88,0xccc0ccc000000000,0xccc0ccc0c0c0c0c0,0xccc0ccc0cc00cc00])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xccc0ccc0ccc0ccc0,0xccc8c8c8ccc8c8c8,0xccc8cc88ccc8cc88,0xccc8ccc8ccc8ccc8,0xcccc000000000000,0xcccc0000cc000000,0xcccc0000cccc0000,0xcccc0000ffff0000])
    | 1 => (limbs [0xcccc0000ffffffff,0xcccc8080cccc8080,0xcccc8800cccc8800,0xcccc888800000000,0xcccc888888888888,0xcccc8888cccc8888,0xccccc000ccccc000,0xccccc0c000000000])
    | 2 => (limbs [0xccccc0c0cccc0000,0xccccc0c0ccccc0c0,0xccccc888ccccc888,0xccccc8c8c8c8c8c8,0xccccc8c8cccc8888,0xccccc8c8ccccc8c8,0xcccccc0000000000,0xcccccc00cc00cc00])
    | 3 => (limbs [0xcccccc00cccc0000,0xcccccc00cccccc00,0xcccccc88cccccc88,0xccccccc0ccccccc0,0xccccccc8ccccccc8,0xcccccccc00000000,0xcccccccc0000cccc,0xcccccccc00cc00cc])
    | 4 => (limbs [0xcccccccc0c0c0c0c,0xcccccccc44444444,0xcccccccc88880000,0xcccccccc88888888,0xccccccccc0c0c0c0,0xccccccccc8c88888,0xccccccccc8c8c8c8,0xcccccccccc00cc00])
    | 5 => (limbs [0xcccccccccc88cc88,0xcccccccccccc0000,0xcccccccccccc8888,0xccccccccccccc8c8,0xcccccccccccccc00,0xccccccccccccdddd,0xccccccccccccffff,0xccccccccccffccff])
    | 6 => (limbs [0xccccccccdddddddd,0xcccccccceeeeeeee,0xccccccccfcfcfcfc,0xccccccccffccffcc,0xccccccccffffffff,0xccccccddccccccdd,0xccccccffccccccff,0xcccccdcdcccccdcd])
    | 7 => (limbs [0xccccffff0000ffff,0xccccffffcccccccc,0xccccffffccccffff,0xccccffffffffffff,0xcccdcccdcccdcccd,0xcccfcccfcccfcccf,0xccdcccdcccdcccdc,0xccddccddccddccdd])
    | 8 => (limbs [0xccfcccfccccccccc,0xccfcccfcccfcccfc,0xccff0000ccff0000,0xccff00ffccff00ff,0xccffcccccccccccc,0xccffccff00000000,0xccffccff00ff00ff,0xccffccffccffccff])
    | 9 => (limbs [0xccffffff00000000,0xccffffffccffffff,0xcdcdcccccdcdcccc,0xcdcdcdcdcccccccc,0xcdcdcdcdcdcdcdcd,0xcdddcdddcdddcddd,0xcece0000cece0000,0xcececececececece])
    | 10 => (limbs [0xcf00cf00ff00ff00,0xcf0f0000cf0f0000,0xcf0fcf0fcf0fcf0f,0xcfcf0000cfcf0000,0xcfcfcccccfcfcccc,0xcfcfcfcfcccccccc,0xcfcfcfcfcfcfcfcf,0xcfcfffffcfcfffff])
    | 11 => (limbs [0xcfff0000cfff0000,0xcfffcfffcfffcfff,0xd0d0f0f0d0d0f0f0,0xdd00dd00dd00dd00,0xdd55dd55dd55dd55,0xddccddccddccddcc,0xdddd0000dddd0000,0xdddddddd55555555])
    | 12 => (limbs [0xddddddddcccccccc,0xdddddddddddddddd,0xddddddddffffffff,0xddffddff00000000,0xdfdfdfdfdfdfdfdf,0xe000e000e000e000,0xe0a0e0a0e0a0e0a0,0xe0c0e0c0e0c0e0c0])
    | 13 => (limbs [0xe0e00000e0e00000,0xe0e0e0e000000000,0xe0e0e0e0a0a0a0a0,0xe0e0e0e0c0c0c0c0,0xe0e0e0e0e000e000,0xe0e0e0e0e0c0e0c0,0xe0e0e0e0e0e0a0a0,0xe0e0e0e0e0e0e0e0])
    | 14 => (limbs [0xe0e0f0f0e0e0f0f0,0xe8e8e8e8e8e8e8e8,0xea00ea00ea00ea00,0xeaaaaaaaeaaaaaaa,0xeaaaeaaa00000000,0xeaaaeaaaeaaaeaaa,0xeaea0000eaea0000,0xeaeac0c0eaeac0c0])
    | 15 => (limbs [0xeaeaeaea00000000,0xeaeaeaeaaaaaaaaa,0xeaeaeaeac0c0c0c0,0xeaeaeaeaeaeaeaea,0xeca0eca0eca0eca0,0xeccceccccccccccc,0xeccceccceccceccc,0xecec0000ecec0000])
    | 16 => (limbs [0xececcccccccccccc,0xecececec00000000,0xececececa0a0a0a0,0xececececcccccccc,0xecececececececec,0xee000000ee000000,0xee00ea00ee00ea00,0xee00ee00aa00aa00])
    | 17 => (limbs [0xee00ee00cc00cc00,0xee00ee00ea00ea00,0xee00ee00ee00ee00,0xee00ff00ee00ff00,0xee88ee88ee88ee88,0xeeaa0000eeaa0000,0xeeaaeeaa00000000,0xeeaaeeaaaaaaaaaa])
    | 18 => (limbs [0xeeaaeeaaee00ee00,0xeeaaeeaaeeaaeeaa,0xeecccccceecccccc,0xeecceccceecceccc,0xeecceeccaa00aa00,0xeecceecccccccccc,0xeecceecceecceecc,0xeee0eee0eee0eee0])
    | 19 => (limbs [0xeeea0000eeea0000,0xeeeaeeeaeeeaeeea,0xeeeceeeceeeceeec,0xeeee000000000000,0xeeee0000aaaa0000,0xeeee0000cccc0000,0xeeee0000eeaa0000,0xeeee0000eecc0000])
    | 20 => (limbs [0xeeee0000eeee0000,0xeeeea0a0eeeea0a0,0xeeeeaaaaaaaaaaaa,0xeeeeaaaaeeeeaaaa,0xeeeeccccaaaa0000,0xeeeecccccccccccc,0xeeeecccceecccccc,0xeeeecccceeeecccc])
    | 21 => (limbs [0xeeeee0e000000000,0xeeeee0e0eeee0000,0xeeeee0e0eeeee0e0,0xeeeeeaeaeeeeeaea,0xeeeeececcccccccc,0xeeeeececeeeeecec,0xeeeeeeaa00000000,0xeeeeeeaaeeeeeeaa])
    | 22 => (limbs [0xeeeeeeee00000000,0xeeeeeeee88888888,0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccc0000,0xeeeeeeeecccccccc,0xeeeeeeeee0e0e0e0,0xeeeeeeeeecececec,0xeeeeeeeeeeee0000])
    | 23 => (limbs [0xeeeeeeeeeeeeaaaa,0xeeeeeeeeeeeecccc,0xeeeeeeeeeeeeeeee,0xeeeeffff00000000,0xeeeeffffeeeeffff,0xeeff0000eeff0000,0xeeffeeffeeffeeff,0xef00ef00ef00ef00])
    | 24 => (limbs [0xefef0000efef0000,0xf000000000000000,0xf0000000f0000000,0xf000f00000000000,0xf000f000a000a000,0xf000f000c000c000,0xf000f000f0000000,0xf000f000f000f000])
    | 25 => (limbs [0xf000f000ff00ff00,0xf000f030f000f030,0xf000f0a0f000f0a0,0xf000f0f0f000f000,0xf000f0f0f000f0f0,0xf000f0f0f0f0f0f0,0xf000ff00f000ff00,0xf000fffff000ffff])
    | 26 => (limbs [0xf020f020f020f020,0xf030f030f000f000,0xf030f030f030f030,0xf030f0f0f030f0f0,0xf050f0f0f050f0f0,0xf080f080f080f080,0xf0a00000f0a00000,0xf0a0f000f0a0f000])
    | 27 => (limbs [0xf0a0f0a000000000,0xf0a0f0a0a0a0a0a0,0xf0a0f0a0e0a0e0a0,0xf0a0f0a0f000f000,0xf0a0f0a0f080f080,0xf0a0f0a0f0a0a0a0,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0f0f0f0f0])
    | 28 => (limbs [0xf0a0f0f0f0a0f0f0,0xf0b0f0b0f0b0f0b0,0xf0c00000f0c00000,0xf0c0f000f0c0f000,0xf0c0f0c000000000,0xf0c0f0c0f000f000,0xf0c0f0c0f0c0f0c0,0xf0e0f0a0f0e0f0a0])
    | 29 => (limbs [0xf0e0f0e0e0e0e0e0,0xf0e0f0e0f000f000,0xf0e0f0e0f0a0f0a0,0xf0e0f0e0f0e0f0e0,0xf0f0000000000000,0xf0f00000f0000000,0xf0f00000f0f00000,0xf0f00000ffff0000])
    | 30 => (limbs [0xf0f00000ffffffff,0xf0f000f0f0f000f0,0xf0f05050f0f05050,0xf0f07070f0f07070,0xf0f08080f0f08080,0xf0f0a000f0f0a000,0xf0f0a0a000000000,0xf0f0a0a0a0a0a0a0])
    | 31 => (limbs [0xf0f0a0a0f0f0a0a0,0xf0f0c000f0f0c000,0xf0f0c0c000000000,0xf0f0c0c0c0c0c0c0,0xf0f0c0c0f0f00000,0xf0f0c0c0f0f0c0c0,0xf0f0e0a0f0f0e0a0,0xf0f0e0e0f0f0a0a0])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xf0f0e0e0f0f0e0e0,0xf0f0f000f000f000,0xf0f0f000f0f00000,0xf0f0f000f0f0f000,0xf0f0f0a0f000f000,0xf0f0f0a0f0f0f0a0,0xf0f0f0c0f0f0f0c0,0xf0f0f0f000000000])
    | 1 => (limbs [0xf0f0f0f00000f0f0,0xf0f0f0f030303030,0xf0f0f0f050505050,0xf0f0f0f05050f0f0,0xf0f0f0f070707070,0xf0f0f0f0a000a000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c0c00000])
    | 2 => (limbs [0xf0f0f0f0c0c0c0c0,0xf0f0f0f0e0c0e0c0,0xf0f0f0f0e0e0a0a0,0xf0f0f0f0e0e0e0e0,0xf0f0f0f0f0000000,0xf0f0f0f0f000a000,0xf0f0f0f0f000f000,0xf0f0f0f0f000f0f0])
    | 3 => (limbs [0xf0f0f0f0f080f080,0xf0f0f0f0f0a0a0a0,0xf0f0f0f0f0a0f0a0,0xf0f0f0f0f0c0f0c0,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f03030,0xf0f0f0f0f0f0a0a0,0xf0f0f0f0f0f0c0c0])
    | 4 => (limbs [0xf0f0f0f0f0f0e0e0,0xf0f0f0f0f0f0f000,0xf0f0f0f0f0f0f0a0,0xf0f0f0f0f0f0f0ff,0xf0f0f0f0f0f0f5f5,0xf0f0f0f0f0f0fcfc,0xf0f0f0f0f0f3f0f3,0xf0f0f0f0f0f5f0f5])
    | 5 => (limbs [0xf0f0f0f0f0faf0fa,0xf0f0f0f0f0fff0f0,0xf0f0f0f0f0fff0ff,0xf0f0f0f0f3f3f3f3,0xf0f0f0f0f8f8f8f8,0xf0f0f0f0fafafafa,0xf0f0f0f0fcfcfcfc,0xf0f0f0f0ffffffff])
    | 6 => (limbs [0xf0f0f0fcf0f0f0fc,0xf0f0f8f8f0f0f8f8,0xf0f0fcfcf0f0fcfc,0xf0f0fff0f0f0fff0,0xf0f0ffff00000000,0xf0f0fffff0f0ffff,0xf0f0ffffffffffff,0xf0f1f0f1f0f1f0f1])
    | 7 => (limbs [0xf0f3f0f0f0f3f0f0,0xf0f5f0f5f0f0f0f0,0xf0f5f0f5f0f5f0f5,0xf0f5f0f5f0fff0ff,0xf0faf0fa00000000,0xf0faf0faf0faf0fa,0xf0fcf0fcf0fcf0fc,0xf0ff0000f0ff0000])
    | 8 => (limbs [0xf0ff00fff0ff00ff,0xf0fff0f000000000,0xf0fff0f0f0fff0f0,0xf0fff0fcf0fff0fc,0xf0fff0ff00000000,0xf0fff0ff00ff00ff,0xf0fff0fff0f0f0f0,0xf0fff0fff0fff0ff])
    | 9 => (limbs [0xf0fff0ffffffffff,0xf0ffffff00000000,0xf0fffffff0ffffff,0xf1f0f1f0f1f0f1f0,0xf1f1f0f0f1f1f0f0,0xf1f1f1f1f0f0f0f0,0xf1f1f1f1f1f1f1f1,0xf2f20000f2f20000])
    | 10 => (limbs [0xf2f2f0f0f2f2f0f0,0xf300f000f300f000,0xf300f300f300f300,0xf300ff00f300ff00,0xf3330000f3330000,0xf333f333f333f333,0xf3f0f0f0f3f0f0f0,0xf3f30000f3f30000])
    | 11 => (limbs [0xf3f30000ffff0000,0xf3f33333f3f33333,0xf3f3f0f000000000,0xf3f3f0f0f3f3f0f0,0xf3f3f3f300000000,0xf3f3f3f3f0f0f0f0,0xf3f3f3f3f3f3f3f3,0xf3f3fffff3f3ffff])
    | 12 => (limbs [0xf3ff0000f3ff0000,0xf3fff0f0f3fff0f0,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500,0xf555f555f555f555,0xf5f0f5f0f5f0f5f0,0xf5f5f5f500000000,0xf5f5f5f555555555])
    | 13 => (limbs [0xf5f5f5f5f0f0f0f0,0xf5f5f5f5f5f5f5f5,0xf5f5f5f5ffffffff,0xf5fff5ff00000000,0xf700f700f700f700,0xf7f70000f7f70000,0xf7f7f7f700000000,0xf800f800f800f800])
    | 14 => (limbs [0xf888f888f888f888,0xf8f0f0f0f8f0f0f0,0xf8f0f8f0f0f0f0f0,0xf8f0f8f0f8f0f8f0,0xf8f80000f8f80000,0xf8f88888f8f88888,0xf8f8f0f0f0f0f0f0,0xf8f8f0f0f8f8f0f0])
    | 15 => (limbs [0xf8f8f8f0f8f8f8f0,0xf8f8f8f8f0f0f0f0,0xf8f8f8f8f888f888,0xf8f8f8f8f8f0f8f0,0xf8f8f8f8f8f8f0f0,0xf8f8f8f8f8f8f8f8,0xfa000000fa000000,0xfa00f000fa00f000])
    | 16 => (limbs [0xfa00f800fa00f800,0xfa00fa0000000000,0xfa00fa00aa00aa00,0xfa00fa00ea00ea00,0xfa00fa00fa00aa00,0xfa00fa00fa00f000,0xfa00fa00fa00fa00,0xfa88fa88fa88fa88])
    | 17 => (limbs [0xfaaa0000faaa0000,0xfaaaaaaafaaaaaaa,0xfaaaf0a0fa00f000,0xfaaaf0a0faaaf0a0,0xfaaafaaa00000000,0xfaaafaaaf000f000,0xfaaafaaafaaafaaa,0xfaeafaeafaeafaea])
    | 18 => (limbs [0xfaf0aa00faf0aa00,0xfaf0f0f0f0f0f0f0,0xfaf0f0f0faf0f0f0,0xfaf0faf0faf0faf0,0xfaf8f0f0faf8f0f0,0xfaf8f8f8faf8f8f8,0xfafa000000000000,0xfafa0000eaea0000])
    | 19 => (limbs [0xfafa0000faaa0000,0xfafa0000fafa0000,0xfafa0000ffff0000,0xfafa8888fafa8888,0xfafaa0a0fafaa0a0,0xfafaaaaa00000000,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa])
    | 20 => (limbs [0xfafac8c8fafa0000,0xfafac8c8fafac8c8,0xfafaeaeafafaeaea,0xfafaf0f000000000,0xfafaf0f0aaaa0000,0xfafaf0f0f0f0f0f0,0xfafaf0f0f8f8f0f0,0xfafaf0f0fa000000])
    | 21 => (limbs [0xfafaf0f0faf0f0f0,0xfafaf0f0fafa0000,0xfafaf0f0fafaa0a0,0xfafaf0f0fafaf0f0,0xfafaf8f0fafaf8f0,0xfafaf8f800000000,0xfafaf8f8f0f0f0f0,0xfafaf8f8f8f8f8f8])
    | 22 => (limbs [0xfafaf8f8fafaf0f0,0xfafaf8f8fafaf8f8,0xfafafaaafafafaaa,0xfafafaf000000000,0xfafafaf0fafafaf0,0xfafafafa00000000,0xfafafafa88888888,0xfafafafaaa00aa00])
    | 23 => (limbs [0xfafafafaaaaaaaaa,0xfafafafac8c80000,0xfafafafaeaeaeaea,0xfafafafaf0f0f0f0,0xfafafafaf8f8f8f8,0xfafafafafa000000,0xfafafafafa00fa00,0xfafafafafaaafaaa])
    | 24 => (limbs [0xfafafafafafa0000,0xfafafafafafaaaaa,0xfafafafafafafafa,0xfafafafaffffffff,0xfaff0000faff0000,0xfafff0f0fafff0f0,0xfafffaff00000000,0xfafffafffafffaff])
    | 25 => (limbs [0xfbfb0000fbfb0000,0xfbfbfbfb00000000,0xfbfbfbfbfbfbfbfb,0xfc00cc00fc00cc00,0xfc00fc00cc00cc00,0xfc00fc00fc00fc00,0xfc00fc00ff00ff00,0xfca8fca8fca8fca8])
    | 26 => (limbs [0xfccc0000fccc0000,0xfcccfccccccccccc,0xfcccfcccf000f000,0xfcccfcccfcccfccc,0xfcf00000fcf00000,0xfcf0fcf000000000,0xfcf0fcf0f0f0f0f0,0xfcf0fcf0fcf0fcf0])
    | 27 => (limbs [0xfcf8fcf8fcf8fcf8,0xfcfc000000000000,0xfcfc0000f0f00000,0xfcfc0000fcfc0000,0xfcfca8a8fcfca8a8,0xfcfccccc00000000,0xfcfccccccccccccc,0xfcfcccccfcfccccc])
    | 28 => (limbs [0xfcfcececfcfcecec,0xfcfcf0f0fcfcf0f0,0xfcfcf8f8fcfcf8f8,0xfcfcfc00fcfcfc00,0xfcfcfcccfcfcfccc,0xfcfcfcf0fcfcfcf0,0xfcfcfcfc00000000,0xfcfcfcfccccccccc])
    | 29 => (limbs [0xfcfcfcfcecececec,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcccfccc,0xfcfcfcfcfcfc0000,0xfcfcfcfcfcfccccc,0xfcfcfcfcfcfcf0f0,0xfcfcfcfcfcfcfcfc,0xfcfffcfffcfffcff])
    | 30 => (limbs [0xfe00fc00fe00fc00,0xfe00fe00ee00ee00,0xfe00fe00fe00fe00,0xfeaa0000feaa0000,0xfeaafeaa00000000,0xfeccfeccfeccfecc,0xfeeefeee00000000,0xfeeefeeefeeefeee])
    | 31 => (limbs [0xfef0fef0fef0fef0,0xfefafefa00000000,0xfefe0000eeee0000,0xfefe0000fafa0000,0xfefe0000fefe0000,0xfefeaaaafefeaaaa,0xfefeccccfafa0000,0xfefef0f000000000])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0xfefef0f0cccc0000,0xfefef0f0fefef0f0,0xfefefafafefefafa,0xfefefcfc00000000,0xfefefcfcfefefcfc,0xfefefefe00000000,0xfefefefecccccccc,0xfefefefef0f0f0f0])
    | 1 => (limbs [0xfefefefefcfcfcfc,0xfefefefefefefefe,0xff00000000000000,0xff000000f0000000,0xff000000ff000000,0xff000000ffffffff,0xff000f00ff000f00,0xff008800ff008800])
    | 2 => (limbs [0xff00a000ff00a000,0xff00aa0000000000,0xff00aa00ff000000,0xff00aa00ff00aa00,0xff00c000ff00c000,0xff00cc0000000000,0xff00cc00ff000000,0xff00cc00ff00cc00])
    | 3 => (limbs [0xff00cc00ff00ff00,0xff00e000ff00e000,0xff00ea00ff00ea00,0xff00ee00ee00ee00,0xff00ee00ff00aa00,0xff00ee00ff00ee00,0xff00f00000000000,0xff00f000ff000000])
    | 4 => (limbs [0xff00f000ff00f000,0xff00f300ff00f300,0xff00f500ff00f500,0xff00f800ff00f800,0xff00fa00fa00fa00,0xff00fa00ff00aa00,0xff00fa00ff00f000,0xff00fa00ff00fa00])
    | 5 => (limbs [0xff00fc00ff00f000,0xff00fc00ff00fc00,0xff00fe00ff00fe00,0xff00ff0000000000,0xff00ff000000ff00,0xff00ff0033003300,0xff00ff00aa000000,0xff00ff00aa00aa00])
    | 6 => (limbs [0xff00ff00cc000000,0xff00ff00cc00cc00,0xff00ff00ee00ee00,0xff00ff00f0000000,0xff00ff00f000f000,0xff00ff00f300f300,0xff00ff00fa00aa00,0xff00ff00fa00f000])
    | 7 => (limbs [0xff00ff00fa00fa00,0xff00ff00fe00fe00,0xff00ff00ff000000,0xff00ff00ff00a000,0xff00ff00ff00aa00,0xff00ff00ff00f000,0xff00ff00ff00fc00,0xff00ff00ff00ffff])
    | 8 => (limbs [0xff00ff00ff05ff05,0xff00ff00ff0fff0f,0xff00ff00ff11ff11,0xff00ff00ff33ff33,0xff00ff00ff55ff55,0xff00ff00ffaaffaa,0xff00ff00ffffff00,0xff00ff00ffffffff])
    | 9 => (limbs [0xff00ff0cff00ff0c,0xff00ff0fff00ff0f,0xff00ff11ff00ff11,0xff00ff33ff00ff00,0xff00ff55ff00ff55,0xff00ffaaff00ff00,0xff00fff0ff00fff0,0xff00ffffff00ff00])
    | 10 => (limbs [0xff00ffffff00ffff,0xff030000ff030000,0xff03ff03ff03ff03,0xff04ff04ff04ff04,0xff05ff05ff00ff00,0xff05ff05ff05ff05,0xff05ff0fff05ff0f,0xff08ff08ff08ff08])
    | 11 => (limbs [0xff0aff0aff00ff00,0xff0cff00ff0cff00,0xff0cff0cff00ff00,0xff0cff0cff0cff0c,0xff0f0000ff000000,0xff0f0000ff0f0000,0xff0fff00ff00ff00,0xff0fff0fff00ff00])
    | 12 => (limbs [0xff0fff0fff0fff0f,0xff11ff11ff11ff11,0xff15ff15ff15ff15,0xff220000ff220000,0xff22ff22ff22ff22,0xff30ff30ff30ff30,0xff330000ff000000,0xff330000ff330000])
    | 13 => (limbs [0xff330000ffff0000,0xff333333ff333333,0xff33ff00ff00ff00,0xff33ff3300000000,0xff33ff33ff00ff00,0xff33ff33ff33ff33,0xff33ffffff33ffff,0xff3f0000ff3f0000])
    | 14 => (limbs [0xff3fff3fff3fff3f,0xff55ff5500000000,0xff55ff5555555555,0xff55ff55ff00ff00,0xff55ff55ff55ff55,0xff55ff55ffffffff,0xff5fff5fff5fff5f,0xff77ff77ff77ff77])
    | 15 => (limbs [0xff80ff80ff80ff80,0xff880000ff880000,0xff888888ff888888,0xff88f080ff88f080,0xff88ff00ff88ff00,0xff88ff8800000000,0xff88ff88ff00ff00,0xff88ff88ff88ff88])
    | 16 => (limbs [0xff8cff8cff8cff8c,0xffa00000ffa00000,0xffa0a0a0ffa0a0a0,0xffa0ff00ffa0ff00,0xffa0ffa000000000,0xffa0ffa0ff00ff00,0xffa0ffa0ff80ff80,0xffa0ffa0ffa0ffa0])
    | 17 => (limbs [0xffa8ffa8ffa8ffa8,0xffaa000000000000,0xffaa0000eeaa0000,0xffaa0000faaa0000,0xffaa0000ff000000,0xffaa0000ff880000,0xffaa0000ffaa0000,0xffaa0000ffff0000])
    | 18 => (limbs [0xffaaaaaa00000000,0xffaaaaaaaaaaaaaa,0xffaaaaaaffaaaaaa,0xffaacc88ff000000,0xffaacc88ffaa0000,0xffaacc88ffaacc88,0xffaaf0a000000000,0xffaaf0a0ff000000])
    | 19 => (limbs [0xffaaf0a0ff00a000,0xffaaf0a0ff00f000,0xffaafaaa00000000,0xffaafaaaff00f000,0xffaafaaaffaafaaa,0xffaaff0000000000,0xffaaff00ff00ff00,0xffaaff00ffaaff00])
    | 20 => (limbs [0xffaaffa000000000,0xffaaffa0ff00ff00,0xffaaffa0ffaaffa0,0xffaaffaa00000000,0xffaaffaaaa00aa00,0xffaaffaaaaaaaaaa,0xffaaffaaf0a0f0a0,0xffaaffaaff000000])
    | 21 => (limbs [0xffaaffaaff00ff00,0xffaaffaaff88ff88,0xffaaffaaffaa0000,0xffaaffaaffaaaaaa,0xffaaffaaffaaff00,0xffaaffaaffaaffaa,0xffaaffaaffffffff,0xffbbffbbff00ff00])
    | 22 => (limbs [0xffc0c0c0ffc0c0c0,0xffc0ffc0c0c0c0c0,0xffc0ffc0ff00ff00,0xffc0ffc0ffc0ffc0,0xffc8ffc8ffc8ffc8,0xffcc0000ff000000,0xffcc0000ffcc0000,0xffccaa88ffccaa88])
    | 23 => (limbs [0xffcccccc00000000,0xffccccccff000000,0xffccccccffcccccc,0xffccf0c0ffccf0c0,0xffccfcccffccfccc,0xffccff00cccc0000,0xffccff00ff00ff00,0xffccff00ffccff00])
    | 24 => (limbs [0xffccff88ffccff88,0xffccffc0ffccffc0,0xffccffcc00000000,0xffccffcccccccccc,0xffccffccff00ff00,0xffccffccffccffcc,0xffccffccffffffff,0xffccffffffccffff])
    | 25 => (limbs [0xffcf0000ffcf0000,0xffddffddffddffdd,0xffeaffea00000000,0xffeaffeaffeaffea,0xffecffecffecffec,0xffee0000eeee0000,0xffee0000ff000000,0xffee0000ffaa0000])
    | 26 => (limbs [0xffee0000ffcc0000,0xffee0000ffee0000,0xffeeaaaaffeeaaaa,0xffeeccccffaa0000,0xffeeeeeeff000000,0xffeeeeeeffeeeeee,0xffeeffaaffeeffaa,0xffeeffee00000000])
    | 27 => (limbs [0xffeeffeecccccccc,0xffeeffeeeeeeeeee,0xffeeffeeffeeffee,0xfff0000000000000,0xfff00000f0f00000,0xfff00000ff000000,0xfff00000fff00000,0xfff0f0f0ff000000])
    | 28 => (limbs [0xfff0f0f0fff0f0f0,0xfff0ff00f0f00000,0xfff0ff00ff00ff00,0xfff0ff00fff0ff00,0xfff0fff000000000,0xfff0fff0aaa0aaa0,0xfff0fff0ccc0ccc0,0xfff0fff0faf0faf0])
    | 29 => (limbs [0xfff0fff0fcf0fcf0,0xfff0fff0ff00ff00,0xfff0fff0ffa0ffa0,0xfff0fff0ffc0ffc0,0xfff0fff0fff00000,0xfff0fff0fff0ff00,0xfff0fff0fff0fff0,0xfff0fff0ffffffff])
    | 30 => (limbs [0xfff30000fff30000,0xfff3fff3fff3fff3,0xfff5fff5fff5fff5,0xfff8fff8fff8fff8,0xfffa0000fafa0000,0xfffa0000ff000000,0xfffa0000fff00000,0xfffa0000fffa0000])
    | 31 => (limbs [0xfffaf0f000000000,0xfffaf0f0ff000000,0xfffafafa00000000,0xfffafafaff000000,0xfffafafafffafafa,0xfffaff00fffaff00,0xfffafff000000000,0xfffafff0fffafff0])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0xfffafffa00000000,0xfffafffaaaaaaaaa,0xfffafffafafafafa,0xfffafffaff00ff00,0xfffafffafff0fff0,0xfffafffafffafffa,0xfffc0000fffc0000,0xfffcfcfcfffcfcfc])
    | 1 => (limbs [0xfffcfff0fffcfff0,0xfffcfffccccccccc,0xfffcfffcf0f0f0f0,0xfffcfffcfcfcfcfc,0xfffcfffcff00ff00,0xfffcfffcfffcfffc,0xfffe0000fffe0000,0xfffefffefffefffe])
    | 2 => (limbs [0xffff000000000000,0xffff000000ff0000,0xffff00000f0f0000,0xffff000033330000,0xffff000077770000,0xffff000088880000,0xffff0000a0a00000,0xffff0000aa000000])
    | 3 => (limbs [0xffff0000aaaa0000,0xffff0000c0c00000,0xffff0000cccc0000,0xffff0000eaea0000,0xffff0000ee000000,0xffff0000eeaa0000,0xffff0000eecc0000,0xffff0000eeee0000])
    | 4 => (limbs [0xffff0000f0000000,0xffff0000f0f00000,0xffff0000f3f30000,0xffff0000fa000000,0xffff0000faaa0000,0xffff0000faf00000,0xffff0000fafa0000,0xffff0000fcfc0000])
    | 5 => (limbs [0xffff0000ff000000,0xffff0000ff330000,0xffff0000ff550000,0xffff0000ff880000,0xffff0000ffaa0000,0xffff0000ffc00000,0xffff0000ffcc0000,0xffff0000fff00000])
    | 6 => (limbs [0xffff0000ffff0055,0xffff0000ffff00cc,0xffff0000ffff00f0,0xffff0000ffff00ff,0xffff0000ffff0505,0xffff0000ffff0c0c,0xffff0000ffff0f0f,0xffff0000ffff5555])
    | 7 => (limbs [0xffff0000ffffa0a0,0xffff0000ffffcccc,0xffff0000fffff0f0,0xffff0000ffffff00,0xffff0000ffffffff,0xffff000fffff000f,0xffff0011ffff0011,0xffff0044ffff0044])
    | 8 => (limbs [0xffff0050ffff0050,0xffff0055ffff0000,0xffff0055ffff0055,0xffff0055ffff00ff,0xffff0088ffff0088,0xffff00aaffff00aa,0xffff00ccffff00cc,0xffff00f0ffff00f0])
    | 9 => (limbs [0xffff00fcffff00fc,0xffff00ff00ff00ff,0xffff00ffffff0000,0xffff00ffffff00ff,0xffff00ffffffffff,0xffff0101ffff0101,0xffff0303ffff0303,0xffff0500ffff0500])
    | 10 => (limbs [0xffff0505ffff0505,0xffff0555ffff0555,0xffff0c00ffff0c00,0xffff0c0cffff0000,0xffff0c0cffff0c0c,0xffff0f00ffff0f00,0xffff0f0fffff0f0f,0xffff0f0fffffffff])
    | 11 => (limbs [0xffff0fffffff0fff,0xffff1111ffff0000,0xffff1111ffff1111,0xffff1155ffff1155,0xffff2020ffff2020,0xffff2222ffff2222,0xffff3000ffff3000,0xffff3030ffff3030])
    | 12 => (limbs [0xffff30f0ffff30f0,0xffff333333333333,0xffff3333ffff0000,0xffff3333ffff3333,0xffff33ffffff33ff,0xffff3f3fffff3f3f,0xffff4444ffff0000,0xffff5050ffff0000])
    | 13 => (limbs [0xffff5050ffff5050,0xffff5500ffff5500,0xffff555500000000,0xffff555555555555,0xffff5555ffff0000,0xffff5555ffff5555,0xffff5555ffffffff,0xffff55ff00000000])
    | 14 => (limbs [0xffff5f5fffff5f5f,0xffff8080ffff0000,0xffff8080ffff8080,0xffff8800ffff0000,0xffff8800ffff8800,0xffff8880ffff8880,0xffff888800000000,0xffff888888888888])
    | 15 => (limbs [0xffff8888ff888888,0xffff8888ffff0000,0xffff8888ffff8080,0xffff8888ffff8888,0xffff88ccffff88cc,0xffffa000ffffa000,0xffffa080ffffa080,0xffffa0a0a0a0a0a0])
    | 16 => (limbs [0xffffa0a0ffa0a0a0,0xffffa0a0ffff0000,0xffffa0a0ffffa0a0,0xffffa800ffffa800,0xffffa888ffffa888,0xffffa8a0ffffa8a0,0xffffa8a8ffff0000,0xffffa8a8ffffa8a8])
    | 17 => (limbs [0xffffaa00ffff0000,0xffffaa00ffffaa00,0xffffaaa0ffffaaa0,0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaacccc8888,0xffffaaaaeeeeaaaa,0xffffaaaaf0f0a0a0])
    | 18 => (limbs [0xffffaaaaffaaaaaa,0xffffaaaaffff0000,0xffffaaaaffffa0a0,0xffffaaaaffffaaaa,0xffffaaaaffffffff,0xffffaaffffffaaff,0xffffbbbbffffbbbb,0xffffc000ffff0000])
    | 19 => (limbs [0xffffc0c000000000,0xffffc0c0ffff0000,0xffffc0c0ffffc0c0,0xffffc8c8ffff0000,0xffffc8c8ffff8888,0xffffc8c8ffffc8c8,0xffffcc00cc00cc00,0xffffcc00ffff0000])
    | 20 => (limbs [0xffffcc00ffff8800,0xffffcc00ffffcc00,0xffffcc88ffff0000,0xffffcc88ffff8888,0xffffcc88ffffcc88,0xffffccc0ffffccc0,0xffffcccc00000000,0xffffcccccccccccc])
    | 21 => (limbs [0xffffcccceeeecccc,0xffffccccf0f0c0c0,0xffffccccff000000,0xffffccccff00cc00,0xffffccccffcccccc,0xffffccccffff0000,0xffffccccffff00cc,0xffffccccffff0c0c])
    | 22 => (limbs [0xffffccccffff8800,0xffffccccffff8888,0xffffccccffffcccc,0xffffccff00000000,0xffffccffffffccff,0xffffddddffffdddd,0xffffe0e0ffff0000,0xffffe0e0ffffa0a0])
    | 23 => (limbs [0xffffe0e0ffffe0e0,0xffffeaeaffffeaea,0xffffecec00000000,0xffffececffffecec,0xffffee00ffffee00,0xffffeeaaffffeeaa,0xffffeeccffffeecc,0xffffeeee00000000])
    | 24 => (limbs [0xffffeeeeeeeeeeee,0xffffeeeeffff0000,0xffffeeeeffffaaaa,0xffffeeeeffffcccc,0xffffeeeeffffeeee,0xfffff000f000f000,0xfffff000ffff0000,0xfffff000ffffa000])
    | 25 => (limbs [0xfffff000fffff000,0xfffff0a000000000,0xfffff0a0ffff0000,0xfffff0a0ffffa0a0,0xfffff0a0fffff0a0,0xfffff0c0fffff0c0,0xfffff0f000000000,0xfffff0f088888080])
    | 26 => (limbs [0xfffff0f0aa00a000,0xfffff0f0aaaaa0a0,0xfffff0f0cccc0000,0xfffff0f0f0f0f0f0,0xfffff0f0fafaf0f0,0xfffff0f0ff000000,0xfffff0f0ff00a000,0xfffff0f0ff00f000])
    | 27 => (limbs [0xfffff0f0ffcc0000,0xfffff0f0fff0f0f0,0xfffff0f0ffff0000,0xfffff0f0ffff3030,0xfffff0f0ffff8080,0xfffff0f0ffffa000,0xfffff0f0ffffa0a0,0xfffff0f0fffff000])
    | 28 => (limbs [0xfffff0f0fffff0f0,0xfffff0ff00000000,0xfffff0fffffff0ff,0xfffff8f8ffff0000,0xfffff8f8ffff8888,0xfffff8f8fffff8f8,0xfffffa00fffffa00,0xfffffaaafffffaaa])
    | 29 => (limbs [0xfffffaf000000000,0xfffffafa00000000,0xfffffafaffff0000,0xfffffafaffffaaaa,0xfffffafafffffafa,0xfffffc00ffff0000,0xfffffcccffff0000,0xfffffcf0fffffcf0])
    | 30 => (limbs [0xfffffcfc00000000,0xfffffcfccccccccc,0xfffffcfcf0f0f0f0,0xfffffcfcff000000,0xfffffcfcffff0000,0xfffffcfcffffa8a8,0xfffffcfcffffcccc,0xfffffcfcfffff0f0])
    | 31 => (limbs [0xfffffcfcfffffcfc,0xfffffefe00000000,0xfffffefefffffefe,0xffffff0000000000,0xffffff00f0f0f000,0xffffff00ff00ff00,0xffffff00ffaaff00,0xffffff00fff0ff00])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0xffffff00ffff0000,0xffffff00ffffcc00,0xffffff00fffff000,0xffffff00ffffff00,0xffffff00ffffffff,0xffffff0fffffff0f,0xffffff33ffffff33,0xffffff55ffffff55])
    | 1 => (limbs [0xffffff88ffffff88,0xffffffa000000000,0xffffffa0ffffffa0,0xffffffaa00000000,0xffffffaaaaaaaaaa,0xffffffaaffaaffaa,0xffffffaaffff0000,0xffffffaaffffffaa])
    | 2 => (limbs [0xffffffcccccccccc,0xffffffccff00ff00,0xffffffccffccffcc,0xffffffccffffcccc,0xffffffccffffff00,0xffffffccffffffcc,0xffffffee00000000,0xfffffff000000000])
    | 3 => (limbs [0xfffffff0ff00ff00,0xfffffff0fff0fff0,0xfffffff0ffffff00,0xfffffff0fffffff0,0xfffffffa00000000,0xfffffffc00000000,0xfffffffcfffffffc,0xffffffff0000000f])
    | 4 => (limbs [0xffffffff00000303,0xffffffff00000a0a,0xffffffff00000f0f,0xffffffff00001111,0xffffffff00003300,0xffffffff00003333,0xffffffff00008888,0xffffffff0000aaaa])
    | 5 => (limbs [0xffffffff0000ffff,0xffffffff00050005,0xffffffff000c000c,0xffffffff00440044,0xffffffff00550000,0xffffffff00550055,0xffffffff00880088,0xffffffff00aa00aa])
    | 6 => (limbs [0xffffffff00cc00cc,0xffffffff00ff0000,0xffffffff00ff00ff,0xffffffff03000300,0xffffffff03030303,0xffffffff05050505,0xffffffff0a000a00,0xffffffff0c000c00])
    | 7 => (limbs [0xffffffff0c0c0000,0xffffffff0c0c0c0c,0xffffffff0ccc0ccc,0xffffffff0f000000,0xffffffff0f000f00,0xffffffff0f0f0f0f,0xffffffff10101010,0xffffffff11001100])
    | 8 => (limbs [0xffffffff11111111,0xffffffff11551155,0xffffffff30303030,0xffffffff33000000,0xffffffff33003300,0xffffffff33333333,0xffffffff3333ffff,0xffffffff44444444])
    | 9 => (limbs [0xffffffff50500000,0xffffffff55550000,0xffffffff55555555,0xffffffff5f5f5f5f,0xffffffff77777777,0xffffffff80008000,0xffffffff80808080,0xffffffff88008800])
    | 10 => (limbs [0xffffffff88880000,0xffffffff88888080,0xffffffff88888888,0xffffffff88cc88cc,0xffffffffa0000000,0xffffffffa000a000,0xffffffffa0a0a0a0,0xffffffffa8a8a8a8])
    | 11 => (limbs [0xffffffffaa000000,0xffffffffaa008800,0xffffffffaa00a000,0xffffffffaa00aa00,0xffffffffaa888888,0xffffffffaa88aa00,0xffffffffaa88aa88,0xffffffffaaaa0000])
    | 12 => (limbs [0xffffffffaaaa8888,0xffffffffaaaaa0a0,0xffffffffaaaaaaaa,0xffffffffaaffaaff,0xffffffffaf00af00,0xffffffffbb00bb00,0xffffffffc000c000,0xffffffffc0c00000])
    | 13 => (limbs [0xffffffffc0c0c0c0,0xffffffffc8c80000,0xffffffffc8c8c8c8,0xffffffffcc000000,0xffffffffcc008800,0xffffffffcc00cc00,0xffffffffcc880000,0xffffffffccc00000])
    | 14 => (limbs [0xffffffffcccc0000,0xffffffffcccc8080,0xffffffffcccc8800,0xffffffffcccc8888,0xffffffffccccc0c0,0xffffffffcccccc00,0xffffffffcccccccc,0xffffffffccccffff])
    | 15 => (limbs [0xffffffffccffccff,0xffffffffdddd0000,0xffffffffe0e0e0e0,0xffffffffee000000,0xffffffffee00ee00,0xffffffffeecc0000,0xffffffffeeccaa00,0xffffffffeecceecc])
    | 16 => (limbs [0xffffffffeeee0000,0xffffffffeeeeaaaa,0xffffffffeeeeeeee,0xfffffffff0000000,0xfffffffff000f000,0xfffffffff0c0f0c0,0xfffffffff0f00000,0xfffffffff0f0a0a0])
    | 17 => (limbs [0xfffffffff0f0f0f0,0xfffffffff8f8f8f8,0xfffffffffa000000,0xfffffffffa00fa00,0xfffffffffaf0faf0,0xfffffffffafa0000,0xfffffffffafaaaaa,0xfffffffffafaf0f0])
    | 18 => (limbs [0xfffffffffafafafa,0xfffffffffc000000,0xfffffffffcccfccc,0xfffffffffcf0fcf0,0xfffffffffcfc0000,0xfffffffffcfcfcfc,0xfffffffffefefefe,0xffffffffff000000])
    | 19 => (limbs [0xffffffffff000f00,0xffffffffff008800,0xffffffffff00a000,0xffffffffff00aa00,0xffffffffff00cc00,0xffffffffff00f000,0xffffffffff00ff00,0xffffffffff00ffff])
    | 20 => (limbs [0xffffffffff33ff33,0xffffffffff550000,0xffffffffff55ff55,0xffffffffff880000,0xffffffffff88ff88,0xffffffffffa0ffa0,0xffffffffffaa0000,0xffffffffffaaff00])
    | 21 => (limbs [0xffffffffffaaffaa,0xffffffffffc00000,0xffffffffffcc0000,0xffffffffffccff00,0xffffffffffccffcc,0xfffffffffff00000,0xfffffffffff0f0f0,0xfffffffffff0ff00])
    | 22 => (limbs [0xfffffffffff0fff0,0xfffffffffffafffa,0xffffffffffff0000,0xffffffffffff0f0f,0xffffffffffff3333,0xffffffffffff5555,0xffffffffffff8888,0xffffffffffffa0a0])
    | 23 => (limbs [0xffffffffffffaa00,0xffffffffffffaaaa,0xffffffffffffcc00,0xffffffffffffcccc,0xffffffffffffeeee,0xfffffffffffff000,0xfffffffffffff0f0,0xfffffffffffffafa])
    | 24 => (limbs [0xfffffffffffffcfc,0xffffffffffffff00,0xfffffffffffffff0])
    | _ => 0
  | _, _ => 0
private def wireAt (i : Nat) : Nat :=
  (wireAtBlocks (i / 256) (i / 8 % 32) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xd63a0c006b271483,0xc005d858e8300125,0x76fe830012658e20,0x300175d6320c003a,0xe563a0c005d558e8,0x13])
    | 1 => (limbs [0x56da0c004935b683,0x800000930470013e,0x6fe83bb4b1cccb0,0x175963a0c0040])
    | _ => 0
  | _, _ => 0
private def states3 (i : Nat) : Nat :=
  (states3Blocks (i / 256) (i / 8 % 32) >>> (42 * (i % 8))) &&& 0x3ffffffffff
private def jumps3Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => 0x34302606
    | _ => 0
  | _, _ => 0
private def jumps3 (i : Nat) : Nat :=
  (jumps3Blocks (i / 256) (i / 8 % 32) >>> (6 * (i % 8))) &&& 0x3f
private def states4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x56e28f595d758ec3,0x6e7420638c300123,0xe3f695ca55ed37b2,0x7001a6d6f24c0069,0x1cc730c005ad9508,0xd2eb])
    | 1 => (limbs [0x1d51aeed3a36fec3,0xf4f5ca5bcc300000,0xa6fea300175563a8,0x700100dbfa4c005d,0x5563b0c005ad9528,0xbc17])
    | 2 => (limbs [0x5462c4006445a493,0xc005826fea3000df,0xc58ec3001a5dada2,0x3a50f9963b0ef840,0x6963b0c0048c5b6a,0xd3d7])
    | 3 => (limbs [0x8eeaa4005d584087,0x8003b57388b00160,0x58e930010e8cca5,0x3000e8dce22c005d,0x93928f453ab6fec,0x16])
    | 4 => (limbs [0x4cca380069b3f895,0xec13863c6e10016b,0xe5bc93bab73963b0,0x70016665421c0065,0x5563a0c005da9428,0x17])
    | 5 => (limbs [0x1c330c006b293287,0x74f5e058cc3d2f78,0x3c6c9d2f780f1b2,0x3d3778163b0f34de,0xad6db0f565da58ec,0x9190])
    | 6 => (limbs [0x65421c005d787487,0xc004f97568b0016c,0xb7568bd652a1d5b0,0x3001781dca2c0069,0x6cfe256463075b6c,0x19])
    | 7 => (limbs [0x5d5a2c005da95087,0xe943163f8e100192,0xc70ca300196d6f24,0x3a2137d63b0c0039,0xadd3a2c000007147,0xe])
    | 8 => (limbs [0x8ccac80000074e4f,0xc00000bac4f000b7,0xe3f8c500129d6da4,0x5000b6cccacb2dc8,0xa16db0c0065e3f89,0xbb52])
    | 9 => (limbs [0x5453440057b518a5,0xf385e070cc3ca4df,0x26a4a3000002ea93,0x3001a29d5a2c0058,0x9dd5a2c004a863c9,0x19])
    | 10 => (limbs [0x563b0f4d58258ec3,0xe462db43ac3d2f75,0xa6a2930019a5d5a2,0x3000e70f1aa40035,0x8dbfb0f4f5f458ec,0xb26e])
    | 11 => (limbs [0xccad0006aa7568b,0xc005e077a8b0007f,0xe5bcc3bb52a163b0,0x3b9d4a163b0f2dc8,0x3163b0f2ddda58ec,0xbab0])
    | 12 => (limbs [0xdbfb0c005ce6fe93,0xee741f58ec3ce0ea,0x9f24f001001d5a2,0x50012a249a1c0000,0x6963b0c004a84549,0xd2f7])
    | 13 => (limbs [0x563a2dd1b7f6fcc3,0x5d1b996fec300175,0xd8d887001910fe25,0x3d64e8dbfb0c005a,0xa18aa2f2dd8258ec,0x14])
    | 14 => (limbs [0x2f993c002dc332b2,0xc005d28408700000,0x3c6c90019116f24,0x700176956237385e,0x1cc7b88005c69508,0x818b])
    | 15 => (limbs [0x1bfa8e4630758ec3,0xf4bdd958ec3000e7,0xc58ec3001a796ea4,0x30019cd53a36e740,0x5dd8a2ef04a8638c,0x1a])
    | 16 => 0x69731e8e
    | _ => 0
  | _, _ => 0
private def states4 (i : Nat) : Nat :=
  (states4Blocks (i / 256) (i / 8 % 32) >>> (42 * (i % 8))) &&& 0x3ffffffffff
private def jumps4Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x182e0000001802,0x1b00])
    | 1 => (limbs [0x254830001202031,0x1081])
    | 2 => (limbs [0x60a0a9040020a05e,0x580])
    | 3 => (limbs [0xb010480081400800,0x344c])
    | 4 => (limbs [0xb00808009282f048,0xa18d])
    | 5 => 0x23607800
    | _ => 0
  | _, _ => 0
private def jumps4 (i : Nat) : Nat :=
  (jumps4Blocks (i / 256) (i / 8 % 32) >>> (10 * (i % 8))) &&& 0x3ff
private def states5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xdd200000000b6e6f,0xcfe2d4005e073278,0x61d2f8000012c,0x4a8756b300000,0xc000000015f8de00,0xe3d80000193a3c25,0x34])
    | 1 => (limbs [0x5560025448c60ec7,0xde12ac00000756e6,0x34b3d80000157,0x1e331cb900000,0xc000008fe4d94e00,0xe598000017560623,0x3562d])
    | 2 => (limbs [0x51e00000000a446f,0xefc23c00000d2ee6,0x65e2f800001a5,0x5e03bab900000,0xc000000002d8de00,0xd558000000031997,0x1ccb7])
    | 3 => (limbs [0x11e000003e170cb3,0xce9aac00000a5139,0x1323d80000157,0x658a508f00000,0xc00000b9cb1d3600,0x94b80060eb1ccc34,0x25411])
    | 4 => (limbs [0x12e00000556756ab,0x9e12ac00000ca11f,0x65c2f80000160,0x49c6f00000,0xc00000001784be00,0xc5a8000018d5c325,0x23a1f])
    | 5 => (limbs [0x8ee000000008c66f,0x2549dc000000011f,0x1ae3574780000000,0x4a83f8b500000,0xc00000000448ee00,0xa4b800000b6ccc2c,0x202a8])
    | 6 => (limbs [0xd56000006764549d,0xcfe35400000b6c9b,0x1daaa04780098b28,0x34f5b2874c700000,0xc00000a4c78d5a00,0x23d8000011f1beac,0x2d])
    | 7 => (limbs [0xcee0000069e83e97,0xe51a3c00000000d4,0xef03c2658000013d,0x51f514a7001a5,0xc0000000165cde00,0x843800000002a11b,0x2d6ca])
    | 8 => (limbs [0x99a00000670ada8f,0x32717c00652af6ae,0xa062c77180000000,0x52370ca700176,0xc00000000c64f600,0x437800001739cca3,0x58])
    | 9 => (limbs [0x1e2000005936b6ab,0x10e1f40047f6fa7f,0x26d3d80000000,0x7287b00000,0xc005da98ab1dc600,0xa2f800001155cca9,0x65])
    | 10 => (limbs [0x13a00262bee394f1,0x1fa17c0000051c7f,0x2373e80000000,0x2723c6b500000,0xc00000000cdcf600,0x13d800000e18b3ac,0x32])
    | 11 => (limbs [0x9660032db0d58ed3,0xa0fa3c000009d2b7,0xa62ac77180000173,0x34f5e0638cb00160,0xc00000946ead3600,0xf4b80000128d75a6,0x34bc7])
    | 12 => (limbs [0x91e000005009ee8f,0x18e9ec00000ce65f,0x3383124d80000000,0x3b175a9b00000,0xc000004de5297200,0x94b800000002b01b,0x2e742])
    | 13 => (limbs [0xcde00000000c405f,0x5ccaac0000000176,0x251b1a4d800000ec,0x7fe5f00000,0x400000818a955a00,0x337800000b7901ae,0x57])
    | 14 => (limbs [0x1aa0000047f434b5,0xcf1ad40069e43a7f,0x1d1b7f5980000109,0x6228409700000,0xc00000000e18ee00,0x75380000106537ac,0x2972c])
    | 15 => (limbs [0x11e00000000acc6f,0xd0d2740000080aff,0x3383ab4780000182,0x65b5bc9b00000,0x4000009eeed51e00,0xb63800000a2911ad,0x12a24642])
    | 16 => (limbs [0x96600000000a906f,0xeb1ec000008f0b7,0x1363780000000,0x7e27700000,0xc00000d2e6251e00,0x637800000001de97,0x5c])
    | 17 => (limbs [0x4f6000005ce62c9b,0x4c9a3c00000000e5,0x2d33d80000166,0x8947700000,0xc0000000114cee00,0x159800d3cf9963b4,0x2362d])
    | 18 => (limbs [0xd6a00000000c885f,0x33f17c000008fe91,0x2632f80000000,0xd525f00000,0xc0069ea507f1ca00,0xe4d800001a5d63a5,0x2802d])
    | 19 => (limbs [0x9960000069e86097,0x31b17c005e076abb,0x53e3780000000,0xc5a5f00000,0xc00000000aecbe00,0x555800000b486e2c,0x24730])
    | 20 => (limbs [0xd4e0000048e840a7,0x9e12ac00000918b6,0x4052f80000177,0x5ce4de9b00000,0xc00000b5b1f94e00,0x12f800000002a39b,0x2b])
    | 21 => (limbs [0x11e000000006da6f,0x2bc1bc00000ce172,0x1da9fc4e80000000,0x5ad850a700000,0xc00000bb4ad11e00,0x637800001781e02a,0x54])
    | 22 => (limbs [0xd6a0000000075e7b,0x8b5b1c00000840a4,0x69a2f80094723,0x48c60e8f00000,0xc00000001724be00,0xc638000015d1beaa,0x173a1040])
    | 23 => (limbs [0x8be00000673af68f,0x1ae17c000000019b,0x2d34a84b80000000,0x5bf5408f00000,0xc00000ac6ead5600,0x24b80000137d63ac,0x2542b])
    | 24 => (limbs [0x9a6002e74203a6d3,0x58b38c005e076ae1,0x251c204b800a512b,0x5f458eab00000,0xc00000000600de00,0x9478000011b23329,0x33839])
    | 25 => (limbs [0x8ee003383ab40ccb,0xba2d40000000116,0x23f9995b0000007f,0x62a7b00000,0xc00000c317691e00,0xe59800000002999b,0x25fad])
    | 26 => (limbs [0x91e000004d19468f,0xcc9f800000cd176,0x5de3780000000,0x69ead88f00000,0x40000074ae8d3600,0x23b800001ab0fe2d,0x42])
    | 27 => (limbs [0x18e000000006407b,0xcf5a5c006b2bc12a,0x1fe3ab5580000196,0x91e6f00000,0xc00000000d58f600,0xf5c8000000018c1e,0x1f3a6])
    | 28 => (limbs [0xd66000000009166f,0x563aac000008acea,0x4263b80000160,0x5526f00000,0xc0000084e8556a00,0x43e8000000032897,0x1e])
    | 29 => (limbs [0x11e000001e32b8b9,0x27f17c00000b5aad,0x62b2f80000000,0x3f25609700000,0xc00000001960be00,0x82f8000000031497,0x64])
    | 30 => (limbs [0x12e0000000047c7d,0x31517c00000d570c,0x2d11fc5680000000,0x3ee3c6b900000,0xc00000000e6cde00,0x558000014714529,0x189aa])
    | 31 => (limbs [0x11e000003866fab3,0x2ae1bc00000cb75d,0x3833b80000000,0x8707700000,0x400000d6463d5c00,0xa4780000174cf1ae,0x34bd9])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x56a000004c53e2b5,0x141ad400000950a9,0x41d3b8000012a,0xa4c6f00000,0xc000007568195600,0x6478000016b5d5aa,0x2e74b])
    | 1 => (limbs [0x8fa00000640ab48f,0x5262740000000089,0x34dd28478000018d,0x4ad9489700000,0xc00000000d40f600,0xe2f8000012158b2c,0x63])
    | 2 => (limbs [0xd96000004a845297,0x22a1dc00593756e8,0x4483b80000000,0x8727700000,0xc00000732dfd4e00,0xd3d800000001c59e,0x2c])
    | 3 => (limbs [0x11e002ed3ab746cb,0x941ab400000d3d7d,0x2133e80000160,0xa6a6f00000,0xc00000b0edf55600,0x23b800000002941b,0x3f])
    | 4 => (limbs [0xcf6000000006527b,0xcc7ae800000000ea,0x16398f5d000000ea,0x2a03f8ad00000,0x4000007321415600,0x9378000015ed152b,0x59])
    | 5 => (limbs [0x11e00000683b908f,0x2ea9bc00000cd74a,0x2543b54b80000000,0x5003c69d00000,0xc00000b36ed51e00,0x759800000ed57c26,0x23fb7])
    | 6 => (limbs [0x15a0000065b21c97,0x2ed1bc0000051a7f,0x52e3780000000,0xd225f00000,0xc00000b5b2a14e00,0x74b8000016eac123,0x32f2c])
    | 7 => (limbs [0xda6000000002725f,0x1beacc0052860eb1,0x334b99478000012a,0x3995608f00000,0xc00000ce08a93a00,0xd478000000009497,0x33b5a])
    | 8 => (limbs [0xcee000003a554ab9,0x1d697c000000012b,0x2bdbb54780000000,0x4807d00000,0xc00000bb48515a00,0x23e8000000033797,0x1e])
    | 9 => (limbs [0xd74000000004a26f,0x9452cc000005fa63,0x32db734d800000c5,0x6007b00000,0xc0000000160cde00,0xa78800001a5e1e25,0x11fd3794])
    | 10 => (limbs [0xee0000065bb048f,0xccca7800000000e1,0x2aa45b538000010a,0x46169cb300000,0xc00000001228de00,0x5598000000015f9d,0x24f3a])
    | 11 => (limbs [0x8f60000065295097,0xe1929c00000000bf,0x2ed3475580000147,0x528654ab00000,0xc00000000e14ee00,0x653800000001f81d,0x2a838])
    | 12 => (limbs [0xde0000000045a7d,0x96f2ac00000000b0,0x33852e4780000160,0x3c67d00000,0xc0069ea510e98e00,0xc6a800000002c29b,0x1a7b311f])
    | 13 => (limbs [0xcf600000000b386f,0xd63b1c0000000075,0x51437800a50c1,0x59b3c6ad00000,0xc00000ae4df55600,0x2478000019daed23,0x34b8e])
    | 14 => (limbs [0x9720000055a4deab,0xdc42ac000004e252,0x25431659800000ea,0x7465f00000,0x4000008fec616600,0xb3d800000b78fe2e,0x35])
    | 15 => (limbs [0xd6a0034f30e58ed3,0xaa5a3c0000051478,0x3c62f80000173,0x8807700000,0xc000008fe4dd2e00,0x25c800000e65bbaa,0x1c929])
    | 16 => (limbs [0xdc6000005da5608f,0x9d5aac0048e5bc5a,0x9b9314d8000012d,0x3883baad00000,0xc00000000fccde00,0x437800001a5dd5a6,0x3c])
    | 17 => (limbs [0xbe0000065b62c9b,0x2f023c000000018c,0x21d2c7718000019c,0x1582a04decb00178,0x4000000009d8de00,0x769800cb72b4fe35,0x173a102c])
    | 18 => (limbs [0x91e000005ce7569b,0xebda3c00000bb574,0x2472de5580000196,0x6187b00000,0xc000000006e4de00,0x378000000032797,0x54])
    | 19 => (limbs [0x16a00000000ab26f,0x4eead400000d3c7f,0xdd1b996580000131,0x587784ab000ea,0xc00000d0cead5600,0x2478000014b251a3,0x2e758])
    | 20 => (limbs [0xcde001f73b53c6d9,0xe9623c000000011b,0x2503b800001a5,0x5fb62c9b00000,0xc0000091c8a15a00,0xf4d8000019c29423,0x33826])
    | 21 => (limbs [0x14e000005cea508f,0x9c32cc00000b052a,0x13915c5980000160,0x6b06f00000,0xc000000018dcbe00,0xe2f80000188a24a5,0x36])
    | 22 => (limbs [0xd1e000000005406f,0x6bea3c00000cdb67,0x31ab994780000195,0x9f45f00000,0xc00000cc46653c00,0xc2f800000001799e,0x66])
    | 23 => (limbs [0xcee001f72c752cf1,0x5beaac0000000106,0x2a1ca8538000015e,0x65b79a9700000,0xc00000000df0f600,0x665800000001d71e,0x14a215b1])
    | 24 => (limbs [0x8ee000006972fc8f,0xfd9f40000000106,0x1053e80000000,0x8787700000,0x400000cb0a493a00,0xb378000016c5152b,0x51])
    | 25 => (limbs [0xd5a0034f6625bcd3,0xe42a5c00000b0478,0x23fa285a80000128,0xbd05f00000,0xc00000001170de00,0xb378000017d2f823,0x3f])
    | 26 => (limbs [0xcee00000000a486f,0xccca78000000010e,0x34bc8e4780000196,0x3f0756b300000,0xc00000000e98f600,0x47800000002e817,0x3382a])
    | 27 => (limbs [0xd72000003994deab,0x8cca78000004fc9b,0x2d69964780000130,0x69e5bcb300000,0xc00000d2f6b11e00,0x59800000d6d032a,0x21031])
    | 28 => (limbs [0x55600000000c3e5f,0xee9f40000074ae6,0x182a1a5c80000000,0x65bb608f00000,0xc00000950de56600,0x3d800000d6d772a,0x2d])
    | 29 => (limbs [0x172000000009945f,0x63fa9c0000062c7f,0x31e2c74b8000016b,0x5728f0a700000,0xc00000001278ee00,0xb3e8000019a2cca3,0x24])
    | 30 => (limbs [0x9560034f5da58ec3,0x17f9ec00000730c5,0x3223d80000000,0x25448c43ac700000,0xc000008fea9d6a00,0xe69800000001381e,0x196e56ad])
    | 31 => (limbs [0x12e00000000b0c6f,0x91427400000c1d2a,0xa159fc6a80000194,0x33a3f8b9001a7,0xc00000af31f94e00,0x52f800d3d6b563b1,0x65])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x8ee0023fb7d3a6f1,0xc7ad8000000011a,0x2ed4855380000108,0x47f3bab500000,0xc000000013c0de00,0x3788000000004917,0x11fdf71d])
    | 1 => (limbs [0x11e003595b2568cd,0x8fe2b400000bab4a,0x34bbab5580000123,0xb5e6f00000,0x400000ba6e196600,0x53d800000fa4f1ae,0x32])
    | 2 => (limbs [0x13a000000005007d,0xa3c25c00000ca4a1,0x4373b80000194,0x5dabaa8f00000,0xc00000001a84be00,0x53800bf103163b8,0x29446])
    | 3 => (limbs [0xf6000000006c27b,0x32d97c00000000ca,0x26f3d80000000,0x5fb9509700000,0xc0000091cc695600,0xf2f8000014a1d42a,0x63])
    | 4 => (limbs [0xd73a7a9430758f03,0x1daa3c0000050878,0x47b3b80000154,0xbaa4f00000,0xc00000cb705d2e00,0xe47800000ead8e2a,0x34197])
    | 5 => (limbs [0x11e0000069e3d497,0x2679bc000009a2ac,0x3385f84780000000,0x48e8f8a700000,0xc00000000920be00,0xd37800000002ad9b,0x52])
    | 6 => (limbs [0xd360000000038c5f,0xcae36400000ca0ea,0x1151934e80076a78,0x1de5f00000,0xc00000000a40ee00,0xd55800000df5452c,0x2f1b7])
    | 7 => (limbs [0x8de000005da514a7,0x1531f4000000016b,0xef02c77180000000,0x34f30758ed3001a5,0x4000003ba5717200,0x34b80000128cfe27,0x2542c])
    | 8 => (limbs [0x52e002ed4a8326c7,0xeed23c00000cc52a,0x33a3d800001a5,0x37f2b8b300000,0xc00000bb4a0d5a00,0x247800000002699b,0x316d4])
    | 9 => (limbs [0x9660000037d3f8b9,0x98b34c00000600a2,0x6652f800d3d0e,0x8387700000,0xc000000017e4be00,0x32f8000000034c17,0x62])
    | 10 => (limbs [0xda60000000044a7d,0x10331c0065b60eb1,0x2f030255800b9d08,0x32937d3c6d900000,0xc00000ca54ad1e00,0x76a800000002431d,0x1a78fe1f])
    | 11 => (limbs [0x56a0000041d540a7,0x983a3c0000084085,0x2ed420538000014b,0xaf66f00000,0x400000950a392e00,0x659800000e18eead,0x1c331])
    | 12 => (limbs [0x8be000005c6840a7,0x8a539400000000ed,0x251b7d4d800540a2,0xca05f00000,0xc00000000decf600,0xb4b8000000022c9d,0x31cc5])
    | 13 => (limbs [0x956000005a662c9b,0x4f1a74000008ceb4,0x5d5b99658000018d,0x65bafa8f000ed,0x4000008f8ddd6600,0xa2f800001400fe27,0x35])
    | 14 => (limbs [0x8ee00000000b626f,0x97326c00000000a1,0x251ade6980000173,0x65b7249b0012a,0xc000007568355600,0x5378000016b5c329,0x57])
    | 15 => (limbs [0xcee0000069b87897,0x8fe3c40000000117,0x2d3a6f5c8008feb7,0x49a7d00000,0xc00000b5ade55600,0xf59800000001ce1b,0x13926])
    | 16 => (limbs [0x4be00000652a508f,0x2f21bc00000000ed,0x2bdb795580000000,0x65b8da9700000,0x400000001548de00,0xa47800000ed51327,0x32ddd])
    | 17 => (limbs [0x156000005e0ba48f,0x54529c00000b5aec,0x3b72f800000e6,0x69eb3e8f00000,0xc00000ced7191e00,0x547800000001371e,0x2473b])
    | 18 => (limbs [0x15600000000b546f,0xe9723c00000756be,0x25448c53800001a5,0x6523c69d00000,0xc00000000af4de00,0xf3b80000157d63aa,0x37])
    | 19 => (limbs [0x92e0034f5da58ecb,0x4c9a3c0000051ca2,0x44b3b8000016b,0x31e3269b00000,0x400000000c5cf600,0x54780000128d1427,0x29405])
    | 20 => (limbs [0xd6600000670b5a8f,0xef023c00000864c4,0x2fa19347800001a0,0x34bde0840c700000,0xc00000bc0f055600,0xd2f80000182e5425,0x67])
    | 21 => (limbs [0x12e000000002167b,0xcfe354000008c2ac,0x32c3924d80095128,0x62d6749b00000,0x400000bd28553a00,0xa568000007f012ad,0x2f022])
    | 22 => (limbs [0x996000000007607b,0xef023c00697a50c5,0x2ebac759800001a6,0x1dab7d3c6d900000,0xc00000ca4a292e00,0x6658000010c95029,0x198a9431])
    | 23 => (limbs [0x1d200000649ada8f,0x621bc003993c657,0x9beaba6c80000000,0x6528fe9700194,0xc0000000172cde00,0x8378000019c2c123,0x38])
    | 24 => (limbs [0x91e0000000084877,0xaee23c00000d556c,0x3263d80000194,0x4d13f8ad00000,0xc00000bb562d1e00,0x35c80000128e4623,0x2c11e])
    | 25 => (limbs [0x4fa00000518878a7,0xc7ab8000000008d,0x16916b5980000103,0x34bb1458ed300000,0x400670bc10818e00,0xe53800000000821f,0x25448])
    | 26 => (limbs [0x11e000005ce6fa9b,0xed6a3c00000af6ac,0x26ba6f4d800001a5,0xa566f00000,0xc000005149bd6600,0x47800000002b39b,0x3202a])
    | 27 => (limbs [0x8f600000000c2c5f,0x137aac00000000ca,0x16f2a055800000ff,0x4287d00000,0xc000007e4a814e00,0xa478000000009a1e,0x34f5d])
    | 28 => (limbs [0x11e000000004b47b,0xcbf23c00000bb52a,0x32d9fc4a800001a6,0x3a36fe9700000,0xc00000afb0814e00,0x95580000176a12a9,0x1d5ba])
    | 29 => (limbs [0xcf6000000009f05f,0x16f2ac00000000c8,0x3291354b8000014a,0x2f052858ee300000,0xc000006ee78d7200,0xa59800001a6d8aa6,0x1a728])
    | 30 => (limbs [0xd5a00000673bc08f,0xc9b23c000007f878,0x34bb864b8000004d,0x78a7b00000,0x400000000424f600,0xf55800000000f29f,0x2f030])
    | 31 => (limbs [0x9c6000002a03c6ad,0x5692cc005e070cdf,0xef02c76580000131,0x5e063cab001a0,0xc00000cb77751e00,0xe37800d3cb790eb4,0x5e])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0x51e00000000a866f,0x22c1dc00000b5a39,0x5f53780000000,0x58270cab00000,0xc00000001924be00,0xa378000016b61029,0x57])
    | 1 => (limbs [0xd72000000006f07b,0x1709ec000006e678,0x2542db5980000000,0x4d87b00000,0xc00000cb6a292e00,0x13b800001a12ed23,0x35])
    | 2 => (limbs [0xd560000000088477,0xcf1a7400000b12ea,0x9b9354b800001a5,0x8427700000,0xc00000be10812e00,0x42f800cc52a16db4,0x62])
    | 3 => (limbs [0x56a000006b2bae8f,0x9d5aac0000070c85,0xe998f5d00000176,0x550498ad00000,0xc0000000080cfa00,0x92f800000ec5032a,0x67])
    | 4 => (limbs [0x53a0000040c756ab,0x18d9ec00000b9c85,0x36c3b80000000,0x3ab738ab00000,0xc00000af6ad15a00,0xe55800000fc937ac,0x2d931])
    | 5 => (limbs [0x536000000009a85f,0x16f2cc00000ca4df,0x1f91e35a8000011d,0x2943ee58ee300000,0xc00000710e194e00,0x853800000ff15823,0x27b4a])
    | 6 => (limbs [0x16a00000528756ab,0x1499f40000085e7f,0x3293ab4d80000000,0x32947f3f8d500000,0xc00000000b2cf600,0xa788000011b183a5,0xa293794])
    | 7 => (limbs [0xda600000000b3e6f,0xe1925c003ab746df,0x4c83780000196,0x5823f8ad00000,0xc00000000accbe00,0xc4b8000016fe0ea5,0x32d9f])
    | 8 => (limbs [0x92e0034f4a35bcd3,0x1c329c00000cb6e3,0x1a92f800000ff,0x67663c9b00000,0xc00000001060ee00,0xb558000000028017,0x26f3a])
    | 9 => (limbs [0xbe0000069784097,0x9beaac000000009d,0x251ade4d80000160,0x4057e49700000,0xc00000000aa0be00,0xa478000000032197,0x33859])
    | 10 => (limbs [0x8de000000007665f,0x4fe2d400000000fe,0x21e31e598000013a,0x55f6bcab00000,0xc00000001178ee00,0x54d80000194898a6,0x305b0])
    | 11 => (limbs [0x9e2002bdcc53d6e5,0x501ab40047f6faae,0x2ef2c755800000e6,0x5284deab00000,0x40000086eead6600,0x13d8005409bca53a,0x37])
    | 12 => (limbs [0xd56000006b28d897,0x25017c00000b04e4,0x1daa034e80000000,0x89a7700000,0xc00000946c153600,0xe538000000024d17,0x29449])
    | 13 => (limbs [0xe06000000009a06f,0x1509bf5969ebc0b1,0x55e3780000000,0xc765f00000,0xc00000c809bd3600,0x8478000000033217,0x2d699])
    | 14 => (limbs [0x8ee0000067b5408f,0x1651ec000000010f,0x1451fc5a80000000,0x58b8789700000,0xc00000001438de00,0xe55800000001749e,0x1d59c])
    | 15 => (limbs [0x8be00000000c125f,0x230a5c0000000125,0x3ac3d80000190,0x1582a0294cd00000,0xc00000d652a52e00,0xc3d800b04f09dab2,0x34])
    | 16 => (limbs [0x566000000005987b,0x8ae38c000008fe4c,0x217ade59800732e1,0x528642ab00000,0xc000005d2ac13600,0xe718000011fddaa5,0xeadbfae])
    | 17 => (limbs [0x8fa000000001ee5f,0x1e71dc0000000040,0x1d597e6580000000,0x6487b0019c,0xc00000bb4e194e00,0x76380000123a3fa9,0x176a5430])
    | 18 => (limbs [0xcfa000004d791c8f,0x55029c000000008a,0x2473165580000118,0x6703c69d00000,0xc0000000173cbe00,0xc6a800000001649e,0x128e3f9f])
    | 19 => (limbs [0xd2e00000000cba5f,0xf91f400000ce11f,0x13914a5a80000000,0x38631cb300000,0xc0000087078d6a00,0x73d800000001c89e,0x32])
    | 20 => (limbs [0x52e0025430758ed3,0x2101dc00000ca52a,0x2941fc5680000000,0x4a85b09700000,0xc00000ce15ed1e00,0xf3e8000012a252a5,0x23])
    | 21 => (limbs [0xde2000005829468f,0x53f2b4005e070c78,0x4993b8000015f,0x46b5a49b00000,0xc0000087864d2e00,0x137800000ed537a6,0x57])
    | 22 => (limbs [0x12e0000040570c97,0xd88a6c00000cb508,0x1d89e35c80000196,0x5da3308f00000,0xc00670bc074d9600,0xf718000000031c17,0x1031d5b7])
    | 23 => (limbs [0xdc60000065f95097,0x163c0c0058258e5a,0xb3b3ab65e97bc103,0x7f25f001ac,0xc003ee76ae659600,0x35c800000ec5c02c,0x1f51d])
    | 24 => (limbs [0xd720000028e51a8f,0xd4529c0000062c78,0xfc2f8000015e,0x9367700000,0xc00000000494be00,0x54b80000196d5023,0x31ac5])
    | 25 => (limbs [0x11e000000006347b,0x1e41bc00000ce146,0x2da3d80000000,0x41d4deb300000,0x400000806ead3600,0x23b800af6a28a539,0x46])
    | 26 => (limbs [0x12e0000060b91c8f,0x1011f400000d652a,0x2c13165580000000,0x1f73b570cd300000,0xc00000001898be00,0xd37800000001c91e,0x51])
    | 27 => (limbs [0x15a0035952862ccb,0x26b97c00000a587f,0x1da9e36c80000000,0x4a861c9700178,0x40000000116cee00,0x3658000011f0fe2d,0x199ef01d])
    | 28 => (limbs [0x98e000004a362c9b,0xae723c0069eb5b05,0x24726f5580000176,0x33a47eb900000,0x400000000c2cf600,0xe55800000e19132d,0x2e52d])
    | 29 => (limbs [0x156000000006727b,0x27a1bc00000bc0c7,0x9d5ba36580000000,0x2786f001ac,0xc000006366657400,0xa2f800000a35332a,0x68])
    | 30 => (limbs [0x966000004a83c6b5,0x563b8c000007dce1,0x47f3b800bb53a,0x2e740c58ec300000,0xc0000000153cde00,0x64b8000011b235a5,0x28038])
    | 31 => (limbs [0x8de000004786fab3,0x8c7ab8000000016d,0x2ed1e35680000081,0xa7e6f00000,0xc000000019a4be00,0x3728000013395823,0x15ee3f9d])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0xd1e000000004507d,0x1fb17c00000a50c1,0x268a8a5380000000,0x2667b00000,0xc000000018b0be00,0x7698000017218e2a,0x196ef02c])
    | 1 => (limbs [0x56a0000043a756ab,0xaba23c0000051483,0x51c3780000194,0x69e5a4b300000,0xc00000a5c6655c00,0x4b800001a5c5aa3,0x2542b])
    | 2 => (limbs [0xd2e002f04203c6f1,0x6e2d400000bd309,0x1c937f598000007f,0x4547d00000,0xc0052860eb1dc600,0x22f800001a5e4623,0x67])
    | 3 => (limbs [0x956000005ce84e97,0x2a89bc00000818d0,0xd6395c6980000000,0x57b70ca7001a5,0xc00000c925f91e00,0xd638000013156dac,0x1a7ad6ca])
    | 4 => (limbs [0xd720000065b4de9b,0x1cc9bc000005bc78,0x2d68894780000000,0xade5f00000,0xc00000a50a995a00,0x84b8000000032997,0x31eca])
    | 5 => (limbs [0x9560000000085477,0x55826c00000a96d0,0x32957b47800000df,0xa5e6f00000,0xc00000bb51fd4e00,0xc748000019c24723,0x12396f1f])
    | 6 => (limbs [0x96600000000ce25f,0xccab800000950b7,0x32dd25478000014a,0x59f3268f00000,0x4000000014c8de00,0x365800000df4f1ae,0x1ac9d599])
    | 7 => (limbs [0x95600000670a3e8f,0x1beaac00000a50c5,0x5f4378000014a,0x2b44469d00000,0xc0000091cce95600,0xd598000014025425,0x23fb7])
    | 8 => (limbs [0xd720034bdc858ec7,0x18b2ac000007c278,0x6412f8000014b,0x5e04e4b300000,0xc0000026a4c56600,0x13d8000000035197,0x31])
    | 9 => (limbs [0xd2e00000316540ab,0x16da8c000009530a,0x2ae2f80000123,0x38c70c9700000,0xc000000004bcbe00,0x137800001081beac,0x53])
    | 10 => (limbs [0x4be000002de2d6b3,0xce9aac000000006f,0x13b2725380000161,0x5636b6ab00000,0x400000000960de00,0xe55800000b791fae,0x1d59d])
    | 11 => (limbs [0x4fa00000652bb48f,0xe5425c00000000a9,0x62e2f80000196,0x4a38269700000,0xc00000560a811e00,0x4b800000ed5cca3,0x32942])
    | 12 => (limbs [0x4f6000005004069d,0x2be1bc00000000cc,0x2123e80000000,0x58731eae00000,0xc00000af71f14e00,0xc3d800000000879d,0x32])
    | 13 => (limbs [0x4be0000052876a8f,0x1a497c00000000f2,0x2ed4a84380000000,0xd325f00000,0xc00000000cc0f600,0xe6980000194ab923,0x1a7a15ad])
    | 14 => (limbs [0x51e00000649b648f,0x2a69bc00000946e6,0x2f05d54780000000,0x58276a8f00000,0xc00000d3cb6d6600,0x34d800000001391d,0x32937])
    | 15 => (limbs [0xde000005ad4deab,0x1739ec000000014b,0xad92296680000000,0x6523329e0019d,0xc00000000b7cf600,0xd2f800000e196f2c,0x13])
    | 16 => (limbs [0x556000005824fcad,0xca53a4000007560a,0x3723d800af69b,0xc425f00000,0xc000000018e8be00,0x14d8000009e137a6,0x1a134])
    | 17 => (limbs [0xd5600000292514b5,0xe8a5c00000bb49b,0x1e63e8000012a,0x6c06f00000,0xc0000000147cde00,0xa37800000001a69e,0x39])
    | 18 => (limbs [0x7e0000000053c6f,0x9c325c0000000000,0x259ade5980000194,0x5ca9468f00000,0xc00000af31fd4e00,0xe4d80000156a30a9,0x2e72d])
    | 19 => (limbs [0xd2e000005bf51497,0x8f1b9400000d367a,0x2c143b53800732e1,0x3ab5609b00000,0x8003b5732e198e00,0xd65800000000d01f,0x194abdb7])
    | 20 => (limbs [0xde000003db756ab,0xde6a5c0000000168,0x1d53e800001a5,0x2e740c58ec700000,0xc004c55bc7f1e200,0xb55800001949bba6,0x3383a])
    | 21 => (limbs [0x11e000002de5609b,0x13c17c00000718e2,0x3434a84b80000000,0x34f5da83ec700000,0x4000000009f4fa00,0xe4d800000c79152e,0x34f31])
    | 22 => (limbs [0x92e00000668b5a8f,0x5132b400000cb70e,0x25e1e85a800000e6,0x4a370c9700000,0xc00000000928fa00,0xd69800000001821e,0x194a3fb7])
    | 23 => (limbs [0xcde00000667b648f,0xf1ba400000000d3,0x15022356800bc103,0x2586f00000,0xc00000a2137d1e00,0x84b800d3cc1d6f34,0x32dc3])
    | 24 => (limbs [0xcde000003fc7e4a7,0x2ed23c0000000038,0x28c22a568000018a,0x2de52cb300000,0xc00000cb67292e00,0x247800b04e18ae38,0x34ddb])
    | 25 => (limbs [0x5360000000039677,0x1492b400000cb6df,0x3383d800000a8,0x3595e03c6e900000,0xc00000b9d7191e00,0xc59800001a5e97a3,0x16f0d])
    | 26 => (limbs [0xda6000000006785f,0x4e9ba4005fd60eb1,0x47c3b800bc083,0x2c7524b500000,0xc00000000ba8f600,0xa598000015d23fa9,0x16f28])
    | 27 => (limbs [0x4ee000006528fc97,0xe1ea5c000000010d,0x5cc9e366800001a5,0x52c5bcab000ed,0xc000000019c0be00,0xe598000000020c9d,0x1c330])
    | 28 => (limbs [0xd56000006527328f,0x9d5aac00000b04d1,0x1beaa05580000124,0x5247d00000,0xc00676bb4b1d9600,0xa59800000001461d,0x1d5a8])
    | 29 => (limbs [0x92e001d1b7f2fcd3,0x1b99ec00000560a2,0x2942b04780000000,0x5306f00000,0xc00000bb4c0d5600,0x74b8000000022e9b,0x32dac])
    | 30 => (limbs [0x95a002542db5b0d3,0x14f9bc00000af686,0xaf03867180000000,0x65b5bc93001ac,0x8000000014a4de00,0x337800000f08c7ae,0x55])
    | 31 => (limbs [0x8f6000004f576a8f,0x1701ec00000000dd,0x21d1984b80000000,0x26f4c2b900000,0xc00000000604de00,0x3668000000029a1b,0x194abd9d])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0xd720000054768eab,0x4f1ae400000bca78,0x2e71fc4e8000009c,0x5d07b00000,0x400000d732a12e00,0xf698000019c0fe27,0xac14526])
    | 1 => (limbs [0xcde000000006867b,0xcbea3c00000000d5,0x1dab9965800001a5,0x639aa88f00178,0x68840c60eb1e0600,0xa6a800000df54b2e,0x196cf594])
    | 2 => (limbs [0xdc6000000006d65f,0x95825c003ab732df,0x96396b698000010c,0x37f60eb300173,0xc00000001144de00,0xe37800000000989e,0x3f])
    | 3 => (limbs [0x14e0000061784097,0x983a5c00000a510d,0x4943780000127,0x99a6f00000,0xc0000093d2394e00,0x43e8000000028f1b,0x24])
    | 4 => (limbs [0xf6000000003d877,0x2951bc00000000b7,0x3973780000000,0x34bde03a6cb00000,0x400000a4ce194e00,0xb2f8000018b4fe27,0x4f])
    | 5 => (limbs [0xcde000f5998294f4,0x963b4c0000000168,0x25d26f5c800c3173,0x5e058cab00000,0xc0000076a9313a00,0xc748000012a583a5,0x1608f195])
    | 6 => (limbs [0xcbe000006587569b,0x1c39dc000000016c,0x262a665980000000,0x4a33c69d00000,0xc00000000a2cee00,0x3538000000019d9e,0x2bdc2])
    | 7 => (limbs [0x15a0000065262c9b,0xfb2d40000073293,0x64d2f80000108,0x34f5285bce300000,0xc0000093cead6600,0xc3e80000123975aa,0x23])
    | 8 => (limbs [0x9660034f5da58ee3,0x963b2c0000090ab7,0x19a3f000bb573,0xb006f00000,0xc00000be10a52e00,0x72f800bc0c70c9b2,0x1a])
    | 9 => (limbs [0xd560000042062cb3,0xe1a25c00000b04ee,0x2c9bab5580000196,0xd85f00000,0x400000001964be00,0xa47800000df501ae,0x3255d])
    | 10 => (limbs [0x8fc0000052b8fea7,0x30e17c0000000067,0x21031c5980000000,0x3b55bc9b00000,0xc0000000171cde00,0xa4b80000196e1e25,0x35643])
    | 11 => (limbs [0xde00000000a706f,0x2141dc000000011a,0x32dc314b80000000,0x3ab5dcab00000,0xc000000014c0de00,0xf59800000002a21b,0x20237])
    | 12 => (limbs [0xd9600000676b628f,0x1d01bc00697bc0b1,0x2462c75380000000,0x2de04ab300000,0xc000000007e4fa00,0x72f8000000021b1d,0x4a])
    | 13 => (limbs [0x8fa000000006a86f,0xa3fa9c000000009f,0x4803b8000015c,0x8ae7700000,0xc006b2950b6da600,0x947800000002509d,0x33b59])
    | 14 => (limbs [0xd56001f739970ce3,0x32017c00000b5abf,0x2bd9e35680000000,0x5824f6ab00000,0x40069758e5f98e00,0xa53800000c38f1ae,0x15028])
    | 15 => (limbs [0x136000005ad62cab,0x1bd1ec0000062cac,0x2d6ade5580000000,0xca85f00000,0x800000000804fa00,0x647800000001399f,0x32913])
    | 16 => (limbs [0xdca00000000bda6f,0x1449dc0057b8fe7a,0x34f5994780000000,0x48a5f00000,0x800000000b50f600,0x4478000012a4ccad,0x327d7])
    | 17 => (limbs [0x15a00000000a826f,0xd37ae40000054aa8,0xdbfa0671800000f4,0x652af28f000ea,0x2de3f85ade200])
    | _ => 0
  | _, _ => 0
private def states5 (i : Nat) : Nat :=
  (states5Blocks (i / 256) (i / 8 % 32) >>> (53 * (i % 8))) &&& 0x1fffffffffffff
private def jumps5Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xa0b702e02b00c000,0x3e0df03])
    | 1 => (limbs [0xa00606e00a00000e,0x3400])
    | 2 => (limbs [0xc13f10902e00c,0x615300])
    | 3 => (limbs [0xe01800e000000000,0x1a00])
    | 4 => (limbs [0x503a18d175014006,0x219])
    | 5 => (limbs [0xe05a02403c00e052,0x201205])
    | 6 => (limbs [0x602c0001d1042000,0x21d904])
    | 7 => (limbs [0x8000000002002008,0x2])
    | 8 => (limbs [0x400a0400061e900c,0xa00])
    | 9 => (limbs [0xa00201000203a00a,0x160ac00])
    | 10 => (limbs [0xe006048002000018,0x17224501])
    | 11 => (limbs [0x4012034000004024,0x401005])
    | 12 => (limbs [0x200c060014000094,0x25f03e01])
    | 13 => (limbs [0x400200a00029100c,0xcc2a901])
    | 14 => (limbs [0x402e00400201002c,0x6800a02])
    | 15 => (limbs [0x62bf0002af004,0x201600])
    | 16 => (limbs [0xa00e01000804a01a,0xa600600])
    | 17 => (limbs [0x74014002000026,0xc01])
    | 18 => (limbs [0xe07e03400a008010,0x5001])
    | 19 => (limbs [0xa3570002c7000000,0x6235900])
    | 20 => (limbs [0xd36901c00000001c,0x1000037])
    | 21 => (limbs [0x3a3e90163ab,0x3f904e00])
    | 22 => (limbs [0x2200000040f,0x1207])
    | 23 => (limbs [0x3014000084098006,0xe400441])
    | 24 => (limbs [0xe00800443b008004,0x2200013])
    | 25 => (limbs [0x400048746b018004,0x49f49502])
    | 26 => (limbs [0x203800000000a,0x4802800])
    | 27 => (limbs [0x400000a0000004d5,0x4fb00000])
    | 28 => (limbs [0x1001406c03e577,0x2801])
    | 29 => (limbs [0x220080d8020599,0x59d00000])
    | 30 => (limbs [0x200400600a020000,0x560a001])
    | 31 => (limbs [0x203800067d0005bb,0x4c6ad00])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x3a002072030020,0xc00800])
    | 1 => (limbs [0x600e002046006024,0x16600605])
    | 2 => (limbs [0x50200020e001615a,0x78100073])
    | 3 => (limbs [0xa7af03a00278f785,0x800213])
    | 4 => (limbs [0xe06803c12411c008,0xc000007])
    | 5 => (limbs [0xa00a00001601c0c2,0x81304a06])
    | 6 => (limbs [0x387181b00014802a,0xc18887])
    | 7 => (limbs [0x200409c012198032,0xba00811])
    | 8 => (limbs [0xc0548af00a0b20ea,0x600000])
    | 9 => (limbs [0x60ec00001a002060,0x6c00001])
    | 10 => (limbs [0xc00a0282da,0x2e00201])
    | 11 => (limbs [0x400c00c0b80ba00a,0x10602])
    | 12 => (limbs [0x208c3221e4016016,0x600000])
    | 13 => 0x61248d98b90fe000
    | 14 => (limbs [0x88eb0a000600e112,0x220c600])
    | 15 => (limbs [0x91700200c0188ef,0x93300405])
    | 16 => (limbs [0x23416a0181f6975,0x400800])
    | 17 => (limbs [0x41120240140069ad,0x200200])
    | 18 => (limbs [0x60186a4000032022,0x160000a])
    | 19 => (limbs [0xe2e02f81f80049cd,0xa210d008])
    | 20 => (limbs [0xb0e00cc018000084,0xbe000a2])
    | 21 => (limbs [0x40c601206011400a,0x64a2f1a])
    | 22 => (limbs [0x26a01e0220343b4,0x438607])
    | 23 => (limbs [0x301c0100020aea5d,0x1400c8a6])
    | 24 => (limbs [0x4038208050126000,0xc0a003])
    | 25 => (limbs [0xaaffa7505a00e002,0x240b222])
    | 26 => (limbs [0x832e0e42b209e46e,0x902aa00])
    | 27 => 0xf8006
    | _ => 0
  | _, _ => 0
private def jumps5 (i : Nat) : Nat :=
  (jumps5Blocks (i / 256) (i / 8 % 32) >>> (12 * (i % 8))) &&& 0xfff
private def states6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xae2debd9d3294ed,0xc0069e8c0b700108,0x52af000000921f,0xf0000001317c005e,0x1171fc000009787])
    | 1 => (limbs [0xd6f2ec000009b07f,0x4000003547f00180,0x9807f95b238fe3b,0xf0000028b1fc0000,0xa183a7c000001807,0x12])
    | 2 => (limbs [0xe21fc0040c70cb7,0xe8830758edb00000,0xd547f0000012f9f,0xf000002481fc0000,0x22f9fc00676b5a8])
    | 3 => (limbs [0x1f72dc006401929f,0xc0000038e7f00108,0xa5dcaf0017821ead,0xf0000031a1fc005d,0x1b19fc0057b28aa])
    | 4 => (limbs [0xa1fc000004427f,0xc00000d5c7f00000,0x1540af00196c2ba7,0xb0000034a1fc0040,0xe99fc005b26fab])
    | 5 => (limbs [0x29b1fc0063d3269f,0xc0000024c7f00000,0x2dc7f0012a0bd2d,0xf0019c074a740000,0x2389fc0069e8569])
    | 6 => (limbs [0x211fc0069e60e9f,0xc00688540af00000,0x57849f0015d0a12b,0xf001acafc2bc0040,0xf49faec005993a2a,0xd])
    | 7 => (limbs [0x5ccabc000005c47f,0xc002b01769f0013f,0xe540af000ed5c0a7,0x300164d53abc003e,0x1ccc2dc0045f176b,0xb])
    | 8 => (limbs [0x2df9fc00697d109f,0xef03c25dceb00000,0x81d2ad00131636ad,0xf00173ad927c0052,0x7afda7c004e43269,0x1a])
    | 9 => (limbs [0x9dc27c004d1574af,0xc002c71b2bb001a7,0x6427b001a923fad,0xd0010805dacc0000,0x6f9f400593454b])
    | 10 => (limbs [0x12d9fc0064a8569f,0xc000006687f00000,0xb2a7f000002811f,0xf00124a472bc0000,0x11fc0000068c7])
    | 11 => (limbs [0x8e9aec000009ac7f,0xc0047f3a6b700160,0x2427f0000016c1f,0xb000d7074a740000,0x4ca53e4006b25bcb,0x7dc7])
    | 12 => (limbs [0xef02bc00000ca05f,0xde13992b8eb001a5,0x1667b0015eca42b,0x7000fb95a2f40000,0x2cf9fc00662878b])
    | 13 => (limbs [0xd6f2ec005b2052af,0xc0026f1d2b900164,0xbbc09f818fb963bc,0xf0000014d1fc0065,0x2d89bc0067002a9])
    | 14 => (limbs [0x2f91fc00686bc0af,0xc000001f07f00000,0x3525f00144137ae,0xd00186e102dc0000,0x17b9fc001e3176b])
    | 15 => (limbs [0x3a9fc0050376a9f,0xc0057b9dcaf00000,0x2732af00160a15ab,0xf00160a62abc006b,0x4911a7c00000a267,0x19])
    | 16 => (limbs [0x963aec0069e3d29f,0xc0066d43a9f000c5,0x81e7f000000019f,0xf000000191fc0000,0x5d0327c000005027,0x1a])
    | 17 => (limbs [0x2041fc00582238ae,0xc00000d687f00000,0xc7f0011e09fad,0xf0000029e9fc0000,0x789fc0000002e7])
    | 18 => (limbs [0x95927c00399176af,0xebd9eb294ed001a7,0x22389f0012a16dac,0xf001782ab2bc0065,0x831fc005da5d8a])
    | 19 => (limbs [0xa52bc000007b87f,0xc00000bf47f000a8,0x26c6f000000e01f,0xf000001d09fc0000,0xbcf5aec00593adaa,0x9])
    | 20 => (limbs [0xce9a7c000007127f,0xc000007106f001a5,0xd514b7000000b11f,0xf000001999fc004a,0xb5daa7c000005f87,0x12])
    | 21 => (limbs [0x9c32dc005ec70cb7,0xc0057b7dcaf00179,0x987f0017b2102d,0xf000ae8fe2f40000,0xd48e27c000001667,0xe])
    | 22 => (limbs [0xa617c005ad05a8f,0xc005ce2fc9f00000,0x758e970015b6062b,0xb0000009f1fc0069,0x819aaec0069e654b,0x17])
    | 23 => (limbs [0x549fe56c8e2d6e7,0x8000008407700000,0xe4acbd000ed48e27,0xf0012b4d92f8003e,0x2839fc0065b52c9])
    | 24 => (limbs [0xde127c000004627f,0xc0067670cb700196,0x4a67f000001781f,0xf0000023b1fc0000,0xaa1fc000000405])
    | 25 => (limbs [0x21039d6396b2b8f3,0xc004743d6b7d6578,0x739c9f000003001f,0xf00178209abc0066,0xa183a3c006521189,0x14])
    | 26 => (limbs [0x474a7400528118a7,0xc001e31f2bd000ed,0x3f8bd000003471f,0xfb04f08ae3ac005e,0x2be9fc000003167])
    | 27 => (limbs [0x109fc00000a987f,0xe3fb7d294f300000,0xe6fabb0000005b9f,0xf0019d9d5aec0069,0x4c6caec000003b27,0x7])
    | 28 => (limbs [0xcc9a7c003d83f8bd,0xc004ee62cbb000c1,0x70cb7000002841f,0xf000fb98e2ec0069,0x14ccaf80030732c9,0x13])
    | 29 => (limbs [0x9f72bc000007a47f,0xc00000c9c5f00176,0x1587f0012a215ad,0xf0013b9daa7c0000,0xf4f1be4000009ba7,0x784d])
    | 30 => (limbs [0xabdabc001e32b8bb,0xc000006387f00198,0xd2fcaf000002091f,0xb00199d0327c005a,0x2e882bc006b963cb,0x15])
    | 31 => (limbs [0x2c4abc004ad732af,0xc000005487f00178,0x7467f000001b99e,0xf000fb9daa7c0000,0x1963abc0066d8569,0x17])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xdbfadc000003247f,0xc000005ca7f000ea,0x1e47f00171961ab,0xb001769f3abc0000,0x2d09fc004a35bc9])
    | 1 => (limbs [0xe0627c0000030e7f,0x40028a176b700196,0x2d67f00078c462f,0xf001acb2527c0000,0xdaf033c000009dc7,0xd659])
    | 2 => (limbs [0x4ae2f800000a9c7f,0x400000a1e7f00062,0xa96af001a78fe2d,0xf001989beaec005e,0x4183a7c000007687,0x14])
    | 3 => (limbs [0x8ae2ec000004ba7f,0xc0000008a6f00072,0x32b8bd000000951f,0xf000a288e2dc001e,0x1da9fc000009547])
    | 4 => (limbs [0xad927c003ee3c6b9,0xc0000005a5f00194,0x82a7f000001679f,0xf000002231fc0000,0xe1e12dc000007ac7,0x10])
    | 5 => (limbs [0x25b9fc004a83d6b7,0xc000002ca7f00000,0x6bb4af0000004a1f,0x70012a0b4adc005f,0x509fc0046c1cab])
    | 6 => (limbs [0xe9af400670bc0af,0xc006391769f0007f,0x4ca7f000002489f,0xf0016b57e2bc0000,0x2421fc00000b687])
    | 7 => (limbs [0x88e2bc00668cc49f,0xc002f858ebb00176,0x2f07f00198a1c2d,0xf001a78872dc0000,0xc19fc0039905a8])
    | 8 => (limbs [0x1339fc00379326bb,0xc000009107f00000,0x15a7f000b98ae2e,0xf000001511fc0000,0x796f2ec00656b04a,0x1a])
    | 9 => (limbs [0x9452dc002470f8bd,0xc005ce40c9f00198,0xe394bb000000259f,0xf0005f814abc003e,0x185dadc000000347,0xe])
    | 10 => (limbs [0x2c79fc000005aa7f,0xc00670cc49f00000,0xf784b7000003291f,0xf000001141fc0047,0x88f5b5c006709dc9,0xd3d9])
    | 11 => (limbs [0xcc9b6c005d33a6bb,0xc000000127f60eb1,0x1ce7f00060816a3,0xf0000032b9fc0000,0x2137aec00000d167,0x1a])
    | 12 => (limbs [0x1c99fc003ee3f8bd,0x40020d3d6bd00000,0x540af00128cfe2f,0xf000001211fc0068,0xac5daec000001d67,0xe])
    | 13 => (limbs [0x8f1be47488c05ad5,0x400582784abbc0f0,0xc847f00087506af,0xf0015b5032bc0000,0xad63b5c006889469,0xd3d0])
    | 14 => (limbs [0x6f9fc0066dcc49f,0xc000004007f00000,0xdc7f000003369f,0xf818eacbf3ac0000,0x68bf2bc00000adc7,0x14])
    | 15 => (limbs [0xe29fc000001627f,0xc0026f4d0bb00000,0x29e7f000000889f,0xb00128cae27c0000,0xa71dc006526fa9])
    | 16 => (limbs [0xa51a7c00676ca49f,0xc006b276a9f0016c,0xa209f000002339f,0xbbc10820639c0067,0x21772bc00510756b,0x17])
    | 17 => (limbs [0x2f01fc00000c067f,0xc005872ceaf00000,0x2840b70000008a1f,0xf0019c0e727c005b,0x6ae723c000009f87,0x17])
    | 18 => (limbs [0x74ad4006a8a50af,0xc0069ed0c9f0011b,0x795aaf0000005f1f,0xf0000032497c004f,0x2ba1fc003e63269])
    | 19 => (limbs [0xc2ba9c005632fcaf,0xc000001067f0011f,0x9be7f000e4dc32d,0xf000000ee9f40000,0xed37aec0068d732a,0x9])
    | 20 => (limbs [0x1502bc0000089e7f,0xc000003f07f00171,0x36fabb001ae4c9a7,0xf000a38f5a7c0059,0xb9c32cc000004167,0xf])
    | 21 => (limbs [0x919fc00283326bd,0xc00000a8e6f00000,0xc805f0000004a9f,0xf0000014e9fc0000,0x13f9fc005b25f0a])
    | 22 => (limbs [0xd8b2ec004a30ae9f,0xc00000a927f0010a,0x2be7f000002429f,0xd000c595d2ec0000,0x1fa9fc0057b1d2a])
    | 23 => (limbs [0xcfba7c00000ba27f,0xc000000c47f00128,0x33f89d0012a10ea7,0xf00131575aec004a,0x2f1fc0069e85e9])
    | 24 => (limbs [0x8c72bc0027e2a6bd,0xc003075ccbb000bb,0xb81eaf0009bcbf2e,0xf0000035c9fc0057,0x95d2bc000003427,0x16])
    | 25 => (limbs [0x10b1fc006b2540af,0xc000009127f00000,0x8950b70019f1452d,0xf000000f51fc0068,0x14a9fc000f01de9])
    | 26 => (limbs [0x1612bc002b4294bd,0xc000e905a9d00172,0x7787f001214ae2d,0xf000002089fc0000,0x331fc000008027])
    | 27 => (limbs [0x5f4abc000bb118b3,0xc004da5d6bb0016b,0xa50af0017821d2b,0xb00174de12ec0059,0x2b1fc0037d326b])
    | 28 => (limbs [0x19e9fc0008c05a97,0xc004b395ab700000,0x79a7f0000022e9b,0xe0014f2062bc0000,0x64f1bb40057b238a,0x784e])
    | 29 => (limbs [0x501af400000c027f,0xc005822a6af0012b,0x2ca49f000000159f,0xf0008740faf40066,0x48b5a7c0057b98aa,0x19])
    | 30 => (limbs [0xc74ab4000006127f,0x4000008b67f000d5,0x270cf30003a4462d,0xd00164e13adef03c,0x3a1fc004ee3f8b])
    | 31 => (limbs [0xad92bc0000065c7f,0x400316238ba001a1,0x28feb76fa74ca53e,0xb000002011fc005b,0xb9732ec00399176a,0xf])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0x2e733c000000107f,0xc00676468bdd6578,0xb326f0009ed3b2b,0xf001081e12dc0000,0xb074adc005ce0729,0x11])
    | 1 => (limbs [0xa192dc0037d5dcbb,0xc000004207f00198,0x63a6bb000ac137ae,0xb000002791fc0031,0xd953af4003ab6feb,0x19])
    | 2 => (limbs [0xaed23c000007d87f,0xc004a8918b70019d,0xa47f000001149f,0xf0000014d9fc0000,0x8cae2e40000016c7,0x7])
    | 3 => (limbs [0x2e9fc000004867f,0xc000003507f00000,0xe3f8b700185f01a7,0xf000000289fc0069,0xb08e2bc000005ec7,0x15])
    | 4 => (limbs [0x3449fc000005f47f,0xc005108feb700000,0xc0a7f0000015f1f,0xf001738ae27c0000,0x25c9fc0038e7189])
    | 5 => (limbs [0xa1d2bc004ad434bd,0xc0028a2d6b70016c,0xd284bb000000091f,0xf0006900e2f80037,0xe0e9aec000007747,0x17])
    | 6 => (limbs [0x4b5abc000001f47f,0x800000b8a7f0015f,0x2f47f0006c83baf,0xf0018b43827c0000,0x249fc006971d29])
    | 7 => (limbs [0x5ccabe62cad946d7,0xc005b2a50af00131,0x6d47f00198aef2b,0xf000000a19fc0000,0x33b9fc0000049e7])
    | 8 => (limbs [0x2a1fc004a33a69f,0xc000002a27f00000,0x20729f000b78f5ae,0xb000003221fc0062,0xa42bbb00031643ab,0x2383])
    | 9 => (limbs [0x1f59fc00000b807f,0xc003075689f00000,0x3be7f000b78ae2e,0xb0000022a9fc0000,0x3051fc003b51769])
    | 10 => (limbs [0x18b2ec0000070c77,0xc006ac9849f0014a,0xe0aeeb00173a1027,0xf574a814539ef02e,0x20b9fc000006aa7])
    | 11 => (limbs [0x1f09fc000002387e,0xc000004667f00000,0x29469f0000013a9f,0xf000000309fc0066,0xad9fc006703a69])
    | 12 => (limbs [0x3529fc0000022e7f,0xc005a1818af00000,0x2767f000002fa1b,0xf0019c10ea7c0000,0xc872a7c000001b67,0x1a])
    | 13 => (limbs [0x2badc004c5540af,0xc0000079e7f00108,0x88feb7001080f42d,0xb0000004f9fc0060,0xb81fc0033a0e0b])
    | 14 => (limbs [0x1301fc002de0aeab,0xc005b2924af00000,0x3ba7f000002bc9f,0x6000000f09fc0000,0x5e9fc0011c118b])
    | 15 => (limbs [0xbf1fc00670a349f,0xc0030e58ebb00000,0x50a0bb0012a074ad,0xf000000bc9fc0033,0x1cc9bc000004d07])
    | 16 => (limbs [0x1ec9fc00697cec9f,0xc000000a07f00000,0xf91caf001238e9ab,0xb000000981fc0060,0x1621fc003b1312b])
    | 17 => (limbs [0x1dd9fc000005227f,0xc002b01189f00000,0x661c9f0009c8e9ad,0xf000e396f2ec0067,0x8e44a7c005282fca,0x12])
    | 18 => (limbs [0x563aec0047f0e8b7,0xc005ce7dc9f000fa,0x59eeaf000000339f,0xf000001851fc0050,0x4c9fc0000058a7])
    | 19 => (limbs [0x32797c006b23f8bd,0xc004057dc9f00000,0x35dc9f000e18ae2d,0xf000002829fc004a,0x1e51fc002a02b8a])
    | 20 => (limbs [0x5daac000004767f,0xc00000ac87f000a8,0x1fa7f000000271f,0xf00087472a7c0000,0x15d1fc000002107])
    | 21 => (limbs [0x3589fc005420e0af,0xc0000004c7f00000,0xd52cb700128c16a7,0xf000003169fc004a,0x1ea1fc00000ae47])
    | 22 => (limbs [0x181fc0024748a9f,0xc0000084e7f00000,0x52fcbb001a2197ae,0xf000000881fc003a,0xec232bc000000c67,0x15])
    | 23 => (limbs [0x8bf2bc000004067d,0x40060fc169f00155,0x758ebb001a20fe2f,0xf000001cf1fc003e,0x1fe1fc006522fc9])
    | 24 => (limbs [0x8ae3cc000008fe77,0xc000000147f784e1,0xc605f000ae937ae,0xd000002fe9fc0000,0x497727c0023a09ab,0x19])
    | 25 => (limbs [0xa6f2bc0057b294af,0x40000077e7f0016c,0x32b8eb001030f1af,0xf000000e49fec11d,0x33a1fc0064e2949])
    | 26 => (limbs [0x639fc006970ae9f,0xc0000055e7f00000,0x51c7f000000679d,0xf0012a24629c0000,0x8ac2bc00000cb07,0x16])
    | 27 => (limbs [0xcbf2bc000009827f,0xc00603540af00079,0x2b8bb000000731f,0xf000a81452bc0031,0x2161fc000009c47])
    | 28 => (limbs [0x25d9fc000001147f,0xc003b53a69f00000,0x958eaf000001d11f,0x70000030a1fc0039,0x78bf33c004a843ab,0xd65a])
    | 29 => (limbs [0x8a127c0048e3f8ad,0xc001eb330b700194,0x61a7f0000018f9f,0xb0019dad327c0000,0x2d21fc003ee620b])
    | 30 => (limbs [0xe9abc0000030a7f,0xc000009b27f0014a,0xb627f000002b49f,0xb000c70ae2ec0000,0x2889fc0027b2b8b])
    | 31 => (limbs [0xd37aec0000076a5f,0xc005b2ac6af000b1,0xa4def30011fcf5ad,0xf000002961fd5d28,0x1618adc000004927,0x13])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xb19fc005821d2af,0xc0000069c7f00000,0xd05a970000009b1f,0xf001aca1eadc001e,0xc02ba3c002ee2fca,0xa])
    | 1 => (limbs [0x163b5c8e0bb118f2,0xc00504950b7d2f03,0x6ea7f000f08282e,0xf0010755d2dc0000,0xc10227c006862fca,0x19])
    | 2 => (limbs [0x963aec00342118bb,0xc0037d3c6bb000fb,0x640cb7000b79032e,0xfd3cc1d63b4c0038,0x185dacc000009fe7,0xe])
    | 3 => (limbs [0x82ba7c005ad95aaf,0xc004a8238b600173,0xb818af000001959f,0xf0012390eabc0057,0x8cc9b5c000007465,0x9512])
    | 4 => (limbs [0x4d1fc00000c885f,0xc0065b2d69f00000,0x616aaf000002f79f,0xf000002861fc0055,0xa59fc003db2fca])
    | 5 => (limbs [0xb51fc000006107f,0xc002b03269f00000,0x8567fbc0c1d773a,0xf0000005a9fc0000,0x3381fc0061abb4a])
    | 6 => (limbs [0x816a5c006b2b90af,0xc00399326af000a2,0x93cb7bb544183b3,0xf000ae8e2af80051,0x4c8ca7c00000a747,0x6])
    | 7 => (limbs [0xca527c000006c87f,0xc0000013c7f00128,0x7294bb00123983ab,0x7000002189fc0037,0xb48aabc005b270cb,0x15])
    | 8 => (limbs [0x1c81fc0000014c7f,0xc00603af6af00000,0x3087f0000030f1f,0xf0016c9d5aec0000,0xfca535c0052805a8,0xca51])
    | 9 => (limbs [0x4a52f4003521d2b5,0xf4f2c7586d700084,0x7294bd000002639f,0xf0011241cadc0024,0x1fb9fc0057d2b8a])
    | 10 => (limbs [0x14dabc003c242abd,0xc0026f176bb000a8,0xb5dcab0013a563ad,0xf0000003e9fc003a,0xc0a527c0000048c7,0x19])
    | 11 => (limbs [0x32f1fc0000019c7f,0xc00582326af00000,0x63c6bd001a22932b,0xf000a0cac2f40020,0x80c9adc00000c0e7,0x10])
    | 12 => (limbs [0x98e2bc006972d09f,0xc002c73babd0016c,0x9454bd001a1b3b27,0xf000000711fc006b,0x1779fc000002187])
    | 13 => (limbs [0x45dabc000000687f,0xc0011c1d2bc0016b,0xa4c2bd000000c31f,0x70000012b9fc002b,0xe8a52f4003860aeb,0xa])
    | 14 => (limbs [0xfbaf4002b25609f,0xc00000870770007f,0xb887f0019c1f727,0xf000000a01fc0000,0x161fc000001fe7])
    | 15 => (limbs [0x4e9fc0040c514b7,0xc000008f87f00000,0xd0a7f0019c0f5a7,0xf000001e99fc0000,0x2a29fc000005287])
    | 16 => (limbs [0xc2baac000008867f,0xc005e0bb4af000ea,0xe70cb7001782d6ab,0xf0011f8c9adc0069,0x1441fc00000a8c6])
    | 17 => (limbs [0x681fc0065b40c9f,0xc006a8a58af00000,0xb24c9f000c1d81ae,0xf0000005a1fc0016,0xd90ea7c0065232c9,0x19])
    | 18 => (limbs [0xcf3a7ebdaba294ed,0xc0058225caf001a5,0xb0aebb000002941b,0xf0000007f1fc003a,0x489fc005105609])
    | 19 => (limbs [0x15827c00593514b7,0xc0000089c7f00103,0xad87f000000699f,0xf000000f41fc0000,0x78e8a7c00409540a,0x1a])
    | 20 => (limbs [0x5c335c000000b06f,0xc000005a47b784ed,0xc40cb7d3d4a18b3a,0xf000000ca9fc0047,0x1cc9fc000006ce7])
    | 21 => (limbs [0x9a3aec0000093c77,0xc0037d3c6bd000fb,0xe3f8af00152c42ab,0xf0014a074abc0048,0xa4e9aec000001827,0xf])
    | 22 => (limbs [0x5e127c00670bc08f,0xc00000a2a7f0017a,0x3127f0005289aad,0xf001609772bc0000,0x48b5af4000000887,0xa])
    | 23 => (limbs [0x1e9fc000000fc77,0xc00676864b700000,0x8af6af000002321f,0xa000000d19fc0068,0x7aed23de115c176f,0x1a])
    | 24 => (limbs [0xca42dc0069e5bcb3,0x4003ab118b30011f,0xb6faaf00164d0d2f,0xb000000000fc0057,0x1cba2dc0067a4deb,0xb])
    | 25 => (limbs [0x8f5abc0069eca49f,0xc0000028a7f00160,0x962cbb000003579f,0x7000002059fc004e,0x3611fc00120220b])
    | 26 => (limbs [0x8e9a7c000001ba7f,0xc00000cc07f00193,0xfb649f001441daa7,0xf0000023f1dc005b,0x4ac2bc002a03a6a,0x16])
    | 27 => (limbs [0x2021fc000001167f,0xc005289dcaf00000,0x26fabb000000269f,0x700176a56abc003c,0x1979fc00386118b])
    | 28 => (limbs [0xce9af4003ab58ebb,0xc00000b527f000f9,0x1d2b5000a81342b,0xf000003061fc0042,0x969fc002a01d2a])
    | 29 => (limbs [0xc5dbe4006708569f,0xc0057b270af7dc74,0x5732af001acabdab,0xf00193cf5a7c0050,0x81cfabc005fb3269,0x17])
    | 30 => (limbs [0x2a59fc000009ca7f,0xc005e05fabb00000,0xf95ab7000874cb27,0xd0010c95d2dc004b,0xc163a7c003ee3c6b,0x19])
    | 31 => (limbs [0xc74abc000007487f,0xc000000b67f000d5,0x80e2b7000001ce9f,0xd000002531fc004a,0xc02ba7c006763f8b,0xa])
    | _ => 0
  | 4, j =>
    match j with
    | 0 => (limbs [0xcae2ec000005c67f,0xc006629509f000ea,0x705a8f0000034f9f,0xf0000008a9fc0005,0x2c91fc000002567])
    | 1 => (limbs [0x9daa7c000001647f,0xc005055bcbb0019d,0x7567f000b78c9ae,0xb0000011f9f40000,0x2171fc002c7508b])
    | 2 => (limbs [0xa3fa5c0069e9c89f,0x4006b2cd09f00194,0xf294e70008fc382f,0xf00164c5aabebdc7,0x14c9fc005ad2d6a])
    | 3 => (limbs [0x3021fc000009627f,0xc000001dc7f00000,0x3447f000e655d2b,0xf000002f39fc0000,0xb8712bc005ce95a9,0xb])
    | 4 => (limbs [0x32da7c0040c1269f,0xc000001f67f001a3,0xd2d6b700197cc9a7,0xf000728a52f4004a,0x118b2ec000000da7,0x1a])
    | 5 => (limbs [0x401fc000002aa7f,0xc000001547f00000,0x43e7f0016b60b2b,0xf0012a251a7c0000,0x2769fc003b560e9])
    | 6 => (limbs [0xd63b6c0068891caf,0xc0000020e7fd3cc1,0xb647f001769e12b,0xf000001ea9fc0000,0x2b19fc002ba5609])
    | 7 => (limbs [0xe15a7c00547102af,0xc00000c0c7f00162,0x1d29f000b78b5ac,0x7000000649fc0067,0x815827c0049e2f4b,0x17])
    | 8 => (limbs [0xd89fc00676bf69f,0xc000008b67700000,0x6be7f0016b4462b,0xf001a7a6127c0000,0xb01fc005de61ca])
    | 9 => (limbs [0x635a7c005ec732af,0xf593ab2fceb0011b,0xa4deb3000001101f,0xb0019c0bf2bc0028,0x41c32dc004c5756b,0x14])
    | 10 => (limbs [0x8f1aec004a85dcb7,0xc000002fe7f000fb,0xe514b700198ad8ab,0xf000000ca1fc002e,0x5963bcc003bb76a9,0xd3cc])
    | 11 => (limbs [0xc16b34000003147f,0xc0000031c7f1d215,0xa667f001441ccab,0xf0009144625c0000,0xc79fc0000055a7])
    | 12 => (limbs [0x2361fc0000068e7f,0xc0000000a7f00000,0xc524bd00171137ae,0x9000000d31fc0040,0x79c72dc001fc176b,0x1a])
    | 13 => (limbs [0x15c1fc000008e87f,0xc005ad3268f00000,0x8818cf000002369f,0x30012a0e9adf4bd2,0xff9fef02c72d6f])
    | 14 => (limbs [0xa082bc0039943aaf,0xc003d3394bd00160,0x3818af000001801e,0x700173a0627c005d,0x6a62abc0047f1d2b,0x17])
    | 15 => (limbs [0x983a7c00582176ab,0xc000004747f00146,0xf8fab70000015c9f,0xf000000cc9f80047,0x199fc000000947])
    | 16 => (limbs [0xae727c000000227f,0xc00000bc47f001a7,0xb207f000003251f,0xb000002851fc0000,0xe79fc006526fab])
    | 17 => (limbs [0xf81fc005103f8bd,0xc00000a005f00000,0xb6fabb00197a62a7,0x70019a0e8a7c0057,0x3081fc004297dcb])
    | 18 => (limbs [0x769fc000000007f,0xc0000037e7f00000,0x21129f0000014b1f,0xf000001df1fc006b,0x349fc003b57329])
    | 19 => (limbs [0xe56a7c0000081c7f,0xc002913f8bd00182,0x798a9f000ed55d27,0xe000000b61fc004d,0x3dd5aec0016b0eeb,0x1a])
    | 20 => (limbs [0xc16a7c0059383ab7,0xc0042b3c6bd001a5,0x66c7f0013cdbeae,0xd0000034d9fc0000,0x1b1fc004ba574b])
    | 21 => (limbs [0xce9aec0065b2b89f,0xc0000005c7f0009b,0x5407f0019dad6a7,0xf001272102dc0000,0xe2f827c0057b3d6a,0x17])
    | 22 => (limbs [0xd99fc004200aea7,0xc000003707f00000,0x8d27f000001e59f,0xf0000010d9fc0000,0x3163b9c006978189,0xb910])
    | 23 => (limbs [0x1ac9fc005b296caf,0xc0000040e7f00000,0xb2c7f0000006f1f,0xf0009bd032ec0000,0xac3e2f40028d3d6a,0x7])
    | 24 => (limbs [0x5b7aec006b28feb7,0xc0000087877000df,0x62fceb001a7abdab,0xf0013a4f5addd5a0,0x6961abc005da2fca,0x17])
    | 25 => (limbs [0x9502bc000002887f,0xc002de398bb00136,0x5827f000ee0c9a7,0xf000001789fc0000,0xbb1fc0000035a7])
    | 26 => (limbs [0x8cc2ec0069e840b7,0xc000004b87f000c5,0xa62cbb0014a1032b,0xf000000e19fc003e,0x2209fc000004127])
    | 27 => (limbs [0xce9af40000011077,0x40000041c7f00169,0x2747f00078c2bab,0xf0012b58d2ec0000,0x1f19fc000006ae7])
    | 28 => (limbs [0x10f1fc003b51189f,0xc0069e950b700000,0x2307f0000026a9f,0xf0004e09aadc0000,0x7963adc000002ba7,0x1a])
    | 29 => (limbs [0xa97c00316016bb,0xc000001e87f00000,0xc07f000001209f,0xf00114163adc0000,0x501fc000008e47])
    | 30 => (limbs [0x74a7c00000bbc6f,0xc006039469f000d7,0x33d69f001a7b3127,0xf000002229fc004a,0x17a1fc006979dc9])
    | 31 => (limbs [0xc9c2dc000008a47f,0xc0000054a7f0011f,0x5c87f000002a51f,0xf000002ab9fc0000,0x18c9adc006a891ca,0xe])
    | _ => 0
  | 5, j =>
    match j with
    | 0 => (limbs [0x13f1fe56ca8946d7,0xc000000ac6f00000,0xc756bb00196cc9a7,0xf001a7a51a7c0040,0x9262f4000008407,0xf])
    | 1 => (limbs [0x151fe74b0758ef3,0xc000bb05a9b00000,0x7e4770016c9772b,0xf000002dc1fc0000,0x35f9fc0000002a7])
    | 2 => (limbs [0x9ae27c000008ee7f,0xc0047c28ab7000d7,0x2762bb000fb9c72e,0xb001238fe2f4005b,0x3319fc005ce58e9])
    | 3 => (limbs [0x32c17c005e0b22af,0xc00000bb27f00000,0x27b6af00123a15ab,0xf00196e8ba7c005b,0x761fc000008887])
    | 4 => (limbs [0x2bd9bc000000e877,0xc005fd58eb700000,0xe5bcbb000001239f,0x70013dde12bc002e,0x1551fc006be87ab])
    | 5 => (limbs [0x111fc00000cbe7f,0xc000007d27f00000,0x6cb69f001a5ca527,0xf001a7911a7c0067,0xacf5a7c00000b907,0x19])
    | 6 => (limbs [0x8c7af80000026a7f,0xc002de3f8b90016c,0x4cc7f000000081f,0xf00196d63adc0000,0x35b1fc005ce3a69])
    | 7 => (limbs [0x1019fc000002b27f,0xc0065b1189f00000,0x6b85f000000bb9f,0x70000016b9fc0000,0x3e1fc0045b15cb])
    | 8 => (limbs [0x14535c00682540af,0xc005ec3c6bd574ac,0xe7cc9f000002891f,0xf00196ed927c0069,0x611ec005ce1769])
    | 9 => (limbs [0xc5da7c000007ca7f,0xc001e313ebd00128,0xf05a9b000000469f,0xfd659dad933c0026,0x1d033ac00000b8c6,0xbc0b])
    | 10 => (limbs [0x1502bc0050576a9f,0xc0051054abd000ac,0x452af0014a102ab,0xb000002731fc005e,0x869fc0037d43ab])
    | 11 => (limbs [0x2babc000001d47f,0xc0031640cbb0014a,0xbd67f0013b937ae,0x3000c7163aec0000,0xed3c27c0026f118b,0x9])
    | 12 => (limbs [0x2a39fc005827dcaf,0xc000001de7f00000,0xfb269f001721032b,0xf0015ed032bc005b,0xacb42ec00000c627,0xe])
    | 13 => (limbs [0xf01fc006357849f,0xc006b9bc0af00000,0x6294bd0011d163ad,0xf000002eb9fc0029,0x82b1abc0000023c7,0x17])
    | 14 => (limbs [0x3499fc00200294bd,0xc000001b07f00000,0x1b87f001381e12e,0xf000003201fc0000,0x14fe2f400000d067,0x14])
    | 15 => (limbs [0xea5abc00528238ae,0xf4f5e058ef300180,0x96c7f000002371f,0xf000a81032bc0000,0x9dab6c0065b0ae8,0xbc0f])
    | 16 => (limbs [0x4872dc002c70a0bb,0xc006b2b04af00131,0xb6fabb0008185aab,0xe0018f05da7c0042,0xf0c9af40014a1a8b,0x7])
    | 17 => (limbs [0x95d27c000002707f,0xc0057b3a6af00194,0xd60e9f0015184629,0xf000001359fc0066,0xb4f4a7c0000096a7,0x19])
    | 18 => (limbs [0xb99fc0000028c7f,0xc001eb2d6b700000,0x7b47f00103137ae,0xf000000351fc0000,0xc8cc27c00697b649,0x1a])
    | 19 => (limbs [0x1ba1fc0047c294b7,0xc002b01929f00000,0xd607f000fb9e12e,0xb000000421fc0000,0xca942bc005f85fab,0x1a])
    | 20 => (limbs [0x21fc0028a4cab7,0xc006034debb00000,0xe606bbd3d4a215b3,0xf00157c74ab4003e,0x3079fc00000afe7])
    | 21 => (limbs [0xa972bc00316294bb,0xc0037d176bb001a7,0xb287f001239f72b,0x7000e48b42ec0000,0x8cb5af4000008be7,0x7])
    | 22 => (limbs [0xd83a7c000001ec7f,0xc0048e118af001a5,0x41a7f00102537ae,0xf0017828d2bc0000,0x9e12bc000007c07,0x16])
    | 23 => (limbs [0xd772bc000004447f,0xc00622bc09f000ea,0x33d6b7000001671f,0xf0019c0a2a7c0041,0x6b1fc0000008e7])
    | 24 => (limbs [0x2761fc0000069c7b,0xc00682626bb00000,0x570c9f000b1c40ae,0xf000000a51fc003b,0x629fc000008647])
    | 25 => (limbs [0x1829fc002de3f8bb,0xc00000d6e7f00000,0xd7c7f0000029d9f,0x70019d914a7c0000,0x45332ec0069e93eb,0xa])
    | 26 => (limbs [0xd7a2bc0000012c7f,0xc00000a3e6f0015e,0x15e7f000002c51f,0x7001acacd2bc0000,0x1181fc004ee8feb])
    | 27 => (limbs [0x201fc0000003c7f,0xc0034e192bb00000,0x9067f0000010c9f,0xf000002599fc0000,0xe09fc000009c07])
    | 28 => (limbs [0x963abc000004d47f,0xc00697c069f00160,0x627f0019482ba3,0xf000002931bc0000,0xbc64aec006972fca,0x9])
    | 29 => (limbs [0x88e2ec0058208aaf,0xc0000082c7f000c5,0xa167f0011b4b5ad,0xb000738bf2bc0000,0x2f89fc000006747])
    | 30 => (limbs [0xec12bc000003a87f,0xc0042f818b700180,0x51a7f00198a542d,0xf98b2b64739c0000,0xb50eb3c0000018c7,0xd3d6])
    | 31 => (limbs [0x3129fc0000080a5f,0xe0630758ef300000,0xd176af000a8137ab,0xb000000ed9fc0045,0x3c9fc0033e118b])
    | _ => 0
  | 6, j =>
    match j with
    | 0 => (limbs [0x4d9fc002de238ba,0xc00690732af00000,0x23c6bd0019c256a7,0xf001ae32da7c003c,0x695d2bc00399238a,0x17])
    | 1 => (limbs [0x48e2b8000007c87f,0xc003073309f000e6,0xa127f000001161f,0xfced76983b3c0000,0x431fc0060391ca])
    | 2 => (limbs [0x651b5c0065b3d697,0xc00000c327fd3d2b,0x11877000003231f,0xf0000002a9fc0000,0x644629c00000c6a7,0xe])
    | 3 => (limbs [0x1daa7c006972389e,0xc00518818af00178,0x2c87f000000849e,0xf000f09c32dc0000,0x13c17c00603b9c9])
    | 4 => (limbs [0xc74abc000006cc7f,0xc002de574bb0015e,0x2a58af00186f0ba7,0xf000001a51fc0066,0x851fc00000a586])
    | 5 => (limbs [0xe9fc0056c232af,0xc000002847f00000,0x32b8bb000000229f,0x70000003b1fc0030,0x12297c004c590eb])
    | 6 => (limbs [0x4e9af40039913eaf,0xc00000b507f00098,0x7ba7f000e18542d,0xf0009bca52e40000,0x2a31fc005ce31c9])
    | 7 => (limbs [0x4b5a7c0000056a7f,0x400000a846f000ed,0x7dc7f000e38eeaf,0xf000a814529c0000,0x8cc9a7c000007027,0x8])
    | 8 => (limbs [0xdd9fc00000d0e7f,0xc000001b47f00000,0x743a9f000002fb9f,0xfcecc1d63b6c0069,0xb55827c000009d67,0x12])
    | 9 => (limbs [0xb1fc000007a07f,0xc000001047f00000,0x6ee7f0016b583ab,0xf001782472bc0000,0xd474a7f4f662a50c,0xe])
    | 10 => (limbs [0xca52ec001fc238bd,0xc004093c6bd000dc,0x5387f000003591f,0xb0000015e1fc0000,0x684629c0037d60eb,0x17])
    | 11 => (limbs [0x5bf2bc000002586f,0xc005b2514b7000e6,0x827f000003331f,0xd000bb85aabc0000,0x799fc00229294b])
    | 12 => (limbs [0x689fc002b02b89f,0xc004a840cb700000,0x71189f000ed416a7,0xf000001951ec0069,0x25f1fc005285daa])
    | 13 => (limbs [0x563aec00261200bd,0xc0000061c7f000df,0x73f8bd001a0d7727,0xe0000021e9fc002c,0x2016a5c002a0238a,0xb])
    | 14 => (limbs [0x712bc003ee52cbd,0xc00000d787f00103,0xe5bcb700196dc9a7,0xf001a79ccabc0069,0x1021fc0000092a7])
    | 15 => (limbs [0x163bac0000022c7f,0xc0069e8749fbc103,0xa294bd000a2937ad,0xf000c59772ec0028,0xe2102dc000000907,0x17])
    | 16 => (limbs [0xce9af4000009bc7f,0xc00461574b7000f4,0xe5bcbb000001491f,0xbbc173a0633c004e,0x6a15abc003ab326b,0x17])
    | 17 => (limbs [0x28b9fc000001467f,0xc0000071c7f00000,0x91d2af0000017d9f,0xf000e64bf2bc0039,0x2aa1fc0000034a7])
    | 18 => (limbs [0x1c41fc00000d1a7f,0xc0000054e7f00000,0x2732af0000001f1f,0xf000001ef1fc003c,0xac872dc0055f1d2a,0x5])
    | 19 => (limbs [0xd0eabc0000054a7d,0xc003162b4bb0015e,0x84eb7000003091f,0xf000ac10327c005e,0xb89fc005e0584a])
    | 20 => (limbs [0x799f4003b511897,0xc004da9ae9f00000,0x342abd000002ff9f,0xf000002659fc0059,0x396f2ac000003747,0x12])
    | 21 => (limbs [0xe62f400662348be,0xc00528176af0007f,0xe732af001182062d,0xf000ed45127c003e,0x12f1fc0000080e7])
    | 22 => (limbs [0xd79fc002f82fcaf,0xc003d7394bb00000,0x747f001461032b,0xf000000511fc0000,0x3183b3c00000b3a7,0xa210])
    | 23 => (limbs [0xd63aec0042005ab7,0x4006552a69f000c1,0x7be7f0019d9422f,0xb00128d6f27c0000,0x86062bc0026f0aeb,0x14])
    | 24 => (limbs [0xc40aec000002da5f,0xc006979249f000d1,0x7d07f0014a2882b,0xf000003601fc0000,0x16102dc005dab26a,0x13])
    | 25 => (limbs [0x8b5abc0048e05aaf,0xc00000d487f00176,0xb294f5000a8137ae,0x50019898b2ef4f1e,0x88cb27c001fc118b,0x19])
    | 26 => (limbs [0x9d5aec0069e394b7,0xc00000c967f000f0,0x2fcaf000002971f,0xf00170ad6abc0060,0x8872a7c002c75609,0x19])
    | 27 => (limbs [0x8e9abc000008287f,0xef04c558ef300160,0xa446bd000001899f,0x70019a8f1af4002b,0x1537aec004ad840b,0x13])
    | 28 => (limbs [0x183adc00000a4c7f,0xc000002067f00108,0x86fabb000a802bab,0xb00183d0d2f40068,0x15d27f4f42b62cd,0x19])
    | 29 => (limbs [0x6e727c001a90ae9f,0xc002c22fcaf0017c,0x507f0011fcae2d,0xb001ab33127c0000,0xad5d2ec0026f1d2b,0xe])
    | 30 => (limbs [0x8c9a7c00000b7c7f,0xf4f66258ed7001ac,0xa2fcb7000001a21f,0xf0000000617c0028,0x2ff1fc00000ba87])
    | 31 => (limbs [0xd6f36c0049f756bb,0xc00528818af95b28,0x53d6b7000000ad1f,0xf001608a52bc004c,0xd563a7c000001867,0xe])
    | _ => 0
  | 7, j =>
    match j with
    | 0 => (limbs [0xe11fc00000a007f,0xc000009927f00000,0x5326b7000001759f,0x3d3d2b583b5c0048,0xb10aaf662ac72b8f,0x17])
    | 1 => (limbs [0xdb9fc000005b27f,0xc003160aeab00000,0xf2fcb7d3d2b50eb5,0xf0000025c1fc0037,0x681d2bc000002827,0x17])
    | 2 => (limbs [0x721fc004a343a9f,0xc0000009e7f00000,0x66fcb7000df416ae,0xf0014a215abc0038,0xc98f2ec005da17ea,0x1a])
    | 3 => (limbs [0x6a9fc002a0118a7,0xc0000033e7f00000,0x28a9f000002939f,0xf000a10e9aec0065,0x13b1bc00652af68])
    | 4 => (limbs [0x3501fc006b2ce09f,0xc0042b514b700000,0xd3a2af0012b4cc2d,0xf000df4b3aec005a,0xeebb2bc000001a87,0x15])
    | 5 => (limbs [0xa772bc004a81d2b5,0xef05ce784db00160,0x33d6bb000bb9502b,0xf001608ab2bc0037,0x39fc005b2818a])
    | 6 => (limbs [0xca52ec000005e47f,0xc00000aee7f0009b,0xab07f000001d91f,0xf000ed5c32dc0000,0xe41fc000002a07])
    | 7 => (limbs [0xddaa7c0065ba209f,0xc000007987f0010a,0x360abb0019ae0627,0xf00128cfe27c0060,0x8d9fc000002a47])
    | 8 => (limbs [0xd63a5f5969ebc0cf,0xc000001767f00196,0x2fc9f000bb8c4ab,0xf001a7a942bc002b,0x9e12ec006b2a30a,0x16])
    | 9 => (limbs [0xf3827c00000d387f,0xc003161d2bb001aa,0x858ee70000032a97,0xe000002fb1ff4f52,0x96bdabc001932e8b,0x17])
    | 10 => (limbs [0x559fc0057b8feaf,0xc000007867f00000,0xd05aaf000002979b,0xf000000651fc005a,0x1da227c003c25609,0xd])
    | 11 => (limbs [0x1491f4006971769f,0x4004ad85eb700000,0x1c27f00160874ab,0x7001a0a8fabc0000,0x2819fc002c805ab])
    | 12 => (limbs [0x1501bc0057227eaf,0xc0000040c7f00000,0xc294f5000eecae2e,0xf000000fa9fe3f9f,0x1809fc0039960ea])
    | 13 => (limbs [0xa52a7c00697a509f,0xdd5b7f2fcf30019d,0x9118f400196c5da6,0xf0000013f1f48e0e,0x17a9fc0058240ca])
    | 14 => (limbs [0x98b2ec000003bc7f,0xc003ab238bb001a7,0x862cbb000002719f,0x700194a0627c0068,0x8d83a7c004c55bcb,0x12])
    | 15 => (limbs [0x3409fd5d26f294f9,0x4003d3574bd00000,0x9247f00180cfe2f,0xf000001411fc0000,0xc04625ed6a1d326c,0x18])
    | 16 => (limbs [0x1379fc004d795a9f,0xc000008e07f00000,0xa666f001080462d,0xf000001179fc0000,0xda9fc00000a027])
    | 17 => (limbs [0x5e12dc004c43d6b7,0xc006b9cec9f00115,0x4547d000002cf9b,0xf000000b09fc0000,0x329fc005722b8a])
    | 18 => (limbs [0x2561fe62bee3a6f9,0x4000002bc7f00000,0x52949fcec87416b7,0xf0014a08e2bc003b,0x1d59ec000001727])
    | 19 => (limbs [0x90333c003f570cb7,0xc00000c227fce16c,0x4307f000df4ae2e,0xf0000020697c0000,0x38c5a7c00000c5e7,0x17])
    | 20 => (limbs [0x99fc000004f47f,0xc00000b3c7f00000,0x41e7f0000025d1f,0xb00198ac12bc0000,0x479fc006625bcb])
    | 21 => (limbs [0x1559fc000bf16caf,0xc000001907f00000,0x4f27f000002069f,0xf000002971bc0000,0xa15a2dc00000cc27,0x12])
    | 22 => (limbs [0x28c9ff5969e874d7,0xc0000065a7f00000,0x5907f0015ed772b,0x70007f08e2f00000,0xac12adc0069e8feb,0x10])
    | 23 => (limbs [0xc8e2d9be9eb294f9,0xf4f697a50cf0011f,0x4f87f001949e127,0x7000002b51fc0000,0x941fc0038e2d6b])
    | 24 => (limbs [0x2c9fc000004ee7f,0xc001a4304af00000,0x6626bb000001439f,0xb0014a256abc0067,0xe09ba7c0034210ab,0x4])
    | 25 => (limbs [0xc61fc002de294bb,0xc005e022aaf00000,0x9047f0000001e1f,0xf0016b4c42bc0000,0x5cf5a7f591932fcc,0x1a])
    | 26 => (limbs [0x8ae27c00000c987f,0xc000001987f00193,0xa83eaf001a216f2e,0xf0019cd06a7c005d,0xa49fc00000aaa7])
    | 27 => (limbs [0x983adc00000cbc5f,0xc000001507f000e1,0xb118bb000001151f,0xb001080482dc003a,0x1c11fc005f8784b])
    | 28 => (limbs [0xaf02bc000006807f,0xc0069e332be001ac,0x2987f000003359f,0xd001a5c2ba3c0000,0x74f1af4006763c6b,0x16])
    | 29 => (limbs [0x2c61fc006765609f,0xf2dac72d6d700000,0x55bcbb00180ed6ab,0x3000000db1fc004c,0x24e9fc0047f6fab])
    | 30 => (limbs [0x50ea7c0042b540af,0xc000003de7f000ed,0xa427f001ac2942b,0xf000001ed9fc0000,0x1261fc005b241aa])
    | 31 => (limbs [0xa39fc000000f07f,0xc0067005a9f00000,0xc724bb000a28ae2d,0xf001a21132f40040,0x7b2da7c000009e27,0x1a])
    | _ => 0
  | 8, j =>
    match j with
    | 0 => (limbs [0x2f51fc002de1d2bb,0xc00676b5aaf00000,0xde7f0011745daa,0xb000000659fc0000,0xab9fc003ee776b])
    | 1 => (limbs [0x8c9abc005933c6bd,0xc000008f87700176,0xf732af000ac08e27,0xf000f5d63aec0039,0xa163abc000004147,0x14])
    | 2 => (limbs [0x2a1bc005ad1daaf,0xc4605705ac700000,0xaba7f000000c81f,0xf0016c9ccabc0000,0xeca533c004ee732a,0xca55])
    | 3 => (limbs [0x801fc0066b40c9f,0xc000003b07f00000,0x9647f0013b9502b,0x70011fca2adc0000,0x6ae727c00593878b,0x17])
    | 4 => (limbs [0x27227c004a38569f,0xc0057b0aeaf00144,0x232c9f000001b29f,0x7000002c49fc006b,0x6e17a7c004312d6b,0x19])
    | 5 => (limbs [0x1061fc006702d69f,0xc000004e47700000,0x6c47f000001b81f,0xf000fc95d2dc0000,0xec4629c000000327,0x15])
    | 6 => (limbs [0x163adc748bb118f1,0xc0065040c9f0014a,0x2f67f0014402aa7,0xf000000669bc0000,0xc2f027c000003107,0x19])
    | 7 => (limbs [0x2751fc006623269f,0xc004a8326b700000,0x760e9f0014a1f72b,0x70000005d1fc005a,0x2b41ff4f21d3d6d])
    | 8 => (limbs [0x10b9fc000008ea7f,0xc003071129f00000,0xc2d6f50017a6f027,0xe000002ed1be569f,0x9983a7c0018e294b,0x16])
    | 9 => (limbs [0xa53b4001d60aebb,0xc000008787f574a8,0x4b27f0019c151a7,0xf0016eec12bc0000,0x58b2ec000000b87,0x1b])
    | 10 => (limbs [0x8e9af40035e6a4b7,0xc0069e79ab70012e,0x82b8af000003539f,0x70012a0a52dc0052,0xfdf72dc0047f8f2b,0x11])
    | 11 => (limbs [0xc16a6c0059376a9f,0xc00662540af000ea,0x4b5aaf00160904ab,0xf000000f99fc0061,0x163fadc0000058c7,0x13])
    | 12 => (limbs [0x10339c0014a200bd,0xc000006ba7fbc108,0xd0aebb000000581f,0xf00176874ab40037,0x44a52f40039914aa,0xa])
    | 13 => (limbs [0xc2baf4006179dc9f,0xc002a52f4bd00078,0xe1d2b9000001e89f,0xf000b78e9aec002d,0x78bf2dc00000d5a7,0x12])
    | 14 => (limbs [0x963b5c005f8818af,0xc006441b89fd65a7,0x2b26af001a9a472b,0xb000df48e2ec005b,0xe942bc002de58eb,0x18])
    | 15 => (limbs [0xeb1fc0059391caf,0xc0000037c7f00000,0xa6b7000ed44fa7,0xb001acb1427c0045,0xb50eabc00307044b,0x16])
    | 16 => (limbs [0x902dc000007c47f,0xc000006b67b0012a,0x7e7f00164e542d,0xf000000e51fc0000,0x2881fc00688b5aa])
    | 17 => (limbs [0x749f400000bb47f,0xf4f5283d6e700000,0x740caf00081877a7,0xf0009bd34aec002a,0x31697c0065295a9])
    | 18 => (limbs [0xcae2ec0065b3309f,0xc0000078e7f000d1,0xa507f000e7cbf2b,0xf000c38c9a7c0000,0xc15d27c000003a27,0x19])
    | 19 => (limbs [0x7797c000000767f,0xc002de5acbb00000,0x9607f0019c04625,0xfcecfb8e9be40000,0x1a9fc000009447])
    | 20 => (limbs [0xa102dc000004d27f,0xc00684cc49f001ac,0xc267f0010ad6f2e,0xf0000027e9fc0000,0x121fc000000727])
    | 21 => (limbs [0x4e1fef0593840e7,0xc00505406bd00000,0xf574af001769082b,0x70017810aaf40051,0x35d1fc003521d2b])
    | 22 => (limbs [0x1c31fc005ce11897,0xc000008987f00000,0x7540af00123816a3,0xf00135d5d27c002a,0x1a29fc000003b87])
    | 23 => (limbs [0x8c6abc000004227f,0xc0038605ab700176,0x3047f0000021a1f,0xb000000389dc0000,0x41f327c003ab40ca,0x14])
    | 24 => (limbs [0xcf4b5c005e03c6bd,0xc004da4debbd3c7a,0x831ebe001acb3b27,0xd000002409fc005f,0xcb9fc002063f8b])
    | 25 => (limbs [0x4bf27c000009ce7f,0xc0000071a7f000ed,0xe4229f000000f49f,0xf000001191fc005c,0x1131f4005ce8569])
    | 26 => (limbs [0x5ccabc0000088e7f,0xc003072f49f000ed,0x82fc9f000002149f,0xf00136251a7c0065,0x22062bc000000345,0x17])
    | 27 => (limbs [0xd8b2ec004b33d6b7,0xc00682864b700164,0x514b7000002709f,0xf000002049fc005e,0x81e12ec000007fa7,0x17])
    | 28 => (limbs [0x3011ff595b2326cf,0xc001fc3e8bd00000,0x558e9f0000000d9f,0xf0019c262a7c0065,0x26e1fc005631c4a])
    | 29 => (limbs [0x2da9fc000004c47f,0xc004c458eb700000,0x1487f0000002f9f,0xf0000033a9fc0000,0xce1fc00000a727])
    | 30 => (limbs [0x17c1fc0000029a7f,0xc0000001e7f00000,0xa0aeb700180d8b2e,0xf000000b91fc0028,0x2b81fc000003dc7])
    | 31 => (limbs [0xc9b5c0000016c6f,0xc001e3326bdcc52a,0xc05ad3000e18ae2e,0xf000000009fc5d88,0xb953abc00000d667,0xb])
    | _ => 0
  | 9, j =>
    match j with
    | 0 => (limbs [0x81da7f4f5da60ecf,0xc00000d2a7f00173,0xd118bb0017aeed2b,0xb60eb1cb5bcc0037,0xa0a52bc00404756b,0x14])
    | 1 => (limbs [0x44627c005b239caf,0xc0040c10aaf00091,0xd1e7f00101d5827,0xf000002b59fc0000,0xd88ca7c005b2b5aa,0x19])
    | 2 => (limbs [0x96f2ec000001707f,0xc000006e67f00136,0xa638af000001a41f,0xf00173a062bc005d,0x48c9a7c005d9a50a,0x19])
    | 3 => (limbs [0x18d9ec00000a1a7f,0xc0000005e7f00000,0x2732af000000399b,0xf001940a527c0066,0x35a9fc006b254ea])
    | 4 => (limbs [0xdd1a7c00000b4e7f,0xc0040c756ab000ea,0xaa20af0011fca52d,0xf000003239fc005d,0x899fc000001c07])
    | 5 => (limbs [0x83e2bc0000044c7f,0xc000006d07f00151,0x2756af00160a062b,0xf0000004c1fc006b,0x90a52f4000000d67,0x8])
    | 6 => (limbs [0xfe9fc00000b267f,0xc003b57328f00000,0x858ebb00164d502b,0xf1d22ec16b64005f,0x78382ec00000aca7,0xb])
    | 7 => (limbs [0x14b9fc000009b67f,0xc000006fa7f00000,0x92b8af0016089fab,0xb001315c32dc0039,0x23c9fc0026f1a2b])
    | 8 => (limbs [0xb1ea7c000007f07f,0xc0000024e7f0019d,0x3487f000002779f,0xf000002691fc0000,0x38bf2bc000001d07,0x12])
    | 9 => (limbs [0x1c79fc004ee8c0b7,0xc0026f238ba00000,0x23f8bd001a7a1a2d,0xb000002e69fc003c,0xc95827c003c26d2b,0x16])
    | 10 => (limbs [0x29e1fc000003b47f,0xc005e0638ab00000,0x2546af00074cb3ae,0xf000ddca2aec005b,0x18d1ec00000cfe7])
    | 11 => (limbs [0xd83aee62cad5bcf3,0xc003f8514b7000ea,0x691caf00116c5dac,0xf756e8cbf36c0067,0x1619fc0069ebb4a])
    | 12 => (limbs [0x2ef9fc006b295097,0xc000000707f00000,0x4c27f0016cac4ab,0x7000002031fc0000,0x5cbf23c0039970cb,0x1a])
    | 13 => (limbs [0xb2fa7c00652a209f,0xc000009a27f0019d,0x4aa7f0000021f9f,0x7000003561fc0000,0x35d9fc004ad1b8b])
    | 14 => (limbs [0xbf27c00000cf07f,0xc005b24debb00194,0x95a7f000003491f,0xb000002169fc0000,0xca542dc006701769,0x1a])
    | 15 => (limbs [0x8e2baf05ce40ccf,0xc002c72b0bb0015b,0x572c9f0012a1e12d,0xf000002399fc003b,0x685daac0000058e7,0x17])
    | 16 => (limbs [0x11b1fc006aca50af,0xd5d2b0540cf00000,0x1a7f0000008f9f,0xf001082062dc0000,0x2631fc006588189])
    | 17 => (limbs [0xbf27c0000097a7f,0xc0069e514b70019c,0xe3f8f9000000d71f,0xb0000011e9fe56ad,0x38b5abc000004de7,0x12])
    | 18 => (limbs [0x20f1fc0069e3d6b7,0x4003ab05abb00000,0xa58ebb00074ca52f,0xf0000001b9fc005d,0x4ec12bc004f79dca,0x16])
    | 19 => (limbs [0xd3f2f400000b1a7f,0xc0047f1d2b5000b1,0x4176af000df42baa,0xf00198ac5a7c0055,0xde1fc000003f87])
    | 20 => (limbs [0x872dc005b2aacaf,0xc0000056e7f0011d,0x7da7f000b1cae2e,0xb0000018a1fc0000,0x2051fc003162b8b])
    | 21 => (limbs [0x2d29ff5969e95ad7,0xc003b53c09f00000,0x47dcaf001ab18dae,0xf000000a99fc005f,0xb963bcc00670b269,0x98af])
    | 22 => (limbs [0xb39fc8e08c05ad6,0xc005e0726bb00000,0xa2b8af000000be1f,0xf0018c03e27c005d,0x1661ec000003fc7])
    | 23 => (limbs [0x74af5d5aee2fceb,0xc000009567f0007f,0xf326b7000000391f,0xf000000ba9fc0047,0x5913aec0065258e9,0xc])
    | 24 => (limbs [0xcf5b5c000000f67f,0xc003991d2add3d0a,0x25bcbb0014ba62ab,0xd000000b49fc003c,0x316f2ec006903c6b,0x17])
    | 25 => (limbs [0x12a1fc003ee4debb,0xc00593756ab00000,0x4507d784ed5ccb3,0xd0017f6942bc0000,0x3069fc0040c3f8b])
    | 26 => (limbs [0x911fc005ec84eb7,0xc000003a47f00000,0xe45f000874c9a7,0xf00176a74abc0000,0xc9152f4002a019aa,0x1a])
    | 27 => (limbs [0x139fc006520ae9f,0xc002a03d6af00000,0xf60eb7001ab10ea7,0xf000eadccaac0047,0xf8b5af40031c2fca,0x9])
    | 28 => (limbs [0x1f32bc0000060c7f,0xc00000d447f0017d,0x5dc9f001948ae27,0x9000e2163abc0067,0xa0a42dc0037d3c6b,0x12])
    | 29 => (limbs [0xfd2dc006888feb7,0xc00528574af0012a,0x7de7f0000005e1f,0x700196c5da7c0000,0x2061fc004a8330b])
    | 30 => (limbs [0x8f1af74f4ad62cf3,0xc004da9469f000e1,0xa6e7f000002c41f,0xf0000034b1fc0000,0xa4bf2bc002a050aa,0x8])
    | 31 => (limbs [0x4b9fc006ac8569f,0xc001fc294bd00000,0x2238af0000035e9f,0xf0000023d1fc0058,0x439fc000003a07])
    | _ => 0
  | 10, j =>
    match j with
    | 0 => (limbs [0xd90aec006704529f,0xc0035e1b2bb00180,0x6647f0000011c1f,0xf0000033817c0000,0x1a91fc005a15dca])
    | 1 => (limbs [0xeb1ec006521769f,0xc006b24debb00000,0x6547f0012a251ad,0xd0000002b9fc0000,0x25daa7c005933f8b,0x10])
    | 2 => (limbs [0x2bdabc0014a26e9f,0xc000009527700182,0xf60abb0019c08e27,0xf001316542dc0060,0xb901af40000033a7,0x13])
    | 3 => (limbs [0x82babc0053c052af,0xc00000b167f00160,0x83a6bb0019c183a7,0xb000fc9e12dc002f,0xcaed2bc003163d6b,0x1a])
    | 4 => (limbs [0x14525c0047f176b3,0xc0000067e7f000ac,0x3a50af0000008e1f,0xf000000119fc0059,0x1cc9b3c00000b307,0xbb4c])
    | 5 => (limbs [0x2979fc001eb04ab7,0xc000004727f00000,0xb649f0000000c1f,0x700064c0e2f8005f,0x8e9fc00193220b])
    | 6 => (limbs [0x82ba9ef0593784eb,0x4004c5522b7000e1,0xd574bb0010acfe2f,0xf00198a932bc0037,0x2d1fc000000d07])
    | 7 => (limbs [0x1502bc00547118a7,0xc001fc0aebd00103,0x51a8be000002de9f,0xf000000219fc001c,0xb4ba2dc002b23269,0x12])
    | 8 => (limbs [0xe69fc006673a69f,0x4000008667f00000,0x3c67d0007f0f5af,0xf000000d81fc0000,0x94c9af4000000fe7,0xa])
    | 9 => (limbs [0x2c71fc006838189f,0xc00000cb65f00000,0x758ef30008d0f6ad,0xd0017813daef4f30,0x2ab1fc005a7574b])
    | 10 => (limbs [0x82bbb95d14a1d2fc,0xc000005647fb265f,0x980a9f0000026b97,0x7000000da1fc0040,0x2b09fc0047f6fab])
    | 11 => (limbs [0x2661fc00000bcc7f,0xc00510840b700000,0x5408f001a0937ae,0x7000003139fc002b,0x74cc27c0000083a7,0x8])
    | 12 => (limbs [0x10417c0000031a7f,0xc006702389e00000,0xb867f000000809f,0xf7dcf08f1be40000,0x2741fc003a32fc9])
    | 13 => (limbs [0xae2dc0043a2fcaf,0xc0064f2949f0012a,0x1d2ad000002c11f,0xa000001d89fc002a,0x34e9af48e0bb05ad,0x8])
    | 14 => (limbs [0x2de1fc004202fcb7,0xc006707c29f00000,0x6ae6f00199d7727,0x7000000cd9fc0000,0x6963abc00296514b,0x17])
    | 15 => (limbs [0x2b11fc00450598bb,0xc000003747b00000,0x74a7f001a5ed92b,0xf000f9963aec0000,0x4cae2ec00550784a,0xe])
    | 16 => (limbs [0x6b9fc000004a47f,0xc000007247b00000,0x14e7fbc1080e9bc,0xf0019da102dc0000,0xd8e8a7c000002b07,0x19])
    | 17 => (limbs [0x68c2bc0000095c7f,0x4000002627b001ae,0xbf87f0007f02bab,0xf001a790ea7c0000,0x28d1fc000003227])
    | 18 => (limbs [0x2e09fc000000c87f,0xc0069e82eb700000,0x9687f001a7a36ad,0xb00105d63adc0000,0x9c9327c004ad4deb,0x4])
    | 19 => (limbs [0x6102dc0069e756bb,0xc0069e874b7001a7,0x2af6af001019daa7,0x70000008d1fc0065,0xe0ae2df5969e3d6d,0x11])
    | 20 => (limbs [0x471fc006b6af6af,0xc0030e5dcbb00000,0xd91caf0000003d1f,0xf000001479fc004a,0x8aed2bc006beb9c9,0x19])
    | 21 => (limbs [0x749fc00420176b7,0xc000006fe7700000,0xa294f50000017c9f,0xf000b788e2ee3fab,0xdd032ec005ceb269,0xd])
    | 22 => (limbs [0xb5a7f4f3073d6d7,0xc0057b176ab00196,0x1207700164cc72b,0xf000002529fc0000,0x2dc9fc000003587])
    | 23 => (limbs [0x16a78003165dabb,0xc0028a40cb700047,0xa407f001a22c12b,0xf0019489fa7c0000,0xfd0eadc000004c87,0x11])
    | 24 => (limbs [0x214adc0069e5609f,0xc000009e67f00178,0xc294f9000002329f,0xb23815c16b38e995,0x2d59fc003c261cb])
    | 25 => (limbs [0xa14adc004ee950b7,0xc0066843a9f0016c,0x56c7f000003541f,0x70000016d9fc0000,0x1256adc00591950b,0x13])
    | 26 => (limbs [0xb31fc006765869f,0xc000001a47f00000,0x92fcaf00180e542d,0xb000002831fc0058,0x7a97abc0052862ca,0x1a])
    | 27 => 0x2de7f
    | _ => 0
  | _, _ => 0
private def states6 (i : Nat) : Nat :=
  (states6Blocks (i / 256) (i / 8 % 32) >>> (42 * (i % 8))) &&& 0x3ffffffffff
private def jumps6Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xd8080000014,0x404641b2])
    | 1 => (limbs [0x60b58000000024,0x50098000])
    | 2 => (limbs [0x80140018008193,0xfe8180004])
    | 3 => (limbs [0x413d87fc06c00c,0x13e8210004])
    | 4 => (limbs [0xe1428070028000,0x60000028])
    | 5 => (limbs [0x2026812829d,0xb0058024])
    | 6 => (limbs [0x2c0000008014000,0x80030000])
    | 7 => (limbs [0x3e000014000c010,0x5000000c])
    | 8 => (limbs [0x1a0050190000006,0x20000004])
    | 9 => (limbs [0x1415a800000c000,0x30018004])
    | 10 => (limbs [0x4000000000000c,0x50586])
    | 11 => (limbs [0x140000018028000,0xf0000004])
    | 12 => (limbs [0x217380080082c7,0x26004000c])
    | 13 => (limbs [0x60260058040004,0x18606])
    | 14 => (limbs [0x20020c3c000000,0x90050038])
    | 15 => (limbs [0x40080ce401402e,0xb0d1c000])
    | 16 => (limbs [0x2e006006000c000,0x1500f0000])
    | 17 => (limbs [0x200002a0006,0x300010010])
    | 18 => (limbs [0x3200000380e8002,0x1400086ba])
    | 19 => (limbs [0x521d78e7c72e0d6,0x1d9800002c])
    | 20 => (limbs [0x40000008000002,0x30010004])
    | 21 => (limbs [0x20010030078409,0x330018058])
    | 22 => (limbs [0x1401e0050008014,0x40000004])
    | 23 => (limbs [0x1a00012bc00c49f,0x50168000])
    | 24 => (limbs [0xe2ac94749b209a,0x30060ab6])
    | 25 => (limbs [0x80001994cc2657,0x110008000])
    | 26 => (limbs [0x697017002004c090,0x31ae413c])
    | 27 => (limbs [0x1401c0008038002,0xc0000000])
    | 28 => (limbs [0x1000a0000000006,0x44001000c])
    | 29 => (limbs [0x1200000280e0000,0x360050000])
    | 30 => (limbs [0x4601301f802c6d3,0x40000010])
    | 31 => (limbs [0x5a05d1c4406470d,0x10000018])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x880000348e36008,0x150000004])
    | 1 => (limbs [0x11ec4f06000,0x18004005c])
    | 2 => (limbs [0x42005017005000e,0x28f6e])
    | 3 => (limbs [0x5a003003804c7e9,0x4008000058])
    | 4 => (limbs [0x402e00a806083f,0x800b8004])
    | 5 => (limbs [0x2a00c00a8018028,0x4318020100])
    | 6 => (limbs [0x2e00400080e8000,0x10008000])
    | 7 => (limbs [0xa002004004c022,0x45aa2b4000])
    | 8 => (limbs [0x180180098018052,0x3801b805c])
    | 9 => (limbs [0x46e80a80248cb,0x5237c0c0])
    | 10 => (limbs [0xc002013809c00c,0x24940ec])
    | 11 => (limbs [0x124b080180000a4,0x730028030])
    | 12 => (limbs [0x969029259c080020,0x8038])
    | 13 => (limbs [0x6c00a00d0028000,0x4d5801005c])
    | 14 => (limbs [0xca00200f0014004,0x100138018])
    | 15 => (limbs [0x26000010843c03c,0x326cc0dc])
    | 16 => (limbs [0x26e40000de,0x490088000])
    | 17 => (limbs [0x2a0000010064000,0x130020080])
    | 18 => (limbs [0xa2d00000780349d7,0xe01200d0])
    | 19 => (limbs [0xa4f0010008088a3b,0x10100050])
    | 20 => (limbs [0x300012a4404c002,0xd00e8000])
    | 21 => (limbs [0xa024004001c000,0xd0400048])
    | 22 => (limbs [0x5400100000ac02c,0x1001012c])
    | 23 => (limbs [0x2a54e8018008008,0x30000008])
    | 24 => (limbs [0x6c55d807956200e,0x280000148])
    | 25 => (limbs [0x1e00700e958a000,0x56d8190000])
    | 26 => (limbs [0xb290002ba4090000,0xc0000118])
    | 27 => (limbs [0x1a01d00d000c000,0x1005801c])
    | 28 => (limbs [0x320010070008000,0x2600a0054])
    | 29 => (limbs [0x1440000030044000,0x2a2ce4000])
    | 30 => (limbs [0x10e00e0008034000,0x12e3c030])
    | 31 => (limbs [0x400250128000002,0x70068008])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xc400403c0118bc7,0x100000000])
    | 1 => (limbs [0xc836388328000bd9,0x6518000054])
    | 2 => (limbs [0x240160000014ca7,0x500082f8])
    | 3 => (limbs [0x4665f80780a0000,0x60000488])
    | 4 => (limbs [0x14813e0050014038,0x10000000])
    | 5 => (limbs [0x8022032199a016,0x240368070])
    | 6 => (limbs [0x40020240000030,0x684b3ac0a4])
    | 7 => (limbs [0x1c01e012005c0f0,0x89000802c])
    | 8 => (limbs [0x7269c8038020020,0x69f8030044])
    | 9 => (limbs [0xe1900737dc018d83,0x230028014])
    | 10 => (limbs [0x9c06538ec0f4012,0x30000010])
    | 11 => (limbs [0x3875481f8128008,0x70008004])
    | 12 => (limbs [0x1400e019007c002,0x1c0010040])
    | 13 => (limbs [0x7000000804c,0x6d00e0184])
    | 14 => (limbs [0xf1f03200180b0102,0x7a681f0044])
    | 15 => (limbs [0x5401500b8208000,0x17045008c])
    | 16 => (limbs [0xf7704a00e1ed208a,0x1a0001f16])
    | 17 => (limbs [0x2004000002410a,0x7e08001f1e])
    | 18 => (limbs [0x14073055008c1d8,0x5300e4])
    | 19 => (limbs [0x4a0020000000088,0x70800c])
    | 20 => (limbs [0x788004fe3,0x8078000000])
    | 21 => (limbs [0xaa04e0000094010,0x4a0120])
    | 22 => (limbs [0x1800f000800000c,0x750000094])
    | 23 => (limbs [0x7c003002801c060,0x2004207e])
    | 24 => (limbs [0x100600e8102,0x34002802c])
    | 25 => (limbs [0x731380460724002,0x730360029])
    | 26 => (limbs [0xe0730000000278,0x83e8020064])
    | 27 => (limbs [0x9500d01c0000116,0x601201c9])
    | 28 => (limbs [0x6000006484ac000,0x180ae802c])
    | 29 => (limbs [0x1411f42b401800e,0x9a001a1c6])
    | 30 => (limbs [0xb400000d0044000,0x1100f0028])
    | 31 => (limbs [0xd009f00a80010ef,0xf0168154])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xe132001a2060ce,0x400800d8])
    | 1 => (limbs [0x1210c60038010004,0x1300ed])
    | 2 => (limbs [0x5c05a44f4000190,0x1300c7a2be])
    | 3 => (limbs [0x4c00a45bc25402c,0x530000000])
    | 4 => (limbs [0x20048008,0x70058490])
    | 5 => (limbs [0x2c400002f002801c,0x1870018074])
    | 6 => (limbs [0xe07504400fc006,0xf5473638a])
    | 7 => (limbs [0xc600c027013c146,0x492455c])
    | 8 => (limbs [0xa961c9e400925b,0x494b84020])
    | 9 => (limbs [0x2c03200125c6024,0x1400ca636])
    | 10 => (limbs [0x410e001005c140,0x9a18768000])
    | 11 => (limbs [0x14e0064d1c254000,0x2a00c0018])
    | 12 => (limbs [0xb810604b056824a,0x505c80c0])
    | 13 => (limbs [0x14801401700c4010,0x9dd853a6fe])
    | 14 => (limbs [0x48ba0f81701d93f7,0x1a0040055])
    | 15 => (limbs [0x1e085000a9a6002,0x5b0020010])
    | 16 => (limbs [0x52702f545c0043ce,0xaa88160005])
    | 17 => (limbs [0xb60b400b8044072,0xf85594044])
    | 18 => (limbs [0x2fe0270e9808c02a,0x401aab32])
    | 19 => (limbs [0x242ad8803ab4215a,0x8])
    | _ => 0
  | _, _ => 0
private def jumps6 (i : Nat) : Nat :=
  (jumps6Blocks (i / 256) (i / 8 % 32) >>> (13 * (i % 8))) &&& 0x1fff
private def states7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xf4f3165dcee400bf,0xf0013b8fea44f5af,0xfd838bb5fac71d2b,0x1762e57664c902])
    | 1 => (limbs [0xf3b6035fc6d1d2bf,0xf43a15d7e2303e2d,0xfc005103fe88cecb,0xbc03a57e000841])
    | 2 => (limbs [0xe5691c5fbc270cb7,0xf1762ad76000629f,0xdc0042b3f800bb47,0x43a5f97f2b4b5a])
    | 3 => (limbs [0xd770575f82d0449f,0xf3a64717e003541f,0xfc8e0bb5f8001f67,0x324ff80d5d2])
    | 4 => (limbs [0xd0e9eb5f8bb0aebb,0xf81815d5facaf02b,0xfd5d0e95edb2818a,0x9888757f3b8bc2])
    | 5 => (limbs [0x4003b53fe9e784bf,0xfd3c5717eb1c74af,0xff3b21d5f8003787,0x57474d7e0018e1])
    | 6 => (limbs [0xcb59535faee2acbf,0xb000ed4bf1fca52d,0xff445215faba4deb,0x95b28d7e87474a])
    | 7 => (limbs [0x604bee5fdb25dcbf,0xf2b815d7e87474af,0xf701c2b5fd0d9dcb,0xbc05297e3a4462])
    | 8 => (limbs [0xdf72c75fcad05a9f,0xfcecc1d7e001c31d,0xfed915c5febbd64b,0x2d4feb1cae2])
    | 9 => (limbs [0xf544ad5fdf8b64bf,0xfa20bb97f80ef02f,0xfe772c75b800c947,0x108ff80d81a])
    | 10 => (limbs [0xcae057578008fe77,0xfd64fb97f382062f,0xfc001673fe03818a,0xc1f2b57f3ba15a])
    | 11 => (limbs [0xf5914a5fe620aebf,0xf3d65ad6fa7a15ad,0xff4f02d4fb350aea,0xc062316fa7b312])
    | 12 => (limbs [0xc004a53f8007326f,0xf0009bcff2b4382f,0xfebd94a57e76326b,0x7848757f64ce9a])
    | 13 => (limbs [0xed905757800b4e7f,0xfbc00e57e818462f,0xfe882045f80071c7,0x9dc5f97f2b4e9a])
    | 14 => (limbs [0x7441975fa1d05a9f,0xf0003b4fe5ac74af,0xf40066d3fca8326b,0x3265f97f1b474a])
    | 15 => (limbs [0xce994a5eac740cbf,0xf1182257e64c5daf,0xff4408c5f8009c67,0xd640197e74c9fa])
    | 16 => (limbs [0xc003cd3f800a967f,0xe001aecffab34f2f,0xfc005053f9d3238b,0xd3d7817fa21032])
    | 17 => (limbs [0xd7715c5fc2b118b7,0xf3d65ad7e000b59f,0xfc0030e3f800b887,0x58e74d7eae9032])
    | 18 => (limbs [0xd6388c5bb073269f,0xf000eacfe0033817,0xfc001fc3f8002447,0x60ebb17eae864a])
    | 19 => (limbs [0xef05ce5f8008127f,0xf7840b57e0002a9f,0xfe880bb5fe62818b,0x1760b57e0025b1])
    | 20 => (limbs [0xd8388c5fd9398abf,0xf43a0b57f9d9882f,0xfc0058c3fe8898ab,0x134ff44256a])
    | 21 => (limbs [0xc004473fd932fcbe,0xfd100b57fa782bab,0xff3b1d35f82d0389,0x7dc4717c528a12])
    | 22 => (limbs [0xc0051a3fc0c2d6bf,0xdc3780d7f9da18af,0xfc0018e3fc2b1d2b,0xd3d9893f2b5f72])
    | 23 => (limbs [0x8002ba3feb2118b7,0xf1182157fac88e2f,0xff594ad5fd7b294b,0x2940b53fa2183a])
    | 24 => (limbs [0xf3116b5fa063cebf,0xf000714fe15c16ab,0xfc004ad3fe880aea,0x40c5ad7f2b6472])
    | 25 => (limbs [0xf4400e5fe9e60e9f,0xfd3c2ed7ec1cac2f,0xfc005563fdb2b26a,0xe4ff3b95d2])
    | 26 => (limbs [0xec9bc25fc2b58ebf,0xfa0b3b97f31416af,0xfe1591c5fe76cc4b,0xc8a3a57f6c95d2])
    | 27 => (limbs [0xe15857578009247f,0xfc944717d6c983af,0x7c002613fe9e58eb,0x3d62317e874c9a])
    | 28 => (limbs [0xc0017e3f8001b87f,0xfd3c8197fa43442f,0xf6d90575fe9e818b,0x2b80b53e74c74a])
    | 29 => (limbs [0x90ea045fbc23c6bf,0xfd112b57e47016af,0xff4f11c5febed64b,0xcec7ad7f9d8a52])
    | 30 => (limbs [0x4e996b5f97e118b7,0xfd3cae97e5f874af,0xfef011c5f3c2732a,0x250fefb9e6a])
    | 31 => (limbs [0xc000063f8e905a9f,0xf8567ad7f780462d,0xfed6a1d5fc09574b,0x77664d7f440b5a])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0xe158e95feb2336bf,0xf3260b57e002bd9b,0x7c5d8ab5fe033a6b,0x818f097f44016a])
    | 1 => (limbs [0xc001003fd93574bf,0xf85674d7e002fe9f,0xf8002003fcc540cb,0xfa4ff9d88e2])
    | 2 => (limbs [0xef02ee5f8003487f,0xf8565297f2b6472b,0xbdf72ee5f80070c7,0x58e4717f1402ba])
    | 3 => (limbs [0xe61c2b5fd0595abf,0xb95a5717fa19772f,0xfe628bb5f8bb05ab,0xced6c97e5ac5da])
    | 4 => (limbs [0xc000b23fbc20aebf,0xf000eacf67ace9af,0xfcbf0bb5d8001767,0xc065ad7fa21122])
    | 5 => (limbs [0xdf71d35fd93818bf,0xf7840b53f80d032f,0xfc5d857578002847,0xd644717e64c2ba])
    | 6 => (limbs [0xdf72c75daba514bf,0xfb656997f2b50eaf,0xdc8e08c5b5e0840b,0x58e15d7f314f5a])
    | 7 => (limbs [0xcae11c5fe90cc4bf,0xf0012ccff64df72f,0xfdc72c75fc2b0aeb,0x98a5d17e875032])
    | 8 => (limbs [0xeab0bb5fb932d6bf,0xfcb65ad7e5ac5dae,0xfef00bb5de62bc0b,0x60e4717d780e9a])
    | 9 => (limbs [0xe5696b5f6b23a6bf,0xf40c4717e6ac2bab,0xfe771eb5fd3c05ab,0x9dd3917f0ae052])
    | 10 => (limbs [0xed95105fe039dcbf,0xfb2704d7e5f8a52f,0xfe62cb65f800d2a7,0xd1cfe5ac74a])
    | 11 => (limbs [0xf5f6885fe7643abd,0x740c5717e8742bab,0xfe7708c5fb47118b,0xd645ad7e874c9a])
    | 12 => (limbs [0xf3b2065f8008687f,0xf1762316e001069f,0xfc002c33f993118b,0x810ff80c462])
    | 13 => (limbs [0xd5d14a5f80065e7f,0xfd643a57ac1cf5af,0xfcb595c5f8002b07,0xbfb4417ec1cc9a])
    | 14 => (limbs [0xc001693f800b127f,0xf11815d5ebb85daf,0xfe884ee5f800d647,0x3a67297faca882])
    | 15 => (limbs [0xc0019b3fcbf40cbf,0xf000350ffa2215af,0xf6774ad5fb69238b,0xd659d93e3a416a])
    | 16 => (limbs [0xec991c5f800ac67f,0xf2fc5a17f31416a7,0xfe883074fe978189,0xd640b53f80c16a])
    | 17 => (limbs [0xf1e8bb5f800cb65f,0xfc5015d5e5ac462d,0xfe15c0c5f97e28ab,0x8564717c0001e9])
    | 18 => (limbs [0xe772c75f80052c7f,0xfd51a797fac8bf2f,0xfc0058b3f8e91b8b,0xb642317e74ce72])
    | 19 => (limbs [0xce982d4fbee238bf,0xececf097eae874af,0xfe7702d5faba238b,0xb64f097e0009c1])
    | 20 => (limbs [0xed92ee57d100b6bf,0xf9dc8757f1805daf,0xfe880e95faba5609,0x95ab1d7f0ad61a])
    | 21 => (limbs [0xc004743f8bb05a9b,0xf78478d7a4708aaf,0x766297e5fd930aeb,0x1ac0fe3a416a])
    | 22 => (limbs [0xc001e33ecad2fcbf,0xf000b1cfeee183af,0xec001973f82d038b,0xd653b97f0ac5da])
    | 23 => (limbs [0xe62c0c5fd93084bf,0xf0007a4ffacb442f,0xff564c55f9eb05ab,0xcec15d5fac98e2])
    | 24 => (limbs [0xcbf15c5f8570aabf,0xf60e3a57e5f8bd2f,0xfdcfaee5fd93326b,0x14f0ffae6c9a])
    | 25 => (limbs [0xe881d35f8004747f,0xf5740b53f80d63af,0xded90bb5dcad574b,0x4c24717d2a0c9a])
    | 26 => (limbs [0xd5d15c5fa1d118bf,0xf5085717e0b40fa7,0xff3b0e95ee88b26b,0xa205f97e52816a])
    | 27 => (limbs [0xc0011c3f2ba238bf,0xf00091cff9d8cb2f,0xfc168294fcc5984b,0x1f0fe002369])
    | 28 => (limbs [0xd838e95ebc25dcbf,0xf3a60b57ec1d0eaf,0xbd030f05fd91326b,0x230ef6b50ea])
    | 29 => (limbs [0xf443ee5fe623269f,0xf001ab0ff64c5dae,0xecb591c5f3ee2fcb,0x1484fe6f05da])
    | 30 => (limbs [0xc000e23fe957dcbf,0xd2384217e470462d,0xde62cad5f91c1d2b,0x3a63a57f52c462])
    | 31 => (limbs [0xe568e95fde040cbf,0xf1d22316e000339f,0xff3142f5fe1b9dcb,0x3265a57f6c963a])
    | _ => 0
  | 2, j =>
    match j with
    | 0 => (limbs [0xe063075fe03238bf,0xfb267ad7e002051f,0xfe62b075f800c007,0xb88ae97f712c9a])
    | 1 => (limbs [0xd7717e57800d7c7f,0xf9dcc1d7e5f816a7,0xfc0009f3fd9340cb,0x8184717f6ca62a])
    | 2 => (limbs [0x9f73c25daba176bf,0x740c7ad7e5288e2f,0xfd2388c5b94a118b,0x180cffac914a])
    | 3 => (limbs [0xed903d5f95c27ebf,0xf0008a4ffa78462f,0xfc001273f94a238b,0x856ae97efb8a52])
    | 4 => (limbs [0x6880e95ee88bc0bf,0xf60e5297e3a472af,0xfe8808c5beb0d3cb,0x1d23717a3a472a])
    | 5 => (limbs [0xe6d4ad5fac7574bf,0xe3260b53e001489f,0xfe86bee5fd10238b,0xbc13b97f44163a])
    | 6 => (limbs [0xcc991c5fe82cecbf,0xfd3c15d7f64c2bab,0xff4bc0c5fc2b326b,0xbc06397e000e51])
    | 7 => (limbs [0xcae0bb5f9d3294bf,0xfd3d0ad3eb1cbf2f,0xde568e95ede07dcb,0xb263a57b030462])
    | 8 => (limbs [0xc000e93ee9e43a9f,0x7a210317f64c462d,0xff593075f8008407,0xbc08457f0310ea])
    | 9 => (limbs [0xe56ade5fd93294bf,0xfcc488d7f6c88e2f,0xff311935fe622b8b,0x304ffa79772])
    | 10 => (limbs [0xe15bc25fe5b2d69f,0xb000f4cff3b8b5af,0xff4f1935f9d3176b,0x470ff80d83a])
    | 11 => (limbs [0xc5d8b55de03176bb,0xf60eb0d7fac963af,0xf8a50e95e800b907,0x98a15d7e470842])
    | 12 => (limbs [0xc000e93f80040c7f,0xf000fb8ffacb3b2f,0xff595e05f8002a67,0xa204717eb1ce52])
    | 13 => (limbs [0xc000b93fe882d6bf,0xe9dc0b53e8185dae,0xff01d105f91c1d2b,0x57415d7fa78bf2])
    | 14 => (limbs [0xdf72ba5fe881d2bf,0xfd105f97eb1ca52f,0xfdb491c5f000b047,0x95a4717d2b4f5a])
    | 15 => (limbs [0xc0005b3f8bb164bb,0xf1d22316b3b8462d,0xfca508c5fe62b64b,0x5dc64d7f314b5a])
    | 16 => (limbs [0x30194a5fde01d2bd,0xf7842ed7e47074af,0xfe7714a5f8000447,0xd3d6c97e6ac2ba])
    | 17 => (limbs [0xf0adb25f8004327f,0xf001948fec1ce8af,0xfdf708c5bb7d294b,0xd3d2b57e7acf3a])
    | 18 => (limbs [0xcc995c5faa72fcbf,0xfc0615d5fac8462f,0xfe5d40c5f8008627,0x9dc3a57e570ab2])
    | 19 => (limbs [0xf4f1eb5bb073a6bf,0xf3a65f97e15c29af,0xff4f16b5fc0c5dcb,0xb6464d7f7802ba])
    | 20 => (limbs [0xd9782d5fde0818bf,0xfcc54417e002ed1b,0xf8005283fcc5118b,0xb3474d7e470462])
    | 21 => (limbs [0xc005b23fa3a0aeaf,0xfc0764d7e5acb42f,0xfc004e03f8e91a8b,0xa208197ec1c2ba])
    | 22 => (limbs [0xf3b0e95fcad118b7,0xf0019c0febb8b5af,0xf6d916b5f8009747,0x3a62317efb874a])
    | 23 => (limbs [0xe882ba5fe95d10bf,0xf9dcfb97f6c85daf,0xfdf702d4feb9d64b,0x1762317e818e72])
    | 24 => (limbs [0xc003bb3faba2fcbf,0xf3d60b53eb1c62af,0xfc7482d5feb205ab,0xa210297e000309])
    | 25 => (limbs [0xdf71d35ee32118b7,0xf2943a57f5b48e2f,0xfc0050d3f8000ae7,0xe4cffa7a882])
    | 26 => (limbs [0xe770615fe7698abf,0xfd3d9d97ef0983af,0xff315935f8003127,0xcc4f097ec1c5fa])
    | 27 => (limbs [0xc004203fa1d238be,0xfd83a797f2b5e12f,0xfc2b8505f82d03eb,0xb194417f3b88e2])
    | 28 => (limbs [0xcae12e5fa56176bf,0xf98a19d7e528a2af,0xfde115c5fe562b8b,0x3782ed7ebb8462])
    | 29 => (limbs [0xc168254f800a506f,0xf818ae97ef08bf2f,0xfd51a065fd931d2b,0x58eb0d7f0ad032])
    | 30 => (limbs [0xe568bb5dea8cc4bf,0xfb264717c0001697,0xef310bb5fdb205ab,0x1762b97efb85da])
    | 31 => (limbs [0xd5d08c5be7643a9f,0xf00105cfe001501b,0xfc0065f3feb2574b,0x5dc3057efb8b5a])
    | _ => 0
  | 3, j =>
    match j with
    | 0 => (limbs [0xc5d88c59800d727f,0xf818b1d7e3a4462f,0xdce28e95ee88c06b,0xdf4ff80e062])
    | 1 => (limbs [0xe061935faee0aeaf,0xf000a80ff9882bab,0xfc8e02d4fde098ab,0x7f69e882])
    | 2 => (limbs [0xe62a1d5faee40cbf,0xfd3d4a15e874a42f,0xff440e95ee88784b,0x2944e17f030ae2])
    | 3 => (limbs [0xe15aee5fc2b3d2bf,0xf96674d7f64d772f,0xed638bb5feb243ab,0xbc0f09770305da])
    | 4 => (limbs [0xe62bee5f9eb1eabf,0xb000140ffac874af,0xff3108c5fb0758eb,0x454ff64d63a])
    | 5 => (limbs [0x42b82d5febbb64bf,0xed6564d7f91474af,0xfd8385757cee238b,0x4680b57e4702ba])
    | 6 => (limbs [0xd8382d5f97e238be,0xf58e54d7e5aca52f,0xfef01eb5f800b427,0x1180b52e5ac2ba])
    | 7 => (limbs [0xc0026f3d8002f07f,0x7000514fe0026f1f,0xfc0017a3f9d3118b,0x164cfe7acbf2])
    | 8 => (limbs [0xec9c2b5fe6240cbf,0xd9dc3a57af4d63af,0xfc001d33f8e91a8b,0xb642316f11c16a])
    | 9 => (limbs [0xc8e1155f000bc07f,0xf000128fe001089f,0xfc000343f88c102b,0xd650ad7f72163a])
    | 10 => (limbs [0xc002b23fce35dcbf,0xf000a9cfe47074af,0xfc2b82d478007327,0x744ff9da772])
    | 11 => (limbs [0xce28e95fd102f4bf,0xf43a2ed76b1cae2e,0xfc0060f3fcad294b,0x2380b53c470802])
    | 12 => (limbs [0xe880575f91c200be,0xfa205297e001ef9f,0xfc003db3f8007c27,0x528fefb8f5a])
    | 13 => (limbs [0xf341d35faba540bf,0xf4c24717f64e772f,0xfde108c5fbee1d2b,0xb2762d7f0adf72])
    | 14 => (limbs [0x90314a5fe033d6bf,0xf2fc3a57eae8a52f,0xf45d8575feb2a20a,0xd3cb1d6eae8a52])
    | 15 => (limbs [0xc002f83fac7238be,0xfd6464d3fa20c9af,0xfc000ab3fe765dcb,0xa20fb97e002061])
    | 16 => 0x16382d4fe03238be
    | _ => 0
  | _, _ => 0
private def states7 (i : Nat) : Nat :=
  (states7Blocks (i / 256) (i / 8 % 32) >>> (31 * (i % 8))) &&& 0x7fffffff
private def jumps7Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x400000a00b01a032,0x5b00802])
    | 1 => (limbs [0x200403a000010000,0x9900000])
    | 2 => (limbs [0x510f00000c00009b,0x1c00212])
    | 3 => (limbs [0x6004149020000002,0x400c00])
    | 4 => (limbs [0x1800800802e008,0x1203800])
    | 5 => (limbs [0x1600207a008004,0x200000])
    | 6 => (limbs [0x200200600c002006,0xb400000])
    | 7 => (limbs [0x1002403416315f,0x1a101a00])
    | 8 => (limbs [0x81cf01e016068000,0xe1d300])
    | 9 => (limbs [0x201601e000002004,0x4807200])
    | 10 => (limbs [0xa21f07200a000,0x22d00603])
    | 11 => (limbs [0x805602801a08e002,0x8000406])
    | 12 => (limbs [0x413c28b273008249,0x2600c02])
    | 13 => (limbs [0x200206c000054038,0x202800])
    | 14 => (limbs [0xa2cd02a0002b7004,0xe400400])
    | 15 => (limbs [0x400600002a0c22d5,0x16c00])
    | 16 => (limbs [0x231f00000c00802e,0x632b00])
    | 17 => (limbs [0x36902034f00009c,0x400])
    | 18 => (limbs [0x6601201c373056,0x10200])
    | 19 => (limbs [0xa42f03e000000000,0xa02409])
    | 20 => (limbs [0x80000000be080463,0x1e03])
    | 21 => (limbs [0xa0340104a948d00a,0x2c00e04])
    | 22 => (limbs [0xb0dc02801c01e082,0x1a0104a])
    | 23 => (limbs [0x200000a0224f10ea,0x1f80180e])
    | 24 => (limbs [0xe0380000e0004511,0x665251f])
    | 25 => (limbs [0x200a5911d402202a,0x8a09815])
    | 26 => (limbs [0x5a0ce0005bd006,0x1e0ac00])
    | 27 => (limbs [0x20260ee0e8062012,0x600003])
    | 28 => (limbs [0xaa00200c000000,0x5a00])
    | 29 => (limbs [0x660525e3016094,0x420022f])
    | 30 => (limbs [0xf1f00260600645ef,0xe15e60])
    | 31 => (limbs [0x901e01210206801c,0xda01062])
    | _ => 0
  | 1, j =>
    match j with
    | 0 => (limbs [0x865701c066000637,0x1206206])
    | 1 => (limbs [0x421405467767304c,0x5a0f200])
    | 2 => (limbs [0xa00e07069967d268,0x6ad06473])
    | 3 => (limbs [0x246cb01a06600a,0x15c6f100])
    | 4 => (limbs [0x613a6ff6f5000000,0xb803249])
    | 5 => 0x8fa030018
    | _ => 0
  | _, _ => 0
private def jumps7 (i : Nat) : Nat :=
  (jumps7Blocks (i / 256) (i / 8 % 32) >>> (12 * (i % 8))) &&& 0xfff
private def states8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0xfc067f1d27fb647f,0x7fd647f2fc7fb267,0x8187f7dc])
    | 1 => (limbs [0xf5747f40c7f2947f,0x77bc07f05a5f8567,0x3a67f118])
    | 2 => (limbs [0xf95a7f2387e2387f,0x7f1767f9dc7f0ae7,0x1d27d58e])
    | 3 => 0x3fa207f2d67f
    | _ => 0
  | _, _ => 0
private def states8 (i : Nat) : Nat :=
  (states8Blocks (i / 256) (i / 8 % 32) >>> (20 * (i % 8))) &&& 0xfffff
private def jumps8Blocks : Nat → Nat → Nat
  | 0, j =>
    match j with
    | 0 => (limbs [0x38083813d381000,0x66])
    | 1 => 0x16
    | _ => 0
  | _, _ => 0
private def jumps8 (i : Nat) : Nat :=
  (jumps8Blocks (i / 256) (i / 8 % 32) >>> (9 * (i % 8))) &&& 0x1ff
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
  | 3 => 14
  | 4 => 129
  | 5 => 1422
  | 6 => 2777
  | 7 => 898
  | 8 => 27
  | 9 => 1
  | _ => 0
private def buckets : Nat → Nat
  | 3 => 5
  | 4 => 43
  | 5 => 474
  | 6 => 926
  | 7 => 300
  | 8 => 9
  | 9 => 1
  | _ => 1

private def essPairs : List (Nat × Nat) := [(2, 3), (1, 3), (9, 13), (5, 13), (9, 25), (5, 37)]

private def pairs : List (Nat × Nat) := [(54, 3), (60, 46), (21, 13), (33, 37), (17, 49), (14, 30), (14, 46), (26, 30), (1, 3), (33, 49), (54, 62), (60, 61), (17, 25), (14, 13), (28, 30), (21, 37), (41, 13), (2, 3), (41, 3), (58, 46), (21, 3), (58, 49), (41, 25), (38, 46), (54, 30), (41, 43), (41, 37), (36, 37), (24, 25), (9, 13), (14, 7), (5, 13), (21, 23), (9, 25), (54, 55), (42, 46), (5, 37), (44, 46), (60, 25), (60, 30), (21, 49), (41, 49), (21, 25), (28, 13), (42, 43), (33, 35), (58, 62), (17, 19), (60, 62), (22, 30), (21, 53), (41, 57), (58, 30), (14, 11), (5, 3), (50, 19), (54, 46), (9, 3), (42, 3), (21, 7), (33, 3), (12, 13), (48, 49), (54, 49), (60, 49), (0, 3), (2, 7), (1, 11), (26, 11), (1, 13), (44, 13), (14, 15), (2, 19), (1, 25), (9, 29), (1, 35), (2, 35), (1, 37), (5, 45), (41, 45), (1, 49), (6, 3), (17, 3), (1, 19), (28, 25), (58, 25), (26, 27), (21, 29), (54, 37)]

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
private theorem check_3_0 : span (checkState 3) 14 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_0 : span (checkState 4) 64 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_64 : span (checkState 4) 64 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_128 : span (checkState 4) 1 128 = true := by decide +kernel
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
private theorem check_5_1408 : span (checkState 5) 14 1408 = true := by decide +kernel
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
private theorem check_6_2752 : span (checkState 6) 25 2752 = true := by decide +kernel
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
private theorem check_7_896 : span (checkState 7) 2 896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_0 : span (checkState 8) 27 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_9_0 : span (checkState 9) 1 0 = true := by decide +kernel
private theorem band_3 (i : Nat) (hi : i < N 3) : checkState 3 i = true :=
  (fun i hlo hhi => span_ok check_3_0 i hlo hhi) i (Nat.zero_le _) hi
private theorem block_4_0_0 : ∀ i, 0 ≤ i → i < 128 → checkState 4 i = true :=
  range_split (mid := 64) (fun i hlo hhi => span_ok check_4_0 i hlo hhi) (fun i hlo hhi => span_ok check_4_64 i hlo hhi)
private theorem block_4_1_0 : ∀ i, 0 ≤ i → i < 129 → checkState 4 i = true :=
  range_split (mid := 128) block_4_0_0 (fun i hlo hhi => span_ok check_4_128 i hlo hhi)
private theorem band_4 (i : Nat) (hi : i < N 4) : checkState 4 i = true :=
  block_4_1_0 i (Nat.zero_le _) hi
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
private theorem block_5_1_5 : ∀ i, 1280 ≤ i → i < 1422 → checkState 5 i = true :=
  range_split (mid := 1408) block_5_0_10 (fun i hlo hhi => span_ok check_5_1408 i hlo hhi)
private theorem block_5_2_0 : ∀ i, 0 ≤ i → i < 512 → checkState 5 i = true :=
  range_split (mid := 256) block_5_1_0 block_5_1_1
private theorem block_5_2_1 : ∀ i, 512 ≤ i → i < 1024 → checkState 5 i = true :=
  range_split (mid := 768) block_5_1_2 block_5_1_3
private theorem block_5_2_2 : ∀ i, 1024 ≤ i → i < 1422 → checkState 5 i = true :=
  range_split (mid := 1280) block_5_1_4 block_5_1_5
private theorem block_5_3_0 : ∀ i, 0 ≤ i → i < 1024 → checkState 5 i = true :=
  range_split (mid := 512) block_5_2_0 block_5_2_1
private theorem block_5_4_0 : ∀ i, 0 ≤ i → i < 1422 → checkState 5 i = true :=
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
private theorem block_6_0_18 : ∀ i, 2304 ≤ i → i < 2432 → checkState 6 i = true :=
  range_split (mid := 2368) (fun i hlo hhi => span_ok check_6_2304 i hlo hhi) (fun i hlo hhi => span_ok check_6_2368 i hlo hhi)
private theorem block_6_0_19 : ∀ i, 2432 ≤ i → i < 2560 → checkState 6 i = true :=
  range_split (mid := 2496) (fun i hlo hhi => span_ok check_6_2432 i hlo hhi) (fun i hlo hhi => span_ok check_6_2496 i hlo hhi)
private theorem block_6_0_20 : ∀ i, 2560 ≤ i → i < 2688 → checkState 6 i = true :=
  range_split (mid := 2624) (fun i hlo hhi => span_ok check_6_2560 i hlo hhi) (fun i hlo hhi => span_ok check_6_2624 i hlo hhi)
private theorem block_6_0_21 : ∀ i, 2688 ≤ i → i < 2777 → checkState 6 i = true :=
  range_split (mid := 2752) (fun i hlo hhi => span_ok check_6_2688 i hlo hhi) (fun i hlo hhi => span_ok check_6_2752 i hlo hhi)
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
private theorem block_6_1_10 : ∀ i, 2560 ≤ i → i < 2777 → checkState 6 i = true :=
  range_split (mid := 2688) block_6_0_20 block_6_0_21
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
private theorem block_6_3_0 : ∀ i, 0 ≤ i → i < 1024 → checkState 6 i = true :=
  range_split (mid := 512) block_6_2_0 block_6_2_1
private theorem block_6_3_1 : ∀ i, 1024 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1536) block_6_2_2 block_6_2_3
private theorem block_6_3_2 : ∀ i, 2048 ≤ i → i < 2777 → checkState 6 i = true :=
  range_split (mid := 2560) block_6_2_4 block_6_1_10
private theorem block_6_4_0 : ∀ i, 0 ≤ i → i < 2048 → checkState 6 i = true :=
  range_split (mid := 1024) block_6_3_0 block_6_3_1
private theorem block_6_5_0 : ∀ i, 0 ≤ i → i < 2777 → checkState 6 i = true :=
  range_split (mid := 2048) block_6_4_0 block_6_3_2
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
private theorem block_7_1_3 : ∀ i, 768 ≤ i → i < 898 → checkState 7 i = true :=
  range_split (mid := 896) block_7_0_6 (fun i hlo hhi => span_ok check_7_896 i hlo hhi)
private theorem block_7_2_0 : ∀ i, 0 ≤ i → i < 512 → checkState 7 i = true :=
  range_split (mid := 256) block_7_1_0 block_7_1_1
private theorem block_7_2_1 : ∀ i, 512 ≤ i → i < 898 → checkState 7 i = true :=
  range_split (mid := 768) block_7_1_2 block_7_1_3
private theorem block_7_3_0 : ∀ i, 0 ≤ i → i < 898 → checkState 7 i = true :=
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
    ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_77974__k10_aux

theorem PEqualNP.Outside.V_meta_77974__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (16909583563102922888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (16909583563102922888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77974__k10_aux.upper, PEqualNP.Outside.V_meta_77974__k10_aux.lower⟩

