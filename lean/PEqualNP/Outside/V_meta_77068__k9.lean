import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77068__k9_aux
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

private def goal : Nat := 18374403540090944136
private def dom_63 : Nat := 18446744073709551615
private def roots_63 : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
private def pairs : List (Nat × Nat) := [(38, 12), (21, 18), (56, 9), (10, 42), (36, 52), (40, 44), (17, 25), (38, 39), (21, 53), (40, 42), (10, 26), (48, 52), (10, 14), (34, 42), (48, 49), (5, 7), (38, 18), (21, 12), (21, 33), (6, 3), (56, 26), (10, 11), (56, 12), (20, 52), (36, 33), (17, 19), (5, 13), (38, 52), (56, 52), (24, 25), (1, 33), (20, 22), (20, 28), (21, 52), (5, 3), (6, 22), (10, 3), (10, 18), (24, 28), (34, 50), (56, 50), (10, 9), (48, 33), (6, 14), (36, 44), (5, 9), (5, 33), (17, 33), (40, 41), (6, 7), (6, 18), (10, 12), (24, 26), (36, 12), (48, 50), (5, 37), (17, 3), (17, 49), (36, 37)]
private def wireAtPacked : Nat → Nat → Nat
  | 0, 0 => (0xffff + ((0xff00ff + ((0xf0f0f0f + ((0x33333333 + ((0x55555555 + ((0xaaaaaaaa + ((0xcccccccc + (0xf0f0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xff00ff00 + ((0xffff0000 + ((0xffffffff + ((0xff000000ff + ((0xf0f00000f0f + ((0x333300003333 + ((0x555500005555 + (0xaaaa0000aaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0xcccc0000cccc + ((0xf0f00000f0f0 + ((0xff000000ff00 + ((0xff00ff00ff00 + ((0xffff00000000 + ((0xffff0000ffff + ((0xffffffffffff + (0xf000f000f000f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x33003300330033 + ((0x55005500550055 + ((0xaa00aa00aa00aa + ((0xcc00cc00cc00cc + ((0xf000f000f000f0 + ((0xff000000ff0000 + ((0xff0000ffff0000 + (0xff00ff00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xff00ff00ff00ff + ((0xff00ffffffffff + ((0xffffff00000000 + ((0xffffff00ffffff + ((0x303030303030303 + ((0x505050505050505 + ((0xa0a0a0a0a0a0a0a + (0xa0aaaaa0a0aaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xaaa0aaa0aaa0aaa + ((0xc0c0c0c0c0c0c0c + ((0xc0c0c0ccccccccc + ((0xccc0ccc0ccc0ccc + ((0xf000f000f000f00 + ((0xf0f00000f0f0000 + ((0xf0f0f0f00000000 + (0xf0f0f0f0f0f0f0f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0xf0f0f0fffffffff + ((0xf0fffff0f0fffff + ((0xfff00000fff0000 + ((0xfff0fff00000000 + ((0xfff0fff0fff0fff + ((0x1111111111111111 + ((0x2222222222222222 + (0x2222aaaa2222aaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x3030303030303030 + ((0x30303030f0f0f0f0 + ((0x3030f0f03030f0f0 + ((0x3300330033003300 + ((0x3300ff003300ff00 + ((0x3333000033330000 + ((0x3333333300000000 + (0x3333333333333333 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x33333333ffffffff + ((0x3333ffff00000000 + ((0x3333ffff3333ffff + ((0x33ff33ff33ff33ff + ((0x3f3f3f3f00000000 + ((0x3f3f3f3f3f3f3f3f + ((0x4444444444444444 + (0x44444444cccccccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x44cc44cc44cc44cc + ((0x5050505050505050 + ((0x50505050f0f0f0f0 + ((0x5050f0f05050f0f0 + ((0x50f050f050f050f0 + ((0x5500550055005500 + ((0x55005500ff00ff00 + (0x5555000055550000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x55550000ffff0000 + ((0x5555555500000000 + ((0x5555555555555555 + ((0x55555555ffffffff + ((0x5555ffff5555ffff + ((0x55ff000055ff0000 + ((0x55ff55ff00000000 + (0x55ff55ff55ff55ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x5f5f00005f5f0000 + ((0x5f5f5f5f5f5f5f5f + ((0x7070707070707070 + ((0x7700770077007700 + ((0x7777000077770000 + ((0x7777777700000000 + ((0x7777777777777777 + (0x8080808080808080 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x8800880088008800 + ((0x8888000088880000 + ((0x8888888800000000 + ((0x8888888888888888 + ((0xa000a000a000a000 + ((0xa0a00000a0a00000 + ((0xa0a0a0a000000000 + (0xa0a0a0a0a0a0a0a0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0xa8a8a8a8a8a8a8a8 + ((0xaa000000aa000000 + ((0xaa00aa0000000000 + ((0xaa00aa00aa00aa00 + ((0xaa88aa88aa88aa88 + ((0xaaa0aaa0aaa0aaa0 + ((0xaaaa000000000000 + (0xaaaa0000aaaa0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0xaaaa8888aaaa8888 + ((0xaaaaa0a0aaaaa0a0 + ((0xaaaaaa00aaaaaa00 + ((0xaaaaaaaa00000000 + ((0xaaaaaaaa88888888 + ((0xaaaaaaaaa0a0a0a0 + ((0xaaaaaaaaaa00aa00 + (0xaaaaaaaaaa88aa88 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0xaaaaaaaaaaaa0000 + ((0xaaaaaaaaaaaaaaaa + ((0xaaaaaaaaffffffff + ((0xaaaaffffaaaaffff + ((0xaaffaaffaaffaaff + ((0xafafafafafafafaf + ((0xbbbbbbbbbbbbbbbb + (0xc000c000c000c000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0xc0c00000c0c00000 + ((0xc0c0c0c000000000 + ((0xc0c0c0c0c0c0c0c0 + ((0xc8c8c8c8c8c8c8c8 + ((0xcc000000cc000000 + ((0xcc00cc0000000000 + ((0xcc00cc00cc00cc00 + (0xcc88cc88cc88cc88 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0xccc0ccc0ccc0ccc0 + ((0xcccc000000000000 + ((0xcccc0000cccc0000 + ((0xcccc8888cccc8888 + ((0xccccc0c0ccccc0c0 + ((0xcccccc00cccccc00 + ((0xcccccc88cccccc88 + (0xcccccccc00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0xcccccccc88888888 + ((0xccccccccc0c0c0c0 + ((0xcccccccccc00cc00 + ((0xcccccccccccc0000 + ((0xcccccccccccc8888 + ((0xcccccccccccccccc + ((0xccccccccffffffff + (0xccccffffccccffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0xccff0000ccff0000 + ((0xccffccff00000000 + ((0xccffccffccffccff + ((0xcfcfcfcfcfcfcfcf + ((0xd0d0d0d0d0d0d0d0 + ((0xdddd0000dddd0000 + ((0xdddddddddddddddd + (0xe0e0e0e0e0e0e0e0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0xeaaaeaaaeaaaeaaa + ((0xeaeaaaaaeaeaaaaa + ((0xeaeaeaeaeaeaeaea + ((0xeccceccceccceccc + ((0xececececcccccccc + ((0xecececececececec + ((0xee00ee00ee00ee00 + (0xeeaaaaaaeeaaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0xeeaaeeaaaaaaaaaa + ((0xeeaaeeaaeeaaeeaa + ((0xeecccccceecccccc + ((0xeecceecccccccccc + ((0xeecceecceecceecc + ((0xeeee0000eeee0000 + ((0xeeeeaaaaaaaaaaaa + (0xeeeeaaaaeeeeaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0xeeeecccccccccccc + ((0xeeeecccceeeecccc + ((0xeeeeeeee00000000 + ((0xeeeeeeeeaaaaaaaa + ((0xeeeeeeeecccccccc + ((0xeeeeeeeeeecceecc + ((0xeeeeeeeeeeeeeeee + (0xf0000000f0000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0xf000f00000000000 + ((0xf000f000f000f000 + ((0xf030f030f030f030 + ((0xf050f050f050f050 + ((0xf0a0f0a0f0a0f0a0 + ((0xf0c0f0c0f0c0f0c0 + ((0xf0f0000000000000 + (0xf0f00000f0f00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0xf0f05050f0f05050 + ((0xf0f0a0a0f0f0a0a0 + ((0xf0f0c0c0f0f0c0c0 + ((0xf0f0f000f000f000 + ((0xf0f0f000f0f0f000 + ((0xf0f0f0a0f0f0f0a0 + ((0xf0f0f0c0f0f0f0c0 + (0xf0f0f0f000000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0xf0f0f0f050505050 + ((0xf0f0f0f0a0a0a0a0 + ((0xf0f0f0f0c0c0c0c0 + ((0xf0f0f0f0f000f000 + ((0xf0f0f0f0f0a0f0a0 + ((0xf0f0f0f0f0c0f0c0 + ((0xf0f0f0f0f0f00000 + (0xf0f0f0f0f0f0f000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0xf0f0f0f0f0f0f0f0 + ((0xf0f0f0f0f0fff0ff + ((0xf0f0f0f0fafafafa + ((0xf0f0f0f0ffffffff + ((0xf0f0f0fff0f0f0ff + ((0xf0f0fafaf0f0fafa + ((0xf0f0fffff0f0ffff + (0xf0faf0faf0faf0fa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0xf0fcf0fcf0fcf0fc + ((0xf0fff0fff0fff0ff + ((0xf2f2f2f2f2f2f2f2 + ((0xf3f3f3f3f3f3f3f3 + ((0xf5f50000f5f50000 + ((0xf5f5f5f5f5f5f5f5 + ((0xf8f0f8f0f8f0f8f0 + (0xf8f8f0f0f8f8f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0xf8f8f8f8f0f0f0f0 + ((0xf8f8f8f8f8f8f8f8 + ((0xfa00fa00fa00fa00 + ((0xfaaaaaaafaaaaaaa + ((0xfaaafaaaaaaaaaaa + ((0xfaaafaaafaaafaaa + ((0xfaf0f0f0faf0f0f0 + (0xfaf0faf0f0f0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0xfaf0faf0faf0faf0 + ((0xfaf8faf8faf8faf8 + ((0xfafa0000fafa0000 + ((0xfafaaaaaaaaaaaaa + ((0xfafaaaaafafaaaaa + ((0xfafaf0f0f0f0f0f0 + ((0xfafaf0f0fafaf0f0 + (0xfafaf8f8fafaf8f8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0xfafafa00fafafa00 + ((0xfafafaaafaaafaaa + ((0xfafafaaafafafaaa + ((0xfafafaf0fafafaf0 + ((0xfafafafa00000000 + ((0xfafafafaaaaaaaaa + ((0xfafafafaf0f0f0f0 + (0xfafafafaf8f8f8f8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0xfafafafafa00fa00 + ((0xfafafafafaaafaaa + ((0xfafafafafaf0faf0 + ((0xfafafafafafaf0f0 + ((0xfafafafafafafafa + ((0xfc00fc00fc00fc00 + ((0xfcccccccfccccccc + (0xfcccfccccccccccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0xfcccfcccfcccfccc + ((0xfcf0f0f0fcf0f0f0 + ((0xfcf0fcf0f0f0f0f0 + ((0xfcf0fcf0fcf0fcf0 + ((0xfcfc0000cccc0000 + ((0xfcfc0000fcfc0000 + ((0xfcfca8a8fcfca8a8 + (0xfcfccccccccccccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0xfcfcccccfcfccccc + ((0xfcfcf000fcfcf000 + ((0xfcfcf0f0f0f0f0f0 + ((0xfcfcf0f0fcfcf0f0 + ((0xfcfcf8f8fcfcf8f8 + ((0xfcfcfcfc00000000 + ((0xfcfcfcfccccccccc + (0xfcfcfcfcf0f0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0xfcfcfcfcf8f8f8f8 + ((0xfcfcfcfcfcccfccc + ((0xfcfcfcfcfcfcf0f0 + ((0xfcfcfcfcfcfcfcfc + ((0xfe00fe00fe00fe00 + ((0xfeccfeccfeccfecc + ((0xfefe0000fefe0000 + (0xfefeaaaaeeeeaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0xfefeaaaafefeaaaa + ((0xfefef0f0fefef0f0 + ((0xfefefaaafefefaaa + ((0xfefefafafefefafa + ((0xfefefefe00000000 + ((0xfefefefecccccccc + ((0xfefefefef0f0f0f0 + (0xfefefefefafafafa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0xfefefefefefefefe + ((0xff00000000000000 + ((0xff000000ff000000 + ((0xff00aa00ff00aa00 + ((0xff00cc00ff00cc00 + ((0xff00f000ff00f000 + ((0xff00ff0000000000 + (0xff00ff00aa00aa00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0xff00ff00cc00cc00 + ((0xff00ff00f000f000 + ((0xff00ff00fa00fa00 + ((0xff00ff00ff000000 + ((0xff00ff00ff00ff00 + ((0xff00ff00ffffffff + ((0xff00ffffff00ffff + (0xff0fff0fff0fff0f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0xff33ff3300000000 + ((0xff33ff33ff33ff33 + ((0xff550000ff550000 + ((0xff55ff55ff55ff55 + ((0xff80ff80ff80ff80 + ((0xff88ff00ff88ff00 + ((0xff88ff88ff00ff00 + (0xff88ff88ff88ff88 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xffa0ffa0ff00ff00 + ((0xffa0ffa0ffa0ffa0 + ((0xffaa0000ffaa0000 + ((0xffaaaaaaffaaaaaa + ((0xffaaff00ff00ff00 + ((0xffaaff00ffaaff00 + ((0xffaaffaa00000000 + (0xffaaffaaaaaaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xffaaffaaff00ff00 + ((0xffaaffaaff88ff88 + ((0xffaaffaaffaaffaa + ((0xffc0ff00ffc0ff00 + ((0xffc0ffc0ffc0ffc0 + ((0xffcc0000ffcc0000 + ((0xffccccccffcccccc + (0xffccff00ff00ff00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xffccff00ffccff00 + ((0xffccff88ffccff88 + ((0xffccffcc00000000 + ((0xffccffcccccccccc + ((0xffccffccff00ff00 + ((0xffccffccffccffcc + ((0xffeeffeeffeeffee + (0xfff00000fff00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xfff0f0f0fff0f0f0 + ((0xfff0ff00ff00ff00 + ((0xfff0ff00fff0ff00 + ((0xfff0fff000000000 + ((0xfff0fff0f0f0f0f0 + ((0xfff0fff0ff00ff00 + ((0xfff0fff0fff0fff0 + (0xfffafffa00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xfffafffafffafffa + ((0xfffc0000fffc0000 + ((0xfffcfffcfffcfffc + ((0xffff000000000000 + ((0xffff000055550000 + ((0xffff0000aaaa0000 + ((0xffff0000cccc0000 + (0xffff0000eeee0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0xffff0000f0f00000 + ((0xffff0000fcfc0000 + ((0xffff0000ff000000 + ((0xffff0000ffcc0000 + ((0xffff0000ffff0000 + ((0xffff0000ffff3333 + ((0xffff0000ffffaaaa + (0xffff0000ffffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0xffff00aaffff00aa + ((0xffff00ffffff00ff + ((0xffff0303ffff0303 + ((0xffff0a0affff0a0a + ((0xffff0f0fffff0f0f + ((0xffff2222ffff2222 + ((0xffff3300ffff3300 + (0xffff3333ffff3333 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xffff5555ffff5555 + ((0xffff8080ffff8080 + ((0xffff8800ffff8800 + ((0xffff8888ffff0000 + ((0xffff8888ffff8888 + ((0xffffa000ffffa000 + ((0xffffa0a0ffff0000 + (0xffffa0a0ffffa0a0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xffffa8a8ffffa8a8 + ((0xffffaa00ffff0000 + ((0xffffaa00ffffaa00 + ((0xffffaa88ffffaa88 + ((0xffffaaa0ffffaaa0 + ((0xffffaaaa00000000 + ((0xffffaaaaaaaaaaaa + (0xffffaaaacccc8888 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xffffaaaaeeeeaaaa + ((0xffffaaaaffff0000 + ((0xffffaaaaffff8888 + ((0xffffaaaaffffa0a0 + ((0xffffaaaaffffaa00 + ((0xffffaaaaffffaaaa + ((0xffffc000ffffc000 + (0xffffc0c0ffffc0c0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xffffcc00ffff0000 + ((0xffffcc00ffffcc00 + ((0xffffcccc00000000 + ((0xffffcccccccccccc + ((0xffffccccffff0000 + ((0xffffccccffffcccc + ((0xffffeeee00000000 + (0xffffeeeeffffeeee <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xfffff000ffff0000 + ((0xfffff000fffff000 + ((0xfffff0a0fffff0a0 + ((0xfffff0f000000000 + ((0xfffff0f0f0f0f0f0 + ((0xfffff0f0ffff0000 + ((0xfffff0f0fffff0f0 + (0xfffffa00fffffa00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0xfffffaaafffffaaa + ((0xfffffafafffffafa + ((0xfffffcfcfffffcfc + ((0xffffff0000000000 + ((0xffffff00ff00ff00 + ((0xffffff00ffccff00 + ((0xffffff00ffff0000 + (0xffffff00ffffaa00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xffffff00fffff000 + ((0xffffff00ffffff00 + ((0xffffffaa00000000 + ((0xffffffaaff00ff00 + ((0xffffffaaffff0000 + ((0xffffffaaffffaaaa + ((0xffffffaaffffffaa + (0xffffffccffffffcc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xfffffff0fffffff0 + ((0xffffffff00000000 + ((0xffffffff0000ffff + ((0xffffffff00cc00cc + ((0xffffffff00ff00ff + ((0xffffffff0f0f0f0f + ((0xffffffff33003300 + (0xffffffff33333333 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xffffffff55555555 + ((0xffffffff80808080 + ((0xffffffff88008800 + ((0xffffffff88880000 + ((0xffffffff88888888 + ((0xffffffffa000a000 + ((0xffffffffa0a0a0a0 + (0xffffffffaa000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xffffffffaa00aa00 + ((0xffffffffaa88aa88 + ((0xffffffffaaaa0000 + ((0xffffffffaaaaaaaa + ((0xffffffffc000c000 + ((0xffffffffc0c00000 + ((0xffffffffc0c0c0c0 + (0xffffffffc8c8c8c8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xffffffffcc000000 + ((0xffffffffcc00cc00 + ((0xffffffffcccc0000 + ((0xffffffffcccc8888 + ((0xffffffffccccc0c0 + ((0xffffffffcccccccc + ((0xffffffffeeeeeeee + (0xfffffffff0000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xfffffffff000f000 + ((0xfffffffff0c0f0c0 + ((0xfffffffff0f00000 + ((0xfffffffff0f0f0f0 + ((0xfffffffffa00fa00 + ((0xfffffffffafafafa + ((0xfffffffffcfcfcfc + (0xffffffffff000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xffffffffff00aa00 + ((0xffffffffff00f000 + ((0xffffffffff00ff00 + ((0xffffffffffaaffaa + ((0xffffffffffcc0000 + ((0xffffffffffccffcc + ((0xfffffffffff0fff0 + (0xffffffffffff0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0xffffffffffffaaaa + ((0xffffffffffffcccc + ((0xfffffffffffff0f0 + (0xffffffffffffff00 <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def wireAt (i : Nat) : Nat :=
  (wireAtPacked (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states3Packed : Nat → Nat → Nat
  | 0, 0 => 0xd4cb234954
  | _, _ => 0
private def states3 (i : Nat) : Nat :=
  (states3Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys3Packed : Nat → Nat → Nat
  | 0, 0 => 0xefdb5e6f2bc1fdd5
  | _, _ => 0
private def keys3 (i : Nat) : Nat :=
  (keys3Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states4Packed : Nat → Nat → Nat
  | 0, 0 => (0x1c2c2cb1f8955 + ((0xd4cb230d04aa8 + ((0x74b40d04a9e540 + ((0x35364a0bf12aa00 + ((0x1ccc2cb1f8955000 + ((0xd4e1654fc4aa8000 + ((0xa658f24aa2940000 + ((0x3859647d2aa00006 + (0x35 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x1a99646216955 + ((0xd4e1658fc4a28 + ((0x6a70b2c803f140 + ((0x35385963e92aa00 + ((0x1a9c04b1f8955000 + ((0xc2d5e58fc4aa8000 + ((0xa6ff2c7e25540000 + ((0x385963f168a00006 + (0x35 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x1a9b24b21ce55 + ((0xd4cb188af4aa8 + ((0x73f0b2c7e25540 + ((0x35385963692aa00 + ((0x1a9c2d25f8955000 + ((0xd4cb230fc4aa8000 + ((0xa7312c7e25540000 + ((0x385a03f12aa00006 + (0x35 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x1c3c2cb1a0b65 + ((0xd4d9285157e28 + ((0x6a70b2c7c25540 + ((0x35368963f12aa00 + ((0x1a9c2cb1e4955000 + ((0xd161658fc4aa8000 + ((0xa659094a9e540000 + ((0x3859646d2aa00006 + (0x35 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x1a9d2cb1f8955 + ((0xd4cb20ae54aa8 + ((0x6a738d057a5540 + ((0x35385963f158a00 + ((0x1bfc2cb1f8955000 + ((0xd4e1658d05aa8000 + ((0xa70b2c8ebf140000 + ((0xd85963f12aa00006 + (0x37 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x1a9c8cb1e4955 + ((0xc2cb238fc4aa8 + ((0x6a659178734140 + ((0x37185963f12aa00 + ((0x1a9c2cddf8955000 + ((0xc761658fc4aa8000 + ((0x32c9427e25540000 + ((0x382963f12aa00007 + (0x35 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x1a9b24b1e4955 + ((0xe1675a0953ca8 + ((0x6a659176825540 + ((0x3538596439f8a00 + ((0x1a9c2d25a0b65000 + ((0xd4e1659157e28000 + ((0xa70b2c7ca5540000 + ((0x185963f12aa00006 + (0x3a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x1b4c2cb1f8955 + ((0xd4e72c8f14aa8 + ((0x6a747857e25540 + ((0x38b6496448f2a00 + ((0x1a9b24b1e2955000 + ((0xd4e730afc4aa8000 + ((0xa6591b8c25540000 + ((0x398963c92aa00006 + (0x35 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x1a9c2cb1f8955 + ((0xd4e1690fc4aa8 + ((0x6a659185ca5540 + ((0x38785963f12aa00 + ((0x1c8c2cb1f8955000 + ((0xe459259113ca8000 + ((0xa70b147e25540000 + ((0x385963f11ca00006 + (0x35 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states4 (i : Nat) : Nat :=
  (states4Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys4Packed : Nat → Nat → Nat
  | 0, 0 => (0x5dce35466376d73 + ((0x8320fd5515fe81f + ((0xc73a32253c38679 + ((0xe32b21adfb7f24f + ((0x103b58e81aabc2cd + ((0x11bc014f06700bfd + ((0x27e6bf95d77ce1ea + (0x2b1426994ba11fc6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x2b41c7a8bbd67923 + ((0x2cf184f6aabfcdda + ((0x2d5d529b87c344c5 + ((0x31d2694786ff0f8d + ((0x339e2ef9e2cc5b26 + ((0x3453ebb4c754e850 + ((0x361ebf0c3dd98143 + (0x4d12b6ff698eee3e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x51bc69001c227d59 + ((0x5554245ba163db35 + ((0x55bd3c3ac3be3986 + ((0x55d3ba00c7b36a87 + ((0x586ea60e93b65c79 + ((0x58d697c94933b6ee + ((0x657c340bc5b28f4e + (0x6709509148793b1b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x77677deb81eee3cd + ((0x7a86e00885b3fbd9 + ((0x7a8d22b9ea0ba2fd + ((0x7d36409e365f5b20 + ((0x7dd5dfcfba107e3a + ((0x8481249fea50988e + ((0x8533e706d76667f9 + (0x88f3b0957a23f0f8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x8949d75891d9cd86 + ((0x8f8f0a6efe20784b + ((0x92104f538257dd85 + ((0x9360b1f60795beae + ((0x94ea692e8636cdd3 + ((0x94f8a5baad2ddd9b + ((0x9657a2c1d5c68d34 + (0x97c8a5696de7744b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x9a0d6de44c8df9f7 + ((0xa080c0ec9032db50 + ((0xa714a00c2120f00f + ((0xa7774606d60debe2 + ((0xab6503e0d83fd627 + ((0xacd5cf557f0e8753 + ((0xb41ca5b1a765533e + (0xba77b5cc02b6b980 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0xbad07f7b8084d878 + ((0xc1f377d962d34918 + ((0xcbccb2be5203e079 + ((0xce26fb4b68fbce8b + ((0xd5c2373774cac633 + ((0xd6a5933ef8fa6b68 + ((0xdab7eb7dad24614e + (0xdca34de2335ca1fb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0xdd4ad470186f4bd5 + ((0xde0bc2eb455b9f2c + ((0xe306143c04bdd395 + ((0xe3e684420acee28c + ((0xe7b04300718415b2 + ((0xe93a8de86db6486f + ((0xeeeb3a612978e8f1 + (0xf07305dde5e44e93 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0xf2df0dfd99debef5 + ((0xf43f16bda55d7738 + ((0xf72168c54a031e68 + ((0xfa13ecc2a0da7a13 + ((0xfd22ad0ecbb0f8d9 + ((0xfe59d8bbac347318 + ((0xfef4c243ae6f69c0 + (0xff721cd6fd2fd32f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys4 (i : Nat) : Nat :=
  (keys4Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states5Packed : Nat → Nat → Nat
  | 0, 0 => (0x35391963112a796 + ((0x1a9b24b12a7925b0 + ((0xd4e1658ee4a9e580 + ((0xa70b2c7e2542ac00 + ((0xb649643d2a796006 + ((0xbdcb1a0953cb0038 + ((0x8658d04a9e5801a9 + ((0x52c682b0f2c00e16 + (0x6a6f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x3532c68254f2556 + ((0x1a9b24b12a791cb0 + ((0xd4d9258fc4a9f580 + ((0xa6c942963f12ac00 + ((0x3649634160796006 + ((0xc2cb21cd03cb0035 + ((0xd258d04a9e5801a9 + ((0x92c6825450c00d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x1a996461a0955 + ((0x1a9b24b1a0ac3cb0 + ((0xd4d9258cc4a9e580 + ((0xfec92c68254f2c00 + ((0x32c6e3412a796006 + ((0xb24b1a0aa3cb0035 + ((0x16590f4a9e5801a9 + ((0x92c6a254f2c00d4e + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x353649fcb1f8956 + ((0x1b4b24dda0953cb0 + ((0xd4d92591d681e580 + ((0xfac92c68254f2c00 + ((0x3649634148796006 + ((0x963412a7920b0035 + ((0x9258ff681e580164 + ((0xf2c68254f2c00d4d + (0x6a6b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x35364963352a796 + ((0x1a9c2cb244fc4ab0 + ((0xd4cb231136825580 + ((0xcac92c68254f2c00 + ((0x364963f168796006 + ((0xb24b1c8d04ab0035 + ((0x1658d05b22d801a9 + ((0x8d04ca54f2c00d4e + (0x5925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x3a185963412a796 + ((0x1a9d0cb216953cb0 + ((0xda61658d04a9e580 + ((0x92591c68254f2c00 + ((0x38596395a0956005 + ((0xb24b220953cb0035 + ((0x9258e74a9e5801a9 + ((0xb2c7e3892ac00d4d + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x35364963a158796 + ((0x1b8bd4b1a0953cb0 + ((0xd4d9258eb6825580 + ((0xa7478568254f2c00 + ((0x3a1b24b1e4956006 + ((0xb24b1f8953cb0035 + ((0x9258da4a9e5801cf + ((0x92c4e254f2c00d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x35364963992a796 + ((0x1b8b24b1a0953cb0 + ((0xec6a70b2c7e25580 + ((0xa73f2c68254f2c00 + ((0x385ac4b1f8956006 + ((0xc2d3658fc4ab0035 + ((0x9258953c969801a9 + ((0x93768254f2c00d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x353859648df8956 + ((0x1a9b24b214953cb0 + ((0xd4e730ad04a9e580 + ((0xa6c92c62254f2c00 + ((0xd64963412a796006 + ((0xc24b1a0953cb0031 + ((0x9258d04a9e5801a9 + ((0x385963f12ac00d8d + (0x7375 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x1a9c2cb1f83f5 + ((0x1a9c2cb1f89539b0 + ((0xebea70b2c7e25580 + ((0xa6c92c6f254f2c00 + ((0x385963f12a3f6006 + ((0xb54b1a0953cb0035 + ((0x9259124a9e5801a9 + ((0x92c64254f2c00d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x35364963f12a0f6 + ((0x1a9c2cb1a0953cb0 + ((0xdc59258e84a9e580 + ((0xa6c92c86254f2c00 + ((0x385a43412a796006 + ((0xb2501f8953cb0035 + ((0x1659207e255801a9 + ((0x92c70a54f2c00d4e + (0x6a6e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x35363963412a796 + ((0x1a9b24b21cb93cb0 + ((0xe1e1658d04a9e580 + ((0xa7232c72b412ac00 + ((0x364963957e956006 + ((0xb24b1e6953cb0035 + ((0x925911659e5801a9 + ((0xb56963f12ac00d4d + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x35764963412a796 + ((0x1c8c2cb1a0953cb0 + ((0xd4e1658d057a5580 + ((0xa6c940682d0f2c00 + ((0x364963d92a796006 + ((0xc2cb1f8954530035 + ((0x91a0953c8f1801a9 + ((0x92c7e3b12ac00d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x35385963411c796 + ((0x1b3b24b1a0953cb0 + ((0xd4e1658e84a9e580 + ((0xa70b2c7e25504c00 + ((0x3649641da0796006 + ((0xcf4b1a0953cb0035 + ((0x9258d0559e5801a9 + ((0xb2c7e2541cc00d4d + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x38585963412a796 + ((0x1a9b24b1dc953cb0 + ((0xd4d9258d74a9e580 + ((0xa6c92c7c254f2c00 + ((0x359963412a796006 + ((0xc44b1a0953cb0035 + ((0x92590e681e5801a9 + ((0x92c68254f2c00d4d + (0x6d6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x35364963c92a796 + ((0x1d1b24b1a0953cb0 + ((0xd4d9282d04a9e580 + ((0xa70b2c7e254c6c00 + ((0x385963f12a866006 + ((0xc8cb1a0953cb0035 + ((0x92590f4a9e5801a9 + ((0xf2c7e254f2c00d4d + (0x6a6e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x35364963f152956 + ((0x1a9b24b1fcd03cb0 + ((0xd4d926ee14a9e580 + ((0xa6c92c8ab40f2c00 + ((0x37c963412a796006 + ((0xc0cb1f8953cb0035 + ((0x8258d04a9e5801a9 + ((0x92c68254f2c00d4e + (0x6f2c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x3532c68254f2326 + ((0x1a9c2cb216953cb0 + ((0xd4e3f0b2c7e25580 + ((0xa6c92c8da54f2c00 + ((0x364964792a796006 + ((0xb24b1e4c44ab0035 + ((0xce58d04a9e5801a9 + ((0x32c68254f2c00d4d + (0x7232 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x35383963412a796 + ((0x1d0b24b1a0953cb0 + ((0xda59258d04a9e580 + ((0xa6c92c72b412ac00 + ((0x3a1c2cb1f8956006 + ((0x963b1a0954530035 + ((0x9258953c931801a9 + ((0x93868254f2c00d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x35364963f12a746 + ((0x1c4b24b1a0953cb0 + ((0xd4e1658e14a9e580 + ((0xa7212c68254f2c00 + ((0x3819634168796006 + ((0xba4b1f8953cb0035 + ((0xb1a0bf57a55801a9 + ((0x8d04a9e4b8c00d4c + (0x6a65 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x353a3b23412a796 + ((0x1a9b24b1f8ac3cb0 + ((0xd4d92591b57a5580 + ((0xa6c92c682812ac00 + ((0xf64963f12a796006 + ((0xb24b1a0b53cb0037 + ((0x9258d04a9e5801a9 + ((0x92c8ebf0f2c00e4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x35371963412a796 + ((0x1a9ce59186953cb0 + ((0xd4d9268d04a9e580 + ((0x22c92c72b412ac00 + ((0xd64963f12a796007 + ((0xae4b1a0953cb0037 + ((0x72c8d04a9e5801a9 + ((0x93c68254f2c00d4e + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x35372963412a796 + ((0x1a9b24d9a0953cb0 + ((0xd4de658d04a9e580 + ((0xa6c92c7da54f2c00 + ((0x366963412a796006 + ((0xbd4b1a0953cb0035 + ((0x1658d04a1e5801a9 + ((0x92c68254f2c00d4e + (0x6e6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x3538596401a0796 + ((0x1a9b24b186953cb0 + ((0xe2ea70b2c7e25580 + ((0x92591c7e254f2c00 + ((0x35e963412a796005 + ((0xc2cb1f8951030035 + ((0xb1a0953c911801a9 + ((0x92c68254f2c00b24 + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x397a9c2cb1f8956 + ((0x1a9b24b1ee953cb0 + ((0xd4d9258d24a9e580 + ((0xa6c94868254f2c00 + ((0x36496340f22a6006 + ((0xcf4b1a0953cb0035 + ((0x9258d04a9dd801d2 + ((0x12c68254f2c00d4d + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x35364963192a796 + ((0x1b8b24b1f8953cb0 + ((0xd4d9258ed4a9e580 + ((0xa658d04c254f2c00 + ((0x37f963412a796006 + ((0xb24b1a0953cb0035 + ((0xb20ab94a9e5801c3 + ((0x34068254f2c00d4c + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x353649bbf12a796 + ((0x1c8b24b1a0953cb0 + ((0xd4d9258c04a9e580 + ((0xa6c92c682bd2ac00 + ((0x385963416c956006 + ((0xbd4b1d0953cb0035 + ((0xb22cd04a9e5801a9 + ((0x32c89a54f2c00d4c + (0x6a72 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x36f64963412a796 + ((0x1a9b2521a0af4ab0 + ((0xd4d9228d04a9e580 + ((0x1ec92c68254f2c00 + ((0x376963412a796007 + ((0xb24b1a08e3cb0035 + ((0x92590f4a9e5801a9 + ((0x32c68254f2c00e95 + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x35375963412a796 + ((0x1aeb24b1a0953cb0 + ((0xd4d9258e84a9e580 + ((0xa70b2c4a9e492c00 + ((0x55e963412a796006 + ((0xc2cb1f8c74ab0038 + ((0xb1a0953c889801a9 + ((0x364a13f12ac00b24 + (0x74b5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x38564963412a796 + ((0x1a9c2cb1f8953cb0 + ((0xe159290d04a9e580 + ((0xa70b2c7e2551ec00 + ((0x32c68254f2506006 + ((0xb24b1a2953cb0035 + ((0x1658fc4a829801a9 + ((0x92c70a54f2c00d4e + (0x6d2c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x35385963412a366 + ((0x1a9b24b226e54ab0 + ((0xd4d6e58d057a5580 + ((0xa6db2c68254f2c00 + ((0x32c82b412a796006 + ((0xc8cb200d03cb0035 + ((0x76bcd04a9e5801a9 + ((0xb2c682d0f2c00d4e + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x353a4963412a796 + ((0x1ccb24b1a0953cb0 + ((0xe159258d057a5580 + ((0xa73b6468254f2c00 + ((0x392963412a796006 + ((0xb24a9a0953cb0035 + ((0x6258e568255801a9 + ((0x8d04a9e426c00d4e + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x35385becb1f8956 + ((0x1a9b24b174953cb0 + ((0xd4d92590b4a9e580 + ((0xa6c94885a54f2c00 + ((0x39e963f12a796006 + ((0x96419a0953cb0035 + ((0x9286d04a9e5801a9 + ((0x92c80395a0c00d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x35364963552a796 + ((0x1cfc2cb1a0953cb0 + ((0xd4e1658cb4a9e580 + ((0xa658c44aa28f2c00 + ((0x364963c12a796006 + ((0xb24b1ecb43cb0035 + ((0x1692d04a9e5801a9 + ((0xb2c933f12ac00d4e + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x3532c8c3412a796 + ((0xd4e16589512a8 + ((0xd4d9258e14a9e580 + ((0xa6c92c873f0f2c00 + ((0x36468254f24e6006 + ((0xb24b1de953cb0035 + ((0x1658d059a55801a9 + ((0x92c85abd2ac00d4e + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x35385963412a7b6 + ((0x1a9963412a792c30 + ((0xd4e1658fc4aa2d80 + ((0xa72d85963f12ac00 + ((0x364963c9a0956006 + ((0xc8cb1f8953cb0035 + ((0x9258d03c8ad801a9 + ((0xf2c68254f2c00d4d + (0x6a72 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x35364963412a376 + ((0x1a9b24b22afc3cb0 + ((0xd4e169b2c682d980 + ((0xa7312c68254f2c00 + ((0x5649642d2a796006 + ((0xb24b226953cb0038 + ((0x1680d04a9e5801c8 + ((0xb2c7e3052ac00d4e + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x35364963e52a796 + ((0x1a9c34b1a0953cb0 + ((0xea59258d04a9e580 + ((0xa70b2c682544cc00 + ((0x3649634128796006 + ((0xd4cb1f8950728035 + ((0x1658fc4aa0d80000 + ((0x92c80340f2c00d4e + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x35385963f1d4956 + ((0x1b4b24b1f8953cb0 + ((0xd4d9258e36825580 + ((0xa6c92c7e3952ac00 + ((0x32c85c152a796006 + ((0xb24b1f8950d30035 + ((0x1658fc4a9ad801a9 + ((0x92c681e490c00d4e + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x3532c682752a796 + ((0x164963412a792b30 + ((0xb255e58d04a9e580 + ((0xa70b2c763412ac00 + ((0x364a03d92a796006 + ((0x963412a792eb0035 + ((0xb1a0953c93d80164 + ((0x92c80340f2c00d4c + (0x722c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x3536496254f23a6 + ((0x1a9ce591f8953cb0 + ((0xd4e1658fc5fa5580 + ((0xa6dd2c68254f2c00 + ((0x7a9c2cb1f8956006 + ((0xbd4b1f8953cb0037 + ((0xc258d04a9e5801a9 + ((0x92c4a9e492c00b24 + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x35364964092a796 + ((0x1a9b44b1a0953cb0 + ((0xd4e1658c54a9e580 + ((0xa6c92c8ca54f2c00 + ((0x385963f12a526006 + ((0xaf4b1f8953cb0035 + ((0x9b0b2c7e255801a9 + ((0x92c7e254f2c00d4e + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x35364a43f12a796 + ((0xd4d9258f24aa8 + ((0xd4e1658d054a5580 + ((0xa6c9427e3892ac00 + ((0x585963412a796006 + ((0xb24b1a0ac3cb0034 + ((0xb21d04681e5801b8 + ((0xb2c7e2e52ac00d4c + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x353749bb412a796 + ((0x1a9c2cb1f89512b0 + ((0xd4e9658d04a9e580 + ((0xa6c92c682a12ac00 + ((0x3649634168796006 + ((0xb24b1f8953cb0035 + ((0x9258fc57a55801c8 + ((0xb2c7e2d92ac00d4d + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x35364a6d09f8956 + ((0x1a9c2cb1f89537b0 + ((0xd4cb22cfc4a9e580 + ((0x2f8b649644cf2c00 + ((0x3648a3f12a796007 + ((0xb23412a792db0035 + ((0xb1a0953c879801a9 + ((0xb2c7e25414a00d4c + (0x30 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x353649dcb1f8956 + ((0x1a9c2cb1ead04ab0 + ((0xd4e16852c7e25580 + ((0xa6c92c67a54f2c00 + ((0x385b24b1f8956006 + ((0xb2545a0953cb0035 + ((0x9258d04a9e5801a9 + ((0x32c7b254f2c00e7d + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0x353649632d2a796 + ((0x1a9b24b1be953cb0 + ((0xd4e71a095451e580 + ((0xa70b2c682b0f2c00 + ((0x564963f12a796006 + ((0xb24b1d2953cb0038 + ((0x9292d04a9e5801a9 + ((0xb2c7e3412ac00d4d + (0x6a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0x37d85963412a796 + ((0x1a9b24b12a792530 + ((0xd4d9258d84a9e580 + ((0xa6c92c88b40f2c00 + ((0x364964052a796006 + ((0x96415f8953cb0035 + ((0x9258d03c91d801a9 + ((0xd64963f12ac00d4d + (0x6a6f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0x37b64963412a796 + ((0x1c8b24b196953cb0 + ((0xd4d9258ec5ca5580 + ((0x32c92c7e254f2c00 + ((0x385963f1e8956007 + ((0xc2d6e58fc4ab0035 + ((0x370b2c7e255801a9 + ((0x385963f12ac00d4e + (0x74b5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0x35365963412a796 + ((0x1a9b24a9f8953cb0 + ((0xb24b1a0953c8cd80 + ((0xa6c94068254f2c00 + ((0x385963f12a2f6006 + ((0xbc4b1a0953cb0035 + ((0x16592068255801a9 + ((0x92c8c3412ac00d4e + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0x37185963412a796 + ((0x1a9cce1658fc4ab0 + ((0xd4e1658fc4a99d80 + ((0xa6c94768254f2c00 + ((0x164963412a796006 + ((0x96411a0953cb0038 + ((0xa70b2c682d9801a9 + ((0x5a168254f2c00e2e + (0x75fa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x353859bb412a796 + ((0x1a9c2cb188953cb0 + ((0xc761658d04a9e580 + ((0xa6c92c763412ac00 + ((0x3859634144956006 + ((0xb24b1a0a74ab0035 + ((0x926ad04a9e5801a9 + ((0xf2c7e254f2c00d4d + (0x6a72 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0x3a56494b412a796 + ((0x1a9b24b1a0a14ab0 + ((0xd4d9258d05725580 + ((0xa70b2c86254f2c00 + ((0x3649647d2a796006 + ((0xba4b1a0953cb0035 + ((0xca58d04a9e5801b4 + ((0x385963f12aa00d4c + (0x35 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0x35382963412a796 + ((0x1a9b24b200fc3cb0 + ((0xd4d9258c54a9e580 + ((0xa74d64963f12ac00 + ((0x364963812a796006 + ((0xbbcb1a0953cb0035 + ((0xa70afc4a881401a9 + ((0x92c7d254f2c00006 + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0x3532c8c415a0956 + ((0x1c5cf4b1a0953cb0 + ((0xd4d9258d0519e580 + ((0xa70b2c7b254f2c00 + ((0x32c4a9e49e496006 + ((0xb24b1a0953cb0035 + ((0x1658d04a9d9801a2 + ((0xf2c7e254f2c00d4e + (0x592a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0x35385963f1d8956 + ((0x1a9c2cb226fc4ab0 + ((0xe2d9258d0499e580 + ((0xa7432c682bd2ac00 + ((0x381963412a796006 + ((0x963f12a7927b0035 + ((0x9258d04a89d801a9 + ((0x92c5da54f2c00d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0x35364963958e956 + (0x1a9b5cb1a0953cb0 <<< 64))
  | _, _ => 0
private def states5 (i : Nat) : Nat :=
  (states5Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys5Packed : Nat → Nat → Nat
  | 0, 0 => (0x1a201f3d73f31d4 + ((0x25f60954af4590d + ((0x320762fe386a346 + ((0x37215d4af01622c + ((0x523329c060ad3ef + ((0x541253db453fce3 + ((0x58da1741a096a96 + (0x58e052a9804f9e9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x60026828a7bca70 + ((0x617b73a0cab6693 + ((0x61d3cccda2e3c84 + ((0x66542fbae41cb7b + ((0x69d61136db5472d + ((0x7130c3a20fb3e83 + ((0x76863c6ed2ed2f1 + (0x8269c952d796fb5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x8320fd5515fe81f + ((0x9476290860988e4 + ((0xab1441ef405d936 + ((0xad119c904aa9809 + ((0xafa950e35a7e46a + ((0xb034020d000c205 + ((0xb5cbdfb123f661f + (0xb6fc9a125e00519 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0xb7036f8ce3e6642 + ((0xbb77aedd5442d3d + ((0xc3e535c543a576a + ((0xdaf5603ec5b3e81 + ((0xde1cdfd783f6b2f + ((0xf0664e3f604822a + ((0xf8e08978ad80c71 + (0x10fe81792e05bbc8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x11784a315798eaf7 + ((0x1181cbacb43b7dcc + ((0x11e4e46bbf2746c4 + ((0x126d959d48626aa7 + ((0x139def8ddfd68743 + ((0x1452dc6829291e00 + ((0x150eb7e8ee8b62f6 + (0x155fa3bd991fd2e9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x158f5ed0eb5c11f3 + ((0x159f83f0b8274d1c + ((0x1636e55ed06ebbcd + ((0x166771870ea6a586 + ((0x16dda5c7545d57b3 + ((0x176a3b9ca56b118a + ((0x176ab237a57ff305 + (0x17822699a9036b12 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x183d289ccd9b9c06 + ((0x19a4993b667d271d + ((0x1b008cc39a2c8abc + ((0x1bf2252abcbd438d + ((0x1c4153d423f2ad21 + ((0x1c4874c93a05d28b + ((0x1c5ef28f3dfb038c + (0x1c9877c911d678a8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x1cb4d6d3673ccc05 + ((0x1d5df6a15481b618 + ((0x1db9b94dfab64fbf + ((0x1ec8f6b7949c2d12 + ((0x1faf54eb499f6db4 + ((0x2060d379574ac7c0 + ((0x20aa17b83163476e + (0x214bb47b56b3a05d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x21c9740f8a5a5195 + ((0x21e1c38855fcb25c + ((0x22269ed725b5b867 + ((0x2265138b0b361055 + ((0x22bc7feffd825189 + ((0x248958e0896fd861 + ((0x25475d53316df017 + (0x2550c9a3d936eed4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x25643f13a8984731 + ((0x263b49377fff1787 + ((0x26a436223c577d98 + ((0x27cefe4036edcb16 + ((0x28a7e2d129e6a9e3 + ((0x28efa78094d8a812 + ((0x2a5e530a5ec631ac + (0x2b020208e4daac39 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x2bb57740008d2b7b + ((0x2bcb1eec51de2eed + ((0x2c53bcad9c13c93a + ((0x2c98fbceae0af965 + ((0x2d2b27ac5d5ce730 + ((0x2d94891fbec0d420 + ((0x2fc9e931736b2689 + (0x326da732337486b5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x32c5ca448d06636e + ((0x32fd04d5e012cf0a + ((0x32fffdb158d9ea0b + ((0x331533dbe6dad370 + ((0x33a9c08c40ecc333 + ((0x347decbf979ab36b + ((0x3483ff82ba10aeba + (0x3585577b2284e238 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x35e933c009e6637e + ((0x360ebdfd83b068d1 + ((0x3660f690561b9b89 + ((0x3723aa2d969d349a + ((0x3724dd360a494d52 + ((0x379c14eb5ee66a23 + ((0x380289ff4993fe81 + (0x38448a77a33ee3aa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x385e2dc5b52f4327 + ((0x39adce6c56a0da3c + ((0x3ac0e4f89970420f + ((0x3c1cf699be2ba42d + ((0x3c9c067507d0dd9c + ((0x3ca10baea745f00a + ((0x3d0252905704669e + (0x3dbbd418d85e0b79 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x3ec8f4431e36dd6b + ((0x401b15dba9fafd84 + ((0x40721e1ca33f84d4 + ((0x41185b4860533c02 + ((0x4193a4747ed1c0f4 + ((0x4220e446ee6cd7b6 + ((0x440dabe5e76f98c1 + (0x4424267be7d2e71b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x4461185e3058173f + ((0x44e81a617a578396 + ((0x471ec30997b76247 + ((0x4756b8dbe318859a + ((0x47ad8e8c9833d360 + ((0x4802ad00e45baaaa + ((0x48575da6d8b3c05d + (0x4890f0f74f8a3f96 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x48a7eb8b5667bf55 + ((0x4ace8a3a1ccf68d8 + ((0x4c50f7e69cf95421 + ((0x4c8c43d9776e359e + ((0x4d2a4cfff7e8b533 + ((0x4e02a46b5f9ad1e1 + ((0x4e7b2fe244fcba69 + (0x4e7f9eab908a8b5c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x4ec09df21d9b17ab + ((0x4edad6bfbc54bff1 + ((0x4f09373d1cc91769 + ((0x4f7ee923f06b89fd + ((0x51cdb1ffdc416094 + ((0x51d39e2f4134a3d0 + ((0x51e75c8c39e79317 + (0x52464c12162de48e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x52529268ffd8db3f + ((0x5289fe7cb1d06c31 + ((0x5331850a96e3160b + ((0x53d845731ad1b1f1 + ((0x544fe2563d4c939e + ((0x54b6429e02631e4d + ((0x54dbc001b931ac4a + (0x54fa8995a6b206d8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x552c13dfcf588037 + ((0x56978d21e428a6e9 + ((0x56d062579823e2b1 + ((0x57429fff0c7c503d + ((0x5791c5793777325b + ((0x580cebbae502a1c0 + ((0x58ea1442a267a97b + (0x58ea2896f7f6b20a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x58ecc4d683319dcb + ((0x59ebea847ddd57b3 + ((0x5a14c0c7f4a8f699 + ((0x5a6621a019e8f86a + ((0x5b75a1bcfc7e66d8 + ((0x5b83de49237576a0 + ((0x5bb3e0391131c783 + (0x5ce2db504c0e2639 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x5d246f88c74bb8a8 + ((0x5d3a21cf718b0498 + ((0x5d52e7810f8766b2 + ((0x5e1be4844ca3ebd5 + ((0x5e53ddf7e42f0d50 + ((0x5f04346c592b73b1 + ((0x5f213e82ec2a12a5 + (0x5f45b87d37ff9f13 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x60dbff94690a77fa + ((0x613caf54e3291b75 + ((0x616673f4bf298ee3 + ((0x6281700f0ef5278d + ((0x645cc14f2fd8fb54 + ((0x650c61322a4dfa30 + ((0x65dd95e562bf3dd2 + (0x65ef69b6b0727d63 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x6649638a3fc2b4bd + ((0x66dea1e49db37b1e + ((0x66ecec21eae1583a + ((0x670bf97b067a7455 + ((0x672fc684c8cf28b1 + ((0x6798db55a9846f41 + ((0x683bbed43f8ae9b8 + (0x68c5be981852892b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x6936b7ce7e3537be + ((0x698b0b12e6ac9713 + ((0x69ed5a7d79bb82ea + ((0x6a25c75823d1416e + ((0x6a309a74effd4989 + ((0x6a3e67233db6382f + ((0x6bce7ac207727d4c + (0x6c8a3fe89acbcb1e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x6d860835e78480b7 + ((0x6e027e954c5584e7 + ((0x6eb42efbcdb051ff + ((0x6efc996361b65ff7 + ((0x6f0acffaf5d8f13b + ((0x6ffa9d5d1f4e4449 + ((0x70cfa644c210c9fc + (0x71885f0b16617f38 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x71f03c6f4e876f2c + ((0x73095da94a24c30f + ((0x73133328d0b60f67 + ((0x735b963c1c8ff5c7 + ((0x737642e3fc418b61 + ((0x7402273e71e00d52 + ((0x741d29a7949c167c + (0x7451b7d68456c521 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x745409ceca886f91 + ((0x74bb9efc280eae0a + ((0x74db72de2ce333f6 + ((0x74f0827fec24f3e5 + ((0x7540af93094d849c + ((0x7558cd717ba39d65 + ((0x75f4b91b6f240882 + (0x76d37dd216d3b0ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x773ddb19b50b6048 + ((0x77793c4f524bc0dd + ((0x77bb84a45fe49c4d + ((0x7902ca4ece0f3391 + ((0x7a2d9bdb9527d72f + ((0x7b0de2d98b1d2f7f + ((0x7b335631c558e5ec + (0x7b9fbf6ae0b41d3e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x7bc393eee4ab37a9 + ((0x7c6fa6e049b1fdbc + ((0x7d239caef029efec + ((0x7d8238a45701d998 + ((0x7db232c588819606 + ((0x7ddb4c5764a750a6 + ((0x7e11d20682a18871 + (0x7e36c875dd28c9cf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x7ea8e6ef139365f7 + ((0x80275048bacccc68 + ((0x802dcf2e5f411d72 + ((0x80fdac1cc75211ef + ((0x81e04d54c96d93b3 + ((0x8280f19ed240307a + ((0x85067142b506dbdc + (0x85fec7ee218e5e36 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x8621a19cf2da3068 + ((0x86220982991f8d03 + ((0x86596b92e8e8a445 + ((0x869c6956048a3c56 + ((0x87052e4169becfdf + ((0x87a2b1e984e3d633 + ((0x897acbd58031280c + (0x89bdb5fe1b9ac1c1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x8ab2cb2315bb719c + ((0x8ac89950db6d9720 + ((0x8bd5766b82c91a2f + ((0x8d357f2b8e47d272 + ((0x8d4593a29f19bed9 + ((0x8db48490609ca14e + ((0x8e2b3bb70c660273 + (0x8e568a1108b637c1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x8e8ca671f389ed7c + ((0x8ea94d297bbda97e + ((0x8ed51b03c3c06045 + ((0x8f7b53a5622e19c7 + ((0x8fee2c1e5f29886f + ((0x91588637d9f97c9b + ((0x915ab6fd4bb5cc71 + (0x915b3e2eeb26c2b6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x91c2a8b8013326e6 + ((0x920f7159229d942f + ((0x93cb02035e983cef + ((0x94b233d9df436790 + ((0x9509e4b7ce06a3eb + ((0x959a94441c1b4562 + ((0x95df3020e75f7eac + (0x966b4e0f870686cb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x96796c7db57d597e + ((0x96be30efc09e1fee + ((0x97bb26c00d76f93c + ((0x97fcecf5274e55b2 + ((0x9834493c4e511ca6 + ((0x98a734f4dc2f7979 + ((0x99689c48fe5f60e0 + (0x9b018be3e35ce70b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x9b9e8c4e2e5a614f + ((0x9d30cbcd6f42046d + ((0x9db464a2385f317a + ((0x9e6844fa7db1ff46 + ((0x9ed34bc24f21c8ad + ((0x9f58687eea1fdd86 + ((0x9ff561800078ab13 + (0xa029da223742339d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0xa143240c236bfa53 + ((0xa194e886643ac0a9 + ((0xa28b904f76df1c94 + ((0xa2ce2d8d4b833b55 + ((0xa2d8359129339810 + ((0xa30facf130c2c3fb + ((0xa32d065a7b672728 + (0xa344033606370efb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0xa3c2769a0179d500 + ((0xa3d60cfe8eb6e4da + ((0xa443f6802c1ddf76 + ((0xa47ccd6712a580c0 + ((0xa4f0052833e424b7 + ((0xa94c539fcf7ca466 + ((0xa9a0ee5b81867a5c + (0xa9c0d79fe0ff45a6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xa9c2b0a285cbc66f + ((0xaa20657661782fe9 + ((0xaa3a9c4f45c8b286 + ((0xaaa562d7e4f6ba9d + ((0xab4f1fc9b8e3c978 + ((0xaca24bf87cd95212 + ((0xad061027ef837464 + (0xad87a247380948df <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xae000e96745c2fdb + ((0xafc5c676e3fde174 + ((0xb01452d78dc61465 + ((0xb1f91104cb6bc01d + ((0xb2239988a6c54764 + ((0xb5b0e9262221c8ff + ((0xb5b358c2f73c53f2 + (0xb5fd69fa94838dcf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xb61a1198494203ce + ((0xb622518cee5ecb18 + ((0xb79136aa8a91183d + ((0xb79c4c38f3abe881 + ((0xb7a75a6df1c85e58 + ((0xb7d44e78c0a2f780 + ((0xb8194ea5bbe1c755 + (0xb96a468c102657fa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xbaca4f4c1ba5103d + ((0xbad07f7b8084d878 + ((0xbb08c3eb981f9648 + ((0xbb63736335bcfb83 + ((0xbd6d358ea2500886 + ((0xbddf9a99c238b5d1 + ((0xbef67f78f2b56637 + (0xbf3230ae604e396c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xbfee59aa2b8fea23 + ((0xc017c30de83da72c + ((0xc235e84749d93d7e + ((0xc28a6ab0c802b5c1 + ((0xc2f96799e802b874 + ((0xc3ade59d41f891de + ((0xc4001e301463c496 + (0xc41acad7f4155a30 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0xc4422042e4045831 + ((0xc48b0164e0295da0 + ((0xc4c1b19b8c6fe54b + ((0xc4f4a47648accd4b + ((0xc57ffad224b702c5 + ((0xc5a4e2e82c6868ee + ((0xc697d42eaf031060 + (0xc6cfc8d75ef602be <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0xc7db6abe788b1e5c + ((0xc85923e83a09e5c7 + ((0xc96aa34fe7cd713d + ((0xc9bbde25d0bc4e96 + ((0xca85d4d107ee60b1 + ((0xcb074c38710de169 + ((0xcba3ecd5423203bc + (0xcbbd3b1559bdc739 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xcbcfbaaf8a34ba83 + ((0xcbe7649431caeb2d + ((0xcc377e9d43221c17 + ((0xcc4cc2e4bf952ea6 + ((0xcc681be2dc7f0678 + ((0xce3cf4d7c2c15d25 + ((0xce5556a9122a26af + (0xd042d7be67ab0323 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xd0b4b65825e6e443 + ((0xd0b690628d6d7805 + ((0xd13df43c9f1245e4 + ((0xd17a036b482e7d62 + ((0xd1aac5937df318ab + ((0xd284d548c1416282 + ((0xd2e26b6de94cd9a6 + (0xd326f21c1359fb87 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xd4edabe8c14a8403 + ((0xd61359c0bc06f467 + ((0xd68f5b73a40e4b24 + ((0xd6c6917690f35bd2 + ((0xd736d8c71456913e + ((0xd7580dc34a9f885c + ((0xd7aded8e461ce61d + (0xd7be72a153fa8ccd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xd7fce4fa63dc6077 + ((0xd84739dd7cb7a502 + ((0xdb2c42f6c939a838 + ((0xdcf0012bc6ed0551 + ((0xdd6626fef2024622 + ((0xdf05d853dab06233 + ((0xdf25613d7b9757ba + (0xdfd8d6a8bf6f89db <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xe06356f58e0d5bda + ((0xe0d9d59cec73fba8 + ((0xe1f3bae5819cdbd9 + ((0xe2750dc58647717c + ((0xe2f83f41fc01a829 + ((0xe3ae922b239856a1 + ((0xe4407d4acbf5c1f4 + (0xe44d6781fef046cb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0xe45114cf903f461f + ((0xe56a73df44c1b617 + ((0xe5c1e044370df74b + ((0xe7a00283ab6b14db + ((0xe800a304a0fc8085 + ((0xe8bed00ecef56bb7 + ((0xe9560defb05e47ea + (0xeba613d7db30b5da <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xec6739b04b04d58c + ((0xed2a664b5669fd0c + ((0xeef509e30684da6b + ((0xef9e5c22e7969f27 + ((0xf19f5f27c1e8b8cb + ((0xf1d42a396bbf5fd1 + ((0xf1dba221d93f5380 + (0xf2df0dfd99debef5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xf363c6babab62978 + ((0xf3e88b29fe0addca + ((0xf48bd6565105727b + ((0xf513ee5182562193 + ((0xf664cdad2a603385 + ((0xf7ec690357b670c7 + ((0xf7f3f32121daf32c + (0xf85da1d5fd46a892 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xf8f36565708a9463 + ((0xf96ce0a3d49d039c + ((0xf9f08de958485b2d + ((0xfa2a3d8a43d4f314 + ((0xfa3dbb8a6bb47908 + ((0xfa67d53a68c462c4 + ((0xfad6a6331df5ce82 + (0xfadf24433d9c8155 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xfb49eacbdcca896c + ((0xfc91e29407a61d9a + ((0xfce18d2dba15166a + ((0xfd25a3c151ee28b4 + ((0xfd5e1c7767c70312 + ((0xfdaa981be7574333 + ((0xfe48e92ce2d2c29c + (0xfe4e00e83dbcb98f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xfea3508e3e43de4d + (0xfed93183c347f22d <<< 64))
  | _, _ => 0
private def keys5 (i : Nat) : Nat :=
  (keys5Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states6Packed : Nat → Nat → Nat
  | 0, 0 => (0xa6c92c68254f2147 + ((0x364a84b1a0953cbe + ((0xb24b1a095439e5f5 + ((0xf6c92c68254f2fa9 + ((0x93b963412a797d4d + ((0x963412a791a3ea6c + ((0xa58d04a9e5f5364 + ((0x8fc4aa08f2fa9c2d + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xa70b64963412a797 + ((0x364963412a791dbe + ((0xd4d92852c7e255b5 + ((0x9258d04a9e8f2e00 + ((0x92c933412a797d4d + ((0xba4b1a0953cb6a6c + ((0x9258d0561e5801a9 + ((0x92c68254f2e00d4d + (0xda6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x2f53649644d2a797 + ((0x37eb24b1a0953cbf + ((0xb24b1a0ac4a9e5f5 + ((0x2ec92c68254f2fa9 + ((0x92c682550a797e97 + ((0x964a1a0953cbea6c + ((0xb1a095459e5f5364 + ((0x92c68254f2da9b24 + (0x6fac <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0xa6c92c7e254f2637 + ((0x396b24b1a0953cbe + ((0xb24b1f895431e5f5 + ((0x16b72c68254f2fa9 + ((0x94068254f2737d4e + ((0xb24b1a0953cbea6c + ((0x1658d04a9e5f9da9 + ((0xb2c68254f2fa9c6e + (0xe96a70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xa6c92c77254f26f7 + ((0x364963413e953cbe + ((0xb24b1a095401e5f5 + ((0x9258d04a9e458fa9 + ((0xd64963412a797d4d + ((0x9634172953cbea73 + ((0xb1ecd04a9e5f5391 + ((0x8bf5ca54f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xa6c92c683052a797 + ((0x385963412a7917be + ((0xb258a58d04a9e5f5 + ((0x9258d04a9e4a8fa9 + ((0x92c6cb412a797d4d + ((0xaecb1a0953cbea6c + ((0xb1a095419e5f5364 + ((0x8ea68254f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0xa73385963412a797 + ((0x3a1b24b1f8953cbe + ((0xc2cb1a0953c99df5 + ((0x9258d04a9e400fa9 + ((0x52c68254f26b7d4d + ((0x963412a7908bea6f + ((0x9258d04a9e5f5364 + ((0x8d04a9e41afb0d4d + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x37164963412a796 + ((0x364963b9a0953cb8 + ((0xb24b1a0953c9adf5 + ((0x46c92c68254f2fa9 + ((0x92c72b4172957d4e + ((0x963412a7901bea6c + ((0xb1a095479e5f5364 + ((0x93768254f2dd2b24 + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x35364963112a796 + ((0x367b24b1a0953cb8 + ((0xd4d9258d04a9e5f5 + ((0x92590f68254f2fd9 + ((0x92c682fd2a797d4d + ((0xd0cb1a0953cbea6c + ((0xce58d04a9e5fafa9 + ((0x92c68254f2fa9b24 + (0xddea6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0xa6c92c843412a797 + ((0x1a9b24b1a0953cbe + ((0xb252e58d04a9e5f9 + ((0xa70b2c68254f2da9 + ((0x92c68254f2577006 + ((0xb24b1f8953cbea6c + ((0xb1a0953c949f8ba9 + ((0x92c68254f2fa9b24 + (0xd4e9ac <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0xa6c92c7e254f2207 + ((0x364964a5a0953cbe + ((0xb24b1d0953c9adf5 + ((0x9258d04a9e480fa9 + ((0x92c7eb412a797d4d + ((0xb24b1f8953cbea6c + ((0xb1a0ce4a9e5f97a9 + ((0x8d04a9e4e0fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0xa7032c68254f2737 + ((0x1a9c2b412a791036 + ((0xb24b1a0bd4a9e5c0 + ((0xa6c92c68254f2fa9 + ((0x944963412a797e16 + ((0x96499a0953cbea6c + ((0xb1a0b94a9e5fa564 + ((0x91368254f2fa9b24 + (0xd4e165 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0xa6c92c68254f2257 + ((0x1a9b24b1ec953cb6 + ((0xd0cb1a095451e5c0 + ((0xa70b2c4a9e45eda9 + ((0x92c682d92a797006 + ((0xb24b226953cbea6c + ((0xb1a0953c9bdf5396 + ((0x8d04a9e412fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0xa6c92c68254f2457 + ((0x364963412a79303e + ((0xc2cb1a0953c855f5 + ((0xa73d2c68254f2da9 + ((0x564963412a797006 + ((0x963412a790536a6f + ((0x9258d04a9e5c0164 + ((0x92c68254f2fa9c4d + (0xed6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0xa72b64963412a797 + ((0x364af4b1a0953cbe + ((0xb24b1a0953e9e5f5 + ((0x92852c68254f2fa9 + ((0x955963412a797d4d + ((0x9634172953cbea6c + ((0x86c8d04a9e5f9164 + ((0x92b68254f2fd2d4e + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x35364963b92a796 + ((0x364963412a793538 + ((0xb7d9258d04a9e5f5 + ((0x9258d04a9e4befa9 + ((0x92c7e31d2a797d4d + ((0x68254f2200536a6c + ((0xb1a095499e5c0164 + ((0x95b68254f2fa9b24 + (0xd4e72c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0xa6c92c7e2551e797 + ((0x1a9b24b21cd03cb6 + ((0xb24fe58d04a9e5c0 + ((0x928d2c68254f2fa9 + ((0x364963412a797d4d + ((0x963f12a79053f2b5 + ((0xb1a0953c8d9f5364 + ((0x90e68254f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x35391963412a796 + ((0x36cb24b1a0953cb8 + ((0xd4d92590f4a9e5b5 + ((0xa6c92c68254f2e00 + ((0x952963412a797e0e + ((0x96254f22f0536a6c + ((0xb1a0a54a9e5c0164 + ((0x92268254f2fa9b24 + (0xd4e165 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x4f5364963412a797 + ((0x385b24b1a0b64abf + ((0xb250258d04a9e5f5 + ((0x9258f468254f2fa9 + ((0x95b963412a797d4d + ((0xb24b1a0953cbea6c + ((0x9258d04a9e5f538d + ((0x8d04a9e410fd2d4d + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x5b5364963412a797 + ((0x364963412a7929bf + ((0xb24b1a095441e5f5 + ((0xc2c92c68254f2fa9 + ((0x964963412a796d4d + ((0x963412a7917b8036 + ((0x9258e568255b5364 + ((0x92c7e254f2e00d4d + (0xd4e16c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0xa6c92c743412a797 + ((0x5bbb24b1a0953cbe + ((0xd4e1658d04a9e5fa + ((0x66c92c68254f2fd8 + ((0x92c6825504797d4e + ((0x963412a791abefac + ((0xb1a0953c86df5364 + ((0x8d04a9e4cefa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0xa6c92c933f12a797 + ((0x364963412a790cbe + ((0xd4d9258953c895b5 + ((0x169b2c68254f2e00 + ((0xb64963412a797d4e + ((0x96415a0953cbf5f8 + ((0xb1f8d04a9e5f5364 + ((0x92368254f2fa9c2c + (0xd4e165 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0xa6e92c68254f2637 + ((0x3649634166953cbe + ((0xb24b1a0953d9e5f5 + ((0x925b2c68254f2fa9 + ((0x92c68254f2387d4d + ((0xc2cb1a0791fb6a6c + ((0x9258fc4a9e5c01a9 + ((0x96468254f2da9cb5 + (0x6a73 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0xa70b2c68254f2737 + ((0xfa9c2cb1a0953cbe + ((0xb24b1a0953c81dfa + ((0x9258d04a9e438fa9 + ((0x92c89ae52a797d4d + ((0x963412a791fbea6c + ((0x9258953e9e5b5385 + ((0x8d04aa04f2e00d4d + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0xa6c94d963416c797 + ((0x364963412a7907be + ((0xd4dea58d04a9e5b5 + ((0x9258d04a9e430e00 + ((0x364963412a797d4d + ((0xc2cb1a0952937575 + ((0x7a58d04a9e5801a9 + ((0x8d04a9e4d0e00d4d + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x35364963412a796 + ((0x3649642da0953cb8 + ((0xb24b1a0953c899f5 + ((0x9258fc4aa0cf2fa9 + ((0x92c682692a797d4d + ((0xb2521a0953cb6a6c + ((0xb1f8ea4a9e5c01a9 + ((0x8f64a9e4e6fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0xa6c92c68254f2717 + ((0x1a9b23412a791036 + ((0xc2d5a58d04a9e5c0 + ((0x9258d03c8fc14da9 + ((0x92c8034172797005 + ((0x963412a7911bea6c + ((0xb1f8953c9adf5364 + ((0x32c68254f2fa9b24 + (0xd4d927 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0xa70b2c6825514797 + ((0x3649f4b1a0953cbe + ((0xb24b1c2d04a9e5f5 + ((0x9258ec68254f2fa9 + ((0x8d04a9e4a44f7d4d + ((0x9644da0953cbea65 + ((0x9258d04a9e5b5364 + ((0x92c682bd2ac00e45 + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x35385963416c956 + ((0x38ab24b1a0953cb8 + ((0xc2cb1a095411e5f5 + ((0xb1a0953c85414da9 + ((0x93768254f2637004 + ((0xb24b12a7917b6a6c + ((0x1658d04a9e5c01a9 + ((0x8fc5fa54f2fa9b25 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0xa70b2c68254f20e7 + ((0x3649d4b1a0953cbe + ((0xd4d9258e84a9e5b5 + ((0x9258d04a94814c00 + ((0x364963f12a797005 + ((0x963412a7e3cbeef5 + ((0xb1a0953c855f5364 + ((0x8953c94892fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x353644a9e45e206 + ((0x1c2b24b1a0953cb0 + ((0xd4e1658fc4a9e580 + ((0x9258d04a9e47ae00 + ((0x92c7e254f2527d4d + ((0xb24b1a0953cbea6c + ((0xb1a0b84a9e5f538c + ((0x8d04a9e4ccfa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0xa70b2c68254f2637 + ((0x385963412a863cbe + ((0xc5d9258d04a9e5f5 + ((0x9258d04a9e424fa9 + ((0x92c682a52a797d4d + ((0x96415a0953cb6a6c + ((0x9258d04a9e5c01a9 + ((0x8d04da54f2fcfd4d + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0xa74f64963412a797 + ((0x3a1b24b188953cbe + ((0xb24b1a0953e1e5f5 + ((0x9258d04a9e49efa9 + ((0x364963412a797d4d + ((0x963412a7b3cb6a6d + ((0xb1f8b94a9e5c01a9 + ((0x8d064a54f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0xa6c92c7e254f2257 + ((0x36496489a0953cbe + ((0xc7e1658d04a9e5f5 + ((0x86c94d68254f2fa9 + ((0x92c90b412a797d4e + ((0x963412a903cbea6c + ((0xb1f8b64a9e5f5364 + ((0x8fc4a9e4defa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0xa6591382b412a797 + ((0x1a9b24b216953cb6 + ((0xd4d9258d04a9e5c0 + ((0x870b2c68254f2fdb + ((0x92c7e254f20a6d4e + ((0x96389a0953cb802c + ((0xb1a0953c9d1f5364 + ((0x8f568254f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0xa6c92c68254f2247 + ((0x364963412a7914be + ((0xb250a58fc4a9e5f5 + ((0x926f2c68254f2fa9 + ((0x92c92b412a797d4d + ((0x9640da0953cbea6c + ((0xb1a095469e5f5364 + ((0xbf4aa28f2fa9b24 + (0xd4cb1a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0xa6c92c68254f2497 + ((0x1a9b24b1a0953cbe + ((0xd4d9258e14a9e5bb + ((0x9258d04a9e4dce00 + ((0x92c68254f22d7d4d + ((0x963412a793abea6c + ((0xb1a0953c82df5364 + ((0x12c68254f2fa9b24 + (0xd4d92b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0xa6c94d963412a797 + ((0x364a7cb1a0953cbe + ((0xb24b1f8d04a9e5f5 + ((0x9258d05ba54f2fa9 + ((0x396963412a797d4d + ((0x9648da0953cbea74 + ((0xb1a0953c815f5364 + ((0x92c68254f2fa9b24 + (0xe6ea6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x3536496340f23f6 + ((0x7c5b24b1a0953cb8 + ((0xb24b1a0953c9cdf9 + ((0x9258d04aa24f2fa9 + ((0x364963412a797d4d + ((0xa6cb226d03cbf5f5 + ((0xb1a0953c841f5364 + ((0x8fc7a254f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xa6c95b963f12a797 + ((0x38db24b1f8953cbe + ((0xd4d9258fc4a9e5f5 + ((0x9258d04a9e47efd2 + ((0x92c68254f2697d4d + ((0xc2cb1a0953cbea6c + ((0xb1a0953c809f8ba9 + ((0x8d03c8fc40da9b24 + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xa70b2c68254f2207 + ((0x364963412a79033e + ((0xb24be58d04a9e5f5 + ((0xa658d04a9e42ada9 + ((0x385963412a797006 + ((0xb24b200d03cb72f5 + ((0xb1a0c24a9e5c01a9 + ((0x8fc4a9e45efa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x35364963412a526 + ((0x364a64b1a0953cb8 + ((0xb24b1d8d05fa55f5 + ((0x927b2c68254f2fa9 + ((0x92c903412a797d4d + ((0x96401a0953cbea6c + ((0x412a7910055b5364 + ((0x92c7e254f2e00d4b + (0xd4e66c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xd2c92c68254f2637 + ((0x385b24b1f8d04abe + ((0xb256a58d04a9e5f5 + ((0xa6c92c3c8fc5eda9 + ((0x92c7e254f2677006 + ((0x963412a79323ea6c + ((0x91a09529081b5364 + ((0x8d065a54f2e00d4d + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xa6c92c68254f2307 + ((0xba9b24b1a0b63cbe + ((0xb255a58d04a9e5f8 + ((0xa658d04a9e49eda9 + ((0x92c682c52a797006 + ((0x963412a8a3cbea6c + ((0xb1a0953c85df5364 + ((0x8d051254f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0xa6c92c68254f2317 + ((0x1a996254f22f0ab6 + ((0xb2521a095451e5c0 + ((0x9258d04aa3cf2fa9 + ((0x3649632d2a797e2d + ((0xb24b12a5217b74b5 + ((0xb1a095411e5c01a9 + ((0x8d04a9e41cfa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0xa70b2c6831d2a797 + ((0x364963412a792cbe + ((0xd4d9284d04a9e5f5 + ((0x9258d04a9e4c2fd2 + ((0x36496254f2496d4d + ((0x963412a790238035 + ((0xb1a095479e5f5364 + ((0x8d04a9e414fa9c2c + (0xd4e165 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xa6c92c682f12a797 + ((0x364963412a7928be + ((0xb24b1a0af4aa29f5 + ((0x9258d04aa30f2fa9 + ((0x364963412a797d4d + ((0x963412a79313eb75 + ((0x9258fc4a9e5b5364 + ((0x8d04aa28f2e00d4d + (0xd4d6e5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xa6c931963412a797 + ((0x364963412a7931be + ((0xb24b1a095431e5f5 + ((0xa6c8fc4a9e440da9 + ((0x92c68254f26d7006 + ((0x96341587935bea6c + ((0xb1a095451e5f5364 + ((0x8d04a9e4ecfc2b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xa6c94e963412a797 + ((0x364963412a793c3e + ((0xb24b1a0953c831f5 + ((0xa6c92c682d0f2da9 + ((0x92c89bf12a797006 + ((0xbecb1a0953cbea6c + ((0xb24cd04a9e5f5385 + ((0x8d04a9e49afc5b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xa71f64963412a797 + ((0xda9b24b1a0953cbe + ((0xd459258d04a9e5f7 + ((0x9258d05f254f2fa9 + ((0x92c682d12a797d4d + ((0x9636da0953cbea6c + ((0x9258d04a9e5f5364 + ((0x8d04a9e486fbad4d + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xa6c92c7e254f2157 + ((0xfd2b24b1a0953cbe + ((0xd0d9258d04a9e5fa + ((0x16592668254f2fa9 + ((0x385b24b1f8956d4e + ((0x96375a0953cb8035 + ((0x9258d04a9e5f5364 + ((0x92c68254f2db6d4d + (0x73ec <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x353649632d2a796 + ((0x364963412a792138 + ((0xb24b21cd0639e5f5 + ((0x9258d04a9e4bcfa9 + ((0x92c68254f2017d4d + ((0x9634da0953cbea6c + ((0x9258d04a9e5f5364 + ((0x8d04a9e45cfa9ce5 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xa6ef64963412a797 + ((0xda9b24b1a0953cbe + ((0xd4e1658fc68255b8 + ((0x92590b4aa28f2e00 + ((0xb2c6825516797d4d + ((0xc2cb1a0953cbea70 + ((0xb21e95479e5f5396 + ((0x92c68254f2fa9b24 + (0xd4e6ac <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xab5364963412a797 + ((0x164963412a7935be + ((0xd4cb1a0791f855b7 + ((0xa6c92c68254f2e00 + ((0x364963412a797dc6 + ((0x963412e953cbea70 + ((0x9258d0290fdb5364 + ((0x92c68254f2e00d4d + (0xd4e52c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xa70f64963412a797 + ((0x36496489f8953cbe + ((0xb24b1a0ad4a9e5f5 + ((0x1658d060a54f2fa9 + ((0x954963412a797d4e + ((0xa44b1a0953cbea6c + ((0xb1a095491e5f5364 + ((0x92668254f2fa9b24 + (0xd4e7a5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0x17535e963412a797 + ((0x1a9963412a790737 + ((0xb24b1a0a64a9e5c0 + ((0xa6c92c68254f2fa9 + ((0x32c68254a4156e2e + ((0xb2501a0953cb0035 + ((0xba58d04a9e5c01a9 + ((0x8e568254f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xa6c92c68254f2207 + ((0x36496435a0953cbe + ((0xb24b1a095421e5f5 + ((0x9258fc71254f2fa9 + ((0x960963412a797d4d + ((0xa54b1a0953cbea6c + ((0x9258d04a9e5f5364 + ((0x92c68254f2fa9ba5 + (0xe5ea6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xa6c92c6b3412a797 + ((0x364963413c953cbe + ((0xb24b18eb94a9e5f5 + ((0x9258d04a9e48cfa9 + ((0x92c68254f2217d4d + ((0x963412a790d3ea6c + ((0xb1a0953c9adf5364 + ((0x92c68254f2fa9c2c + (0xd7ea6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0x1753649644da0797 + ((0x364a14b1f8d04abf + ((0xb24b1a0953c87df5 + ((0xeec92c68254f2fa9 + ((0x92c923412a797e2e + ((0xac4b1f8953cbea6c + ((0x3658fc4a9e5f5364 + ((0x8d04a9e4cefa9b25 + (0xd4dde5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0x35364963b1a0956 + ((0x1a9963412a5227b0 + ((0xb24b1c2953c98dc0 + ((0x1658d05fa54f2fa9 + ((0x92c68254f2167d4e + ((0x96489a0953cbea6c + ((0xb24ed04a9e5f9f64 + ((0xb2c68254f2fa9b24 + (0xddea70 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0x375364963f12a797 + ((0x1a9b24b1f8791fb7 + ((0xb24b1f8953c9cdc0 + ((0xa6c92c7e254f2fa9 + ((0x92c7e254f23f7ebe + ((0x963412a79293ea6c + ((0xb1a0c74a9e5f5385 + ((0xb2c68254f2fa9b24 + (0xd4e9b0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0x3536496254a4496 + ((0x1a9963f12a790ab0 + ((0x6a70b2c7e25540 + ((0x9258d04a9e4d8e00 + ((0x92c682551e797d4d + ((0x963412a913cbea6c + ((0xb1a0953c995f5364 + ((0x8d059254f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0xa6c92c68254f20a7 + ((0x1a9b24b1f8952936 + ((0xb24b1a0953c875c0 + ((0x9259207e254f2fa9 + ((0x92c682d0f2737d4d + ((0xb24b1a0953cbea6c + ((0xb1a0ca4a9e5f5393 + ((0x8d04a9fcf2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0x35377963412a796 + ((0x364a9cb1a0953cb8 + ((0xc2cb1a0b94a9e5f5 + ((0xa6c92c68254f2fa9 + ((0x92c682592a797d66 + ((0xab4b1f8953cbea6c + ((0xb1a0af4a9e5f5364 + ((0x8d05b254f2fa9b24 + (0xd4e165 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0xa6c94da13412a797 + ((0x1a9c0cb1a0953cb6 + ((0xc2cb1a0953c9bdc0 + ((0x9258d04a9e4e4fa9 + ((0x92c7e25514797d4d + ((0x963412a791f3ea6c + ((0xb1a0953c829b5364 + ((0x8d062254f2e00c2c + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0xa73764963412a797 + (0x6 <<< 64))
  | _, _ => 0
private def states6 (i : Nat) : Nat :=
  (states6Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys6Packed : Nat → Nat → Nat
  | 0, 0 => (0x3a22acf9ed6e8e + ((0x7dc83fdab8d4d0 + ((0x8e69bd22627c8d + ((0x997bbd942f3bd2 + ((0xc77bad308a8e54 + ((0x1342dcf4e6bd524 + ((0x256b43e9fcce135 + (0x2a82f2834733d32 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x371e5bfbfedd0a9 + ((0x3ba56b1be32bc74 + ((0x66542fbae41cb7b + ((0x68c8ea780881c12 + ((0x741eec9699a8cec + ((0x76863c6ed2ed2f1 + ((0x9476290860988e4 + (0xa738e39ba8e9bbe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0xb6c733e9ca41c6b + ((0xc13030acb596b7f + ((0xc8b064e0757eb96 + ((0xcbac3dd93194a19 + ((0xcdcab9e487ae018 + ((0xd50f73ad7e4777d + ((0xda1d75a8beac372 + (0xdaf5603ec5b3e81 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0xde1f16a59601e9f + ((0xde39d8fa5c21fe8 + ((0xe38c71b0e7b6c65 + ((0x10441eb2029ef854 + ((0x104c3c65ad0d5de3 + ((0x106b1e6f2f4ff7dc + ((0x1099fe7cfe1c5615 + (0x10aa83900bf9fcc5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x11c70942f0459c2f + ((0x12312900fe414e9b + ((0x1255040b3c9f2e45 + ((0x12c5f4e3b12b935a + ((0x1447d282155591c6 + ((0x1455cfb1aacb2521 + ((0x1488a6f6d8159180 + (0x14ea5c6204dd14e4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x16108abcb5b5fdd3 + ((0x165237edaa01b61a + ((0x16b089c557b194ff + ((0x16d8df8d68f75839 + ((0x18871e4e7b2d0b7f + ((0x18f0855d2e11651b + ((0x1913b6f4f9daf15e + (0x19a927347fed9f36 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x19c5e68ba4736ba0 + ((0x1adb1ae4b3942ca3 + ((0x1adfcbd4399c4bd1 + ((0x1b2a3ca6dea8fda0 + ((0x1bce419011f5b597 + ((0x1bf2c6ab3f7611d1 + ((0x1c25b31614dc8bc3 + (0x1c5aec0c7c6a9c8b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x1d5df6a15481b618 + ((0x1d7edf9c77c741b2 + ((0x1f879ef5fffa4492 + ((0x1fa973d4526b4c66 + ((0x202b6823e1412c68 + ((0x20c56a9d565292af + ((0x210644b36be5ebf3 + (0x214bb47b56b3a05d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x2265138b0b361055 + ((0x233ce44af42fd4da + ((0x25a76f4c15c36b80 + ((0x25bb2767a680048b + ((0x25fb03720c39de9b + ((0x2654f441f0297abb + ((0x26d4ca0449412eaf + (0x280a4a232539119a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x28d1653e8610fa83 + ((0x2a4b66d86dd048c2 + ((0x2ae91224d2d44c58 + ((0x2bcb1eec51de2eed + ((0x2cb7582b2f816ca6 + ((0x2d7824b06128f13f + ((0x2d8e0b08703c288e + (0x2dffff403a55918b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x2e2413e41fcc0846 + ((0x2e6ec6703c3e097c + ((0x2e7d6502478c57b4 + ((0x2e936d339329a884 + ((0x2f1be617e8132a49 + ((0x2fc1f05cf47cd0c3 + ((0x3023130a4b3443e6 + (0x30abb9dc04ab9dbb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x30ba57b14de75ba4 + ((0x30e0040fd9da6324 + ((0x32f1ecafc9c34546 + ((0x33059d1e0856bd5c + ((0x33323b9d64121560 + ((0x34df4a3e000ad511 + ((0x3518e148dec203a2 + (0x357df382bfa58d92 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x35fe73a866b17162 + ((0x3724dd360a494d52 + ((0x374cd30b12b86746 + ((0x38ee6e2cdc3571ec + ((0x3a017b7272892466 + ((0x3a32a86545bd3a5f + ((0x3a71b1ff5e9d27d6 + (0x3b067d3371eaf08d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x3b0f11ea2060ce51 + ((0x3c344f62e51c317f + ((0x3c5e26c36700d224 + ((0x3ca10baea745f00a + ((0x3cb32805985d9bec + ((0x3cb67971dd69ccf4 + ((0x3cc843e936a68f16 + (0x3ce77d2506aeddf1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x3ea3258ff2ec0937 + ((0x3ed68d5836deca6d + ((0x3f094dbb922dac7c + ((0x3f5153ea66413b73 + ((0x3f57e2c7e43bed8b + ((0x3f5c805a10943d86 + ((0x3f710f5fee32af97 + (0x3fd2a380fed30586 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x401b15dba9fafd84 + ((0x40e908f3a76df0e6 + ((0x4111729ace1a94d9 + ((0x4161f144de136937 + ((0x41991b680164c884 + ((0x41cb5e956566012b + ((0x43595bf60e0c658a + (0x439a3e489ceadc0c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x440d7132cd49729d + ((0x440dabe5e76f98c1 + ((0x445c47e7863dd63a + ((0x4471f3b3681fd134 + ((0x448a60ea2b449f7b + ((0x449d0a94f8e92176 + ((0x45341f7d89dafefc + (0x47514fa368bdfb73 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x4802ad00e45baaaa + ((0x48198365dbb168c5 + ((0x48575da6d8b3c05d + ((0x493160743402cf57 + ((0x49423e7c34a17e98 + ((0x49d9c8b267c10ff3 + ((0x49dc0f54cfadaf48 + (0x4a6ddc9b6c3aedc4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x4a7fbfa8f1d90c5b + ((0x4b1d09b76a512d1d + ((0x4c94e9604e968166 + ((0x4d1d896192ca5b74 + ((0x4d3ebe5dc9135292 + ((0x4d949e28c490b053 + ((0x4da5233bd26e5703 + (0x4ee51f1475313bfe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x4f4ddabcfc5ce2e6 + ((0x518d7ab372c2a27f + ((0x51e93eb12ab99b3b + ((0x52237fdbd8ebb08d + ((0x5331850a96e3160b + ((0x534cd79970761058 + ((0x53d845731ad1b1f1 + (0x54166db3b7c19f78 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x551f4e652db0e07b + ((0x55a7a597bba959bf + ((0x56a5ca3cb2b5bfb7 + ((0x56c086376ae7c5de + ((0x56ed3ea010a823b9 + ((0x56fcef0bd116c413 + ((0x57cd3f0cc0a1015c + (0x57da6b800010a60f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x57e676bd616e5bbb + ((0x58903042a9c50c64 + ((0x589aa9e798e52d34 + ((0x594ce4680f4a37b8 + ((0x5956bbb1e8225b60 + ((0x59871428377d356f + ((0x59d370a1177e41ea + (0x5ab584fe4259c18d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x5be00ea536689996 + ((0x5c6a68af5da717b1 + ((0x5d04a50c2bc4f283 + ((0x5d250d779c0397f2 + ((0x5d9d48f258e2630d + ((0x5e5050026097b729 + ((0x5e8825839d95eeb7 + (0x5f213e82ec2a12a5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x5f275a2637fe877f + ((0x5f904710f456ed90 + ((0x60e11f9a7c264577 + ((0x612f81792523acaa + ((0x6167ec1e7ebd1e19 + ((0x6193f3bfe1e619db + ((0x61a583fac461684e + (0x6350afdf9b4c29a2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x643f9d30aea6ca7f + ((0x64a1882eb88c9b73 + ((0x650c61322a4dfa30 + ((0x65cafcef7b20ee3c + ((0x6691d2f23aa86a59 + ((0x6702d279f9f48f89 + ((0x672fc684c8cf28b1 + (0x67fe8233bb379ffd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x68c5be981852892b + ((0x6939402c50955e5d + ((0x6959661bc1cad45a + ((0x69b83ee8f1aec02d + ((0x69f9c40e76e4e63f + ((0x6a25c75823d1416e + ((0x6a4daf2877c16e05 + (0x6a81186ff069a5e4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x6b8d269103591e21 + ((0x6ddaa3bba04ebd62 + ((0x6e716869da845230 + ((0x6f3baa87ec235530 + ((0x6f9725e6cca68972 + ((0x701511e970f369d6 + ((0x702c26e9f7ce1361 + (0x7047e36e968fd03b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x708825da16e5da1b + ((0x70b2966ce2985052 + ((0x712ecbc42c64811d + ((0x71309b665b3e53a2 + ((0x71ce5c98476d13c7 + ((0x7278932e8619e7d0 + ((0x73095da94a24c30f + (0x735b963c1c8ff5c7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x737642e3fc418b61 + ((0x73ec90cd5fd67aa6 + ((0x75090788762b1425 + ((0x75a2ba75847cce6f + ((0x75c35f599fed6702 + ((0x75e90dd8a2a9cc2a + ((0x768e35acfe4cfcd0 + (0x769f8b66040dad6a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x76a7e507905d7b71 + ((0x771f778345a17d91 + ((0x77bb84a45fe49c4d + ((0x77ee2cff85802d90 + ((0x78aed2171d0ce069 + ((0x78c5000f3e5b7b0d + ((0x7958c66f2d752c62 + (0x7ac5b66aec6d2d32 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x7afdf2fc2aa60061 + ((0x7bc393eee4ab37a9 + ((0x7c6fa6e049b1fdbc + ((0x7c9f2d38491d5d2c + ((0x7e3292fc680ff75d + ((0x7e472ae48654db73 + ((0x7f6badeff07df699 + (0x7fe36e5adbc15cd1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x8042c9ca9b17f592 + ((0x80999f7b50334358 + ((0x80dd055c7e5d48fc + ((0x8167239598d5e22d + ((0x8193fc7a0e672f4d + ((0x81e04d54c96d93b3 + ((0x82e5f60465dd896f + (0x8331ef53d84037cd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x835a6a0a31853819 + ((0x83d5e7e3aea3e4fe + ((0x844ff8a817d6dc9b + ((0x84acd6fb5d931620 + ((0x84d5d45416669539 + ((0x855dde38bdb550c7 + ((0x85bd693cd695d271 + (0x86302a05a62020ea <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x86a2fb9c5e854031 + ((0x87687c4732af4802 + ((0x87f5482bd4c88761 + ((0x88137037f182ea8a + ((0x882bf761b6ae435d + ((0x89ddca4a04834ae4 + ((0x8aa603666a5cf335 + (0x8b1639f35670f6a5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x8b9321eb3734f258 + ((0x8bd5766b82c91a2f + ((0x8c3f324234f4ece9 + ((0x8d3bf344f54c0396 + ((0x8d5b0165d53d9bc3 + ((0x8d68d73427773548 + ((0x8e1824ce8757f02f + (0x8ee45c76b0517ecc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x8f8bc3fc2d6a8fec + ((0x8fe7f93aedf999cb + ((0x8ff5dbde5e150a42 + ((0x90f09cafde5d1c72 + ((0x918690bb1a644bc9 + ((0x91e7f3ea39d01cd0 + ((0x92f192ea2aa96e40 + (0x9311438c6331e80d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x936133bb624fd1fd + ((0x93a069e8792a19f5 + ((0x93cb02035e983cef + ((0x940817a30794046f + ((0x944334518eb8b44e + ((0x94726b81882f881f + ((0x94aafa42286816f8 + (0x95960585c81337ea <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x96478413d5be91f6 + ((0x968ad0ebf73784d0 + ((0x96ce104cddf29c28 + ((0x96f2f345a4b0b5ed + ((0x97adab14db2052d5 + ((0x97b024aa08ce1bcb + ((0x9850962880e3dbec + (0x9b377a3e57aab90a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x9b4aefae270c1167 + ((0x9be93d5e2a001586 + ((0x9c21f9d1fe72e1bd + ((0x9c78f7fff802285b + ((0x9c8ae6bcbacb47ce + ((0x9cb6b4ecc2378de9 + ((0x9d3cb1cc7c77496b + (0x9dc211558a9e2a43 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x9de34651c0e72161 + ((0x9e39261cbc647f22 + ((0x9e49ab2fca4225d2 + ((0x9e8e936ba85a7419 + ((0x9f374d9d2b9af512 + ((0x9fd8fd10a2e0c832 + ((0xa0404016064c2c3d + (0xa05fd4d1af08459e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xa084ec446183df39 + ((0xa0c5c6c8d9a32ddc + ((0xa11ef744235c7e91 + ((0xa1b1ff9bbf658aa6 + ((0xa222c8bd3634a7b6 + ((0xa344033606370efb + ((0xa37eb56a3b99e323 + (0xa3f15f8d6849df27 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xa3fd7225c068e9c7 + ((0xa49593440127d799 + ((0xa4d5475d9f526a4b + ((0xa4ed1d68c9b7e6bf + ((0xa5b099cbf1def0bf + ((0xa687a6f3878571ad + ((0xa6c6e4bf4761bedd + (0xa7650e2b62bb94ad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xa7a92fe8e01cdcb0 + ((0xa7e99e91d5baa4df + ((0xa7e9e80a8ce704a0 + ((0xa86e3eeeb1635466 + ((0xa87ef373f7e474de + ((0xa8967758b19a479a + ((0xa912574948651dfe + (0xa93384705800feb1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xa9a3586ddbffbe40 + ((0xaacbb5d9423d5af9 + ((0xab6c0815a0f8ac6e + ((0xad061027ef837464 + ((0xad6c49930b2d4237 + ((0xad82c585dd5a3459 + ((0xae5b4b61c13cefd6 + (0xae8bdb931744198a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0xaeb09dfacfc66cb0 + ((0xaed54edc49bccda5 + ((0xaee2ce45e8d8ec9c + ((0xb034be3402ccb760 + ((0xb0af1f534450885b + ((0xb120c1664ac02cc6 + ((0xb203a7343c9f6e63 + (0xb3a284b356d1d5af <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0xb3f9f3c8431c9f77 + ((0xb440a26897aaba34 + ((0xb48bd05998b38d36 + ((0xb4a8116b7ed280aa + ((0xb5fd69fa94838dcf + ((0xb623058220e60159 + ((0xb66e49930f014990 + (0xb6fde2f53aa0f869 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xb796e116c1057cfe + ((0xb80bb757c08b0830 + ((0xb8189d29e197a0f5 + ((0xb87b4aa82ffaf701 + ((0xb953cb241a5107fd + ((0xb95b5054ca106d59 + ((0xb96a468c102657fa + (0xba54fe78200b5c04 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xbc2cb66427ce4ced + ((0xbd3d6976618c4fd0 + ((0xbd943f2716a79d96 + ((0xbe7f2baf98228c31 + ((0xbfd881949ce29476 + ((0xc00942ee6db1444b + ((0xc0809adca9b2e2d7 + (0xc161dec1943d6787 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xc1676dca792e2602 + ((0xc1d3f7f9bf047141 + ((0xc2a1e41a67b00300 + ((0xc2f96799e802b874 + ((0xc31d1b227dedb69f + ((0xc39edc11cdbae194 + ((0xc40dc3be96f1a07e + (0xc426aec70c2666de <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xc4efe7d79b3ce19f + ((0xc4f15f331006c434 + ((0xc60326497a37c26d + ((0xc60507180692ba87 + ((0xc63d0b5769511b26 + ((0xc65c8108c47970b0 + ((0xc7a23933d180c5ec + (0xc936c402f87f624e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xc9fd4e632548fb31 + ((0xca284231513b8ff3 + ((0xca3692f0bbc05dd4 + ((0xca474f1da32632ae + ((0xca85d4d107ee60b1 + ((0xcb50854dc6ee43ed + ((0xcb6622e8e91f84eb + (0xcba3ecd5423203bc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0xcbcfbaaf8a34ba83 + ((0xcc3c0ec710b66653 + ((0xcc3c80c1d8ae094b + ((0xcd74575f1a329c42 + ((0xcdc7566865dd40e8 + ((0xce36e4ba055e93f2 + ((0xcec626b773d38eba + (0xced6e0a57aaea449 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xcf932fd6c5c61283 + ((0xd0112d7f8694d2a6 + ((0xd042d7be67ab0323 + ((0xd0927d5947d0c55d + ((0xd0a737aec5766934 + ((0xd0e8fde3df4dc5aa + ((0xd2fa884d95d6db00 + (0xd331f1a9ea561689 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xd3bc664b159312de + ((0xd41fd6ff3c29717f + ((0xd43730b1ce1f12e2 + ((0xd49fffd0782d3bcb + ((0xd504e34ad5d6a4ce + ((0xd655fb9a2e27eeef + ((0xd682a33bcf227203 + (0xd6c4c6ac1f4e4f5e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xd7a25e17da8e6a49 + ((0xd80d043b2a8316d1 + ((0xd892842b0d7dc7c1 + ((0xd915eb10ef41a395 + ((0xd9b824ad64a75e55 + ((0xd9caaf8cab7abd83 + ((0xdb0809079fb7b2f3 + (0xdb1d3bdff88df3cb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xdb3da4a919d1c1f6 + ((0xdbfbbddfe8c233f3 + ((0xdc5d4dc23abf9161 + ((0xdcd39cbc69552270 + ((0xdce9b329677beb42 + ((0xdcf0012bc6ed0551 + ((0xdd3737bca902dbcc + (0xdd68de55caa4f0b8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xdd7f8bf027f83977 + ((0xdd83a6e08f868bec + ((0xddc6263a01448b60 + ((0xde0d5f281f4b0417 + ((0xde473992409d7bbd + ((0xdeb07ac417e2db87 + ((0xdf0f2a9a5b3e74ad + (0xdf1d6868fca901f4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xdf5dbb16ad98b758 + ((0xdfd455acaf5db4db + ((0xdfe3ec6402342ffe + ((0xdff07557b710ae1d + ((0xe21fcb50e70d847c + ((0xe238648e877c145e + ((0xe28cff4a3985ea54 + (0xe3088fb11359458b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xe342cd9555ce1e63 + ((0xe3c90cbc7c0e0fa9 + ((0xe4494514dc85062e + ((0xe4d61f185290252c + ((0xe5463aa8c107f6d4 + ((0xe63a8d79bfe706b9 + ((0xe6ec0c07cd9260c5 + (0xe70115eb3f748dab <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0xe7a00283ab6b14db + ((0xe83dc3b59799d500 + ((0xe842ace1a7d20394 + ((0xe90063c645c5845d + ((0xe9e8cafbf064ded5 + ((0xea46aa845c8ec293 + ((0xea6bcccbd4aac2ec + (0xeb0faa775ec4b75c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0xebdc02324f7e87d9 + ((0xebef77a21edfe036 + ((0xecc681c5f646b08c + ((0xed2f6eb0b29f169d + ((0xef331b5fa02e42e8 + ((0xf0936b5ca9c7ce50 + ((0xf0f493740990f9b5 + (0xf1055f9473e1374d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0xf1351d883c99ee6b + ((0xf256878fb7395975 + ((0xf2df0dfd99debef5 + ((0xf35afeed7cba3312 + ((0xf368e93ed575a3ce + ((0xf3b4d8ccb1bc0566 + ((0xf3bfd55f62e27185 + (0xf3d3357131a7be72 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0xf3f882a1011552a7 + ((0xf4a1fa19b83cb896 + ((0xf53c5b94a2933cbd + ((0xf65521bfe9b2bf8e + ((0xf655a2d3ce231106 + ((0xf67f5ed8c4980dba + ((0xf761b599eacb59a7 + (0xf774f59969a3be02 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0xf7ec690357b670c7 + ((0xf80493518416d91a + ((0xf81e419d184da964 + ((0xfaf24d0bb6f65d78 + ((0xfb4302ae35754d80 + ((0xfc10900998cc7b3d + ((0xfcec2f1ecc63348e + (0xfd06dbc6ac14ca28 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0xfd2e31319c03c829 + ((0xfd5e1c7767c70312 + ((0xfd7712539828cd98 + ((0xfdad8eea51b12deb + ((0xfe274d79d52e0328 + ((0xfe7fa7f0d9bd0a73 + ((0xffbbd9c616f572b6 + (0xffc8dd4bd9025483 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => 0xffcc807ade7ed653
  | _, _ => 0
private def keys6 (i : Nat) : Nat :=
  (keys6Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states7Packed : Nat → Nat → Nat
  | 0, 0 => (0xa70b64963412a797 + ((0x36496499a0953cbe + ((0xcb59258d04a9e5f5 + ((0x9258d04a9e4d6fa9 + ((0x92c682fd2a797d4d + ((0xb24b1a0953cbea6c + ((0x1658d04a9e5b77a9 + ((0x8d04a9e4a4e00d4e + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xa6c92c682e52a797 + ((0x364963416c953cbe + ((0xb24b1a0953c9bdf5 + ((0x9258d04a9e414da9 + ((0x942963412a797005 + ((0xadcb1a0953cbea6c + ((0x9258d04a9e5f5364 + ((0x92c68254f2fa9c6d + (0xe96a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0xa6c92c68254f22f7 + ((0x364963412a7933be + ((0xd4d9258d04a9e5b5 + ((0xa6c8d04a9e440c00 + ((0x92c89b412a797006 + ((0xb24b12a7917b6a6c + ((0xb1a0953c855c01a9 + ((0x92268254f2fa9b24 + (0xd4d925 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0xa6c94d963412a797 + ((0x364963f1a0953cbe + ((0xd4d9258d03c8fdb5 + ((0x9258d04a9e4e6e00 + ((0x364963412a797d4d + ((0x963412a791fbf5f5 + ((0xb1a0953c855b5364 + ((0x92c68254a4c00d4c + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xa6c956963412a797 + ((0x364963412a8a3cbe + ((0xb24b1a095411e5f5 + ((0xa6c92c7e254f2da9 + ((0x92c68254f2637006 + ((0x963412a863cbea6c + ((0x9258d04a9e5f5364 + ((0x92c68254f2fa9d0d + (0xe2ea6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xa6c92c68254f2207 + ((0x7a9b24b1a0953cbe + ((0xb24b1a0c74a9e5f9 + ((0x9258d04aa3cf2fa9 + ((0x92c68254f20a7d4d + (0x6a6c <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states7 (i : Nat) : Nat :=
  (states7Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys7Packed : Nat → Nat → Nat
  | 0, 0 => (0x371e5bfbfedd0a9 + ((0x741eec9699a8cec + ((0xde39d8fa5c21fe8 + ((0x1f879ef5fffa4492 + ((0x25fb03720c39de9b + ((0x280a4a232539119a + ((0x2bcb1eec51de2eed + (0x2d8e0b08703c288e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x3518e148dec203a2 + ((0x3a017b7272892466 + ((0x3a71b1ff5e9d27d6 + ((0x3cb67971dd69ccf4 + ((0x3f5153ea66413b73 + ((0x4d3ebe5dc9135292 + ((0x4d949e28c490b053 + (0x4da5233bd26e5703 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x534cd79970761058 + ((0x57da6b800010a60f + ((0x68c5be981852892b + ((0x6ddaa3bba04ebd62 + ((0x7278932e8619e7d0 + ((0x75e90dd8a2a9cc2a + ((0x7958c66f2d752c62 + (0x87687c4732af4802 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x96478413d5be91f6 + ((0x96ce104cddf29c28 + ((0x9b4aefae270c1167 + ((0x9c21f9d1fe72e1bd + ((0x9c8ae6bcbacb47ce + ((0x9e8e936ba85a7419 + ((0xa1b1ff9bbf658aa6 + (0xa3fd7225c068e9c7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xab6c0815a0f8ac6e + ((0xad82c585dd5a3459 + ((0xb203a7343c9f6e63 + ((0xb96a468c102657fa + ((0xbd3d6976618c4fd0 + ((0xbd943f2716a79d96 + ((0xca3692f0bbc05dd4 + (0xdcd39cbc69552270 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xdd7f8bf027f83977 + ((0xdf1d6868fca901f4 + ((0xf0f493740990f9b5 + ((0xf368e93ed575a3ce + (0xf3f882a1011552a7 <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys7 (i : Nat) : Nat :=
  (keys7Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states8Packed : Nat → Nat → Nat
  | 0, 0 => 0x35364963412a796
  | _, _ => 0
private def states8 (i : Nat) : Nat :=
  (states8Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys8Packed : Nat → Nat → Nat
  | 0, 0 => 0x68c5be981852892b
  | _, _ => 0
private def keys8 (i : Nat) : Nat :=
  (keys8Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def dataAt : Nat → Nat → Nat
  | 3 => states3
  | 4 => states4
  | 5 => states5
  | 6 => states6
  | 7 => states7
  | 8 => states8
  | _ => fun _ => 0
private def keyAt : Nat → Nat → Nat
  | 3 => keys3
  | 4 => keys4
  | 5 => keys5
  | 6 => keys6
  | 7 => keys7
  | 8 => keys8
  | _ => fun _ => 0
private def N : Nat → Nat
  | 3 => 1
  | 4 => 72
  | 5 => 450
  | 6 => 521
  | 7 => 45
  | 8 => 1
  | _ => 0

private def essPairs : List (Nat × Nat) := [(2, 3), (1, 3), (8, 12), (1, 9), (2, 18), (1, 33)]

def ambStep (directed : Bool) (i c w : Nat) : Nat :=
  if w.testBit i then c &&& w else if directed then c else c ^^^ (c &&& w)

def ambRows (D T : Nat) (directed : Bool) (i : Nat) (ws : List Nat) : Nat :=
  ws.foldl (ambStep directed i) (D ^^^ (T &&& D))

def ambCheck (D T : Nat) (rows : List Nat) (s : Nat) (ws : List Nat) : Bool :=
  rows.all fun i =>
    !(T &&& D).testBit i || ambRows D T (ws.length == s + 1) i ws == 0

lemma ambStep_test (directed : Bool) (i j c w : Nat) :
    (ambStep directed i c w).testBit j = true → c.testBit j = true ∧
      (if directed then w.testBit i ≤ w.testBit j else w.testBit i = w.testBit j) := by
  cases directed <;> cases hi : w.testBit i <;> cases hj : w.testBit j <;>
    cases hc : c.testBit j <;> simp [ambStep, hi, hj, hc, Nat.testBit_and, Nat.testBit_xor]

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

private def trueRows : List Nat := [12, 18, 33, 42, 52, 7, 25, 14, 26, 3, 9, 22, 28, 37, 44, 49, 50, 11, 13, 19, 35, 41]

private def hWord (w : Nat) : Nat :=
  let x := ((w ^^^ (w >>> 30)) * 13787848793156543929) &&& dom_63
  let y := ((x ^^^ (x >>> 27)) * 10723151780598845931) &&& dom_63
  y ^^^ (y >>> 31)

private def hState (ws : List Nat) : Nat :=
  (ws.foldl (fun a w => a + hWord w) 0) &&& dom_63

private def decodeWords : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => wireAt (w &&& 511) :: decodeWords n (w >>> 9)

private def S (s i : Nat) : List Nat :=
  let w := dataAt s i
  decodeWords (w &&& 15) (w >>> 4)

private def idx (s : Nat) (ws : List Nat) : Nat :=
  bsr (fun i => keyAt s i) (hState ws) 10 0 (N s)

private def rejects (s : Nat) (ws : List Nat) : Bool :=
  if s = 0 then !(ws == [goal]) else
  !(ambCheck dom_63 goal trueRows s ws) || found S N idx s ws

private def checkState : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(nextD dom_63 (s + 2 - ws.length) ws (fun zs => !(rejects s zs)))

private theorem goal_mask : goal &&& dom_63 = goal := by decide +kernel

private theorem statesSound {cap : Nat} (checked : ∀ s ≤ cap, ∀ i < N s, checkState s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dom_63 goal s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi h
    have hb := checked s hs i hi
    cases s with
    | zero => simp [checkState, zero_done h rfl] at hb
    | succ s =>
      have hfun (zs : List Nat) (hz : RunD dom_63 goal s zs) : Bool.not (rejects s zs) = true := by
        by_cases h0 : s = 0
        · subst s
          simp [rejects, zero_done hz rfl]
        · have hc : ambCheck dom_63 goal trueRows s zs = true :=
            ambCheck_ok (by decide +kernel) trueRows (by rwa [goal_mask])
          have hf : found S N idx s zs = false := by
            cases he : found S N idx s zs with
            | false => rfl
            | true =>
              simp only [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at he
              exact absurd (Run.perm he.2 hz) (ih s (by omega) (by omega) _ he.1)
          simp [rejects, h0, hc, hf]
      have hh := nextD_complete h s rfl _ (List.Perm.refl _) _ hfun
      simp only [checkState, hh, Bool.not_true, Bool.false_eq_true] at hb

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
private theorem check_3_0 : span (checkState 3) 1 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_0 : span (checkState 4) 8 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_8 : span (checkState 4) 8 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_16 : span (checkState 4) 8 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_24 : span (checkState 4) 8 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_32 : span (checkState 4) 8 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_40 : span (checkState 4) 8 40 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_48 : span (checkState 4) 8 48 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_56 : span (checkState 4) 8 56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_4_64 : span (checkState 4) 8 64 = true := by decide +kernel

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
private theorem check_5_360 : span (checkState 5) 8 360 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_368 : span (checkState 5) 8 368 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_376 : span (checkState 5) 8 376 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_384 : span (checkState 5) 8 384 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_392 : span (checkState 5) 8 392 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_400 : span (checkState 5) 8 400 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_408 : span (checkState 5) 8 408 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_416 : span (checkState 5) 8 416 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_424 : span (checkState 5) 8 424 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_432 : span (checkState 5) 8 432 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_440 : span (checkState 5) 8 440 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_448 : span (checkState 5) 2 448 = true := by decide +kernel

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
private theorem check_6_520 : span (checkState 6) 1 520 = true := by decide +kernel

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
private theorem check_7_40 : span (checkState 7) 5 40 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_0 : span (checkState 8) 1 0 = true := by decide +kernel

private theorem level_3 : ∀ i, 0 ≤ i → i < 1 → checkState 3 i = true :=
  (span_ok check_3_0)

private theorem level_4 : ∀ i, 0 ≤ i → i < 72 → checkState 4 i = true :=
  (range_split (range_split (range_split (span_ok check_4_0)
    (span_ok check_4_8))
    (range_split (span_ok check_4_16)
    (span_ok check_4_24)))
    (range_split (range_split (span_ok check_4_32)
    (span_ok check_4_40))
    (range_split (span_ok check_4_48)
    (range_split (span_ok check_4_56)
    (span_ok check_4_64)))))

private theorem level_5 : ∀ i, 0 ≤ i → i < 450 → checkState 5 i = true :=
  (range_split (range_split (range_split (range_split (range_split (span_ok check_5_0)
    (range_split (span_ok check_5_8)
    (span_ok check_5_16)))
    (range_split (range_split (span_ok check_5_24)
    (span_ok check_5_32))
    (range_split (span_ok check_5_40)
    (span_ok check_5_48))))
    (range_split (range_split (span_ok check_5_56)
    (range_split (span_ok check_5_64)
    (span_ok check_5_72)))
    (range_split (range_split (span_ok check_5_80)
    (span_ok check_5_88))
    (range_split (span_ok check_5_96)
    (span_ok check_5_104)))))
    (range_split (range_split (range_split (span_ok check_5_112)
    (range_split (span_ok check_5_120)
    (span_ok check_5_128)))
    (range_split (range_split (span_ok check_5_136)
    (span_ok check_5_144))
    (range_split (span_ok check_5_152)
    (span_ok check_5_160))))
    (range_split (range_split (span_ok check_5_168)
    (range_split (span_ok check_5_176)
    (span_ok check_5_184)))
    (range_split (range_split (span_ok check_5_192)
    (span_ok check_5_200))
    (range_split (span_ok check_5_208)
    (span_ok check_5_216))))))
    (range_split (range_split (range_split (range_split (span_ok check_5_224)
    (range_split (span_ok check_5_232)
    (span_ok check_5_240)))
    (range_split (range_split (span_ok check_5_248)
    (span_ok check_5_256))
    (range_split (span_ok check_5_264)
    (span_ok check_5_272))))
    (range_split (range_split (span_ok check_5_280)
    (range_split (span_ok check_5_288)
    (span_ok check_5_296)))
    (range_split (range_split (span_ok check_5_304)
    (span_ok check_5_312))
    (range_split (span_ok check_5_320)
    (span_ok check_5_328)))))
    (range_split (range_split (range_split (span_ok check_5_336)
    (range_split (span_ok check_5_344)
    (span_ok check_5_352)))
    (range_split (range_split (span_ok check_5_360)
    (span_ok check_5_368))
    (range_split (span_ok check_5_376)
    (span_ok check_5_384))))
    (range_split (range_split (range_split (span_ok check_5_392)
    (span_ok check_5_400))
    (range_split (span_ok check_5_408)
    (span_ok check_5_416)))
    (range_split (range_split (span_ok check_5_424)
    (span_ok check_5_432))
    (range_split (span_ok check_5_440)
    (span_ok check_5_448)))))))

private theorem level_6 : ∀ i, 0 ≤ i → i < 521 → checkState 6 i = true :=
  (range_split (range_split (range_split (range_split (range_split (range_split (span_ok check_6_0)
    (span_ok check_6_8))
    (range_split (span_ok check_6_16)
    (span_ok check_6_24)))
    (range_split (range_split (span_ok check_6_32)
    (span_ok check_6_40))
    (range_split (span_ok check_6_48)
    (span_ok check_6_56))))
    (range_split (range_split (range_split (span_ok check_6_64)
    (span_ok check_6_72))
    (range_split (span_ok check_6_80)
    (span_ok check_6_88)))
    (range_split (range_split (span_ok check_6_96)
    (span_ok check_6_104))
    (range_split (span_ok check_6_112)
    (span_ok check_6_120)))))
    (range_split (range_split (range_split (range_split (span_ok check_6_128)
    (span_ok check_6_136))
    (range_split (span_ok check_6_144)
    (span_ok check_6_152)))
    (range_split (range_split (span_ok check_6_160)
    (span_ok check_6_168))
    (range_split (span_ok check_6_176)
    (span_ok check_6_184))))
    (range_split (range_split (range_split (span_ok check_6_192)
    (span_ok check_6_200))
    (range_split (span_ok check_6_208)
    (span_ok check_6_216)))
    (range_split (range_split (span_ok check_6_224)
    (span_ok check_6_232))
    (range_split (span_ok check_6_240)
    (range_split (span_ok check_6_248)
    (span_ok check_6_256)))))))
    (range_split (range_split (range_split (range_split (range_split (span_ok check_6_264)
    (span_ok check_6_272))
    (range_split (span_ok check_6_280)
    (span_ok check_6_288)))
    (range_split (range_split (span_ok check_6_296)
    (span_ok check_6_304))
    (range_split (span_ok check_6_312)
    (span_ok check_6_320))))
    (range_split (range_split (range_split (span_ok check_6_328)
    (span_ok check_6_336))
    (range_split (span_ok check_6_344)
    (span_ok check_6_352)))
    (range_split (range_split (span_ok check_6_360)
    (span_ok check_6_368))
    (range_split (span_ok check_6_376)
    (span_ok check_6_384)))))
    (range_split (range_split (range_split (range_split (span_ok check_6_392)
    (span_ok check_6_400))
    (range_split (span_ok check_6_408)
    (span_ok check_6_416)))
    (range_split (range_split (span_ok check_6_424)
    (span_ok check_6_432))
    (range_split (span_ok check_6_440)
    (span_ok check_6_448))))
    (range_split (range_split (range_split (span_ok check_6_456)
    (span_ok check_6_464))
    (range_split (span_ok check_6_472)
    (span_ok check_6_480)))
    (range_split (range_split (span_ok check_6_488)
    (span_ok check_6_496))
    (range_split (span_ok check_6_504)
    (range_split (span_ok check_6_512)
    (span_ok check_6_520))))))))

private theorem level_7 : ∀ i, 0 ≤ i → i < 45 → checkState 7 i = true :=
  (range_split (range_split (span_ok check_7_0)
    (range_split (span_ok check_7_8)
    (span_ok check_7_16)))
    (range_split (span_ok check_7_24)
    (range_split (span_ok check_7_32)
    (span_ok check_7_40))))

private theorem level_8 : ∀ i, 0 ≤ i → i < 1 → checkState 8 i = true :=
  (span_ok check_8_0)

private theorem checked : ∀ s ≤ 8, ∀ i < N s, checkState s i = true := by
  intro s hs i hi
  interval_cases s
  · simp [N] at hi
  · simp [N] at hi
  · simp [N] at hi
  · exact level_3 i (Nat.zero_le i) hi
  · exact level_4 i (Nat.zero_le i) hi
  · exact level_5 i (Nat.zero_le i) hi
  · exact level_6 i (Nat.zero_le i) hi
  · exact level_7 i (Nat.zero_le i) hi
  · exact level_8 i (Nat.zero_le i) hi

private theorem low_63 : Lower dom_63 roots_63 goal 9 := by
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
  have hs : s ≤ 8 := by omega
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

theorem lower : ∀ t : ℕ, HasCircuitSize 6 fn t → 9 ≤ t :=
  lower_to_circuit6 fn goal 9 (by decide +kernel) (by unfold IsConst; decide +kernel) low_63

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [3, 12]⟩,
    ⟨.and, [9, 13]⟩], 14⟩

lemma fan : FanInTwo circ := by
  intro g hg
  simp [circ] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma upper : HasCircuitSize 6 fn 9 :=
  ⟨circ, fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_77068__k9_aux

theorem PEqualNP.Outside.V_meta_77068__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403540090944136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403540090944136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77068__k9_aux.upper, PEqualNP.Outside.V_meta_77068__k9_aux.lower⟩
