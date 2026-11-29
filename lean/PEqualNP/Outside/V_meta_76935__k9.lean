import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76935__k9_aux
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

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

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

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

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

private def goal : Nat := 17215267586906827424
private def dom_63 : Nat := 18446744073709551615
private def roots_63 : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
private def pairs : List (Nat × Nat) := [(60, 5), (50, 22), (49, 35), (38, 46), (42, 26), (19, 51), (20, 22), (33, 37), (10, 11), (17, 25), (14, 46), (38, 54), (50, 51), (44, 46), (42, 46), (19, 9), (60, 26), (19, 23), (14, 30), (50, 26), (28, 29), (14, 9), (19, 5), (3, 35), (33, 35), (33, 41), (14, 22), (42, 58), (38, 37), (24, 26), (60, 46), (4, 5), (14, 26), (42, 35), (18, 26), (50, 35), (19, 22), (49, 51), (49, 53), (56, 25), (1, 5), (3, 11), (19, 35), (18, 22), (28, 22), (38, 39), (40, 41), (49, 9), (6, 22), (10, 26), (19, 26), (33, 5), (49, 57), (52, 22), (3, 5), (38, 5)]
private def wireAtPacked : Nat → Nat → Nat
  | 0, 0 => (0xffff + ((0xff00ff + ((0xf0f0f0f + ((0x33333333 + ((0x55555555 + ((0xaaaaaaaa + ((0xcccccccc + (0xf0f0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xff00ff00 + ((0xffff0000 + ((0xffffffff + ((0xff000000ff + ((0xf0f00000f0f + ((0x333300003333 + ((0x555500005555 + (0xaaaa0000aaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0xcccc0000cccc + ((0xf0f00000f0f0 + ((0xff000000ff00 + ((0xffff00000000 + ((0xffff0000ffff + ((0xffffffffffff + ((0xf000f000f000f + (0x33003300330033 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x55005500550055 + ((0xaa00aa00aa00aa + ((0xcc00cc00cc00cc + ((0xf000f000f000f0 + ((0xf0f0f000f0f0f0 + ((0xff000000ff0000 + ((0xff00ff00000000 + (0xff00ff00ff00ff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xff00ffffffffff + ((0xffffff00000000 + ((0xffffff00ffffff + ((0x303030303030303 + ((0x505050505050505 + ((0xa0a0a0a0a0a0a0a + ((0xc0c0c0c0c0c0c0c + (0xf000f000f000f00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xf00ff000f00ff00 + ((0xf0f00000f0f0000 + ((0xf0f0f0f00000000 + ((0xf0f0f0f0f0f0f0f + ((0xf0f0f0fffffffff + ((0xf0fffff00000000 + ((0xf0fffff0f0fffff + (0xfff0fff0fff0fff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x1111111111111111 + ((0x2222222222222222 + ((0x3030303030303030 + ((0x3300330033003300 + ((0x3333000033330000 + ((0x3333333300000000 + ((0x3333333333333333 + (0x33333333ffffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x3333ffff3333ffff + ((0x33ff33ff33ff33ff + ((0x3f3f3f3f3f3f3f3f + ((0x4444000044440000 + ((0x4444444444444444 + ((0x44cc44cc44cc44cc + ((0x4c4c4c4c4c4c4c4c + (0x5050505050505050 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x50f050f050f050f0 + ((0x5500550055005500 + ((0x5555000055550000 + ((0x55550000ffff0000 + ((0x5555555500000000 + ((0x5555555555555555 + ((0x55555555ffffffff + (0x5555ffff5555ffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x55ff000055ff0000 + ((0x55ff55ff00000000 + ((0x55ff55ff55ff55ff + ((0x5f005f005f005f00 + ((0x5f5f00005f5f0000 + ((0x5f5f5f5f00000000 + ((0x5f5f5f5f5f5f5f5f + (0x7777000077770000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x7777777777777777 + ((0x8080808080808080 + ((0x8800880088008800 + ((0x8888000088880000 + ((0x8888888800000000 + ((0x8888888888888888 + ((0xa000a000a000a000 + (0xa0a00000a0a00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0xa0a0a0a000000000 + ((0xa0a0a0a0a0a0a0a0 + ((0xa8a8a8a8a8a8a8a8 + ((0xaa000000aa000000 + ((0xaa00aa0000000000 + ((0xaa00aa00aa00aa00 + ((0xaa88aa88aa88aa88 + (0xaaa0aaa0aaa0aaa0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0xaaa8aaa8aaa8aaa8 + ((0xaaaa000000000000 + ((0xaaaa0000aaaa0000 + ((0xaaaa8888aaaa8888 + ((0xaaaaa0a0aaaaa0a0 + ((0xaaaaaa00aaaaaa00 + ((0xaaaaaaaa00000000 + (0xaaaaaaaa88888888 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0xaaaaaaaaa0a0a0a0 + ((0xaaaaaaaaaa00aa00 + ((0xaaaaaaaaaaa0aaa0 + ((0xaaaaaaaaaaaa0000 + ((0xaaaaaaaaaaaaaaaa + ((0xaaaaaaaaffffffff + ((0xaaaaffff00000000 + (0xaaaaffffaaaaffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0xaaffaaffaaffaaff + ((0xafafafafafafafaf + ((0xbbbbbbbbbbbbbbbb + ((0xc000c000c000c000 + ((0xc0c00000c0c00000 + ((0xc0c0c0c000000000 + ((0xc0c0c0c0c0c0c0c0 + (0xc0f0c0f0c0f0c0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0xc8c8c8c800000000 + ((0xc8c8c8c8c8c8c8c8 + ((0xcc000000cc000000 + ((0xcc00cc0000000000 + ((0xcc00cc00cc00cc00 + ((0xcc88cc8800000000 + ((0xcc88cc88cc88cc88 + (0xccc00000ccc00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0xccc0ccc0ccc0ccc0 + ((0xccc8ccc8ccc8ccc8 + ((0xcccc000000000000 + ((0xcccc0000cccc0000 + ((0xcccc0000ffff0000 + ((0xcccc8080cccc8080 + ((0xcccc8800cccc8800 + (0xcccc8888cccc0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0xcccc8888cccc8888 + ((0xccccc0c0ccccc0c0 + ((0xccccc8c8ccccc8c8 + ((0xcccccc00cccccc00 + ((0xcccccc88cccccc88 + ((0xcccccccc00000000 + ((0xcccccccc44440000 + (0xcccccccc44444444 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0xcccccccc80808080 + ((0xcccccccc88008800 + ((0xcccccccc88888888 + ((0xccccccccc0c00000 + ((0xccccccccc0c0c0c0 + ((0xcccccccccc000000 + ((0xcccccccccc00cc00 + (0xccccccccccc00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0xccccccccccc0ccc0 + ((0xcccccccccccc0000 + ((0xcccccccccccc8888 + ((0xccccccccccccc0c0 + ((0xcccccccccccccc00 + ((0xcccccccccccccccc + ((0xccccccccccccffff + (0xcccccccceeeeeeee <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0xccccccccffffffff + ((0xccccffff00000000 + ((0xccccffffccccffff + ((0xccff0000ccff0000 + ((0xccffccff00000000 + ((0xccffccffccffccff + ((0xcf00cf00cf00cf00 + (0xcfcf0000cfcf0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0xcfcfcfcf00000000 + ((0xcfcfcfcfcfcfcfcf + ((0xdddd0000dddd0000 + ((0xdddddddd00000000 + ((0xdddddddddddddddd + ((0xe0e0e0e0e0e0e0e0 + ((0xeaeaaaaaeaeaaaaa + (0xeaeaeaea00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0xeaeaeaeaeaeaeaea + ((0xeccceccceccceccc + ((0xecec0000ecec0000 + ((0xececa0a0ececa0a0 + ((0xececccccececcccc + ((0xecececec00000000 + ((0xececececa0a0a0a0 + (0xececececcccccccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0xecececececececec + ((0xee00ee00ee00ee00 + ((0xeeaaaaaaeeaaaaaa + ((0xeeaaeeaa00000000 + ((0xeeaaeeaaeeaaeeaa + ((0xeecc0000eecc0000 + ((0xeeccaa00eeccaa00 + (0xeecccccceecccccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0xeecceecc00000000 + ((0xeecceeccaa00aa00 + ((0xeecceecccccccccc + ((0xeecceecceecceecc + ((0xeeeaaaaaeeeaaaaa + ((0xeeeceeeceeeceeec + ((0xeeee0000cccc0000 + (0xeeee0000eeee0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0xeeeeaaaacccc0000 + ((0xeeeeaaaaeeeeaaaa + ((0xeeeecccc00000000 + ((0xeeeecccceeeecccc + ((0xeeeeeeee00000000 + ((0xeeeeeeeeaaaaaaaa + ((0xeeeeeeeecccccccc + (0xeeeeeeeeeeeeeeee <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0xf0000000f0000000 + ((0xf000f00000000000 + ((0xf000f000f000f000 + ((0xf0a0f0a0f0a0f0a0 + ((0xf0c0f0c0f0c0f0c0 + ((0xf0e0f0e0f0e0f0e0 + ((0xf0f0000000000000 + (0xf0f00000f0f00000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0xf0f0a0a0f0f0a0a0 + ((0xf0f0c0c0f0f0c0c0 + ((0xf0f0e0e0f0f0e0e0 + ((0xf0f0f000f0f0f000 + ((0xf0f0f0a0f0f0f0a0 + ((0xf0f0f0f000000000 + ((0xf0f0f0f000f000f0 + (0xf0f0f0f0a0a0a0a0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0xf0f0f0f0c0c0c0c0 + ((0xf0f0f0f0e0e0e0e0 + ((0xf0f0f0f0f000f000 + ((0xf0f0f0f0f0f00000 + ((0xf0f0f0f0f0f0a0a0 + ((0xf0f0f0f0f0f0f0f0 + ((0xf0f0f0f0fff0fff0 + (0xf0f0f0f0ffffffff <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0xf0f0fffff0f0ffff + ((0xf0fff0ff00000000 + ((0xf0fff0fff0fff0ff + ((0xf1f1f1f1f1f1f1f1 + ((0xf3f0f3f0f3f0f3f0 + ((0xf3f3f3f3f3f3f3f3 + ((0xf5f50000f5f50000 + (0xf5f5f5f5f5f5f5f5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0xf8f0f8f0f8f0f8f0 + ((0xf8f8f8f800000000 + ((0xf8f8f8f8f0f0f0f0 + ((0xf8f8f8f8f8f8f8f8 + ((0xfa00fa00fa00fa00 + ((0xfaaafaaa00000000 + ((0xfaaafaaafaaafaaa + (0xfaf0f0f0faf0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0xfaf0faf0f0f0f0f0 + ((0xfaf0faf0faf0faf0 + ((0xfafa0000fafa0000 + ((0xfafaaaaafafaaaaa + ((0xfafaf0f0fafaf0f0 + ((0xfafafafa00000000 + ((0xfafafafaaaaaaaaa + (0xfafafafaf0f0f0f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0xfafafafafafafafa + ((0xfc00fc00fc00fc00 + ((0xfccc0000fccc0000 + ((0xfcccfccc00000000 + ((0xfcccfcccfcccfccc + ((0xfcf00000fcf00000 + ((0xfcf0f0f0fcf0f0f0 + (0xfcf0fcf0fcf0fcf0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0xfcfc0000cccc0000 + ((0xfcfc0000fcfc0000 + ((0xfcfca8a8fcfca8a8 + ((0xfcfccccc00000000 + ((0xfcfcccccf0f00000 + ((0xfcfcccccfcfccccc + ((0xfcfcf0f0fcfcf0f0 + (0xfcfcfcfc00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0xfcfcfcfccccccccc + ((0xfcfcfcfcf0f0f0f0 + ((0xfcfcfcfcfcfcfcfc + ((0xfe00fe00fe00fe00 + ((0xfefe0000fefe0000 + ((0xfefeaaaafefeaaaa + ((0xfefefefe00000000 + (0xfefefefefefefefe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0xff00000000000000 + ((0xff000000ff000000 + ((0xff00aa00ff00aa00 + ((0xff00cc00ff00cc00 + ((0xff00ee00ff00ee00 + ((0xff00f000ff00f000 + ((0xff00fa00ff00fa00 + (0xff00ff0000000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0xff00ff000f000f00 + ((0xff00ff00aa00aa00 + ((0xff00ff00cc00cc00 + ((0xff00ff00ee00ee00 + ((0xff00ff00f000f000 + ((0xff00ff00ff000000 + ((0xff00ff00ff00aa00 + (0xff00ff00ff00ff00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0xff00ff00fff0fff0 + ((0xff00ff00ffffffff + ((0xff00ffffff00ffff + ((0xff0fff0f00000000 + ((0xff0fff0fff0fff0f + ((0xff11ff11ff11ff11 + ((0xff30ff30ff30ff30 + (0xff33ff33ff33ff33 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0xff550000ff550000 + ((0xff55ff55ff55ff55 + ((0xff80ff80ff80ff80 + ((0xff88ff8800000000 + ((0xff88ff88ff00ff00 + ((0xff88ff88ff88ff88 + ((0xffa0ff00ffa0ff00 + (0xffa0ffa0ff00ff00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xffa0ffa0ffa0ffa0 + ((0xffaa0000ffaa0000 + ((0xffaaaaaaffaaaaaa + ((0xffaaff00ffaaff00 + ((0xffaaffaa00000000 + ((0xffaaffaaaaaaaaaa + ((0xffaaffaaff00ff00 + (0xffaaffaaffaaffaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xffc00000ffc00000 + ((0xffc0ff00ffc0ff00 + ((0xffc0ffc0ffc0ffc0 + ((0xffcc0000cccc0000 + ((0xffcc0000ffcc0000 + ((0xffccaa88ffccaa88 + ((0xffcccccc00000000 + (0xffccccccff000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xffccccccffcccccc + ((0xffccff00ffccff00 + ((0xffccffcc00000000 + ((0xffccffcccccccccc + ((0xffccffccff00ff00 + ((0xffccffccffccffcc + ((0xffee0000ffee0000 + (0xffeeaaaaffeeaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xffeeffee00000000 + ((0xffeeffeeffeeffee + ((0xfff00000fff00000 + ((0xfff0aaa0fff0aaa0 + ((0xfff0f0f0f0f0f0f0 + ((0xfff0f0f0fff0f0f0 + ((0xfff0faf0fff0faf0 + (0xfff0ff00ff00ff00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xfff0ff00fff0ff00 + ((0xfff0ffa0fff0ffa0 + ((0xfff0fff000000000 + ((0xfff0fff0f0f0f0f0 + ((0xfff0fff0ff00ff00 + ((0xfff0fff0fff0fff0 + ((0xfffa0000fffa0000 + (0xfffaaaaafffaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0xfffafffa00000000 + ((0xfffafffafffafffa + ((0xfffc0000fffc0000 + ((0xfffcfffc00000000 + ((0xfffcfffcfffcfffc + ((0xffff000000000000 + ((0xffff000055550000 + (0xffff0000aaaa0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0xffff0000cccc0000 + ((0xffff0000eeee0000 + ((0xffff0000f0f00000 + ((0xffff0000fcfc0000 + ((0xffff0000ff000000 + ((0xffff0000ffcc0000 + ((0xffff0000fff00000 + (0xffff0000ffff0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xffff0000ffff3333 + ((0xffff0000ffffaaaa + ((0xffff0000ffffffff + ((0xffff000fffff000f + ((0xffff0033ffff0033 + ((0xffff00aaffff00aa + ((0xffff00ffffff00ff + (0xffff0303ffff0303 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xffff0a0affff0a0a + ((0xffff0f0fffff0f0f + ((0xffff1111ffff1111 + ((0xffff2222ffff2222 + ((0xffff3030ffff3030 + ((0xffff3300ffff3300 + ((0xffff3333ffff0000 + (0xffff3333ffff3333 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xffff5555ffff5555 + ((0xffff8080ffff8080 + ((0xffff8800ffff8800 + ((0xffff8888ffff0000 + ((0xffff8888ffff8888 + ((0xffffa000ffffa000 + ((0xffffa0a0ffff0000 + (0xffffa0a0ffffa0a0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xffffa8a8ffffa8a8 + ((0xffffaa00ffff0000 + ((0xffffaa00ffffaa00 + ((0xffffaa88ffffaa88 + ((0xffffaaa0ffffaaa0 + ((0xffffaaaa00000000 + ((0xffffaaaaaaaaaaaa + (0xffffaaaacccc8888 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xffffaaaaeeeeaaaa + ((0xffffaaaaffff0000 + ((0xffffaaaaffff8888 + ((0xffffaaaaffffa0a0 + ((0xffffaaaaffffaa00 + ((0xffffaaaaffffaaaa + ((0xffffbbbbffffbbbb + (0xffffc0c0ffffc0c0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0xffffcc00ffffcc00 + ((0xffffcccc00000000 + ((0xffffcccccccccccc + ((0xffffccccffff0000 + ((0xffffccccffffcccc + ((0xffffeeee00000000 + ((0xffffeeeeffffeeee + (0xfffff000ffff0000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xfffff000fffff000 + ((0xfffff0f000000000 + ((0xfffff0f0f0f0f0f0 + ((0xfffff0f0ffff0000 + ((0xfffff0f0fffff0f0 + ((0xfffffafa00000000 + ((0xfffffafafffffafa + (0xfffffcfc00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xfffffcfcfffffcfc + ((0xffffff0000000000 + ((0xffffff00ff00ff00 + ((0xffffff00ffff0000 + ((0xffffff00ffffff00 + ((0xffffffaa00000000 + ((0xffffffaaffffffaa + (0xffffffcc00000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xffffffccffffffcc + ((0xfffffff0fffffff0 + ((0xffffffff00000000 + ((0xffffffff00003333 + ((0xffffffff0000ffff + ((0xffffffff00330033 + ((0xffffffff00550055 + (0xffffffff00f000f0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xffffffff00ff00ff + ((0xffffffff03030303 + ((0xffffffff05050505 + ((0xffffffff0f000f00 + ((0xffffffff0f0f0f0f + ((0xffffffff11111111 + ((0xffffffff22222222 + (0xffffffff30303030 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xffffffff33003300 + ((0xffffffff33330000 + ((0xffffffff33333333 + ((0xffffffff55550000 + ((0xffffffff55555555 + ((0xffffffff80808080 + ((0xffffffff88008800 + (0xffffffff88888888 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xffffffffa000a000 + ((0xffffffffa0a00000 + ((0xffffffffa0a0a0a0 + ((0xffffffffaa000000 + ((0xffffffffaa00aa00 + ((0xffffffffaaa0aaa0 + ((0xffffffffaaaa0000 + (0xffffffffaaaaaaaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xffffffffc0c00000 + ((0xffffffffc0c0c0c0 + ((0xffffffffcc000000 + ((0xffffffffcc00cc00 + ((0xffffffffcccc0000 + ((0xffffffffcccccccc + ((0xffffffffeeeeeeee + (0xfffffffff0000000 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0xfffffffff000f000 + ((0xfffffffff0f00000 + ((0xfffffffff0f0a0a0 + ((0xfffffffff0f0f0f0 + ((0xfffffffffafafafa + ((0xfffffffffcfcfcfc + ((0xffffffffff000000 + (0xffffffffff00aa00 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0xffffffffff00ff00 + ((0xffffffffffaaffaa + ((0xffffffffffccffcc + ((0xfffffffffff00000 + ((0xfffffffffff0fff0 + ((0xffffffffffff0000 + ((0xffffffffffffaaaa + (0xffffffffffffcccc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0xfffffffffffff0f0 + (0xffffffffffffff00 <<< 64))
  | _, _ => 0
private def wireAt (i : Nat) : Nat :=
  (wireAtPacked (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states3Packed : Nat → Nat → Nat
  | 0, 0 => (0x9a395928d4 + ((0x49dcac93ea0 + ((0x24ee56223500 + ((0x12772b24f0800 + (0x93bc9928d4000 <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states3 (i : Nat) : Nat :=
  (states3Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys3Packed : Nat → Nat → Nat
  | 0, 0 => (0x64493ddf91801893 + ((0x8b7785a7690f17a3 + ((0xafac19fc52056827 + ((0xbdf5f15bfe20e0f3 + (0xf9715c37d8b730a3 <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys3 (i : Nat) : Nat :=
  (keys3Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states4Packed : Nat → Nat → Nat
  | 0, 0 => (0x12772a35106c5 + ((0x93b9598883628 + ((0x49dcac6469b140 + ((0x2deb956a34d8a00 + ((0x12772a4d066c5000 + ((0x93b951a863628000 + ((0x9e0c8d419b140000 + ((0xe546a0cd8a00004 + (0x2b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x12772a38d8425 + ((0x93b95748d41a8 + ((0x49dcaae46a0d40 + ((0x3652772b24fca00 + ((0x12779235066c5000 + ((0xd939572883628000 + ((0x9dca8d360ed40000 + ((0xee54820cd8a00004 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x13872a35066c5 + ((0x9fc9dcac946a8 + ((0x6ca4ee5649e540 + ((0x3659faea74d8a00 + ((0x16f93b952e6c5000 + ((0x93b957c8d3628000 + ((0x9dcac8469b140000 + ((0xb2746a0cd8a00004 + (0x2a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x12772a55066c5 + ((0xaeb491a833628 + ((0x49dcac05e9b140 + ((0x24ee55ea34d8a00 + ((0x12756a35066c5000 + ((0xd954da49d3628000 + ((0x9dca8d439b140000 + ((0xf0072b251aa00004 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x12763ab51a6c5 + ((0x9a3951a833628 + ((0x49dcab3469b140 + ((0x24ee564a34cca00 + ((0x12772b01066c5000 + ((0x93b951a833628000 + ((0x95728d419b140000 + ((0x52772a5cd8a00003 + (0x2a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x1277ca35066c5 + ((0x93b956c833628 + ((0x49dcac94695140 + ((0x24ee5469fcd8a00 + ((0x12772b251a555000 + ((0x93b9582833628000 + ((0x9dcab2469b140000 + ((0xee5419f4d8a00004 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x1277eb95929d5 + ((0xa0b951a833628 + ((0x49dcac7469b140 + ((0x24ee55aa0cd8a00 + ((0xe563ae51a6c5000 + ((0xb7c9dca8e3628000 + ((0xca4ee56227540000 + ((0xee548a0cd8a00006 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x13c93b95929d5 + ((0x93b956ab23628 + ((0x5bebaf54e9b140 + ((0x24ee564a34d8a00 + ((0x12772a0cf06c5000 + ((0x93b951a853628000 + ((0xca4ead441b140000 + (0x6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states4 (i : Nat) : Nat :=
  (states4Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys4Packed : Nat → Nat → Nat
  | 0, 0 => (0x6188e41360453f4 + ((0x682da7392366e98 + ((0x6f9dfafe14398cf + ((0x8dd83efe361c8cc + ((0x9a08f41339cbaf4 + ((0xddcd5620836e422 + ((0xede8367ed14545b + (0x16d1141c1c193e33 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x1b8070e2928542f1 + ((0x25f28de33e16a767 + ((0x2a5e241fc58b38bc + ((0x3039d6d03741e4bb + ((0x33988b8199816f35 + ((0x36aa13bf37504b25 + ((0x3a3ebd970d45530c + (0x3cedeac75b3e7740 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x3dd6b90e7e078fd6 + ((0x425de27514983891 + ((0x48bf24080eba598c + ((0x4ce037873facb33d + ((0x57d011f97298923c + ((0x5be696bc28bc62e2 + ((0x5cf2b5b57c5e9f49 + (0x604dbc537c0dcc52 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x60c665223ca3b75c + ((0x67ea36a58113a252 + ((0x6b57d25cbfc58d0a + ((0x6c80bf80ecee29e6 + ((0x72011d149f96461d + ((0x726aabddb70f62c4 + ((0x8fdc9ddf44caa3ac + (0x99da9ed78c499946 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x9d10dbb9cfb9d985 + ((0x9e706d29524a5725 + ((0x9ee0a7ff1ade9a6d + ((0x9f2e885cacc9dedb + ((0xa4d08f485a4b27ff + ((0xa5f97c6c8773c4db + ((0xa9ec2362223750fc + (0xadee5d79e36dec25 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xb4ef4278cf05d7fd + ((0xbbeeeaa97fa46b24 + ((0xbc67dedf78676a77 + ((0xbd3cbc3bbbb81bf7 + ((0xc049f8010fe34cee + ((0xc1f36d69b6190f67 + ((0xc3a2f0795f3cb5f7 + (0xc59eb4f129d95635 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0xc8ca9103054ca0a1 + ((0xcb5ef98b7b873e23 + ((0xd1093b11b7975843 + ((0xd2dbc876a63053df + ((0xd4fbe207525ae464 + ((0xd7401f52bb5457b8 + ((0xdf8e9c4239dc35e9 + (0xe442baaa0c8fb7c4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0xec5f9e0e551a957f + ((0xf0853c837df944fb + ((0xf2b88a9e417cc666 + ((0xf562e605767cc510 + ((0xf81d20a5beeb1f85 + ((0xf8f5e5de642ec286 + (0xfebf0d71b4af4046 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys4 (i : Nat) : Nat :=
  (keys4Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states5Packed : Nat → Nat → Nat
  | 0, 0 => (0x3656f9c3953a6c6 + ((0x1b293b958e9d3630 + ((0xb7c9dcaaf4e9b180 + ((0x9dfae54ea0cd8c00 + ((0x59593b95326c6004 + ((0x93b959e883630036 + ((0x958eb94e9b1801b2 + ((0x72772a74d8c00d93 + (0x6cb1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x3658a93b95866c6 + ((0x1b293b953a6c2430 + ((0x49dca8d441b140 + ((0xcadf2772a7cd8c00 + ((0x52772a0cd8106006 + ((0xc249dca9d3630036 + ((0x9dca8d419b1801b2 + ((0xead4ea34d8c00d64 + (0x5be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x2df27662b53a6c6 + ((0x1b2b7c9dcac33630 + ((0x93b953a8d441b180 + ((0x9dca8d419b070c00 + ((0x59593b95706c6004 + ((0x93b959e8d3630036 + ((0x9ddce54e9b18016f + ((0xf2772afcd8c00d94 + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x3656f72b0d726c6 + ((0x16f93b95429d3630 + ((0xd95be4ee55b9b180 + ((0xbdcacf5ca34d8c00 + ((0x56f93b953a6a6005 + ((0xb4c9dca9d3630036 + ((0xbe4ee54e9b1801b2 + ((0xf275c2b4d8c00e35 + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x2df2772a651a6c6 + ((0x1cab7c9dca9d3630 + ((0xd9682df5d4e9b180 + ((0xbe4ee552274d8c00 + ((0xf9593b953a6c6005 + ((0x93c59ca9d363003b + ((0x9dca8d419b18016f + ((0xf277c274d8c00a4c + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x2df2772b293a6c6 + ((0x1b2b7c9df2c33630 + ((0xe1dbe4ee54e9b180 + ((0xbe4ef172a74d8c00 + ((0x56f93b693a6c6005 + ((0xc549dca9d3630036 + ((0x9dcab8469b1801cc + ((0xee546a0cd8c00b7c + (0x7564 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x36b6f93b953a6c6 + ((0x12772a35066c0fb0 + ((0x93b951a833d1b180 + ((0xca9f2772a74d8c00 + ((0x72772a35066c6006 + ((0xb7c9dee9d363003b + ((0xbe4ee54e9b1801b2 + ((0xee54e9b8d8c00e65 + (0x5be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x2df2772a35006c6 + ((0x19db7c9dca9d3630 + ((0xd95beab274e9b180 + ((0xcadf5972a74d8c00 + ((0x59493b953a6c6006 + ((0x93b95929d3630036 + ((0xbe4ee54e9b1801b2 + ((0xee54ea34d8c00e2d + (0x60e4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x3656f93a74d81c6 + ((0x16f93c3dca9d3630 + ((0x9e49dca9d419b180 + ((0xcadf2775a74d8c00 + ((0xf4a93b953a6c6006 + ((0xb7c9de09d363002d + ((0x9dca9d429b1801b2 + ((0xf2772a74d8c00d94 + (0x6cae <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x3332772a75066c6 + ((0x1b2b7d75a49d3630 + ((0xe15be4ee54e9b180 + ((0xcb2b2772a74d8c00 + ((0xf2b93b953a6c6006 + ((0xb7c9df29d363002d + ((0xfe4ee54e9b1801cc + ((0x72772a74d8c00e15 + (0x6cae <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x24ee56ea35066c6 + ((0x1b2b7c9dca6c1f30 + ((0xb7cce4ee54e9b180 + ((0xcab15272a74d8c00 + ((0x59572ae53a6c6006 + ((0x72a35066c0530036 + ((0xb64ee54e9b180127 + ((0xf2772a04d8c00d95 + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x2df3472a751a6c6 + ((0x1b2b7c9d5a9d3630 + ((0xd949dca9d441b180 + ((0xcadf274e9dcd8c00 + ((0xf6f93b953a6c6006 + ((0x93b958c9d3630036 + ((0x564ee54e9b1801b2 + ((0xb2772a30d8c00ed6 + (0x6cb2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x3152772a751a6c6 + ((0x1de93b953a833630 + ((0xd95bd72ad4e9b180 + ((0x9dcac946a0cd8c00 + ((0x12772a751a6c6004 + ((0xcac9df29d363002d + ((0x9dcac04e9b1801b2 + ((0xb1c72a74d8c00b7c + (0x6cb2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x2df2772a751a6c6 + ((0x16f93b95989d3630 + ((0xbfc9dca9d469b180 + ((0xca4ee561af4d8c00 + ((0x56f93b95846c6006 + ((0xcb49dca9d3630036 + ((0x9dca9d431b1801b2 + ((0xf064ea0cd8c00d94 + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x24f0f84b953a6c6 + ((0x1b2b7c9dca993630 + ((0xb7b95729d469b180 + ((0xcadf2772a70d8c00 + ((0xee5662e53a6c6006 + ((0x93b951a83363002d + ((0x9e06e54e9b180195 + ((0x52772a74d8c00b7c + (0x6cac <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x3a12772a75066c6 + ((0x1b2b7c9dca8f3630 + ((0xd949dca9d421b180 + ((0x22df2772a74d8c00 + ((0xf1f72a35066c6007 + ((0xb7c9dca9d3630024 + ((0x9dca96419b1801c9 + ((0x12772a74d8c00d94 + (0x5bea <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x3656f93b95706c6 + ((0x1b2ac3953a833630 + ((0xb7c9dcab85a9b180 + ((0x9dca8d419ecd8c00 + ((0x92772a35066c6004 + ((0x93be53a8d3630034 + ((0x324ee54e9b18016f + ((0xa8d419d0d8c00d96 + (0x49dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x3a52772a75066c6 + ((0x1b2b7c81ca9d3630 + ((0xece564ee54e9b180 + ((0xcadf2772b14d8c00 + ((0x58393b953a6c6006 + ((0x93b956c9d3630036 + ((0x4e4ee54e9b18016f + ((0xf2772a74d8c00d96 + (0x77ed <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x3656f93b95366c6 + ((0x1b2b7c9d3a6c2030 + ((0xd95be6ee54e9b180 + ((0x9e12e54ea34d8c00 + ((0x52772ae93a836004 + ((0xcfc9dca9d3630036 + ((0x9dcac14e9b1801b2 + ((0xefd72a74d8c00b7c + (0x6564 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x2df4793b953a6c6 + ((0x1b293b953a6c27b0 + ((0xd949dcaae4ea0d80 + ((0xbe8d2772a74d8c00 + ((0xf2772a74fa6c6005 + ((0x93b953a6c213002d + ((0x951a8336175801c3 + ((0xef94e9f0d8c0093b + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x3658193b953a6c6 + ((0x1b293b951a833630 + ((0xd95be64e54e9b180 + ((0xca4ee54a20cd8c00 + ((0x54493b953a6c6006 + ((0xb349dca9d3630029 + ((0xa4ee54e9b1801b2 + ((0xf3472a74d8c00d96 + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x3658993b953a6c6 + ((0x12788b951a833630 + ((0xb7c9dca8d459b180 + ((0x9dcad746a0cd8c00 + ((0x57193b953a6c6004 + ((0xc549dca9d3630036 + ((0x9dcaa0419b1801b2 + ((0xee546a0cd8c00d94 + (0x73e4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x3659593b95346c6 + ((0x1b2b7c9dca9e3630 + ((0xd95a24ee54e9b180 + ((0xcadf2772a74d8c00 + ((0xf2772ad53a6c6006 + ((0xbfc9dca9d363002d + ((0x9dca9d360ed801b2 + ((0xee5419f8d8c00d94 + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x24ee546a0cd8456 + ((0x12772a35066c1bb0 + ((0xd95be50e54e9b180 + ((0xcadf384e9d8d8c00 + ((0x59093b953a6c6006 + ((0xb7b95729d3630036 + ((0x9e0ae54e9b1801b2 + ((0xb2772a74d8c00d94 + (0x6ca8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x3c16f93b95326c6 + ((0x1b29c3953a833630 + ((0xd949dcaa34e9b180 + ((0xcb1f2772a74d8c00 + ((0x92772a35066c6006 + ((0x93b951a6c033003a + ((0xfe4ee564a758016f + ((0xee54ea34d8c00d94 + (0x5124 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x24ee569235066c6 + ((0x1dab7c9dca9d3630 + ((0xd962a4ef94e9b180 + ((0xca4f1472a74d8c00 + ((0x76f93b953a6c6006 + ((0xb7c4dca9d3630039 + ((0xbe4ee54e9b1801b2 + ((0xf5d68a74d8c00ebd + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x3658693b953a6c6 + ((0x1b2b7c9dca8c3630 + ((0xd949dcac3419b180 + ((0xe6df2772a74d8c00 + ((0x56b93b953a6c6006 + ((0x72b3d1a833630036 + ((0x164ee54e9b180127 + ((0xf2772a74d8c00d96 + (0x6ead <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x3816f93b953a6c6 + ((0x12772a35066c3130 + ((0xd95be4ef94e9b180 + ((0xcadf1c72a74d8c00 + ((0x54e93b953a6c6006 + ((0xaad4a4e9d3630036 + ((0x9dca9d489b1801b2 + ((0xee54e9b042c00b7c + (0x5be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x3656e93b953a6c6 + ((0x1b293b9510763630 + ((0xcacf24ee54e9b180 + ((0xfe4ee546a0cd8c00 + ((0xf2772b2d1a6c6004 + ((0x93b951a83363002d + ((0x9dca9d3610d8016f + ((0xb2772a74d8c00d94 + (0x6672 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x24ee54ea34d8426 + ((0x12772a651a833630 + ((0xf1dbe4ee54e9b180 + ((0xcabb5269274d8c00 + ((0x57b93b953a6c6006 + ((0x93b953a833630036 + ((0x9e12e54e9b1801ca + ((0xb2772a28d8c00d94 + (0x6cb2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x3652772a0cf26c6 + ((0x1b2b7d75e89d3630 + ((0xd95bdca9d360a180 + ((0xcadf5493a74d8c00 + ((0xd6faac9d3a6c6006 + ((0xb7d763a9d363003b + ((0x9dca883e1b1801b2 + ((0xd2772a74d8c00d94 + (0x6caf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x3652772b1d1a6c6 + ((0x1b2cac99ca9d3630 + ((0xb7c9dca8d449b180 + ((0xbe4ee972a74d8c00 + ((0x56f72a74d84b6005 + ((0x93b951a833630036 + ((0x9dca9d419b180165 + ((0xee546a0cd8c00e64 + (0x6724 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x3c12772a35066c6 + ((0x1b2cac79ca9d3630 + ((0xd949dcabe4e9b180 + ((0xbebb3c72a74d8c00 + ((0xd6f93b953a6c6005 + ((0x93b95909d3630036 + ((0xbe4ee54e9b1801b2 + ((0xf0a72a74d8c00ecd + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x3656fa0b953a6c6 + ((0x16f93b953a783630 + ((0xef6564ee54e9b180 + ((0xcb0f3872a74d8c00 + ((0x55593a75066c6006 + ((0x72a35066c15b0036 + ((0x9dca9d3613580127 + ((0xf1572a74d8c00b7c + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x2a52772a751a6c6 + ((0x12787b953a833630 + ((0xb7c9dca9d360b580 + ((0x2a4ee54ea0cd8c00 + ((0xee546a0cd8596005 + ((0x93bf5ca9d3630024 + ((0x9dcace469b18016f + ((0xb2772a74dec00b7c + (0x6cb2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x3652772a74d84c6 + ((0x1b2ba49dca9d3630 + ((0xd9575a49d419b180 + ((0xa4ee54ea0cd8c00 + ((0x56f93b853a6c6007 + ((0x72b351a833630036 + ((0xbe4ee54e9b180127 + ((0xf2772a74d8c00dfd + (0x6f6d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x3652772af53a6c6 + ((0x1b2cad61ca9d3630 + ((0xd95124ee54e9b180 + ((0xbe4ee54ea4cd8c00 + ((0xb9593b953a6c6005 + ((0x72a3506753630034 + ((0x9dca8d441b180127 + ((0xf2772a74d8c00cac + (0x69ed <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x3652756a75066c6 + ((0x12772b3d8e8d3630 + ((0xd95be4ee54d1b180 + ((0x2b0f2772a74d8c00 + ((0xf6f93b953a6c6007 + ((0xb1c9dca9d3630035 + ((0xea4ee54e9b18016f + ((0xee546a0cd8a00d95 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x24f0e72a35066c6 + ((0x16f93b95448d3630 + ((0xd9656ad274e9b180 + ((0xca4f0272a74d8c00 + ((0xf2772b1d1a6c6006 + ((0x72a751a83363002d + ((0x95989d419b180127 + ((0xf27729b07ac0093b + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x3652772aa93a6c6 + ((0x16f93b953a6c24b0 + ((0xb7d824ee54e9b180 + ((0xcadf276f274d8c00 + ((0xe546a0cd81f5006 + ((0xb7ce1ca9d3630000 + ((0x9dcac9469b1801ca + ((0xe54ea34d8c00d94 + (0x5beb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x3652772a74d8426 + ((0x1b293b9532833630 + ((0xd95bebad34e9b180 + ((0xbe4ee55da74d8c00 + ((0xf1272a35066c6005 + ((0x93b951a6c1e30024 + ((0xf64ee54e9b18016f + ((0xe8d419b056a00d95 + (0x24 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x3652772ae1066c6 + ((0x1b2b7cb9ca9d3630 + ((0xd95d64ee54e9b180 + ((0x9dca8d419b028c00 + ((0x59593b713a6c6004 + ((0x9e49dca9d3630036 + ((0x564ee55e2758016f + ((0xee546a0cd8c00d96 + (0x66e4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x2df2772a64d8666 + ((0x199b7c9dca9d3630 + ((0xd96564ee44e9b180 + ((0xca4ee546a20d8c00 + ((0xb9593b953a6c6006 + ((0xb7c9dcac33630035 + ((0x4a4ee54e9b1801cc + ((0xf2772a28d8c00d95 + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x3652772a750e6c6 + ((0x1b293b954e9d3630 + ((0xd95be4ee64e9b180 + ((0xcb2b3872a74d8c00 + ((0xf1972a35066c6006 + ((0xcac9dcacf2ab0024 + ((0x9dca8d360e1401b2 + ((0xf2672a74d8c00004 + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x3654093b953a6c6 + ((0x1b2b7c79ca9d3630 + ((0xd949e00e564a7580 + ((0xbe4ef24ea34d8c00 + ((0x56fabb953a6c6005 + ((0x93b953a8d3630036 + ((0xbe4ee54e9b180187 + ((0xb2772b0cd8c00ef5 + (0x6cb2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x3652763ab53a6c6 + ((0x16f93b95928d3630 + ((0xcac9dcacf469b180 + ((0xca4ee559a74d8c00 + ((0x52772b253a666006 + ((0x93b953a8d3630036 + ((0x9dcac7469b140191 + ((0xee55c2c8d8c00004 + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0x3656f93c193a6c6 + ((0x1b2b7d75ec9d3630 + ((0xb7c9dca9d481b180 + ((0x364ee546a0cd8c00 + ((0xf0072a35066c6005 + ((0x9c3953a8d3630024 + ((0x958e9d469b18016f + ((0xacc63a74d8c0093b + (0x49dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0x3a16f93b953a6c6 + ((0x1b2c3c9dcab83630 + ((0xd949dca9d419b180 + ((0xbe4ecf56a34d8c00 + ((0x76f93b953a6c6005 + ((0xa949dca9d3630037 + ((0x564ee54e9b1801e3 + ((0xf2772a74d8c00e56 + (0x6ced <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0x3656f91b953a6c6 + ((0x1b2a1c9dca9d3630 + ((0xd95c24ee54e9b180 + ((0x9dca8d419b0ccc00 + ((0x57c93b953a6c6004 + ((0xb7d61ca9d3630036 + ((0x951a83411b1801b2 + ((0xee546a0cd8c0093b + (0x7964 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0x364e55ca75066c6 + ((0x16f93c2dca9d3630 + ((0xc249dca9d469b180 + ((0xbe4ee561b00d8c00 + ((0xee546a0cd8366005 + ((0xcac9db49d3630024 + ((0x9dcac3469b1801b2 + ((0xf2772a74d8c00b7c + (0x696d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0x3655f93b953a6c6 + ((0x16f93b951a883630 + ((0xd95be4eec4e9b180 + ((0xcadf3872ae0d8c00 + ((0x58893b953a6c6006 + ((0xb7c9dcab43630036 + ((0xbe4ee54e9b1801b2 + ((0xb2772a74d8c00df5 + (0x7332 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0x12772a0cd8375 + ((0x93b951a8322a8 + ((0xa649dca8d419b180 + ((0x4adf2772a74d8c00 + ((0xf2772aa13a6c6007 + ((0x93c21ca9d363002d + ((0xbead274e9b1801b2 + ((0xef94ea0cd8c00d95 + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0x3656f93b553a6c6 + ((0x19dcac9dca9d3630 + ((0xd9656ab274e9b180 + ((0xcb2b5972a74d8c00 + ((0x56f96b953a6c6006 + ((0xcac9dcab04eb0036 + ((0x9dca8d419b1801b2 + ((0xf2772ae93ac00aec + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0x32b2787b953a6c6 + ((0x195a549dca9d3630 + ((0xb7c9e18e54e9b180 + ((0xcadf5d4e9ccd8c00 + ((0x52772a74fe6c6006 + ((0xb7c9dcaae4eb0036 + ((0x56bad24e9b1801b2 + ((0xb2772a74d8c00d96 + (0x70b2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0x24ee546a0cec6c6 + ((0x1b293b95929d2ab0 + ((0xd95bdcaa64e9b180 + ((0xca612772a74d8c00 + ((0xee546a0cd8536006 + ((0xb7c9dcab83630024 + ((0xbe4ee54c1b1801ca + ((0x72772a74d8c00d95 + (0x6caa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0x3659293b953a6c6 + ((0x1b293b95649d3630 + ((0xd949dca92419b180 + ((0xbe4f0f72b3cd8c00 + ((0x56f93b713a6c6005 + ((0x93b95928d3628036 + ((0xbebadb4e9b180000 + ((0x52772b3cd8c00d95 + (0x5be9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0x3656f93bc93a6c6 + ((0x16faac9d3a8d3630 + ((0x93b951a833615180 + ((0xbe4ee54ea54d8c00 + ((0x59593ab53a6c6005 + ((0xaf49dca9d3630036 + ((0x1e4ee54e9b1801b2 + ((0xac94ea34d8c00d96 + (0x49dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0x3656f93b95626c6 + ((0x1b2b7c9dc89d3630 + ((0xecc9dca9d419b180 + ((0xb6df2772a74d8c00 + ((0xee546a0cd8556006 + ((0x72a35067c3630024 + ((0x764efd4e9b180127 + ((0xf3672a74d8c00b7d + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0x3654172a75066c6 + ((0x1c1b7c9dca9d3630 + ((0xd95be4ee54e98180 + ((0xbe4ef572a74d8c00 + ((0x59193b953a6c6005 + ((0xaeb493a8d3630036 + ((0xbeb0e54e9b18016f + ((0xee555a74d8c00ecd + (0x5be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0x3657893b953a6c6 + ((0x1dbb7c9dca993630 + ((0xcac9dca9d469b180 + ((0x564ee566274d8c00 + ((0xb6f93b953a6c6006 + (0x39 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states5 (i : Nat) : Nat :=
  (states5Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys5Packed : Nat → Nat → Nat
  | 0, 0 => (0xa2fb3a0ee65426 + ((0xebbd579f6e2605 + ((0x1077300e1cd08ca + ((0x2f1c04cc616df33 + ((0x31b188cc649a89a + ((0x3f329a3f6c35a3f + ((0x4de644d3a31b226 + (0x541253db453fce3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x58e052a9804f9e9 + ((0x60026828a7bca70 + ((0x6188e41360453f4 + ((0x67241ae19ea9c41 + ((0x70f4e295220f02b + ((0x76863c6ed2ed2f1 + ((0x76a50c52ae19984 + (0x82e80b7c9ec9f5d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x898ccea261eba01 + ((0x9476290860988e4 + ((0x95c31feb752b6a6 + ((0x96fcc9b7fd7a203 + ((0x99dcbeb87eaf258 + ((0xa1ef92c8ab256a4 + ((0xafa950e35a7e46a + (0xb034020d000c205 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0xd3a098620cd1505 + ((0xddee0c8433b226d + ((0xde1cdfd783f6b2f + ((0xe11a0222575e2c5 + ((0x10d4988093b9afa9 + ((0x10fe81792e05bbc8 + ((0x126d959d48626aa7 + (0x12a00c3f6681cdd8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x1376d9b0263597c8 + ((0x142419b9c573ff38 + ((0x15470b5c859baf66 + ((0x155fa3bd991fd2e9 + ((0x158f5ed0eb5c11f3 + ((0x166771870ea6a586 + ((0x16fe6d611a9bf933 + (0x176ab237a57ff305 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x1794113d3cee49ab + ((0x183d289ccd9b9c06 + ((0x186c56e796c2495d + ((0x198fc716c17640e7 + ((0x1999782110bd8097 + ((0x19a4993b667d271d + ((0x19f98d0ee7d6e186 + (0x1a075a90d8765e20 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x1a76f8b1621ef172 + ((0x1ab349c497197527 + ((0x1af9e40e7065c710 + ((0x1b2bc49361e01d9c + ((0x1c51263d6bca3da4 + ((0x1cb4d6d3673ccc05 + ((0x1d5df6a15481b618 + (0x202c803de3b74d89 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x2206bc6b42e2cd79 + ((0x22bc7feffd825189 + ((0x2319fe7f0cec90a2 + ((0x235675bd3fd10a11 + ((0x248958e0896fd861 + ((0x2545684b5e5392d2 + ((0x25475d53316df017 + (0x25487e03d35f2807 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x25599a2fa876d0e5 + ((0x26419db16bdb0639 + ((0x2686cd5815e4d411 + ((0x26b7af6ed3067b8f + ((0x276e7194f43755d4 + ((0x27cefe4036edcb16 + ((0x28d868244c059048 + (0x28efa78094d8a812 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x29c0c7b89322fe65 + ((0x2ab678d111f266a2 + ((0x2bc68681efadbfd8 + ((0x2bcb1eec51de2eed + ((0x2bebc7f87f0355ff + ((0x2c53bcad9c13c93a + ((0x2c6b73b1376629ca + (0x2df65e3936549b29 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x2e28514878b23565 + ((0x2e5c5986d1e48801 + ((0x2f020736ee719175 + ((0x2fbba1c81dcd5c6c + ((0x2fbdc5e1eca1bb0e + ((0x312c407570368e57 + ((0x32c5ca448d06636e + (0x32d5d450864d66e3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x349dd0cc7ca0b065 + ((0x34cd5f4030750a6d + ((0x35fb10871ddb21b6 + ((0x3601ad7a0ad7486e + ((0x364f2dd5df6fbbb6 + ((0x36dc61f5c91a6691 + ((0x36df7c6ea43da14c + (0x385e2dc5b52f4327 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x386d82a9c3c58f20 + ((0x38ba2cef992a0d2e + ((0x38c00635cb38968e + ((0x3a1fecf33b84703e + ((0x3a90e7fc6246bda1 + ((0x3ac0e4f89970420f + ((0x3afdf2eb84a1813f + (0x3b0836c457429f58 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x3c26e00fb1ca1e1b + ((0x3c912c420dfc38bf + ((0x3ccbcd3ef982880d + ((0x3ce4e5bf427bf761 + ((0x3d0252905704669e + ((0x3d1d102ae40549d5 + ((0x3dbf57a7f00db1e4 + (0x3ec105add4eb221d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x3f5c2c6e1cf610c1 + ((0x4015b8388cbe02d8 + ((0x401987054c8daa3c + ((0x407fccb9186fc057 + ((0x4083d337a8bfc4e0 + ((0x40a5a3942f0f0c59 + ((0x410d010b5921f9f5 + (0x4193a4747ed1c0f4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x4203ec0318428d75 + ((0x431be255c1b0edf7 + ((0x431f90d75e284e9d + ((0x4424267be7d2e71b + ((0x4475ac9dd8bbc89c + ((0x44d5c92ef11713d5 + ((0x44daa564756159b3 + (0x4663db407a21e344 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x46986b974e5f4c96 + ((0x46b3966203f00bf5 + ((0x46dbd9190693708a + ((0x4a106972b79c1bc8 + ((0x4b175b6414e35b98 + ((0x4b1ca61bf95c313d + ((0x4d2a4cfff7e8b533 + (0x4f88c1dfabc069f5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x500e7f5c52f9b19b + ((0x503a5e3797fe4ce5 + ((0x504db80f4124bf8a + ((0x51bc78d94fd72400 + ((0x51e75c8c39e79317 + ((0x521c4e4ca9fac464 + ((0x52529268ffd8db3f + (0x5289fe7cb1d06c31 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x54c9eeac4da42e2f + ((0x54dbc001b931ac4a + ((0x54fa8995a6b206d8 + ((0x55416ecc62e528a3 + ((0x55d5102925ed7529 + ((0x57429fff0c7c503d + ((0x5820d10ce06f68a7 + (0x58e0e086a8aa7b83 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x58e4616b89723fe7 + ((0x58ea2896f7f6b20a + ((0x5a40a665ad62067e + ((0x5b5615ea0794b353 + ((0x5bcc1894542faf75 + ((0x5caca8776df33496 + ((0x5cbb5cca6f1b8042 + (0x5ce51cfed69034a3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x5d246f88c74bb8a8 + ((0x5d3b859bab1f4a8e + ((0x5d52e7810f8766b2 + ((0x5d8775298765ac26 + ((0x5d9021d66c2227bd + ((0x5f04346c592b73b1 + ((0x60dbff94690a77fa + (0x613caf54e3291b75 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x616673f4bf298ee3 + ((0x62eee53c15a1403b + ((0x630f10a442d2a07e + ((0x632ec1467b5b1a4b + ((0x645cc14f2fd8fb54 + ((0x650c61322a4dfa30 + ((0x65159f0b0b1ef440 + (0x653e07f7945a4d4a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x65dd95e562bf3dd2 + ((0x6709cb37f9bdc767 + ((0x672fc684c8cf28b1 + ((0x68c5be981852892b + ((0x69092c19d086ad1f + ((0x696aabc7600af31d + ((0x6a213fdcf51c20ce + (0x6a610619f80c234d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x6ac1c8dcdf5d643e + ((0x6bc72b08024ae434 + ((0x6c28a615353ee66f + ((0x6c7d1a156566f530 + ((0x6c8a3fe89acbcb1e + ((0x6cb8658db316154c + ((0x6d26c6da721e7f18 + (0x6d42c1e03a22a077 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x6db313ad232e4afd + ((0x6db93b5465de5d98 + ((0x6efc996361b65ff7 + ((0x6f0acffaf5d8f13b + ((0x70395af27777f90c + ((0x70e34482f1cc601a + ((0x724064bafc6f0653 + (0x7248905129b4f004 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x724c9f1d4de33f52 + ((0x73da1c1a6ab1fb8a + ((0x7402273e71e00d52 + ((0x741d29a7949c167c + ((0x745409ceca886f91 + ((0x74db72de2ce333f6 + ((0x74f0827fec24f3e5 + (0x7509457823ae5999 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x7540af93094d849c + ((0x7558cd717ba39d65 + ((0x765da2aadd019256 + ((0x76bfe98785580d92 + ((0x76d37dd216d3b0ff + ((0x77353946e1aa6016 + ((0x773ddb19b50b6048 + (0x775fb98bcd91fac9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x77793c4f524bc0dd + ((0x77a56fd3cdbe6386 + ((0x77bb84a45fe49c4d + ((0x7802d6701db6f996 + ((0x78d4e186710a95f8 + ((0x793849ff7dc1ea8b + ((0x7a701e4d36e61104 + (0x7b335631c558e5ec <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x7ba76ecb275a5646 + ((0x7bf55565c0d9a43c + ((0x7c75ed91f8787061 + ((0x7c8511bed5627723 + ((0x7d89c74d23567475 + ((0x7da0433ff5836697 + ((0x7db232c588819606 + (0x7fafe7f275b69ab5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x8067319f88fb0954 + ((0x808d19ca7d2da13a + ((0x80a6690243148709 + ((0x80d4c45182c7c08b + ((0x80fdac1cc75211ef + ((0x813a59d41c6c08aa + ((0x81e04d54c96d93b3 + (0x824b347dd96bc86e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x82e65351cf84981e + ((0x83066ebc5aa79848 + ((0x830a1834df317083 + ((0x836db871ba713add + ((0x85f82cbc36cc0b33 + ((0x872428434d94aec9 + ((0x8785ed589ae1d36f + (0x87b8659f45907e14 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x884b4440db42ddf6 + ((0x88743a9e177cfe2f + ((0x8898c8624824293f + ((0x88f72058e3a9794b + ((0x8a556b74602d8283 + ((0x8a727c3238348e42 + ((0x8a7436bbab79bf8a + (0x8ac85bfd33b1ec03 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x8ad8e110418f92b3 + ((0x8bb84e7a8672af48 + ((0x8bc91902109330a4 + ((0x8c71ee86bfe971cd + ((0x8c7b69bd704a65ec + ((0x8cd537fb64356d0b + ((0x8d4857bb079919c8 + (0x8db48490609ca14e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x8e2b3bb70c660273 + ((0x8e4a8448e94178c5 + ((0x8ea94d297bbda97e + ((0x8fc9a5a54e4a3bc2 + ((0x90303e9963e49a14 + ((0x9080956ddf974c08 + ((0x911edf04f578c43f + (0x91c2a8b8013326e6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x92452b90229f7804 + ((0x9357ddcbc2d30fab + ((0x941d45dc1f78c52f + ((0x9484b1af4b2f5f46 + ((0x950e29546f31e1bf + ((0x95db80326f1ed5c1 + ((0x965a8911817a4d64 + (0x96796c7db57d597e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x96be30efc09e1fee + ((0x971051f5f4e71539 + ((0x97ccb8eb68ea7014 + ((0x98dcc69c46a5c94a + ((0x98efb7eebc9e41a6 + ((0x999e2683ccc85361 + ((0x99b418742b25809b + (0x9b3060876bc57475 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x9c6341c6d4c4f7a8 + ((0x9ca2b69be683a845 + ((0x9ee76ed9903d5b14 + ((0x9fcdf2e45df31434 + ((0xa013faf7c1bab61c + ((0xa0846db40a6d6552 + ((0xa0c4b568dd9f9b72 + (0xa115c8d9a300ace0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0xa1e39f5a876d13df + ((0xa244f7ec11cdf37e + ((0xa2d8359129339810 + ((0xa34ac42504d7e6d4 + ((0xa4366dcd3c6709a3 + ((0xa4e481027e82c627 + ((0xa5b29b642665221f + (0xa5f97c6c8773c4db <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0xa66cfe00bfb69a0d + ((0xa67379544651212d + ((0xa6f58d018f33cc28 + ((0xa70f8b1bba8672c7 + ((0xa8b001e525a6f9ff + ((0xa93d202a08c2278d + ((0xa9a76c5c64f44231 + (0xa9c0d79fe0ff45a6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xa9c2b0a285cbc66f + ((0xaa20657661782fe9 + ((0xaa3a9c4f45c8b286 + ((0xaa4716173788cb12 + ((0xab0e61900f6ff912 + ((0xac01565bbc07ca33 + ((0xaca4ef349a284ac3 + (0xacfe77bf466f9773 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xad061027ef837464 + ((0xad2bf852e3b60c4a + ((0xad34789ef435dffe + ((0xada722429740780c + ((0xafac5102f53b2380 + ((0xb00df311cf39e05b + ((0xb1f91104cb6bc01d + (0xb31ccbad11cb07da <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xb3aeabb1a5575608 + ((0xb3eba4e651e75252 + ((0xb622518cee5ecb18 + ((0xb68c84439c966812 + ((0xb79136aa8a91183d + ((0xb9708d3dbeecca9f + ((0xbb08c3eb981f9648 + (0xbb7ae8b8f5761723 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xbc2fea434f32d5b7 + ((0xbcaa879e3c2af4f3 + ((0xbd36774ebe75920b + ((0xbd5a977059afd9a7 + ((0xbd6d358ea2500886 + ((0xbddf9a99c238b5d1 + ((0xbee40a188927e314 + (0xbf45d4299fe022ac <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xbfbf20252ca1716e + ((0xc1a08e10c88ac2f2 + ((0xc2706410c956a668 + ((0xc3a85b8e4871f9e8 + ((0xc49c3a1ba1d083b2 + ((0xc4aa4a04c42cef54 + ((0xc4b2c5adbacff6d5 + (0xc56eda49ddf1586d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0xc6cd8336a7b97165 + ((0xc8b2ee264ce70986 + ((0xc9bd211d74206708 + ((0xc9c5ef24c3d7c875 + ((0xcb074c38710de169 + ((0xcb4d8a7af12e05b7 + ((0xcba3ecd5423203bc + (0xcc4cc2e4bf952ea6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0xccf35dffb790a747 + ((0xcd09acd8e48c66cc + ((0xcd245980c43dfc66 + ((0xcec32a4502b5682f + ((0xcf110aa294a0ac9d + ((0xd0bf3def013e9802 + ((0xd1093b11b7975843 + (0xd1581fbe7d204724 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xd1aac5937df318ab + ((0xd30675ddfdd553b8 + ((0xd31b4e6a8594d080 + ((0xd37b41e844dfcda6 + ((0xd401ce214d13d7d8 + ((0xd4041cb1a85de916 + ((0xd44cdecf38e5baf5 + (0xd4b72b019517d599 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xd4edabe8c14a8403 + ((0xd5bf16028dc33432 + ((0xd5dbfeb26f4a929d + ((0xd62699d4a2d4d7e6 + ((0xd6603cece28def18 + ((0xd6c4b482b3e9e0f2 + ((0xd7297a0dfeffa4fa + (0xd7802a8548a57434 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xd7a7b6858da48a7b + ((0xd7c65563aaa93be3 + ((0xd7fce4fa63dc6077 + ((0xd955b7a66d941d6d + ((0xd970a04920227795 + ((0xd99d5647acf80283 + ((0xd9acb5d46723640b + (0xd9bea49129ec837e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xd9cea5a80a0e1ebe + ((0xd9d4de85d5a2db86 + ((0xdac9853e86a667e1 + ((0xdb7f96e3f25880f8 + ((0xdbc25140177bafc9 + ((0xdc9ed8754a492659 + ((0xdca884081f811dd4 + (0xdd0e9aa3882f105a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xdd7025c7e6b3d504 + ((0xddbf5514a413f5b0 + ((0xde58fe03acd4123d + ((0xde75a83944f31791 + ((0xdf05d853dab06233 + ((0xdf78fad3d27c520e + ((0xe060c7169754f28a + (0xe06356f58e0d5bda <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0xe12400614527c991 + ((0xe1312ffa2f8a2577 + ((0xe1c9511870491349 + ((0xe2f83f41fc01a829 + ((0xe2f8a27e24268311 + ((0xe3ae922b239856a1 + ((0xe3f02cad55a82666 + (0xe4d1c4beb6dca5bf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xe50d90e862988191 + ((0xe5c1e044370df74b + ((0xe61f5ed346783664 + ((0xe65bd611795cafd3 + ((0xe6f79180f00e3018 + ((0xe800a304a0fc8085 + ((0xe89fc5ea1019e81e + (0xe8bed00ecef56bb7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xe946fe05a566abfb + ((0xea73d1e92dc2fb96 + ((0xecb92923a783ac42 + ((0xed128d219cd42102 + ((0xed1f3e81a38ee9b9 + ((0xed2a664b5669fd0c + ((0xedbbd9254b7e0c64 + (0xeecbe6d62939659a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xef376508abc0aa13 + ((0xf02c7a46f7ba1ab0 + ((0xf128a59ca5925979 + ((0xf1dba221d93f5380 + ((0xf1dbcf3fedf3bc5a + ((0xf1f6c6b8fb80c2a3 + ((0xf2ef0bb122f62a27 + (0xf3203b224615a890 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xf363c6babab62978 + ((0xf38572bf471383b9 + ((0xf3b066a6da2cf1a4 + ((0xf439b6ce44c33ec2 + ((0xf48bd6565105727b + ((0xf562e605767cc510 + ((0xf56674d40c32b783 + (0xf5668ab1cd1f8e5d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xf664cdad2a603385 + ((0xf67b1ff6a6642592 + ((0xf68f0e293931a909 + ((0xf6f3c8c566fa109c + ((0xf7d2bf946a00b02f + ((0xf7e984f20e488d06 + ((0xf7ec690357b670c7 + (0xf8a689c2f7cb27c2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xf9f08de958485b2d + ((0xfa3116fa84e9ec49 + ((0xfa5e97d55e91233a + ((0xfa67d53a68c462c4 + ((0xfa71274ad0ad8b80 + ((0xfac7fcfb85c8d946 + ((0xfb1dffef29f8b4d6 + (0xfb25e69b3ce492a0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xfb417bd1635e0be5 + ((0xfc4051e4521d62d4 + ((0xfd11413a5d62acfe + ((0xfd1af3160e4c6366 + ((0xfd5e1c7767c70312 + ((0xfe179a48ab69fb92 + ((0xfe1fef6a9c3e9320 + (0xfeb825246b41431b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0xfed93183c347f22d + ((0xff2b58da4d68f5ee + ((0xff2c4063eb55c3dd + ((0xff968c964787de81 + (0xff994b3462e30692 <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys5 (i : Nat) : Nat :=
  (keys5Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states6Packed : Nat → Nat → Nat
  | 0, 0 => (0xcadf2772a74d8137 + ((0x56faac9dca9d363e + ((0xb7c9dca9d3f1b1f6 + ((0x36df2772a74d8fb2 + ((0x56f9c3953a6c6d96 + ((0x9d49dca9d3638036 + ((0x9dcac74e9b1b656f + ((0xa9d469b08ae00d94 + (0xb7c9dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xcadf2772a74d82f7 + ((0x55da949dca9d363e + ((0x93b953a8d360ddf6 + ((0x567f2772a74d8f6f + ((0xf2772a74d8597d96 + ((0x93b953a83363f2ad + ((0xbe4ee54e9b1f654d + ((0xee54e9b066fb2cad + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0xca4f0072a75066c7 + ((0x56f72a74f86c2ebe + ((0xb7c9d9ead4e9b1f6 + ((0xbe4ee54e9b4d8fb2 + ((0xf278fb953a6c7d95 + ((0xc249dca9d3636cad + ((0x75cad24e9b1c01b2 + ((0xee5419b06cdb2b7d + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0xbe4ee5692751a6c7 + ((0x52772a75066c333d + ((0xd95be4ee5619b1b6 + ((0x9dca9d41a08d8e00 + ((0x52772a75066c7d94 + ((0x93b959e8d3637976 + ((0xbe4ee54e9b1c016f + ((0xa9d419b06cfc7d95 + (0xd949dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xcb1d6f93b953a6c7 + ((0x56f93b95869d363e + ((0xb7c9dca9d3d9b1f6 + ((0xbe4f2272a74d8fb2 + ((0xee567a751a6c7d95 + ((0x93b953a88363dbe4 + ((0x959ecc4e9b1f656f + ((0xa9d469b0c4f6f93b + (0xb7c9dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xcb496f93b953a6c7 + ((0x595b2c9dca9d363e + ((0xd95be4ee54e9b1f6 + ((0x732b2772a74d8fdd + ((0x59593b953a6c7d96 + ((0x93b953a8322b7836 + ((0x9dcaad4e9b1c01b2 + ((0xb3f72a74d8fb2b7c + (0xd95beb <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0xcadf2772a74e86c7 + ((0xf3f93b953a8d363e + ((0xb7c9dca9d3609ded + ((0x2adf2772a74d8db2 + ((0x76f93b953a6c7007 + ((0x93bfdca9d363ecb5 + ((0x9dcad84e9b1f656f + ((0xee54e9b056fb2b7c + (0xd96564 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0xcadf6c93b953a6c7 + ((0x56f93b953a6c23be + ((0xb7d764e9d3b1b1f6 + ((0x764ee54ea0cd8fb2 + ((0xf27753953a6c7d95 + ((0x93b953a6c333ecad + ((0x9e4ee54e9b1fcb6f + ((0xee54e9e4d8fb2b7d + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0xcadf277d3953a6c7 + ((0x5a6cac9dca9d363e + ((0xcac9dca9d36165f6 + ((0xbe4ee54e9b000fb2 + ((0x52772a74d85d7d95 + ((0x93b953a6c08becb1 + ((0xbe4ee54e9b1f656f + ((0xee54e9b01afc4d95 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x3996f93b953a6c6 + ((0x56f93bf1ca9d3638 + ((0xb7c9dcadd4e9b1f6 + ((0x9dca9d419d8d8fe0 + ((0xf2772a74d85d7d94 + ((0xb7c9dca9d363ecad + ((0x9dca9d469b1f65a0 + ((0xee54e9b006f6fb2c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x72df2772a751a6c7 + ((0x16f93b953a8d363e + ((0x93b953a833614dfc + ((0xcadf5593a74d8db2 + ((0x56f93b953a6c7006 + ((0x93b95929d3636cae + ((0xbe4ee54e9b1c01b2 + ((0xf1172a74d8fe7d95 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0xcadf2772b5d3a6c7 + ((0x16f93c3dca9d3636 + ((0x93b953a8d360adc0 + ((0xbe632772a74d8f6f + ((0xf4a93b953a6c6d95 + ((0xb7c9dca9d363802d + ((0x9e1ae54e9b1f9fb2 + ((0xf2772a74d8fb2b7c + (0xec6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0xca4ee54ea0cd8557 + ((0x52772a75067c363e + ((0xd95bebad24e9b1b6 + ((0xbe972772a74d8e00 + ((0xee54ea34d8597d95 + ((0xb7c9dca9d3635be4 + ((0x564ee54e9b1801c2 + ((0xee54e9b094e00d96 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0xcadf2772a74d8457 + ((0x5aeb7c9dca9d363e + ((0xb7c9e48e54e9b1f6 + ((0xbe4ef94e9b0bafb2 + ((0xf2772a74d8377d95 + ((0x93c05ca9d363ecad + ((0x959a9d469b1f656f + ((0x50f72a74d8f6f93b + (0xb7c9e2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0xcadf2772b8d3a6c7 + ((0x56f93b953a6c31be + ((0xc8c9dca9d36199f6 + ((0xcb2ae54e9b03edb2 + ((0xf2772b513a6c7006 + ((0xb7c9dca9d363ecad + ((0xa4ee54e9b1fa9b2 + ((0xf2756a74d8db2b7d + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x82df278fb953a6c7 + ((0x56f93b951a83363f + ((0xb7c9dcad24e9b1f6 + ((0x564f1272a74d8fb2 + ((0xf2772ae0d8597d96 + ((0x93b953a883636cad + ((0x9dca9d36091c01b2 + ((0xa9d469d4d8fb2b7c + (0xb7c9dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0xcb592772a75066c7 + ((0x1b2cac9d3a6c15b6 + ((0x93b953a83360e1c0 + ((0xbe4ee567a74d8fb2 + ((0xf2772a74d8627d95 + ((0x93b953a6c04becad + ((0x9dca9d360e9f656f + ((0xee54ea34d8db2b7c + (0x5be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0xcadf2772a74d8527 + ((0x59593b953a6c0a3e + ((0xb7c9dcacc4e9b1b6 + ((0x2adf2772a74d8e00 + ((0xf2772a74d80a6d96 + ((0xb7c9dca9d363802d + ((0xbe4ee54e9b1f6598 + ((0xacf5ca74d8fe8d95 + (0xd95bdc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0xcb476f93b953a6c7 + ((0x56fb449dca9d363e + ((0xb7c9dca9d389b1f6 + ((0xbe7f2772a74d8fb2 + ((0xf5c93b953a6c7d95 + ((0x93c95ca9d363ecad + ((0xbe4ee54c9b1b656f + ((0xf1272b3cd8e00d95 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0xcadf2772a74d85c7 + ((0x57fb7c9dca9d363e + ((0xb7b953a8d3607db6 + ((0xbe4ee54e9b0a2e00 + ((0xf5593c653a6c7d95 + ((0x72a74d81f0536cad + ((0x9dca9d4c9b1c016f + ((0xb2772a74d8fb2b7c + (0xd95be7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0xcadf4893b953a6c7 + ((0x3b2b7c9dca9d363e + ((0xb7c9dca9d360c5fb + ((0x9e24e54ea34d8fb2 + ((0x56f93b95706c6b7c + ((0x93b953a833638036 + ((0x9e20e54e9b1f6549 + ((0xf2772a74d8fb2b7c + (0xd95e6d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x4f656f93b953a6c7 + ((0x56fac49dca9d363f + ((0xb7c9d3a8d360adb6 + ((0xbe4e9d360ac14c00 + ((0xf2772ae13a6c7005 + ((0x93b953a83363ecad + ((0x9e32e54e9b1fabb2 + ((0xee56ba74d8fb2cac + (0xecdbe4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x87656f93b953a6c7 + ((0x52772a75066c0fbf + ((0x93b953a833d1b1f6 + ((0xca4ee54ea0cd8fb2 + ((0xf3e93b953a6c7ede + ((0x72a751a6c0a3ecad + ((0x9dfae54e9b1edf27 + ((0xb2772a74d8fb2b7c + (0xd95bec <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0xcb396f93b953a6c7 + ((0x1b2b7c9dca9d363e + ((0xb7c9dca9d36021fc + ((0xcadf2772a74d8fb2 + ((0xf2772a74d8467f26 + ((0x93b953a8d363ecad + ((0x9dca9d401b1f376f + ((0xf2772a74d8fb2b7c + (0xd9602d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0xcadf2772a74d82b7 + ((0xf4da549dca9d363e + ((0xb7c9df2e54e9b1ed + ((0x3edf2772a74d8fb2 + ((0xf5d93b753a6c7f07 + ((0xcac9dca9d363ecad + ((0xbe4ee54e9b1fcdb2 + ((0xee54e9b060fb2d35 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0xcadf2772a74d81a7 + ((0x56f93b953a6c2cbe + ((0xb7c9dca9d36061f6 + ((0x569b2772a74d8fb2 + ((0xf2784b953a6c7d96 + ((0x93c01ca9d363ecad + ((0x9e34e54e9b1f6595 + ((0x2e54ea34d8fb2cac + (0xb7c9e3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x97b76f93b953a6c7 + ((0x58493b953a6c2abf + ((0xb7c9dcacd4e9b1f6 + ((0xbe4ee54e9bcd8fb2 + ((0xf2993b953a6c7d95 + ((0x93b951a833636cad + ((0x9dca9d360c9c01b2 + ((0xadd4ea0cd8fb2b7c + (0xd949dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x3856f93b94d8366 + ((0x1b2cac9dca6c1b30 + ((0xcac9dca9d36199c0 + ((0xcb2b2772a74d8fb2 + ((0xee54ea35066c7f2e + ((0x93b953a6c03beca4 + ((0x953a8336029f656f + ((0xee54e9b036fb293b + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0xadf2772a74d8367 + ((0x59593b953a6c1b3f + ((0xb7c9dca9d3a9b1f6 + ((0xbe9b2772b3cd8fb2 + ((0xf2772a74d80f7d95 + ((0xc549dca9d3636cad + ((0x9dca9d3605dc01b2 + ((0xf2772a74d8fb2b7c + (0xf16cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x3659593b953a456 + ((0x1b2b449dca9d3630 + ((0xb7c9dca9d36169c0 + ((0xcadf2772a74d8db2 + ((0xf27873953a6c7006 + ((0x93b953a6c12becad + ((0xfe4ee54e9b1b656f + ((0xee54ea34d8e00d95 + (0xb7d364 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0xcadf2772a953a6c7 + ((0x52772b253a83363e + ((0x93c01ca9d469b1f6 + ((0xbe4ee54e9b0c8f6f + ((0x56f72ae53a6c6d95 + ((0x8cb95ae9d3638036 + ((0x95ba9d36199f6527 + ((0xee54e9b03ed6f93b + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0xcb2b5d93b953a6c7 + ((0x16f93b951a6c1b36 + ((0xb7c9dca6c1b02980 + ((0x9dca9d469b0cce00 + ((0xee54ea35046c7b7c + ((0x93b953a8d363dbe4 + ((0x9dca9d36089fcb6f + ((0x12772a74d8fb2b7c + (0xd95be7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0xcb2b2772a75066c7 + ((0x56f9e49dca9d363e + ((0xb7c9de6e54e9b1f6 + ((0xbe4efb72a74d8fb2 + ((0xee54e9b08a427d95 + ((0x72a751a6c1b3eca4 + ((0x9e24e54e9b1edf27 + ((0xf5d93a74d8fb2b7c + (0xd9692d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x97656f93b95326c7 + ((0x599b7c9dca9d363f + ((0x93c7dca9d419b1f6 + ((0x564ee54e9d8d8fb2 + ((0xee54ea34d8146d96 + ((0x72a74d8140530024 + ((0xbe4e9d360ad80127 + ((0x92772a74d8e00d95 + (0xd95be8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0xcb2b2772a74d80e7 + ((0x56f9cc9dca9d363e + ((0xb7c9dca9d360ddb6 + ((0xbe4ee54ea348ac00 + ((0x56f93be53a6c6005 + ((0x93b953a450530036 + ((0x9dca9d469b1c016f + ((0xee54e9c8d8f6fa64 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0xcadf2772a74d8147 + ((0x5a493b953a83363e + ((0xd95bd3a6c1587db6 + ((0xbe4ee54e9b068e00 + ((0xf2772a35066c6d95 + ((0xb7c9dca9d363802d + ((0x9dca9d469b1f659b + ((0xa9d419d0d8f6faec + (0xd949dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0xcadf2772b453a6c7 + ((0x56f93b953a6c2c3e + ((0xcac9dca9d36155f6 + ((0x564ee54e9f0d8fb2 + ((0x56f93b953a6c7d96 + ((0x72a751a83363ecb3 + ((0x9dca9d36049edf27 + ((0xee55e274d8fb2b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x3652784b953a6c6 + ((0xdb2b7c9dca9d3638 + ((0xb7c9dcaa94e9b1fb + ((0xc2df2772a74d8fb2 + ((0xf1f72a74d8667d96 + ((0x93b953a70363dbe4 + ((0x9dca9d36109f656f + ((0xf2772a74d8fb2b7c + (0xd95dad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x3652772a74de6c6 + ((0xf2772a751a763638 + ((0xb7c9dcadf4e9b1ed + ((0xbe4f1972a74d8fb2 + ((0xd9593b953a6c7d95 + ((0x93c61ca9d363ecb3 + ((0x9dca9d491b1f656f + ((0xee5679b0aafb2b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0xca4f1284b953a6c7 + ((0x3b2b7c9dca9d363e + ((0x93b953a8336175fd + ((0x9dca9d469b0a8fb2 + ((0x99593b953a6c7b7c + ((0xb7c9dca9d3636cb5 + ((0x9de8e54e9b1c01d9 + ((0xee54e9b0cefb2b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0xcadf277f3953a6c7 + ((0x56f93b953a6c11be + ((0xb7c9dca9d36099f6 + ((0xfe792772a74d8fb2 + ((0xf5d72a74f86c7b7c + ((0x72a751a6c2abecad + ((0xd64ee54e9b1edf27 + ((0xa9d469f0d8fb2b7c + (0xb7c9dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0xcadf278eb953a6c7 + ((0x56f93c1dca9d363e + ((0xb7c9dca9d459b1f6 + ((0x9dcad74ea0cd8fb2 + ((0xf2772a74d83f7d94 + ((0xb7c9dca9d363ecad + ((0x9dca9d36185fcdb2 + ((0xee54e9b052fb2b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0xcadf2772a74d8687 + ((0x56f93b953a6c05be + ((0xd949dca9d419b1f6 + ((0xbec32772a74d8fcf + ((0xf277eb953a6c6d95 + ((0xa6c9dca9d363802d + ((0x4a4ee54e9b1f656f + ((0xf0072a74d8fb2b7d + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0xcadf5872b5d3a6c7 + ((0x56f93b95a09d363e + ((0xb7c9e34e54e9b1f6 + ((0xbe4ee54e9b00afb2 + ((0xf5d93b493a6c7d95 + ((0x72a75066c22becad + ((0xbe4ee54e9b1f6527 + ((0xf27729b06cddcd95 + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x3657f93b94d8366 + ((0x56f93b953a6c3338 + ((0xb7c9dca9d411b1f6 + ((0xcadf2772a74d8fb2 + ((0x96faeb953a6c7f2e + ((0x93b953a6c083ecb5 + ((0x9dca9d469b1f656f + ((0xee54e9b06cfacb7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x3654493b953a6c6 + ((0x57f93b953a6c1b38 + ((0xb7c9dca9d3616df6 + ((0xcb2b2772a74d8fb2 + ((0x52772a75066c7eae + ((0x93b953a6c013f536 + ((0xbdca6c1b07db656f + ((0xee54e9b03ee00d95 + (0xd96564 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xcadf2772a74d8067 + ((0x56f9649dca9d363e + ((0xccdbe4ee54e9b1f6 + ((0xca4ee54e9b028d9c + ((0x59593b953a6c7006 + ((0x72b493a83363f6f6 + ((0x9dcad94e9b1f6527 + ((0xf2772a748adb2b7c + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0x3edf2772a74d8667 + ((0x56fa649dca9d363f + ((0xb7cee4ee54e9b1f6 + ((0xbe4f1772a74d8fb2 + ((0x12772a35066c5d95 + ((0x93c11ca9d3638000 + ((0x953a6c0f851b656f + ((0xacf4ea0cd8e00d93 + (0xd949dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xca4ee54ea0cd8627 + ((0x56fb249dca9d363e + ((0xd95be4e6c1b0adb6 + ((0xbe4ee54e9b0ace00 + ((0x56f72a748a1f6d95 + ((0x93b95c49d3638036 + ((0x953a8d419b1b656f + ((0xee54e9b058e0093b + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0x24ee54ea0cd80a6 + ((0x56faec9dca9d3638 + ((0x9fc9dca9d419b1f6 + ((0xca4ee54e9b084db2 + ((0xf2772b2d3a6c7006 + ((0x93b953a83363ecad + ((0x9dca9d36059f656f + ((0xee558274d8fb2b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xcadf2772a74d82e7 + ((0x1b293a74d82b0a36 + ((0xb7c9dcadd4e9b1c0 + ((0xbe4ee54ea34d8fdb + ((0xee54ea34d81f7ead + ((0xb7c9d3a4515b5be4 + ((0x9dca9d3b1b1c01b2 + ((0xee54ea34d8fb2b7c + (0xeddbe4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0xcadf2772a74d80e7 + ((0x59593b95ba9d363e + ((0xb7c9dca9d36139f6 + ((0xbe4ee54e9b0a6fb2 + ((0xf2772a74d8047d95 + ((0x93b953a8d363ecad + ((0x9dca9d36029f6595 + ((0xee569a74d8fb2cac + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xcadf2772a74d8447 + ((0x56f93b953a89363e + ((0xd95be4ee54e9b1f6 + ((0xbe4ee54e9b0a8fbc + ((0xf3c93b953a6c6d95 + ((0x93b953a83363802d + ((0x9dca9d419b1f6565 + ((0xee54ea0cd8fb2ce4 + (0xf06ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xcadf2f93b953a6c7 + ((0x199b7c9dca9d3636 + ((0xb7c9dca9d36155c0 + ((0xbe4ee54e9f0d8fb2 + ((0x55293b953a6c6d95 + ((0x93b953a6c2fb8036 + ((0x9dcac336175f656f + ((0xa9d419b056fb2b7c + (0xd949dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xcadf2772b3d1a6c7 + ((0x56f93b953a6c34be + ((0xb7d464ee54e9b1f6 + ((0xbe4ee54e9b0d6fb2 + ((0xf2772a74d80c7d95 + ((0xc6c9dca9d363ecad + ((0x9d3a7636165f6595 + ((0xfd72a74d8fb2b7c + (0xb7c9e0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xcadf2772a74d8417 + ((0xf2772b753a8d363e + ((0xcf5be4ee54e9b1ed + ((0x9dca9d419b0b2fb2 + ((0x56f93b953a6c7d94 + ((0x93b953a6c0837476 + ((0xbe4ee54e9b1c01b2 + ((0xee56b274d8fb2d8d + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xcadf2772b393a6c7 + ((0x76f93c7dca9d363e + ((0xb7c9ddae54e9b1fb + ((0x9dca9d469b014fb2 + ((0x56f93b953a6c7b7c + ((0x93b953a6c1cbf3b6 + ((0xbe4ee54e9b1f656f + ((0xf2772a74d8fe5f05 + (0xd96b2d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xcb2b278fb953a6c7 + ((0x56f93bbdca9d363e + ((0xd95be4ee54e9b1f6 + ((0x7adf2772a74d8dca + ((0xf2772a74d8387007 + ((0xa249dca9d363ecad + ((0x9dca9d36141f654d + ((0xee54e9b002fb2b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xcadf2773b953a6c7 + ((0x5aab7c9dca9d363e + ((0xb7c9dca9d360a9f6 + ((0x1edf2772a74d8fb2 + ((0x56f93b953a6c7d96 + ((0x93b953a88363f5b6 + ((0x564ee54e9b1f6595 + ((0xacf63a74d8fb2d26 + (0xd949dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0xcb516f93b953a6c7 + ((0x9b2b7c9dca9d363e + ((0xb7c9dca9d36175f6 + ((0xca4ee5360d828dcc + ((0x56f93b953a6c7006 + ((0xb7c9dca9d363f336 + ((0x9dca9d419b1b6591 + ((0xce54ea0cd8e00d94 + (0xd949e1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0xcadf2772a893a6c7 + ((0x1b2b7c9dca451b36 + ((0xd15be4ee54e9b1c0 + ((0xbe4ee54ea34d8fb2 + ((0xf6f93b953a6c7cad + ((0x93b958e9d363ecb2 + ((0x9dcad84e9b1f656f + ((0xf5872a74d8db2cac + (0x6cad <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0xcadf5b93b953a6c7 + ((0x56fa4c9dca9d363e + ((0xb7d763ee54e9b1f6 + ((0x9e3ee54ea34d8fb2 + ((0x4e54ea0cd81f6b7c + ((0x93b953a963638036 + ((0xa24ee54e9b1f656f + ((0xee54e9b01cdd5d95 + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0xcadf2772ae53a6c7 + ((0xbb2b7c9dca9d363e + ((0xd949dca9d22851ba + ((0xbe552772a74d8e00 + ((0xf277b3953a6c7d95 + ((0x93b953a6c0fbecad + ((0x9e1ee54e9b1f656f + ((0xee54e9e8d8fb2b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0xcadf6a93b953a6c7 + ((0x56fa549dca9d363e + ((0xc25be4ee54e9b1f6 + ((0xcadf2772a74d8fb2 + ((0xf27743953a6c7ede + ((0x893953a83363ecad + ((0x9dcaac4e9b1f6527 + ((0xee54e9b078fb2b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0xbe4ee54ea34f66c7 + ((0x96f93b953a8d363d + ((0xb7c9dca9d36081f4 + ((0xbe4ee54e9b032fb2 + ((0xb2772a74d85d7d95 + ((0x93a75066c15b6cb2 + ((0xbe4ee54e9b1c01b2 + ((0xee54e9b03cfc2d95 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0xcadf278db953a6c7 + ((0x52772a75066c0a3e + ((0xc3c9dca9d36165f6 + ((0x3edf2772a74d8fb2 + ((0x52772a748a426edf + ((0x93b95ae9d3638036 + ((0x9dca9d36019b6595 + ((0xee54e9b02ae00b7c + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0x7adf278cb953a6c7 + ((0x56f93c85ca9d363f + ((0xd96564ee54e9b1f6 + ((0xbe70e54e9b0b2fcf + ((0xb2772a74d8457d95 + ((0x93b95ba9d363ecb2 + ((0x564ee54e9b1f656f + ((0xa9d469b0bafb2d76 + (0xb7c9dc <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0xcadf2772a74d85e7 + ((0x56f93b953a8d363e + ((0xb7c9dca9d4a1b1f6 + ((0xbe4ee54e9b0aefb2 + ((0xf2772b313a6c7d95 + ((0x93b953a6c053ecad + ((0x65ca9d419b1f656f + ((0xee54e9b070db293c + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0xcadf2772a74d81d7 + ((0x5a1b7c9dca9d363e + ((0xb7c9dcae04e9b1f6 + ((0xbe4ee54e9ccd8fb2 + ((0x58793b953a6c6d95 + ((0xad49dca9d3638036 + ((0x9dcad24e9b1f656f + ((0x2e54ea34d8fb2cac + (0xb7c9e2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0xbe4ee56ba751a6c7 + ((0x1b2b7c9dca9d363d + ((0xb7c9dcaa04e9b1f7 + ((0xbe4ee54ea34d8fb2 + ((0xf5d93c013a6c7e7d + ((0x93b95929d363ecad + ((0x9dcacf4e9b1f656f + ((0x32772a74d8db2cac + (0x6cb2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0xcb2b2772a74d8627 + ((0x56f93b953a6c32be + ((0xb7c9dca9d360d5f6 + ((0x564ee54ea34d8db2 + ((0xb2772a74d80a6006 + ((0x93b95b69d3638032 + ((0xbe4ee54e9b1f656f + (0x1b2d4d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states6 (i : Nat) : Nat :=
  (states6Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys6Packed : Nat → Nat → Nat
  | 0, 0 => (0x3a22acf9ed6e8e + ((0x7dc83fdab8d4d0 + ((0x8e69bd22627c8d + ((0x997bbd942f3bd2 + ((0xa2fb3a0ee65426 + ((0xc77bad308a8e54 + ((0xebbd579f6e2605 + (0xef2c8009b3bd7e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x1342dcf4e6bd524 + ((0x18a539611ce0657 + ((0x1f48eab2ca13d74 + ((0x256b43e9fcce135 + ((0x338c6a1ad321c1c + ((0x35dc42e2cb69b68 + ((0x371e5bfbfedd0a9 + (0x3ba56b1be32bc74 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x3e4506734eaa59a + ((0x4b1375076a5dce8 + ((0x6091c1a8aaba5a8 + ((0x68c8ea780881c12 + ((0x741eec9699a8cec + ((0x76863c6ed2ed2f1 + ((0x81a4291dfbeaad0 + (0x8612fc87e041ad9 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x87a02c078399892 + ((0x93839ec556aeb2f + ((0x9476290860988e4 + ((0x98f381a4efa31cd + ((0x9a126d711c35140 + ((0xa1ef92c8ab256a4 + ((0xa738e39ba8e9bbe + (0xba4d385ff527d8b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xc13030acb596b7f + ((0xc8b064e0757eb96 + ((0xcdcab9e487ae018 + ((0xd50f73ad7e4777d + ((0xd629cea0c00b956 + ((0xda1d75a8beac372 + ((0xdcce91c6832d3fa + (0xdd2d376f814bcc6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xde39d8fa5c21fe8 + ((0x10441eb2029ef854 + ((0x106b1e6f2f4ff7dc + ((0x1099fe7cfe1c5615 + ((0x10aa83900bf9fcc5 + ((0x1113b2401760f339 + ((0x12312900fe414e9b + (0x1252b533673de2a1 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 6 => (0x1255040b3c9f2e45 + ((0x12b27561ffb8d063 + ((0x12c5f4e3b12b935a + ((0x142419b9c573ff38 + ((0x1447d282155591c6 + ((0x1488a6f6d8159180 + ((0x16108abcb5b5fdd3 + (0x165237edaa01b61a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 7 => (0x16b089c557b194ff + ((0x16d8df8d68f75839 + ((0x174626f0f7794d78 + ((0x1882482ff7f0b5e0 + ((0x18871e4e7b2d0b7f + ((0x18a518c77d401aad + ((0x18f0855d2e11651b + (0x1913b6f4f9daf15e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 0 => (0x19a927347fed9f36 + ((0x19c5e68ba4736ba0 + ((0x1adfcbd4399c4bd1 + ((0x1b2a3ca6dea8fda0 + ((0x1bce419011f5b597 + ((0x1bf2c6ab3f7611d1 + ((0x1c25b31614dc8bc3 + (0x1c5aec0c7c6a9c8b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 1 => (0x1d5df6a15481b618 + ((0x1d7edf9c77c741b2 + ((0x1e91eee8a00141da + ((0x1f19e74e939777d5 + ((0x1f879ef5fffa4492 + ((0x1fa973d4526b4c66 + ((0x209fdfd5628ae782 + (0x20c56a9d565292af <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 2 => (0x20f5bfa05e084543 + ((0x210644b36be5ebf3 + ((0x21be5185d5ca8a1c + ((0x2319fe7f0cec90a2 + ((0x233ce44af42fd4da + ((0x2545684b5e5392d2 + ((0x25a76f4c15c36b80 + (0x25bb2767a680048b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 3 => (0x25fb03720c39de9b + ((0x26419db16bdb0639 + ((0x26adf91109eda548 + ((0x26d4ca0449412eaf + ((0x276e7194f43755d4 + ((0x280a4a232539119a + ((0x28d1653e8610fa83 + (0x2a4b66d86dd048c2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 4 => (0x2a53a990b8845942 + ((0x2aaa7f416d9fa708 + ((0x2ab678d111f266a2 + ((0x2ae91224d2d44c58 + ((0x2b3b8cf799883aff + ((0x2bc68681efadbfd8 + ((0x2bcb1eec51de2eed + (0x2cb7582b2f816ca6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 5 => (0x2d8e0b08703c288e + ((0x2dffff403a55918b + ((0x2e6ec6703c3e097c + ((0x2e7d6502478c57b4 + ((0x2e936d339329a884 + ((0x2f1be617e8132a49 + ((0x2fcb8a26f71eaca1 + (0x2ff47247d9a264de <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 6 => (0x3023130a4b3443e6 + ((0x30abb9dc04ab9dbb + ((0x30ba57b14de75ba4 + ((0x30e0040fd9da6324 + ((0x32f1ecafc9c34546 + ((0x33059d1e0856bd5c + ((0x33323b9d64121560 + (0x34cd5f4030750a6d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 1, 7 => (0x34df4a3e000ad511 + ((0x34e24c6f192eec4a + ((0x3518e148dec203a2 + ((0x357df382bfa58d92 + ((0x35ad187f361d697a + ((0x35fb10871ddb21b6 + ((0x35fe73a866b17162 + (0x36b1d15734c3be92 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 0 => (0x374cd30b12b86746 + ((0x38ee6e2cdc3571ec + ((0x39524ee167ae6fc5 + ((0x3a017b7272892466 + ((0x3a71b1ff5e9d27d6 + ((0x3b067d3371eaf08d + ((0x3b0f11ea2060ce51 + (0x3c26e00fb1ca1e1b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 1 => (0x3c344f62e51c317f + ((0x3c5e26c36700d224 + ((0x3c912c420dfc38bf + ((0x3cb32805985d9bec + ((0x3cb67971dd69ccf4 + ((0x3cc843e936a68f16 + ((0x3ce77d2506aeddf1 + (0x3df422680d4cb087 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 2 => (0x3ea3258ff2ec0937 + ((0x3ed68d5836deca6d + ((0x3f094dbb922dac7c + ((0x3f5153ea66413b73 + ((0x3f57e2c7e43bed8b + ((0x3fd2a380fed30586 + ((0x4015b8388cbe02d8 + (0x4070ac4b5f022059 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 3 => (0x40e908f3a76df0e6 + ((0x4111729ace1a94d9 + ((0x413bc53339c65252 + ((0x4161f144de136937 + ((0x41bcbc2e27494f79 + ((0x41cb5e956566012b + ((0x43595bf60e0c658a + (0x445c47e7863dd63a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 4 => (0x4471f3b3681fd134 + ((0x448a60ea2b449f7b + ((0x45341f7d89dafefc + ((0x45d9b4a61f917cc0 + ((0x46986b974e5f4c96 + ((0x46e0efa70272c6f5 + ((0x47514fa368bdfb73 + (0x48198365dbb168c5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 5 => (0x493160743402cf57 + ((0x49423e7c34a17e98 + ((0x494a2f503c21611a + ((0x49d9c8b267c10ff3 + ((0x49dc0f54cfadaf48 + ((0x49e9dcd6c04d2be2 + ((0x4a6ddc9b6c3aedc4 + (0x4a7d9c94fb806f38 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 6 => (0x4a7fbfa8f1d90c5b + ((0x4a95cc0a7ef042e9 + ((0x4adc6654583c94d2 + ((0x4c33a88353a10b66 + ((0x4c94e9604e968166 + ((0x4cb9e7e6c6ecc152 + ((0x4d1d896192ca5b74 + (0x4d3ebe5dc9135292 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 2, 7 => (0x4d949e28c490b053 + ((0x4da5233bd26e5703 + ((0x4ee51f1475313bfe + ((0x4f4ddabcfc5ce2e6 + ((0x518d7ab372c2a27f + ((0x51a84c5c1fcc7063 + ((0x51e93eb12ab99b3b + (0x52237fdbd8ebb08d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 0 => (0x534cd79970761058 + ((0x54f03710b1a35e9f + ((0x551f4e652db0e07b + ((0x55a7a597bba959bf + ((0x56371330c46ad8ca + ((0x56a5ca3cb2b5bfb7 + ((0x56c086376ae7c5de + (0x56fcef0bd116c413 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 1 => (0x57cd3f0cc0a1015c + ((0x57da6b800010a60f + ((0x58903042a9c50c64 + ((0x594ce4680f4a37b8 + ((0x59871428377d356f + ((0x59d370a1177e41ea + ((0x5ab584fe4259c18d + (0x5ac99dbecc26dcf2 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 2 => (0x5ba0875e7b763ae4 + ((0x5be00ea536689996 + ((0x5c6a68af5da717b1 + ((0x5d04a50c2bc4f283 + ((0x5d250d779c0397f2 + ((0x5d3b859bab1f4a8e + ((0x5d9d48f258e2630d + (0x5e0ad38e60890327 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 3 => (0x5e4bb797fe674814 + ((0x5e5050026097b729 + ((0x5f275a2637fe877f + ((0x5f904710f456ed90 + ((0x607f29592c6dad40 + ((0x60e11f9a7c264577 + ((0x610ec2bb580d5c19 + (0x612f81792523acaa <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 4 => (0x618f5b557fb5aac6 + ((0x6193f3bfe1e619db + ((0x6350afdf9b4c29a2 + ((0x643f9d30aea6ca7f + ((0x64a1882eb88c9b73 + ((0x650c61322a4dfa30 + ((0x65cafcef7b20ee3c + (0x6691d2f23aa86a59 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 5 => (0x6702d279f9f48f89 + ((0x672fc684c8cf28b1 + ((0x67fe8233bb379ffd + ((0x68c5be981852892b + ((0x6939402c50955e5d + ((0x6959661bc1cad45a + ((0x696aabc7600af31d + (0x69a8a58b6f3626e6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 6 => (0x69f9c40e76e4e63f + ((0x6a026f39235b3e00 + ((0x6a2f31c4776a3118 + ((0x6b8d269103591e21 + ((0x6cb8658db316154c + ((0x6cf6fa4db886fbb6 + ((0x6d0ec57ecc05cc94 + (0x6ddaa3bba04ebd62 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 3, 7 => (0x6e716869da845230 + ((0x6eac1125c083a657 + ((0x6f3baa87ec235530 + ((0x6f831b4997ea76ad + ((0x6fda19779179bd4b + ((0x6fec08345442dcbe + ((0x701511e970f369d6 + (0x7047e36e968fd03b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 0 => (0x708825da16e5da1b + ((0x70b2966ce2985052 + ((0x712ecbc42c64811d + ((0x71309b665b3e53a2 + ((0x71ce5c98476d13c7 + ((0x71efb4e341d20909 + ((0x7278932e8619e7d0 + (0x73261d4c609bfefd <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 1 => (0x73dae05d2f36c17b + ((0x73ec90cd5fd67aa6 + ((0x74582ee3c092965e + ((0x75090788762b1425 + ((0x7513211358dd1f96 + ((0x75a2ba75847cce6f + ((0x75e90dd8a2a9cc2a + (0x768e35acfe4cfcd0 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 2 => (0x76a7e507905d7b71 + ((0x771f778345a17d91 + ((0x775164046f7e22d1 + ((0x775e939d59e07eb7 + ((0x77bb84a45fe49c4d + ((0x77ee2cff85802d90 + ((0x77f6b4bb9a9f6c89 + (0x78c5000f3e5b7b0d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 3 => (0x7958c66f2d752c62 + ((0x7af9dda9fcba295a + ((0x7afdf2fc2aa60061 + ((0x7c9f2d38491d5d2c + ((0x7da0433ff5836697 + ((0x7e472ae48654db73 + ((0x7ecd298d3a70415e + (0x7f6b4425939737b7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 4 => (0x7f6badeff07df699 + ((0x7fe36e5adbc15cd1 + ((0x8042c9ca9b17f592 + ((0x80999f7b50334358 + ((0x80dd055c7e5d48fc + ((0x80e3e6fd76d1c949 + ((0x8167239598d5e22d + (0x8193fc7a0e672f4d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 5 => (0x81e04d54c96d93b3 + ((0x82e5f60465dd896f + ((0x8331ef53d84037cd + ((0x835a6a0a31853819 + ((0x835c20d42c0f5fcb + ((0x844ff8a817d6dc9b + ((0x84acd6fb5d931620 + (0x84d5d45416669539 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 6 => (0x855dde38bdb550c7 + ((0x8564c8abd6170353 + ((0x86302a05a62020ea + ((0x87687c4732af4802 + ((0x87f5482bd4c88761 + ((0x882bf761b6ae435d + ((0x89ddca4a04834ae4 + (0x8b3582933a748859 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 4, 7 => (0x8b9321eb3734f258 + ((0x8c3f324234f4ece9 + ((0x8c9ddf1056f24e04 + ((0x8cbc71cc63880249 + ((0x8d3bf344f54c0396 + ((0x8d4857bb079919c8 + ((0x8d68d73427773548 + (0x8e1824ce8757f02f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 0 => (0x8ee45c76b0517ecc + ((0x8f8bc3fc2d6a8fec + ((0x8fe7f93aedf999cb + ((0x8ffc22900cdb7ce7 + ((0x9095a07017a444c4 + ((0x909e8aedfb03e4c0 + ((0x90f09cafde5d1c72 + (0x90f5609eb01f3286 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 1 => (0x918690bb1a644bc9 + ((0x91e7f3ea39d01cd0 + ((0x92f192ea2aa96e40 + ((0x9311438c6331e80d + ((0x936133bb624fd1fd + ((0x93a069e8792a19f5 + ((0x940817a30794046f + (0x944334518eb8b44e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 2 => (0x94726b81882f881f + ((0x94aafa42286816f8 + ((0x95208a3d7c311b0c + ((0x95960585c81337ea + ((0x95db80326f1ed5c1 + ((0x96478413d5be91f6 + ((0x968ad0ebf73784d0 + (0x96ce104cddf29c28 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 3 => (0x96d29b21a0df57f3 + ((0x96f2f345a4b0b5ed + ((0x97b024aa08ce1bcb + ((0x9850962880e3dbec + ((0x9a5b6105999be2b7 + ((0x9aa44b22c7343200 + ((0x9b377a3e57aab90a + (0x9b4aefae270c1167 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 4 => (0x9befdcdd6ec47b59 + ((0x9c21f9d1fe72e1bd + ((0x9c78f7fff802285b + ((0x9c8ae6bcbacb47ce + ((0x9d37f439bcbd0502 + ((0x9d3cb1cc7c77496b + ((0x9d97b4685537f2c4 + (0x9e8e936ba85a7419 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 5 => (0x9ee76ed9903d5b14 + ((0x9f33809af012de0b + ((0x9f374d9d2b9af512 + ((0x9fd8fd10a2e0c832 + ((0xa01bdd385f4ec6ce + ((0xa0404016064c2c3d + ((0xa05fd4d1af08459e + (0xa084ec446183df39 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 6 => (0xa0c5c6c8d9a32ddc + ((0xa11ef744235c7e91 + ((0xa179672ee8691c1b + ((0xa1b1ff9bbf658aa6 + ((0xa222c8bd3634a7b6 + ((0xa22f216335ba0d14 + ((0xa37eb56a3b99e323 + (0xa3fd7225c068e9c7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 5, 7 => (0xa4247c2de7ade479 + ((0xa49593440127d799 + ((0xa4ed1d68c9b7e6bf + ((0xa5b099cbf1def0bf + ((0xa5f97c6c8773c4db + ((0xa687a6f3878571ad + ((0xa6c6e4bf4761bedd + (0xa717bb8cc9812dd8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 0 => (0xa787f219b5953148 + ((0xa7e9e80a8ce704a0 + ((0xa86e3eeeb1635466 + ((0xa8967758b19a479a + ((0xa912574948651dfe + ((0xa93384705800feb1 + ((0xa93d202a08c2278d + (0xa9a3586ddbffbe40 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 1 => (0xa9ccb98c3461d666 + ((0xab6c0815a0f8ac6e + ((0xac679404bd3944e5 + ((0xad061027ef837464 + ((0xad6c49930b2d4237 + ((0xad82c585dd5a3459 + ((0xae5b4b61c13cefd6 + (0xae8bdb931744198a <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 2 => (0xaeb09dfacfc66cb0 + ((0xaed54edc49bccda5 + ((0xb00a3415ca3beccb + ((0xb034be3402ccb760 + ((0xb0e0ad67c16fce67 + ((0xb120c1664ac02cc6 + ((0xb203a7343c9f6e63 + (0xb27e89e0962096e4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 3 => (0xb3a284b356d1d5af + ((0xb3f9f3c8431c9f77 + ((0xb440a26897aaba34 + ((0xb4a8116b7ed280aa + ((0xb623058220e60159 + ((0xb66e49930f014990 + ((0xb6fde2f53aa0f869 + (0xb796e116c1057cfe <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 4 => (0xb80bb757c08b0830 + ((0xb87b4aa82ffaf701 + ((0xb953cb241a5107fd + ((0xb95b5054ca106d59 + ((0xb9708d3dbeecca9f + ((0xba54fe78200b5c04 + ((0xbaaade431b88b9c5 + (0xbabb635629666075 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 5 => (0xbc2cb66427ce4ced + ((0xbcaa879e3c2af4f3 + ((0xbd3d6976618c4fd0 + ((0xbd943f2716a79d96 + ((0xbee40a188927e314 + ((0xbfd881949ce29476 + ((0xc00942ee6db1444b + (0xc06317b3c76e19ca <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 6 => (0xc161025bae5ddc57 + ((0xc161dec1943d6787 + ((0xc1676dca792e2602 + ((0xc1d3f7f9bf047141 + ((0xc2a1e41a67b00300 + ((0xc39edc11cdbae194 + ((0xc3b48a5b56914719 + (0xc3e3d1e734bee8be <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 6, 7 => (0xc426aec70c2666de + ((0xc455b4eba3088ea5 + ((0xc4efe7d79b3ce19f + ((0xc4f0ab9a5708af81 + ((0xc4f15f331006c434 + ((0xc595eaf90e67a7af + ((0xc60326497a37c26d + (0xc60507180692ba87 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 0 => (0xc63d0b5769511b26 + ((0xc6578f6b2a458002 + ((0xc65c8108c47970b0 + ((0xc759a4189a8ce797 + ((0xc7a23933d180c5ec + ((0xc936c402f87f624e + ((0xca284231513b8ff3 + (0xca3692f0bbc05dd4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 1 => (0xca474f1da32632ae + ((0xcb50854dc6ee43ed + ((0xcb6622e8e91f84eb + ((0xcba3ecd5423203bc + ((0xcc3c0ec710b66653 + ((0xcc6934554da963df + ((0xcd74575f1a329c42 + (0xcdc7566865dd40e8 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 2 => (0xce36e4ba055e93f2 + ((0xcec626b773d38eba + ((0xced6e0a57aaea449 + ((0xcf932fd6c5c61283 + ((0xd0112d7f8694d2a6 + ((0xd0a737aec5766934 + ((0xd0e8fde3df4dc5aa + (0xd2277a31f9a4c140 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 3 => (0xd331f1a9ea561689 + ((0xd3bc664b159312de + ((0xd41fd6ff3c29717f + ((0xd43730b1ce1f12e2 + ((0xd49fffd0782d3bcb + ((0xd504e34ad5d6a4ce + ((0xd5dbfeb26f4a929d + (0xd64f8046a78d67cf <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 4 => (0xd655fb9a2e27eeef + ((0xd682a33bcf227203 + ((0xd6c4c6ac1f4e4f5e + ((0xd6d3073759656599 + ((0xd7a25e17da8e6a49 + ((0xd892842b0d7dc7c1 + ((0xd915eb10ef41a395 + (0xd99d5647acf80283 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 5 => (0xd9b824ad64a75e55 + ((0xd9caaf8cab7abd83 + ((0xda4350126a97341a + ((0xdaa31041031221dc + ((0xdaf0e3d5f746c6d4 + ((0xdb0809079fb7b2f3 + ((0xdb3da4a919d1c1f6 + (0xdbfbbddfe8c233f3 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 6 => (0xdc5d4dc23abf9161 + ((0xdcd39cbc69552270 + ((0xdce9b329677beb42 + ((0xdd3737bca902dbcc + ((0xdd68de55caa4f0b8 + ((0xdd7f8bf027f83977 + ((0xdd83a6e08f868bec + (0xddc6263a01448b60 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 7, 7 => (0xde473992409d7bbd + ((0xdeb07ac417e2db87 + ((0xdf0f2a9a5b3e74ad + ((0xdf1d6868fca901f4 + ((0xdf5dbb16ad98b758 + ((0xdf8ed348dd11f142 + ((0xdfd455acaf5db4db + (0xdff07557b710ae1d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 0 => (0xe03dcd15e1f27508 + ((0xe144bf073f39b4d8 + ((0xe21fcb50e70d847c + ((0xe238648e877c145e + ((0xe28cff4a3985ea54 + ((0xe2ff4df2f9a1d59c + ((0xe3088fb11359458b + (0xe4494514dc85062e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 1 => (0xe5463aa8c107f6d4 + ((0xe66f0689846d35d4 + ((0xe70115eb3f748dab + ((0xe71feac4e5e404b0 + ((0xe83dc3b59799d500 + ((0xe90063c645c5845d + ((0xe983bd99b5f7a829 + (0xe9e8cafbf064ded5 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 2 => (0xea46aa845c8ec293 + ((0xea6bcccbd4aac2ec + ((0xeb0faa775ec4b75c + ((0xefb7a821f6a4710a + ((0xf0936b5ca9c7ce50 + ((0xf0f493740990f9b5 + ((0xf1055f9473e1374d + (0xf2e8c06d9971d982 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 3 => (0xf35afeed7cba3312 + ((0xf368e93ed575a3ce + ((0xf3b4d8ccb1bc0566 + ((0xf3bfd55f62e27185 + ((0xf3d3357131a7be72 + ((0xf3f882a1011552a7 + ((0xf47ebc6189a75174 + (0xf49547f3a2a6c497 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 4 => (0xf53c5b94a2933cbd + ((0xf67f5ed8c4980dba + ((0xf761b599eacb59a7 + ((0xf774f59969a3be02 + ((0xf7ec690357b670c7 + ((0xf80493518416d91a + ((0xf81e419d184da964 + (0xf91c48df3ff7997b <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 5 => (0xf95c24e9a5b1738b + ((0xfaf24d0bb6f65d78 + ((0xfb4302ae35754d80 + ((0xfb6b6b9abeb0a68a + ((0xfc10900998cc7b3d + ((0xfcec2f1ecc63348e + ((0xfd06dbc6ac14ca28 + (0xfd5e1c7767c70312 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 8, 6 => (0xfd7712539828cd98 + ((0xfdad8eea51b12deb + ((0xfe7fa7f0d9bd0a73 + ((0xff2c4063eb55c3dd + ((0xffbbd9c616f572b6 + ((0xffc8dd4bd9025483 + (0xffcc807ade7ed653 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys6 (i : Nat) : Nat :=
  (keys6Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states7Packed : Nat → Nat → Nat
  | 0, 0 => (0xcb2b6f93b953a6c7 + ((0x56f93c7dca9d363e + ((0xd25be4ee54e9b1f6 + ((0xbe4ee54e9b0bafb2 + ((0xf2772b5d3a6c7d95 + ((0xb7c9dca9d363ecad + ((0x564ee54e9b1b9fb2 + ((0xee54e9b08ae00d96 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0xcadf2772b493a6c7 + ((0x56f93b959e9d363e + ((0xb7c9dca9d36189f6 + ((0xbe4ee54ea34d8db2 + ((0xf2772a74d80a6005 + ((0x9fc9dca9d363802d + ((0x964ee54e9b1f656f + ((0xf2772a74d8fb2b7d + (0xd9672d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x83656f93b953a6c7 + ((0x56f93b953a6c15bf + ((0xb7c9dca9d36165f6 + ((0xcadf2772a74d8db2 + ((0x56f72a74d81f6006 + ((0x93c49ca9d3638036 + ((0xbe4e9d360adb656f + ((0xee54e9b028e00d95 + (0xd95be4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0xcadf278cb953a6c7 + ((0x56fa6c9dca9d363e + ((0xb7c9e00e54e9b1f6 + ((0xcadf27729b06cdb2 + ((0xf2772a74d8667006 + ((0xb7c9dca9d363ecad + ((0x9dca9d360d9fcbb2 + ((0xee54e9b028db2b7c + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0x3656f93b953a456 + ((0x56faec9dca9d3638 + ((0xb7c9dca9d419b1f6 + ((0xbe4ee54e9d8d8fb2 + ((0xf2772a74d8557d95 + ((0x93b953a7c363ecad + ((0xbe4ee54e9b1f656f + ((0xee54ea0cd8db2d65 + (0x6ca4 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0x57656f93b953a6c7 + ((0x56f93b953a6c0fbf + ((0xd95be4ee54e9b1f6 + ((0xbe4ee56ea74d8fdb + ((0xf2772a751a6c7d95 + ((0x93b953a6c053ecad + (0x3656f <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def states7 (i : Nat) : Nat :=
  (states7Packed (i / 64) (i / 8 % 8) >>> (67 * (i % 8))) &&& (0xffffffffffffffff + (0x7 <<< 64))
private def keys7Packed : Nat → Nat → Nat
  | 0, 0 => (0x371e5bfbfedd0a9 + ((0x741eec9699a8cec + ((0xde39d8fa5c21fe8 + ((0x1f879ef5fffa4492 + ((0x25fb03720c39de9b + ((0x280a4a232539119a + ((0x2bcb1eec51de2eed + (0x2d8e0b08703c288e <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 1 => (0x3518e148dec203a2 + ((0x3a017b7272892466 + ((0x3a71b1ff5e9d27d6 + ((0x3c26e00fb1ca1e1b + ((0x3cb67971dd69ccf4 + ((0x3f5153ea66413b73 + ((0x4d3ebe5dc9135292 + (0x4d949e28c490b053 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 2 => (0x4da5233bd26e5703 + ((0x534cd79970761058 + ((0x57da6b800010a60f + ((0x68c5be981852892b + ((0x6ddaa3bba04ebd62 + ((0x7278932e8619e7d0 + ((0x75e90dd8a2a9cc2a + (0x7958c66f2d752c62 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 3 => (0x87687c4732af4802 + ((0x96478413d5be91f6 + ((0x96ce104cddf29c28 + ((0x9b4aefae270c1167 + ((0x9c21f9d1fe72e1bd + ((0x9c8ae6bcbacb47ce + ((0x9e8e936ba85a7419 + (0xa1b1ff9bbf658aa6 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 4 => (0xa3fd7225c068e9c7 + ((0xab6c0815a0f8ac6e + ((0xad82c585dd5a3459 + ((0xb203a7343c9f6e63 + ((0xbd3d6976618c4fd0 + ((0xbd943f2716a79d96 + ((0xca3692f0bbc05dd4 + (0xd5dbfeb26f4a929d <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | 0, 5 => (0xdcd39cbc69552270 + ((0xdd7f8bf027f83977 + ((0xdf1d6868fca901f4 + ((0xf0f493740990f9b5 + ((0xf368e93ed575a3ce + (0xf3f882a1011552a7 <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64))
  | _, _ => 0
private def keys7 (i : Nat) : Nat :=
  (keys7Packed (i / 64) (i / 8 % 8) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
private def states8Packed : Nat → Nat → Nat
  | 0, 0 => 0x3656f93b953a6c6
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
  | 3 => 5
  | 4 => 63
  | 5 => 477
  | 6 => 567
  | 7 => 46
  | 8 => 1
  | _ => 0

private def essPairs : List (Nat × Nat) := [(4, 5), (20, 22), (1, 5), (1, 9), (6, 22), (3, 35)]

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
  !(coversP pairs s ws) || found S N idx s ws

private def checkState : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(nextD dom_63 (s + 2 - ws.length) ws (fun zs => !(rejects s zs)))

private theorem goal_mask : goal &&& dom_63 = goal := by decide +kernel

private theorem pairsOK :
    pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
      !(goal &&& dom_63).testBit p.1 && (goal &&& dom_63).testBit p.2) = true := by
  decide +kernel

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
        · have hc : coversP pairs s zs = true :=
            coversP_ok (by decide +kernel) pairs pairsOK (by rwa [goal_mask])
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

private theorem rangeSplit {P : Nat → Prop} {lo mid hi : Nat}
    (hleft : ∀ i, lo ≤ i → i < mid → P i)
    (hright : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then hleft i hlo h else hright i (Nat.le_of_not_lt h) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_3_0 : span (checkState 3) 5 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_3 : ∀ i, 0 ≤ i → i < 5 → checkState 3 i = true :=
  (span_ok check_3_0)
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
private theorem check_4_56 : span (checkState 4) 7 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_4 : ∀ i, 0 ≤ i → i < 63 → checkState 4 i = true :=
  (rangeSplit (rangeSplit (rangeSplit (span_ok check_4_0) (span_ok check_4_8)) (rangeSplit (span_ok check_4_16) (span_ok check_4_24))) (rangeSplit (rangeSplit (span_ok check_4_32) (span_ok check_4_40)) (rangeSplit (span_ok check_4_48) (span_ok check_4_56))))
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
private theorem check_5_448 : span (checkState 5) 8 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_456 : span (checkState 5) 8 456 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_464 : span (checkState 5) 8 464 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_5_472 : span (checkState 5) 5 472 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_5 : ∀ i, 0 ≤ i → i < 477 → checkState 5 i = true :=
  (rangeSplit (rangeSplit (rangeSplit (rangeSplit (rangeSplit (rangeSplit (span_ok check_5_0) (span_ok check_5_8)) (rangeSplit (span_ok check_5_16) (span_ok check_5_24))) (rangeSplit (rangeSplit (span_ok check_5_32) (span_ok check_5_40)) (rangeSplit (span_ok check_5_48) (span_ok check_5_56)))) (rangeSplit (rangeSplit (rangeSplit (span_ok check_5_64) (span_ok check_5_72)) (rangeSplit (span_ok check_5_80) (span_ok check_5_88))) (rangeSplit (rangeSplit (span_ok check_5_96) (span_ok check_5_104)) (rangeSplit (span_ok check_5_112) (span_ok check_5_120))))) (rangeSplit (rangeSplit (rangeSplit (rangeSplit (span_ok check_5_128) (span_ok check_5_136)) (rangeSplit (span_ok check_5_144) (span_ok check_5_152))) (rangeSplit (rangeSplit (span_ok check_5_160) (span_ok check_5_168)) (rangeSplit (span_ok check_5_176) (span_ok check_5_184)))) (rangeSplit (rangeSplit (rangeSplit (span_ok check_5_192) (span_ok check_5_200)) (rangeSplit (span_ok check_5_208) (span_ok check_5_216))) (rangeSplit (rangeSplit (span_ok check_5_224) (span_ok check_5_232)) (rangeSplit (span_ok check_5_240) (span_ok check_5_248)))))) (rangeSplit (rangeSplit (rangeSplit (rangeSplit (rangeSplit (span_ok check_5_256) (span_ok check_5_264)) (rangeSplit (span_ok check_5_272) (span_ok check_5_280))) (rangeSplit (rangeSplit (span_ok check_5_288) (span_ok check_5_296)) (rangeSplit (span_ok check_5_304) (span_ok check_5_312)))) (rangeSplit (rangeSplit (rangeSplit (span_ok check_5_320) (span_ok check_5_328)) (rangeSplit (span_ok check_5_336) (span_ok check_5_344))) (rangeSplit (rangeSplit (span_ok check_5_352) (span_ok check_5_360)) (rangeSplit (span_ok check_5_368) (span_ok check_5_376))))) (rangeSplit (rangeSplit (rangeSplit (rangeSplit (span_ok check_5_384) (span_ok check_5_392)) (rangeSplit (span_ok check_5_400) (span_ok check_5_408))) (rangeSplit (rangeSplit (span_ok check_5_416) (span_ok check_5_424)) (rangeSplit (span_ok check_5_432) (span_ok check_5_440)))) (rangeSplit (rangeSplit (span_ok check_5_448) (span_ok check_5_456)) (rangeSplit (span_ok check_5_464) (span_ok check_5_472))))))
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
private theorem check_6_560 : span (checkState 6) 7 560 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_6 : ∀ i, 0 ≤ i → i < 567 → checkState 6 i = true :=
  (rangeSplit (rangeSplit (rangeSplit (rangeSplit (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_0) (span_ok check_6_8)) (rangeSplit (span_ok check_6_16) (span_ok check_6_24))) (rangeSplit (rangeSplit (span_ok check_6_32) (span_ok check_6_40)) (rangeSplit (span_ok check_6_48) (span_ok check_6_56)))) (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_64) (span_ok check_6_72)) (rangeSplit (span_ok check_6_80) (span_ok check_6_88))) (rangeSplit (rangeSplit (span_ok check_6_96) (span_ok check_6_104)) (rangeSplit (span_ok check_6_112) (span_ok check_6_120))))) (rangeSplit (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_128) (span_ok check_6_136)) (rangeSplit (span_ok check_6_144) (span_ok check_6_152))) (rangeSplit (rangeSplit (span_ok check_6_160) (span_ok check_6_168)) (rangeSplit (span_ok check_6_176) (span_ok check_6_184)))) (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_192) (span_ok check_6_200)) (rangeSplit (span_ok check_6_208) (span_ok check_6_216))) (rangeSplit (rangeSplit (span_ok check_6_224) (span_ok check_6_232)) (rangeSplit (span_ok check_6_240) (span_ok check_6_248)))))) (rangeSplit (rangeSplit (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_256) (span_ok check_6_264)) (rangeSplit (span_ok check_6_272) (span_ok check_6_280))) (rangeSplit (rangeSplit (span_ok check_6_288) (span_ok check_6_296)) (rangeSplit (span_ok check_6_304) (span_ok check_6_312)))) (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_320) (span_ok check_6_328)) (rangeSplit (span_ok check_6_336) (span_ok check_6_344))) (rangeSplit (rangeSplit (span_ok check_6_352) (span_ok check_6_360)) (rangeSplit (span_ok check_6_368) (span_ok check_6_376))))) (rangeSplit (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_384) (span_ok check_6_392)) (rangeSplit (span_ok check_6_400) (span_ok check_6_408))) (rangeSplit (rangeSplit (span_ok check_6_416) (span_ok check_6_424)) (rangeSplit (span_ok check_6_432) (span_ok check_6_440)))) (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_448) (span_ok check_6_456)) (rangeSplit (span_ok check_6_464) (span_ok check_6_472))) (rangeSplit (rangeSplit (span_ok check_6_480) (span_ok check_6_488)) (rangeSplit (span_ok check_6_496) (span_ok check_6_504))))))) (rangeSplit (rangeSplit (rangeSplit (span_ok check_6_512) (span_ok check_6_520)) (rangeSplit (span_ok check_6_528) (span_ok check_6_536))) (rangeSplit (rangeSplit (span_ok check_6_544) (span_ok check_6_552)) (span_ok check_6_560))))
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
private theorem check_7_40 : span (checkState 7) 6 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_7 : ∀ i, 0 ≤ i → i < 46 → checkState 7 i = true :=
  (rangeSplit (rangeSplit (rangeSplit (span_ok check_7_0) (span_ok check_7_8)) (rangeSplit (span_ok check_7_16) (span_ok check_7_24))) (rangeSplit (span_ok check_7_32) (span_ok check_7_40)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_8_0 : span (checkState 8) 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_8 : ∀ i, 0 ≤ i → i < 1 → checkState 8 i = true :=
  (span_ok check_8_0)
private theorem checked : ∀ s ≤ 8, ∀ i < N s, checkState s i = true := by
  intro s hs i hi
  interval_cases s
  · simp [N] at hi
  · simp [N] at hi
  · simp [N] at hi
  · exact checked_3 i (Nat.zero_le i) hi
  · exact checked_4 i (Nat.zero_le i) hi
  · exact checked_5 i (Nat.zero_le i) hi
  · exact checked_6 i (Nat.zero_le i) hi
  · exact checked_7 i (Nat.zero_le i) hi
  · exact checked_8 i (Nat.zero_le i) hi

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

set_option maxHeartbeats 2500000 in
theorem upper : HasCircuitSize 6 fn 9 := by
  let C : Circuit :=
    ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩,
      ⟨.and, [2, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [11, 12]⟩,
      ⟨.or, [9, 13]⟩], 14⟩
  exact ⟨C, by simp [C, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_76935__k9_aux

theorem PEqualNP.Outside.V_meta_76935__k9 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17215267586906827424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17215267586906827424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76935__k9_aux.upper, PEqualNP.Outside.V_meta_76935__k9_aux.lower⟩
