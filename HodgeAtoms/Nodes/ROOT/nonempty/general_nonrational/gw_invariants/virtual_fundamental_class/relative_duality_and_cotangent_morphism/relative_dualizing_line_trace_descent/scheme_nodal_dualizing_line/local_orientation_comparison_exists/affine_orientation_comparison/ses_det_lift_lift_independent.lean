module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

public section
open exteriorPower

/-- If the `(a+1)`st exterior products of `U` vanish, changing quotient factors by vectors in the
image of `f` does not change a combined exterior product whose first `a` factors come from `f`. -/
@[blueprint "ses_det_lift_lift_independent"]
theorem HodgeAtoms.sesDetLiftLiftIndependent
    {R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V]
    {a b : ℕ}
    (hvanish : ∀ x : Fin (a+1) → U, ιMulti R (a+1) x = 0)
    (f : U →ₗ[R] V) (u : Fin a → U) (v v' : Fin b → V)
    (hdiff : ∀ j, ∃ x : U, v j - v' j = f x) :
    ιMulti R (a+b) (Fin.append (f ∘ u) v) =
      ιMulti R (a+b) (Fin.append (f ∘ u) v') := by
  -- Helper: anticommute ι R z across a product of ι R's
  have hcomm_list : ∀ (l : List V) (z : V),
      (l.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R z =
        ((-1 : R) ^ l.length) • (ExteriorAlgebra.ι R z * (l.map (ExteriorAlgebra.ι R)).prod) := by
    intro l z
    induction l with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', mul_smul]
      rw [mul_assoc, ih, Algebra.mul_smul_comm, ← mul_assoc]
      have hswap : ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R z =
          -(ExteriorAlgebra.ι R z * ExteriorAlgebra.ι R y) := by
        have hsq := ExteriorAlgebra.ι_sq_zero (R := R) (y + z)
        rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
          ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
        exact eq_neg_of_add_eq_zero_left hsq
      rw [hswap, neg_mul, neg_one_smul, smul_neg, mul_assoc]
  -- Helper: any wedge with (f ∘ u) in the first `a` slots and `f x` at slot `a + j` vanishes
  have hkill : ∀ (w : Fin b → V) (j : Fin b) (x : U),
      ιMulti R (a + b) (Fin.append (f ∘ u) (Function.update w j (f x))) = 0 := by
    intro w j x
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    change ((List.ofFn (ExteriorAlgebra.ι R ∘ Fin.append (f ∘ u) (Function.update w j (f x)))).prod) = 0
    rw [← List.map_ofFn, List.ofFn_fin_append, List.map_append, List.prod_append]
    -- Split `List.ofFn (Function.update w j (f x))` at `j`
    let w' := Function.update w j (f x)
    have hsplit : List.ofFn w' =
        (List.ofFn w').take j.1 ++ [f x] ++ (List.ofFn w').drop (j.1 + 1) := by
      have hlt : j.1 < (List.ofFn w').length := by simp
      have hget : (List.ofFn w')[j.1] = f x := by simp [w']
      rw [List.append_assoc, List.singleton_append, ← hget, ← List.drop_eq_getElem_cons hlt,
        List.take_append_drop]
    rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp only [List.map_singleton, List.prod_singleton]
    rw [← mul_assoc, hcomm_list, Algebra.mul_smul_comm, ← mul_assoc]
    have hzero : ((List.ofFn (f ∘ u)).map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R (f x) = 0 := by
      have hmap : ((List.ofFn (f ∘ u)).map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R (f x) =
          ExteriorAlgebra.map f ((↑(ιMulti R (a + 1) (Fin.snoc u x)) : ExteriorAlgebra R U)) := by
        rw [ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
        change _ = ExteriorAlgebra.map f (List.ofFn (ExteriorAlgebra.ι R ∘ Fin.snoc u x)).prod
        have hsnoc : List.ofFn (Fin.snoc u x) = List.ofFn u ++ [x] := by
          refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
          rw [List.getElem_ofFn]
          by_cases hi : i < a
          · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
            simp [Fin.snoc, hi]
          · have hieq : i = a := by simp at h₁; omega
            subst hieq
            rw [List.getElem_append_right (by simp)]
            simp [Fin.snoc]
        rw [← List.map_ofFn (g := ExteriorAlgebra.ι R) (f := Fin.snoc u x), hsnoc,
          List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, map_mul,
          map_list_prod]
        have hmap_ι : ∀ z : U, ExteriorAlgebra.map f (ExteriorAlgebra.ι R z) =
            ExteriorAlgebra.ι R (f z) := fun z => by
          simp [ExteriorAlgebra.map]
          rfl
        rw [hmap_ι x]
        congr 2
        rw [← List.map_ofFn (g := f) (f := u), List.map_map, List.map_map]
        exact List.map_congr_left fun z _ => (hmap_ι z).symm
      rw [hmap, hvanish (Fin.snoc u x), ZeroMemClass.coe_zero, map_zero]
    rw [hzero, zero_mul, smul_zero, zero_mul]
  -- Inductively replace coordinates k = 0, ..., b from v' to v
  have hcast_ne_nat : ∀ (i₁ : Fin a) (i₂ : Fin b), Fin.castAdd b i₁ ≠ Fin.natAdd a i₂ := by
    intro i₁ i₂ h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hnat_inj : ∀ {i₁ i₂ : Fin b}, Fin.natAdd a i₁ = Fin.natAdd a i₂ → i₁ = i₂ := by
    intro i₁ i₂ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hv
    omega
  have hstep : ∀ (k : ℕ) (hk : k ≤ b),
      ιMulti R (a + b) (Fin.append (f ∘ u) (fun j : Fin b => if j.1 < k then v j else v' j)) =
        ιMulti R (a + b) (Fin.append (f ∘ u) v') := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      let j₀ : Fin b := ⟨k, hk⟩
      obtain ⟨x, hx⟩ := hdiff j₀
      let wPrev : Fin b → V := fun j => if j.1 < k then v j else v' j
      have hwNext : (fun j : Fin b => if j.1 < k + 1 then v j else v' j) =
          Function.update wPrev j₀ (v' j₀ + f x) := by
        ext j
        by_cases hj : j = j₀
        · subst hj
          simp [j₀, sub_eq_iff_eq_add.mp hx, add_comm]
        · have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
          rw [Function.update_of_ne hj]
          dsimp only [wPrev]
          by_cases hlt : j.1 < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hlt' : ¬ j.1 < k + 1 := by omega
            simp [hlt, hlt']
      rw [hwNext]
      have happ : Fin.append (f ∘ u) (Function.update wPrev j₀ (v' j₀ + f x)) =
          Function.update (Fin.append (f ∘ u) wPrev) (Fin.natAdd a j₀) (v' j₀ + f x) := by
        ext i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp [Fin.append_left, Function.update_of_ne (hcast_ne_nat i₁ j₀)]
        · by_cases h2 : i₂ = j₀
          · subst h2
            simp [Fin.append_right]
          · have hne : Fin.natAdd a i₂ ≠ Fin.natAdd a j₀ := fun h => h2 (hnat_inj h)
            simp [Fin.append_right, Function.update_of_ne h2, Function.update_of_ne hne]
      rw [happ, AlternatingMap.map_update_add]
      have hterm1 : Function.update (Fin.append (f ∘ u) wPrev) (Fin.natAdd a j₀) (v' j₀) =
          Fin.append (f ∘ u) wPrev := by
        ext i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp [Fin.append_left, Function.update_of_ne (hcast_ne_nat i₁ j₀)]
        · by_cases h2 : i₂ = j₀
          · subst h2
            rw [Function.update_self, Fin.append_right]
            simp [wPrev, j₀]
          · have hne : Fin.natAdd a i₂ ≠ Fin.natAdd a j₀ := fun h => h2 (hnat_inj h)
            simp [Fin.append_right, Function.update_of_ne hne]
      have hterm2 : Function.update (Fin.append (f ∘ u) wPrev) (Fin.natAdd a j₀) (f x) =
          Fin.append (f ∘ u) (Function.update wPrev j₀ (f x)) := by
        ext i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp [Fin.append_left, Function.update_of_ne (hcast_ne_nat i₁ j₀)]
        · by_cases h2 : i₂ = j₀
          · subst h2
            simp [Fin.append_right]
          · have hne : Fin.natAdd a i₂ ≠ Fin.natAdd a j₀ := fun h => h2 (hnat_inj h)
            simp [Fin.append_right, Function.update_of_ne h2, Function.update_of_ne hne]
      rw [hterm1, hterm2, hkill wPrev j₀ x, add_zero]
      exact ih (Nat.le_of_lt hk)
  simpa using hstep b le_rfl
