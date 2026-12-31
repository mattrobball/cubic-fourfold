module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.recurrence_algebra
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Iteration of the first Chern class along an equality of operators: if the comparison
`C Q = Q c + S` holds for the total first Chern operators and `C S = 0`, then
`C^e Q = Q c^e + S c^{e-1}` in every degree. -/
theorem firstChernIter_powers
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L)
    (L' : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    (hL' : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L')
    (Q : ∀ d : ℤ, rationalChowGroup X.X d →ₗ[ℚ]
      rationalChowGroup Y.X (d + ((1 : ℕ) : ℤ)))
    (S : ∀ d : ℤ, rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup Y.X d)
    (cmp : ∀ (d : ℤ) (a : rationalChowGroup X.X d),
      rationalChowReindex (by omega : (d + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = d)
        (@firstChernChowOperation K _ Y hY L' hL' (d + ((1 : ℕ) : ℤ)) (Q d a)) =
      rationalChowReindex (by omega : (d - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ) = d)
        (Q (d - ((1 : ℕ) : ℤ)) (@firstChernChowOperation K _ X hX L hL d a)) + S d a)
    (kill : ∀ (d : ℤ) (a : rationalChowGroup X.X d),
      @firstChernChowOperation K _ Y hY L' hL' d (S d a) = 0)
    (k : ℤ) (a : rationalChowGroup X.X k) (e : ℕ) (he : 1 ≤ e) :
    rationalChowReindex (by omega : (k + ((1 : ℕ) : ℤ)) - (e : ℤ) =
        k - (e : ℤ) + ((1 : ℕ) : ℤ))
      (@firstChernChowOperationIter K _ Y hY L' hL' e (k + ((1 : ℕ) : ℤ)) (Q k a)) =
    Q (k - (e : ℤ))
        (@firstChernChowOperationIter K _ X hX L hL e k a) +
      rationalChowReindex (by omega : k - ((e - 1 : ℕ) : ℤ) =
          k - (e : ℤ) + ((1 : ℕ) : ℤ))
        (S (k - ((e - 1 : ℕ) : ℤ))
          (@firstChernChowOperationIter K _ X hX L hL (e - 1) k a)) := by
  obtain ⟨C, hC⟩ := directSum_exists_shift
    (A := fun d => rationalChowGroup Y.X d) (B := fun d => rationalChowGroup Y.X d)
    (fun d : ℤ => d - 1) (fun d => @firstChernChowOperation K _ Y hY L' hL' d)
  obtain ⟨c, hc⟩ := directSum_exists_shift
    (A := fun d => rationalChowGroup X.X d) (B := fun d => rationalChowGroup X.X d)
    (fun d : ℤ => d - 1) (fun d => @firstChernChowOperation K _ X hX L hL d)
  obtain ⟨QE, hQE⟩ := directSum_exists_shift
    (A := fun d => rationalChowGroup X.X d) (B := fun d => rationalChowGroup Y.X d)
    (fun d : ℤ => d + ((1 : ℕ) : ℤ)) (fun d => Q d)
  obtain ⟨SE, hSE⟩ := directSum_exists_shift
    (A := fun d => rationalChowGroup X.X d) (B := fun d => rationalChowGroup Y.X d)
    (fun d : ℤ => d) (fun d => S d)
  have hCP : C ∘ₗ QE = QE ∘ₗ c + SE := by
    apply LinearMap.ext
    intro y
    refine directSum_eq_of_lof (C ∘ₗ QE) (QE ∘ₗ c + SE) ?_ y
    intro d b
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hQE, hC, hc, hSE]
    simp only [DirectSum.lof_eq_of]
    have hcmp := cmp d b
    rw [← directSum_of_rationalChowReindex
      (by omega : (d + ((1 : ℕ) : ℤ)) - (1 : ℤ) = d)
      (@firstChernChowOperation K _ Y hY L' hL' (d + ((1 : ℕ) : ℤ)) (Q d b))]
    rw [hcmp, map_add, directSum_of_rationalChowReindex
      (by omega : (d - (1 : ℤ)) + ((1 : ℕ) : ℤ) = d)
      (Q (d - ((1 : ℕ) : ℤ)) (@firstChernChowOperation K _ X hX L hL d b))]
    rfl
  have hCS : C ∘ₗ SE = 0 := by
    apply LinearMap.ext
    intro y
    refine directSum_eq_of_lof (C ∘ₗ SE) 0 ?_ y
    intro d b
    simp only [LinearMap.comp_apply, hSE, hC, LinearMap.zero_apply]
    rw [kill d b]
    exact (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (d - 1)).map_zero
  have hmain : ∀ (e : ℕ) (he : 1 ≤ e),
      (C ^ e) ∘ₗ QE = QE ∘ₗ (c ^ e) + SE ∘ₗ (c ^ (e - 1)) := by
    intro e
    induction e with
    | zero => intro h; omega
    | succ e ih =>
      intro he
      cases e with
      | zero =>
        simpa [pow_one, pow_zero, LinearMap.comp_id, Module.End.one_eq_id] using hCP
      | succ e =>
        have hprev : (C ^ (e + 1)) ∘ₗ QE =
            QE ∘ₗ (c ^ (e + 1)) + SE ∘ₗ (c ^ e) := by
          simpa using ih (by omega)
        have hstep : (C ^ (e + 2)) ∘ₗ QE = QE ∘ₗ (c ^ (e + 2)) + SE ∘ₗ (c ^ (e + 1)) := by
          calc (C ^ (e + 2)) ∘ₗ QE
              = C ∘ₗ ((C ^ (e + 1)) ∘ₗ QE) := by
                rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
            _ = C ∘ₗ (QE ∘ₗ (c ^ (e + 1)) + SE ∘ₗ (c ^ e)) := by rw [hprev]
            _ = C ∘ₗ (QE ∘ₗ (c ^ (e + 1))) + C ∘ₗ (SE ∘ₗ (c ^ e)) := by
                rw [LinearMap.comp_add]
            _ = (C ∘ₗ QE) ∘ₗ (c ^ (e + 1)) + (C ∘ₗ SE) ∘ₗ (c ^ e) := by
                rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
            _ = (QE ∘ₗ c + SE) ∘ₗ (c ^ (e + 1)) + 0 ∘ₗ (c ^ e) := by rw [hCP, hCS]
            _ = QE ∘ₗ (c ^ (e + 2)) + SE ∘ₗ (c ^ (e + 1)) := by
                rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.zero_comp, add_zero,
                  ← Module.End.mul_eq_comp, ← pow_succ']
        simpa using hstep
  have h4 : rationalChowReindex (by omega : (k + ((1 : ℕ) : ℤ)) - (e : ℤ) =
      k - (e : ℤ) + ((1 : ℕ) : ℤ))
      (@firstChernChowOperationIter K _ Y hY L' hL' e (k + ((1 : ℕ) : ℤ)) (Q k a)) =
    Q (k - (e : ℤ))
        (@firstChernChowOperationIter K _ X hX L hL e k a) +
      rationalChowReindex (by omega : k - ((e - 1 : ℕ) : ℤ) =
          k - (e : ℤ) + ((1 : ℕ) : ℤ))
        (S (k - ((e - 1 : ℕ) : ℤ))
          (@firstChernChowOperationIter K _ X hX L hL (e - 1) k a)) := by
    have htot := congrArg (fun f => f (DirectSum.lof ℚ ℤ
      (fun d => rationalChowGroup X.X d) k a)) (hmain e he)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at htot
    rw [hQE] at htot
    rw [← @firstChernChowOperationIter_lof K _ Y hY L' hL' C hC e
      (k + ((1 : ℕ) : ℤ)) (Q k a)] at htot
    rw [← @firstChernChowOperationIter_lof K _ X hX L hL c hc e k a,
      ← @firstChernChowOperationIter_lof K _ X hX L hL c hc (e - 1) k a] at htot
    rw [hQE, hSE] at htot
    have hA : DirectSum.of (fun d => rationalChowGroup Y.X d)
        (k - (e : ℤ) + ((1 : ℕ) : ℤ))
        (rationalChowReindex (by omega : (k + ((1 : ℕ) : ℤ)) - (e : ℤ) =
            k - (e : ℤ) + ((1 : ℕ) : ℤ))
          (@firstChernChowOperationIter K _ Y hY L' hL' e
            (k + ((1 : ℕ) : ℤ)) (Q k a))) =
        DirectSum.of (fun d => rationalChowGroup Y.X d)
          ((k + ((1 : ℕ) : ℤ)) - (e : ℤ))
          (@firstChernChowOperationIter K _ Y hY L' hL' e
            (k + ((1 : ℕ) : ℤ)) (Q k a)) :=
      directSum_of_rationalChowReindex (by omega) _
    have hB : DirectSum.of (fun d => rationalChowGroup Y.X d)
        (k - (e : ℤ) + ((1 : ℕ) : ℤ))
        (rationalChowReindex (by omega : k - ((e - 1 : ℕ) : ℤ) =
            k - (e : ℤ) + ((1 : ℕ) : ℤ))
          (S (k - ((e - 1 : ℕ) : ℤ))
            (@firstChernChowOperationIter K _ X hX L hL (e - 1) k a))) =
        DirectSum.of (fun d => rationalChowGroup Y.X d)
          (k - ((e - 1 : ℕ) : ℤ))
          (S (k - ((e - 1 : ℕ) : ℤ))
            (@firstChernChowOperationIter K _ X hX L hL (e - 1) k a)) :=
      directSum_of_rationalChowReindex (by omega) _
    simp only [DirectSum.lof_eq_of] at htot
    rw [← hA, ← hB] at htot
    rw [← (DirectSum.of (fun d => rationalChowGroup Y.X d)
      (k - (e : ℤ) + ((1 : ℕ) : ℤ))).map_add] at htot
    exact DirectSum.of_injective (β := fun d => rationalChowGroup Y.X d)
      (k - (e : ℤ) + ((1 : ℕ) : ℤ)) htot
  exact h4

end HodgeAtoms.Stack
