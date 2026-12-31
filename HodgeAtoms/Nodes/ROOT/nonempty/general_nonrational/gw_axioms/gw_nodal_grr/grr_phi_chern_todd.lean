module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_regular_embedding_inverse_todd
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series_whitney
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».singular_chern_character.newton_weighted_homogeneous

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative

namespace HodgeAtoms.Stack

universe u

/-- Compute both series inside any commutative subalgebra containing the
Chern operations. Weighted homogeneity removes the component projections. -/
theorem grrPhi_chernTodd {k : Type u} [Field k]
    {Y : StackOver (Spec (CommRingCat.of k))} (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (B : Subalgebra ℚ (Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d)))
    [IsMulCommutative B] (y : Fin r → B)
    (hy : ∀ i, (y i).val = chernOperationTotal Y hY F r hF (i.val + 1)) :
    grrPhi ((dmStackChernCharacter Y hY).1 F r hF) =
      PowerSeries.map B.val.toRingHom (PowerSeries.mk fun j =>
        MvPolynomial.aeval y (TauCeti.chernCharacterPolynomial r j)) ∧
    grrPhi ((dmStackChernCharacter Y hY).2.1 F r hF) =
      PowerSeries.map B.val.toRingHom (PowerSeries.mk fun j =>
        MvPolynomial.aeval y ((bernoulli'PowerSeries ℚ).multiplicativeSequence r j)) := by
  let D := Algebra.adjoin ℚ (Set.range fun i : Fin r =>
    chernOperationTotal Y hY F r hF (i + 1))
  have hD : IsMulCommutative D := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact chernOperationTotal_commute Y hY F F r r hF hF (a.val + 1) (b.val + 1)
  have hle : D ≤ B := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change chernOperationTotal Y hY F r hF (i.val + 1) ∈ B
    rw [← hy i]
    exact (y i).property
  let z : Fin r → D := fun i =>
    ⟨chernOperationTotal Y hY F r hF (i + 1), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have ev (P : MvPolynomial (Fin r) ℚ) :
      (MvPolynomial.aeval z P).val = (MvPolynomial.aeval y P).val := by
    let inc := Subalgebra.inclusion hle
    have h := algHom_aeval inc z P
    have he : (fun i => inc (z i)) = y := funext fun i => Subtype.ext (hy i).symm
    rw [he] at h
    exact congrArg Subtype.val h
  have aux (A : GrrOps Y) (P : ℕ → MvPolynomial (Fin r) ℚ)
      (hw : ∀ j, (P j).IsWeightedHomogeneous (fun i : Fin r => i.val + 1) j)
      (ha : ∀ j m, A j m = chernPolynomialOperation Y hY F r hF (P j) j m) :
      grrPhi A = PowerSeries.map B.val.toRingHom
        (PowerSeries.mk fun j => MvPolynomial.aeval y (P j)) := by
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, grrPhi_coeff_lof, ha,
      chernPolynomialOperation_apply, ev]
    exact (aeval_weightedHomogeneous_lowers Y y (by
      intro i d v
      rw [hy, chernOperationTotal_lof, DirectSum.component.lof_self])
        (P j) (hw j) m γ).symm
  refine ⟨aux _ _ ?_ ((dmStackChernCharacter_def Y hY).1 F r hF),
    aux _ _ (isWeightedHomogeneous_multiplicativeSequence _ r)
      ((dmStackChernCharacter_def Y hY).2.1 F r hF)⟩
  intro j
  rw [TauCeti.chernCharacterPolynomial_eq_C_mul_newtonMvPolynomial]
  exact (newtonMvPolynomial_isWeightedHomogeneous ℚ r j).C_mul _

end HodgeAtoms.Stack
