module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.simplex_class_bridge
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.tau_ceti_sign_base
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.tau_ceti_sign_step

public section

open AlgebraicTopology AlgebraicTopology.Singular TauCeti

namespace HodgeAtoms

/-- For every `n`, the local orientation of `ℝ^{n+1} = Fin (n + 1) → ℝ` at the origin selected by
the standard basis orientation (Tau Ceti, coefficients `ULift ℤ`) is `(-1) ^ (n (n + 1) / 2)` times
the relative class of HodgeConjecture's standard affine `(n + 1)`-simplex. -/
@[blueprint "projective_fundamental_class_comparison_real_model_normalization_tau_ceti_pi"]
theorem realModelNormalizationTauCetiPi (n : ℕ) :
    ((Pi.basisFun ℝ (Fin (n + 1))).orientation.localOrientation
        (Module.finrank_fin_fun ℝ)).val =
      ((-1 : ℤ) ^ (n * (n + 1) / 2)) •
        ((puncturedPair ℝ (n + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
          (standardSingularSimplex (n + 1))
          (standardSingularSimplex_faces_avoid_origin n)).hom (ULift.up 1) := by
  induction n with
  | zero => exact realModelNormalizationTauCetiBase
  | succ n ih => exact realModelNormalizationTauCetiStep n ih

/-- For every `n`, Tau Ceti's local orientation of Euclidean `(n + 1)`-space at the origin,
selected by the standard orientation and read in the punctured pair of `ℝ^{n+1}` with coefficients
`ULift ℤ`, is `(-1) ^ (n (n + 1) / 2)` times the Tau Ceti relative class of HodgeConjecture's
standard affine `(n + 1)`-simplex (ordered vertices `e₀, …, e_n, (-1, …, -1)`). -/
@[blueprint "projective_fundamental_class_comparison_real_model_normalization_tau_ceti"]
theorem realModelNormalizationTauCeti (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let hdim : Module.finrank ℝ E = n + 1 := by rw [finrank_euclideanSpace_fin]
    let o := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
    let pairIso : pointComplementPair (0 : E) ≅ puncturedPair ℝ (n + 1) :=
      TopPair.isoOfSubset (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph
        (fun _ => not_congr (EuclideanSpace.equiv (Fin (n + 1)) ℝ).map_eq_zero_iff)
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    TopPair.singularHomologyMap pairIso.hom Z (n + 1)
        ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
          (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : E)) (n := n) o hdim).val =
      ((-1 : ℤ) ^ (n * (n + 1) / 2)) •
        ((puncturedPair ℝ (n + 1)).relClass Z (standardSingularSimplex (n + 1))
          (standardSingularSimplex_faces_avoid_origin n)).hom (ULift.up 1) := by
  intro E hdim o pairIso Z
  let f : E ≃L[ℝ] (Fin (n + 1) → ℝ) := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  have h1 := Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl o hdim
  have h2 := Orientation.localOrientation_map f o hdim (Module.finrank_fin_fun ℝ)
  have h3 : o.map _ f.toLinearEquiv = (Pi.basisFun ℝ (Fin (n + 1))).orientation := by
    rw [← Module.Basis.orientation_map]
    congr 1
  have h4 : pairIso.hom = f.complZeroPairIso.hom := by
    ext x
    · apply Subtype.ext
      refine (TopPair.Hom.w_apply pairIso.hom x).trans ?_
      refine Eq.trans ?_ (TopPair.Hom.w_apply f.complZeroPairIso.hom x).symm
      erw [ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
      rfl
    · erw [ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
      rfl
  rw [← h1, h4, ← LocalOrientation.coe_map, ← h2]
  convert realModelNormalizationTauCetiPi n using 4

end HodgeAtoms
