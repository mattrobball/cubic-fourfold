module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.closedSubscheme_projectiveSpace_topologicalKrullDim_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

universe u




/-- Let `X` be a closed subscheme of `ℙⁿ_ℂ` smooth over `Spec ℂ`, and `U ⊆ X` a nonempty clopen
connected subset with `V` the open subscheme of `X` on `U`. Then `V ⟶ X ⟶ ℙⁿ_ℂ` is a closed
immersion, `V` is smooth over `Spec ℂ`, integral, and of finite Krull dimension `m`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral"]
theorem component_smooth_integral (n : ℕ) (X : Scheme.{0})
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion i]
    [Smooth (i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))]
    (U : Set X) (hU : IsClopen U) (hUc : _root_.IsConnected U) (V : X.Opens)
    (hV : (V : Set X) = U) :
    IsClosedImmersion (V.ι ≫ i) ∧
    Smooth (V.ι ≫ i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) ∧
    IsIntegral V.toScheme ∧
    ∃ m : ℕ, topologicalKrullDim V.toScheme = (m : WithBot ℕ∞) := by
  have hrange : Set.range V.ι = U := by rw [Scheme.Opens.range_ι, hV]
  have hclosed : IsClosedImmersion (V.ι ≫ i) := by
    have : IsClosedImmersion V.ι :=
      IsClosedImmersion.of_isPreimmersion V.ι (by rw [hrange]; exact hU.isClosed)
    infer_instance
  refine ⟨hclosed, ?_⟩
  have hsmooth : Smooth (V.ι ≫ i ≫ Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) := by
    infer_instance
  refine ⟨hsmooth, ?_⟩
  have hne : Nonempty V.toScheme := by
    obtain ⟨x, hx⟩ := hUc.nonempty
    exact ⟨⟨x, by rw [← SetLike.mem_coe, hV]; exact hx⟩⟩
  have hconn : ConnectedSpace V.toScheme := by
    have hpre : _root_.IsPreconnected (Set.univ : Set V.toScheme) := by
      have := hUc.isPreconnected
      rw [← hrange, ← Set.image_univ] at this
      exact V.isOpenEmbedding.isInducing.isPreconnected_image.mp this
    exact { isPreconnected_univ := hpre, toNonempty := hne }
  have hirr := irreducibleSpace_of_smooth_connectedSpace (K := ℂ) (X := V.toScheme)
    (V.ι ≫ i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))
  have hred := isReduced_of_smooth (V.ι ≫ i ≫ Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced _, ?_⟩
  obtain ⟨m, -, hm⟩ := closedSubscheme_projectiveSpace_topologicalKrullDim_le (K := ℂ) n
    V.toScheme (V.ι ≫ i)
  exact ⟨m, hm⟩
