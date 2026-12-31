module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_contracts_all_components.fiber_class_zero_contracts.fiber_class_zero_each_parametrization_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_nonconstant_positive_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_contracts_all_components.fiber_class_zero_contracts.constant_normalized_fiber_maps_contract_components
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.Affine

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A genus-zero marked map over `Spec ℂ` to a smooth projective complex variety whose integral
fiber class at the unique complex point is `0` contracts every irreducible component of its
fibre. -/
@[blueprint "fiber_class_zero_contracts"]
theorem complexFiberClass_eq_zero_contracts_all_components
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (ξ : MarkedMapObject Y.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) n)
    (h0 : complexFiberClass (Over.mk Y.structureMap) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) n ξ
      (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) = 0) :
    ∀ E : Set (ξ.of.obj.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).curve.total,
      E ∈ irreducibleComponents (ξ.of.obj.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).curve.total →
      (ξ.of.obj.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).IsContractedComponent E := by
  let S : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
  let s : ComplexPoint S := 𝟙 S
  obtain ⟨Pembed⟩ := Y.projective.nonempty_presentation
  -- An ample invertible sheaf on `Y`: `𝒪(1)` on the ambient projective space (pulled back
  -- from `Proj` over `ℤ` along `pullback.snd`), then along the projective presentation.
  have hf : ∀ i : ULift (Fin (Pembed.ambientDimension + 1)),
      MvPolynomial.X i.down ∈
        MvPolynomial.homogeneousSubmodule (Fin (Pembed.ambientDimension + 1)) (ULift.{0} ℤ) 1 :=
    fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) i.down)
  have hcover : (⨆ i : ULift (Fin (Pembed.ambientDimension + 1)),
      Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (Pembed.ambientDimension + 1)) (ULift.{0} ℤ))
        (MvPolynomial.X i.down)) = ⊤ := by
    have hrange : Set.range (fun i : ULift (Fin (Pembed.ambientDimension + 1)) =>
        (MvPolynomial.X i.down :
          MvPolynomial (Fin (Pembed.ambientDimension + 1)) (ULift.{0} ℤ)))
        = Set.range (MvPolynomial.X : Fin (Pembed.ambientDimension + 1) →
            MvPolynomial (Fin (Pembed.ambientDimension + 1)) (ULift.{0} ℤ)) := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.down, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i⟩, rfl⟩
    have hle : (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (Pembed.ambientDimension + 1))
          (ULift.{0} ℤ))).toIdeal
        ≤ Ideal.span (Set.range (fun i : ULift (Fin (Pembed.ambientDimension + 1)) =>
            (MvPolynomial.X i.down :
              MvPolynomial (Fin (Pembed.ambientDimension + 1)) (ULift.{0} ℤ)))) := by
      rw [hrange]
      exact AlgebraicGeometry.Proj.irrelevant_le_span_range_X
        (Fin (Pembed.ambientDimension + 1)) (ULift.{0} ℤ)
    exact Proj.iSup_basicOpen_eq_top _ _ hle
  haveI : CompactSpace
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (Pembed.ambientDimension + 1))
        (ULift.{0} ℤ))) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero _)
  let O1Z : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (Pembed.ambientDimension + 1))
        (ULift.{0} ℤ))) :=
    ⟨Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (Pembed.ambientDimension + 1)) (ULift.{0} ℤ))
        (1 : ℤ),
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : ULift (Fin (Pembed.ambientDimension + 1)) => MvPolynomial.X i.down) hf hcover 1⟩
  have hO1Z : (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1Z).IsAmple :=
    Proj.isAmple_twistingSheaf
      (fun i : ULift (Fin (Pembed.ambientDimension + 1)) => MvPolynomial.X i.down) hf hcover
      Nat.one_pos
  let π₂ : (Over.mk (ProjectiveSpace.toBase (Fin (Pembed.ambientDimension + 1))
        (Spec (CommRingCat.of ℂ)))).left ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (Pembed.ambientDimension + 1))
        (ULift.{0} ℤ)) :=
    CategoryTheory.Limits.pullback.snd _ _
  haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@IsAffineHom)
      (CategoryTheory.Limits.terminal.from
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (Pembed.ambientDimension + 1))
          (ULift.{0} ℤ)))) :=
    ⟨AlgebraicGeometry.isAffineHom_isStableUnderBaseChange.of_isPullback⟩
  haveI : IsAffineHom π₂ := by
    apply MorphismProperty.pullback_snd
    infer_instance
  let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Over.mk (ProjectiveSpace.toBase (Fin (Pembed.ambientDimension + 1))
        (Spec (CommRingCat.of ℂ)))).left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback π₂).obj O1Z
  have hO1 : IsAmple
      (Over.mk (ProjectiveSpace.toBase (Fin (Pembed.ambientDimension + 1))
        (Spec (CommRingCat.of ℂ)))).left O1 := by
    have h := TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback hO1Z π₂
    rwa [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk] at h
  haveI : IsClosedImmersion Pembed.immersion := Pembed.isClosedImmersion
  let A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Pembed.immersion).obj O1
  have hA : IsAmple Y.scheme A :=
    amplePullbackClosedImmersion Pembed.immersion O1 hO1
  -- Every component has zero `A`-degree, hence is constant by positivity for nonconstant maps.
  have hdegrees := fiberClassZeroEachParametrizationClass Y n (Over.mk (𝟙 _)) (𝟙 _) ξ A hA h0
  have hconst : ∀ (p : ComplexFiberParametrization Y.over (S := S) n ξ s)
      (v : complexFiberComponents Y.over (S := S) n ξ s),
      ∃ y : Y.scheme, ∀ x : (Over.mk (ProjectiveSpace.toBase (Fin 2)
        (Spec (CommRingCat.of ℂ)))).left,
        (complexFiberFamilyOf Y.over (S := S) n ξ s p v).left x = y := by
    intro p v
    by_contra hcon
    haveI : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2)
        (Spec (CommRingCat.of ℂ)))).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian
          (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
          (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) }
    have hpos := rationalCurveNonconstantPositivePairing Y A hA
      (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))))
      HodgeAtoms.projectiveLine_isCurveOver
      (complexFiberFamilyOf Y.over (S := S) n ξ s p v) hcon
    exact (ne_of_gt hpos) (hdegrees p v)
  exact constantNormalizedFiberMapsContractComponents Y.over n ξ hconst

end HodgeAtoms
