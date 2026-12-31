module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_step_lof_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.lof_mem_canonical_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.gysin_mem_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.divisor_gysin_hodge_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
import HodgeConjecture.Mathlib.Topology.KrullDimension
import Hironaka.Scheme.FiniteType
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

/-- The exceptional component of the blowup Hodge decomposition is a morphism of rational
Hodge structures defined over `ℚ`.

For the blowup `φ : X̃ = Bl_Z X → X` of a smooth connected projective complex variety `X`
and a smooth connected closed subvariety `Z ⊂ X` of codimension `r ≥ 2`, with exceptional
divisor `j : D → X̃`, projection `π : D → Z`, and `p = c₁(O_D(1)) ∈ H²(D;ℚ)`, the map

`H^{k-2l-2}(Z;ℚ)(-l-1) → H^k(X̃;ℚ)`, `β ↦ j_*(p^l ∪ π^*β)`,

defined over `ℚ` by `blowupDecompositionExceptional`, is a morphism of rational Hodge
structures.  Here `H(m)` is the Tate twist: same `ℚ`-vector space, `H(m)^{a,b}=H^{a+m,b+m}`
via `tateTwist`.  Degree is stated with naturals `l,d`: `l ≤ r-2`, `k = d+2l+2`; integer
`k,l` with `k-2l-2<0` give zero source.  The complexification sends the `(a,b)` piece of
the twist to the `(a,b)` piece of the target; equivalently it sends `(a,b)` to `(a+l+1,b+l+1)`
before twisting. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism"]
theorem exceptionalHodgeMorphism
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX] [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let TZ : TopCat := TopCat.of (ComplexPoint YZ)
    let TB : TopCat := TopCat.of (ComplexPoint YB)
    letI : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
    letI : IsProjective YX.hom := by dsimp [YX]; infer_instance
    letI : Smooth YZ.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
    letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ fX I.subschemeι
    letI : SmoothOfRelativeDimension n YB.hom := smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := (blowup_projectivity (X := Over.mk fX) I).2
    let HZ : Type := ⨁ k : ℕ, (Cohomology ℚ TZ k : Type)
    let HB : Type := ⨁ k : ℕ, (Cohomology ℚ TB k : Type)
    letI : FiniteDimensional ℚ HZ := (componentwiseBettiHodgeFacts YZ).1
    letI : FiniteDimensional ℚ HB := (componentwiseBettiHodgeFacts YB).1
    let HDZ : RationalHodgeStructure HZ := smoothProjectiveBettiHodgeStructure YZ
    let HBD : RationalHodgeStructure HB := smoothProjectiveBettiHodgeStructure YB
    ∀ (l : ℕ), l ≤ r - 2 → ∀ (d : ℕ),
      let k : ℕ := d + 2 * l + 2
      let h : d = k - 2 * l - 2 := by omega
      let E0 : Cohomology ℚ TZ (k - 2 * l - 2) →ₗ[ℚ] Cohomology ℚ TB k :=
        blowupDecompositionExceptional fX n r I hr hrn l k (by omega)
      let E : Cohomology ℚ TZ d →ₗ[ℚ] Cohomology ℚ TB k :=
        E0.comp (eqToIso (congrArg (Cohomology ℚ TZ) h)).toLinearEquiv.toLinearMap
      let lofZ := DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TZ i : Type)) d
      let lofB := DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TB i : Type)) k
      ∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ TZ d)),
        (lofZ.baseChange ℂ ξ) ∈ (TwistInvariance.tateTwist HDZ (-(l : ℤ) - 1)).piece (a, b) →
        (lofB.baseChange ℂ (E.baseChange ℂ ξ)) ∈ HBD.piece (a, b) := by
  intro YX YZ YB TZ TB HZ HB HDZ HBD l _hl d k hh E0 E lofZ lofB a b ξ h
  haveI : Smooth fX := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
  haveI : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
  haveI : IsProjective YX.hom :=
    inferInstanceAs (IsProjective fX)
  have hproper : ¬ IsIso I.subschemeι := by
    intro hIso
    haveI := hIso
    have hkrull1 : topologicalKrullDim X = ((n : ℕ) : WithBot ℕ∞) := by
      rw [topologicalKrullDim_eq_krullDim]
      exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := fX) (d := n)
    have hkrull2 : topologicalKrullDim I.subscheme = (((n - r : ℕ)) : WithBot ℕ∞) := by
      rw [topologicalKrullDim_eq_krullDim]
      exact SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := I.subschemeι ≫ fX) (d := n - r)
    have hhomeo : IsHomeomorph (TopCat.homeoOfIso (asIso I.subschemeι.base)) :=
      (TopCat.homeoOfIso (asIso I.subschemeι.base)).isHomeomorph
    have hEq := IsHomeomorph.topologicalKrullDim_eq _ hhomeo
    rw [hkrull1, hkrull2] at hEq
    have hnr : n - r = n := by exact_mod_cast hEq
    omega
  have hIne : I ≠ ⊥ := by
    intro hI
    apply hproper
    rw [hI]
    infer_instance
  haveI : AlgebraicGeometry.IsIntegral YZ.left := inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  haveI : Smooth YZ.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
  haveI : IsProjective YZ.hom :=
    closedSubscheme_isProjective ℂ fX I.subschemeι
  haveI : SmoothOfRelativeDimension n YB.hom := smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  haveI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  haveI : IsProjective YB.hom :=
    (blowup_projectivity (X := YX) I).2
  haveI : QuasiCompact fX := by
    obtain ⟨P⟩ := (inferInstance :
      IsProjective fX).nonempty_presentation
    letI : IsClosedImmersion P.immersion := P.isClosedImmersion
    rw [← P.immersion_toBase]
    infer_instance
  haveI : AlgebraicGeometry.IsIntegral YB.left := by
    haveI : Smooth (I.subschemeι ≫ fX) :=
      SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
    have h := Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
      X fX I hproper
    exact h
  haveI : FiniteDimensional ℚ HZ := (componentwiseBettiHodgeFacts YZ).1
  haveI : FiniteDimensional ℚ HB := (componentwiseBettiHodgeFacts YB).1
  have hmemCast : ∀ {T : TopCat} [FiniteDimensional ℚ (⨁ i : ℕ, (Cohomology ℚ T i : Type))]
      {m n : ℕ} (e : m = n)
      (H : RationalHodgeStructure (⨁ i : ℕ, (Cohomology ℚ T i : Type))) (pq : ℤ × ℤ)
      (η : ℂ ⊗[ℚ] (Cohomology ℚ T m : Type)),
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ T i : Type)) n).baseChange ℂ
          (((eqToIso (congrArg (Cohomology ℚ T) e)).toLinearEquiv.toLinearMap).baseChange ℂ η) ∈
        H.piece pq ↔
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ T i : Type)) m).baseChange ℂ η ∈ H.piece pq := by
    intro T _inst m n e H pq η
    cases e
    simp
  have hmemEqToHom : ∀ {T : TopCat} [FiniteDimensional ℚ (⨁ i : ℕ, (Cohomology ℚ T i : Type))]
      {m n : ℕ} (e : m = n)
      (H : RationalHodgeStructure (⨁ i : ℕ, (Cohomology ℚ T i : Type))) (pq : ℤ × ℤ)
      (η : ℂ ⊗[ℚ] (Cohomology ℚ T m : Type)),
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ T i : Type)) n).baseChange ℂ
          (((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Cohomology ℚ T) e)).hom :
            (Cohomology ℚ T m : Type) →ₗ[ℚ] (Cohomology ℚ T n : Type)).baseChange ℂ η) ∈
        H.piece pq ↔
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ T i : Type)) m).baseChange ℂ η ∈ H.piece pq := by
    intro T _inst m n e H pq η
    cases e
    simp
  have hk : k = d + 2 * l + 2 := rfl
  have hnInt : (0 : ℤ) ≤ ((k - 2 : ℕ) : ℤ) := by omega
  have ht : (TwistInvariance.tateTwist HDZ (-(l : ℤ) - 1)).piece (a, b)
      = HDZ.piece (a - (l : ℤ) - 1, b - (l : ℤ) - 1) := by
    have e1 : a + (-(l : ℤ) - 1) = a - (l : ℤ) - 1 := by ring
    have e2 : b + (-(l : ℤ) - 1) = b - (l : ℤ) - 1 := by ring
    dsimp only [TwistInvariance.tateTwist]
    rw [e1, e2]
  rw [ht] at h
  have hbridgeZ : HDZ.piece (a - (l : ℤ) - 1, b - (l : ℤ) - 1)
      = (canonicalRationalHodgeStructure YZ).piece (a - (l : ℤ) - 1, b - (l : ℤ) - 1) :=
    (smoothProjectiveBettiHodgeStructure_piece YZ _).trans (componentwiseBettiIntegral YZ _)
  rw [hbridgeZ] at h
  have hbridgeB : HBD.piece (a, b) = (canonicalRationalHodgeStructure YB).piece (a, b) :=
    (smoothProjectiveBettiHodgeStructure_piece YB _).trans (componentwiseBettiIntegral YB _)
  rw [hbridgeB]
  have h1 : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TZ i : Type)) (k - 2 * l - 2)).baseChange ℂ
        (((eqToIso (congrArg (Cohomology ℚ TZ) hh)).toLinearEquiv.toLinearMap).baseChange ℂ ξ)
      ∈ (canonicalRationalHodgeStructure YZ).piece (a - (l : ℤ) - 1, b - (l : ℤ) - 1) :=
    (hmemCast hh _ _ ξ).mpr h
  let YD : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
  let πOver : YD ⟶ YZ := masterExceptionalProj YX I
  let πTop : TopCat.of (ComplexPoint YD) ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
  haveI : AlgebraicGeometry.IsIntegral YD.left := by
    haveI : Smooth fX := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
    let Xb : AlgebraicGeometry.SmoothProjectiveComplexVariety := ⟨X, fX⟩
    have hXdim : topologicalKrullDim X = (n : WithBot ℕ∞) := by
      rw [topologicalKrullDim_eq_krullDim]
      exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := fX) (d := n)
    have hZdim : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) := by
      rw [topologicalKrullDim_eq_krullDim]
      exact SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := I.subschemeι ≫ fX) (d := n - r)
    haveI : FiniteType fX := by
      haveI : LocallyOfFiniteType fX := by infer_instance
      infer_instance
    exact (Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
      Xb n r hXdim I hZdim hr hrn hIne).2
  letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  letI : Smooth YD.hom := SmoothOfRelativeDimension.smooth (n := n - 1) (f := YD.hom)
  letI : IsProjective YD.hom :=
    closedSubscheme_isProjective ℂ YB.hom I.exceptionalDivisor.subschemeι
  letI : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
  letI : SecondCountableTopology (ComplexPoint YD) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 1) → ℂ) (ComplexPoint YD)
  have h2 : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) i : Type))
        (k - 2 * l - 2)).baseChange ℂ
        (((cohomologyMap ℚ (k - 2 * l - 2) πTop).baseChange ℂ)
          (((eqToIso (congrArg (Cohomology ℚ TZ) hh)).toLinearEquiv.toLinearMap).baseChange ℂ ξ))
      ∈ (canonicalRationalHodgeStructure YD).piece (a - (l : ℤ) - 1, b - (l : ℤ) - 1) := by
    letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
    letI : Smooth YD.hom := SmoothOfRelativeDimension.smooth (n := n - 1) (f := YD.hom)
    letI : IsProjective YD.hom :=
      closedSubscheme_isProjective ℂ YB.hom I.exceptionalDivisor.subschemeι
    have hlof_lmap : ∀ (m : ℕ) (η : ℂ ⊗[ℚ] (Cohomology ℚ TZ m : Type)),
        ((DirectSum.lmap (fun j => cohomologyMap ℚ j πTop)).baseChange ℂ)
            ((DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TZ i : Type)) m).baseChange ℂ η)
          = (DirectSum.lof ℚ ℕ
              (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) i : Type)) m).baseChange ℂ
            ((cohomologyMap ℚ m πTop).baseChange ℂ η) := by
      intro m η
      induction η using TensorProduct.inductionOn with
      | tmul z x => simp [LinearMap.baseChange_tmul, DirectSum.lmap_lof]
      | add η₁ η₂ h1 h2 => simp [map_add, h1, h2]
    have hmem_map : ((DirectSum.lmap (fun j => cohomologyMap ℚ j πTop)).baseChange ℂ)
          ((DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TZ i : Type)) (k - 2 * l - 2)).baseChange ℂ
            (((eqToIso (congrArg (Cohomology ℚ TZ) hh)).toLinearEquiv.toLinearMap).baseChange ℂ ξ))
        ∈ (canonicalRationalHodgeStructure YD).piece (a - (l : ℤ) - 1, b - (l : ℤ) - 1) :=
      (centerPullbackHodgeMorphism πOver).1 _
        (Submodule.mem_map.mpr ⟨_, h1, rfl⟩)
    rwa [hlof_lmap] at hmem_map
  letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  letI : Smooth YD.hom := SmoothOfRelativeDimension.smooth (n := n - 1) (f := YD.hom)
  letI : IsProjective YD.hom :=
    closedSubscheme_isProjective ℂ YB.hom I.exceptionalDivisor.subschemeι
  letI : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
  letI : SecondCountableTopology (ComplexPoint YD) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 1) → ℂ) (ComplexPoint YD)
  let TD : TopCat := TopCat.of (ComplexPoint YD)
  let O1 := cartierDivisorRestrictedBundle I.exceptionalDivisor
    (blowupExceptionalDivisor_isEffectiveCartier I)
  let compD : ∀ j : ℕ, TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j ≃ₗ[ℚ]
      Cohomology ℚ TD j :=
    fun j => ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv
  let pTD : Cohomology ℚ TD 2 :=
    (integralToRationalCohomology TD 2) (algebraicLineBundleFirstChernClass YD (n - 1) O1)
  let pPowTD : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * l) :=
    (singularCohomologyCupPower TD (K := ℚ) ((compD 2).symm pTD)).1 l
  let cupMap : Cohomology ℚ TD (k - 2 * l - 2) →ₗ[ℚ] Cohomology ℚ TD (2 * l + (k - 2 * l - 2)) :=
    (compD (2 * l + (k - 2 * l - 2))).toLinearMap ∘ₗ
      (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * l) (k - 2 * l - 2)
        (2 * l + (k - 2 * l - 2)) rfl pPowTD) ∘ₗ (compD (k - 2 * l - 2)).symm.toLinearMap
  letI : IsManifold 𝓘(ℝ, Fin (n - 1) → ℂ) ∞ (ComplexPoint YD) :=
    (IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin (n - 1) → ℂ) ω (ComplexPoint YD))).of_le le_top
  letI : ChartedSpace (Fin (2 * (n - 1)) → ℝ) (ComplexPoint YD) :=
    (complexChartTauOrientation (n - 1) (ComplexPoint YD)).choose
  letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint YB) :=
    (complexChartTauOrientation n (ComplexPoint YB)).choose
  have eab : ((a - 1) - (l : ℤ), (b - 1) - (l : ℤ)) = (a - (l : ℤ) - 1, b - (l : ℤ) - 1) :=
    Prod.ext_iff.mpr ⟨by ring, by ring⟩
  rw [← eab] at h2
  have h3 : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TD i : Type))
        (2 * l + (k - 2 * l - 2))).baseChange ℂ
        ((cupMap.baseChange ℂ)
          (((cohomologyMap ℚ (k - 2 * l - 2) πTop).baseChange ℂ)
            (((eqToIso (congrArg (Cohomology ℚ TZ) hh)).toLinearEquiv.toLinearMap).baseChange ℂ ξ)))
      ∈ (canonicalRationalHodgeStructure YD).piece (a - 1, b - 1) :=
    cupStep_lof_mem_canonicalPiece YD (n - 1) O1 l (k - 2 * l - 2) (a - 1) (b - 1) _ h2
  have hin : 2 * l + (k - 2 * l - 2) = ((k - 2 : ℕ) : ℤ).toNat := by omega
  let hCD := complexChartTauOrientation (n - 1) (ComplexPoint YD)
  let oD := Classical.choose (Classical.choose_spec hCD)
  let hCY := complexChartTauOrientation n (ComplexPoint YB)
  let oY := Classical.choose (Classical.choose_spec hCY)
  let jOver : YD ⟶ YB :=
    Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
  let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
  let hshiftN : ((k - 2 : ℕ) : ℤ).toNat + 2 * n = (((k - 2 : ℕ) : ℤ) + 2).toNat + 2 * (n - 1) := by
    omega
  let gN : Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat) →ₗ[ℚ]
      Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) :=
    complexOrientedGysinPushforwardNat ℚ (2 * (n - 1)) (2 * n) (ComplexPoint YD) (ComplexPoint YB)
      oD oY jTop _ _ hshiftN
  have hYproj : «def.projective_variety» YB.left (I.blowUpπ ≫ fX) :=
    ⟨inferInstance, (blowup_projectivity (X := YX) I).2⟩
  haveI : SmoothOfRelativeDimension n (I.blowUpπ ≫ fX) :=
    smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  haveI : SmoothOfRelativeDimension (n - 1)
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  have hgys := (divisorGysin_hodgeShift n (by omega) (I.blowUpπ ≫ fX) hYproj
    I.exceptionalDivisor (blowupExceptionalDivisor_isEffectiveCartier I) ((k - 2 : ℕ) : ℤ)).2.2.2
    hnInt
  have hgNshift := hgys.2.1
  let η4 : ℂ ⊗[ℚ] (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat : Type) :=
    ((eqToIso (congrArg (Cohomology ℚ TD) hin)).toLinearEquiv.toLinearMap).baseChange ℂ
      ((cupMap.baseChange ℂ)
        (((cohomologyMap ℚ (k - 2 * l - 2) πTop).baseChange ℂ)
          (((eqToIso (congrArg (Cohomology ℚ TZ) hh)).toLinearEquiv.toLinearMap).baseChange ℂ ξ)))
  have hη4 : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TD i : Type))
        ((k - 2 : ℕ) : ℤ).toNat).baseChange ℂ η4
      ∈ (canonicalRationalHodgeStructure YD).piece (a - 1, b - 1) :=
    (@hmemCast _ (componentwiseBettiHodgeFacts YD).1 _ _ hin _ _ _).mpr h3
  have eNatOuter : (((k - 2 : ℕ) : ℤ) + 2).toNat =
      ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat := by
    omega
  have decHoutEq : ((((k - 2 : ℕ) : ℤ) -
      (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat = k := by
    omega
  let η6 : ℂ ⊗[ℚ] (Cohomology ℚ TB
      ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat : Type) :=
    (((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Cohomology ℚ TB) eNatOuter)).hom :
      (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) : Type) →ₗ[ℚ]
      (Cohomology ℚ TB
        ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat : Type)).baseChange ℂ
      ((gN.baseChange ℂ) η4))
  have h4mem : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TB i : Type))
        (((k - 2 : ℕ) : ℤ) + 2).toNat).baseChange ℂ ((gN.baseChange ℂ) η4)
      ∈ (canonicalRationalHodgeStructure YB).piece (a, b) := by
    have h := gysinMemCanonical gN hgNshift (a - 1) (b - 1) η4 hη4
    rwa [show (a - 1) + 1 = a by ring, show (b - 1) + 1 = b by ring] at h
  have hdecHt : (0 : ℤ) ≤ (((k - 2 : ℕ) : ℤ) -
      (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))) := by
    omega
  have h6mem : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TB i : Type))
        ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat).baseChange ℂ η6
      ∈ (canonicalRationalHodgeStructure YB).piece (a, b) :=
    (hmemEqToHom eNatOuter _ _ _).mpr h4mem
  let η7 : ℂ ⊗[ℚ] (Cohomology ℚ TB k : Type) :=
    ((eqToIso (congrArg (Cohomology ℚ TB) decHoutEq)).toLinearEquiv.toLinearMap).baseChange ℂ η6
  have h7mem : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TB i : Type)) k).baseChange ℂ η7
      ∈ (canonicalRationalHodgeStructure YB).piece (a, b) :=
    (hmemCast decHoutEq _ _ _).mpr h6mem
  have hpairIn : ∀ η : ℂ ⊗[ℚ] (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat : Type),
      (((@eqToHom (ModuleCat ℚ) _ (if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat) else ModuleCat.of ℚ PUnit : ModuleCat ℚ) (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat) (dite_eq_left hnInt)).hom :
          ((if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat)
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) →ₗ[ℚ]
        (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat : Type)).baseChange ℂ
      (((@eqToHom (ModuleCat ℚ) _ (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat) (if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat) else ModuleCat.of ℚ PUnit : ModuleCat ℚ) (by rw [dite_eq_left hnInt])).hom :
          (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat : Type) →ₗ[ℚ]
        ((if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat)
          else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type)).baseChange ℂ η)) = η := by
    intro η
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have hmap : (((@eqToHom (ModuleCat ℚ) _ (if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat) else ModuleCat.of ℚ PUnit : ModuleCat ℚ) (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat) (dite_eq_left hnInt)).hom :
          ((if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat)
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) →ₗ[ℚ]
        (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat : Type)) ∘ₗ
        ((@eqToHom (ModuleCat ℚ) _ (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat) (if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat) else ModuleCat.of ℚ PUnit : ModuleCat ℚ) (by rw [dite_eq_left hnInt])).hom :
          (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat : Type) →ₗ[ℚ]
        ((if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat)
          else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type))) = LinearMap.id := by
      have hp : (Cohomology ℚ TD ((k - 2 : ℕ) : ℤ).toNat : ModuleCat ℚ) =
          (if _hm : 0 ≤ ((k - 2 : ℕ) : ℤ) then Cohomology ℚ TD (((k - 2 : ℕ) : ℤ).toNat)
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) := by
        rw [dite_eq_left hnInt]
      have htr := CategoryTheory.eqToHom_trans hp (dite_eq_left hnInt)
      rw [Subsingleton.elim (hp.trans (dite_eq_left hnInt)) (Eq.refl _)] at htr
      show (((@eqToHom (ModuleCat ℚ) _ _ _ hp) ≫
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hnInt))).hom) = LinearMap.id
      rw [htr]
      simp
    rw [hmap]
    simp
  have hpairOut : ∀ η : ℂ ⊗[ℚ] (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) : Type),
      (((@eqToHom (ModuleCat ℚ) _ (if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))) then Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat else ModuleCat.of ℚ PUnit : ModuleCat ℚ) (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat) (dite_eq_left hdecHt)).hom :
          ((if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) -
              (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))
            then Cohomology ℚ TB
              ((((k - 2 : ℕ) : ℤ) -
                (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) →ₗ[ℚ]
        (Cohomology ℚ TB
          ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat : Type)).baseChange ℂ
      (((@eqToHom (ModuleCat ℚ) _ (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat)) (if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))) then Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat else ModuleCat.of ℚ PUnit : ModuleCat ℚ) (by rw [congrArg (Cohomology ℚ TB) eNatOuter, dite_eq_left hdecHt])).hom :
          (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) : Type) →ₗ[ℚ]
        ((if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) -
              (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))
            then Cohomology ℚ TB
              ((((k - 2 : ℕ) : ℤ) -
                (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type)).baseChange ℂ η))
      = (((@eqToHom (ModuleCat ℚ) _ (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat)) (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat) (congrArg (Cohomology ℚ TB) eNatOuter)).hom :
          (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) : Type) →ₗ[ℚ]
        (Cohomology ℚ TB
          ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat : Type)).baseChange ℂ η) := by
    intro η
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have hmap : (((@eqToHom (ModuleCat ℚ) _ (if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))) then Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat else ModuleCat.of ℚ PUnit : ModuleCat ℚ) (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat) (dite_eq_left hdecHt)).hom :
          ((if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) -
              (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))
            then Cohomology ℚ TB
              ((((k - 2 : ℕ) : ℤ) -
                (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) →ₗ[ℚ]
        (Cohomology ℚ TB
          ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat : Type)) ∘ₗ
        ((@eqToHom (ModuleCat ℚ) _ (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat)) (if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))) then Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat else ModuleCat.of ℚ PUnit : ModuleCat ℚ) (by rw [congrArg (Cohomology ℚ TB) eNatOuter, dite_eq_left hdecHt])).hom :
          (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) : Type) →ₗ[ℚ]
        ((if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) -
              (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))
            then Cohomology ℚ TB
              ((((k - 2 : ℕ) : ℤ) -
                (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type)))
      = (((@eqToHom (ModuleCat ℚ) _ (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat)) (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat) (congrArg (Cohomology ℚ TB) eNatOuter)).hom :
          (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) : Type) →ₗ[ℚ]
        (Cohomology ℚ TB
          ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat : Type))) := by
      have hp : (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) : ModuleCat ℚ) =
          (if _hm : 0 ≤ (((k - 2 : ℕ) : ℤ) -
              (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))
            then Cohomology ℚ TB
              ((((k - 2 : ℕ) : ℤ) -
                (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) := by
        rw [congrArg (Cohomology ℚ TB) eNatOuter, dite_eq_left hdecHt]
      have htr := CategoryTheory.eqToHom_trans hp (dite_eq_left hdecHt)
      rw [Subsingleton.elim (hp.trans (dite_eq_left hdecHt))
        (congrArg (Cohomology ℚ TB) eNatOuter)] at htr
      show (((@eqToHom (ModuleCat ℚ) _ _ _ hp) ≫
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdecHt))).hom) =
        ((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Cohomology ℚ TB) eNatOuter)).hom)
      rw [htr]
    rw [hmap]
  have hEdef : E = E0.comp
      ((eqToIso (congrArg (Cohomology ℚ TZ) hh)).toLinearEquiv.toLinearMap) := rfl
  have hE0def : E0 = blowupDecompositionExceptional fX n r I hr hrn l k (by omega) := rfl
  rw [hEdef, LinearMap.baseChange_comp]
  simp only [LinearMap.comp_apply]
  rw [hE0def, blowupDecompositionExceptional_eq fX n r I hr hrn l k (by omega)]
  dsimp only []
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  rw [hgys.1]
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  rw [hpairIn, hpairOut]
  convert h7mem using 2
  show _ = ((eqToIso (congrArg (Cohomology ℚ TB) decHoutEq)).toLinearEquiv.toLinearMap).baseChange ℂ η6
  try congr 1
  show _ = (((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Cohomology ℚ TB) eNatOuter)).hom :
      (Cohomology ℚ TB ((((k - 2 : ℕ) : ℤ) + 2).toNat) : Type) →ₗ[ℚ]
      (Cohomology ℚ TB
        ((((k - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))).toNat : Type)).baseChange ℂ
      ((gN.baseChange ℂ) η4))
  try congr 1
  show _ = ((complexOrientedGysinPushforwardNat ℚ (2 * (n - 1)) (2 * n) (ComplexPoint YD) (ComplexPoint YB) oD oY jTop _ _ hshiftN).baseChange ℂ) η4
  try congr 1
  show _ = ((eqToIso (congrArg (Cohomology ℚ TD) hin)).toLinearEquiv.toLinearMap).baseChange ℂ ((cupMap.baseChange ℂ) (((cohomologyMap ℚ (k - 2 * l - 2) πTop).baseChange ℂ) (((eqToIso (congrArg (Cohomology ℚ TZ) hh)).toLinearEquiv.toLinearMap).baseChange ℂ ξ)))
  try congr 1
  show _ = ((((compD (2 * l + (k - 2 * l - 2))).toLinearMap ∘ₗ (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * l) (k - 2 * l - 2) (2 * l + (k - 2 * l - 2)) rfl pPowTD) ∘ₗ (compD (k - 2 * l - 2)).symm.toLinearMap).baseChange ℂ) (((cohomologyMap ℚ (k - 2 * l - 2) πTop).baseChange ℂ) (((eqToIso (congrArg (Cohomology ℚ TZ) hh)).toLinearEquiv.toLinearMap).baseChange ℂ ξ)))
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  try congr 1
  try congr 1
  try congr 1
  try congr 1
  try congr 1
  try congr 1
  try congr 1
  try congr 1

end HodgeAtoms
