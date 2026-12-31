module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.exceptional_hyperplane_hodge
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open scoped DirectSum TensorProduct Manifold ContDiff

/-- A rational class whose sheaf form is a Hodge class of codimension `p` lies in
the diagonal `(p, p)` piece of the canonical rational Hodge structure. -/
theorem hodgeClassesCanonicalPiece
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom]
    [∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U] (p : ℕ)
    (x : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) (2 * p))
    (hx : (rationalCohomologyLinearEquivSingularCohomology Y (2 * p)).symm x ∈
      hodgeClasses ℚ Y p) :
    (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) k)
        (2 * p) x) ∈ (canonicalRationalHodgeStructure Y).piece ((p : ℤ), (p : ℤ)) := by
  rw [canonicalRationalHodgeStructure_piece_nat]
  simp only [Submodule.mem_comap]
  rw [TwistInvariance.totalBettiToDeRham_tmul_lof, one_smul]
  have hpp : p + p = 2 * p := by ring
  rw [hpp]
  exact ⟨fieldToDeRhamCohomologyLinear ℚ Y (2 * p)
    ((rationalCohomologyLinearEquivSingularCohomology Y (2 * p)).symm x), hx, rfl⟩

/-- The singular-to-de-Rham comparison of the complexification of an integral
class is the rational field-to-de-Rham map of its sheaf form. -/
theorem singularToDeRhamIntegralClassEq
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom]
    (aZ : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2) :
    singularToDeRhamComparison Y 2
        (complexIntegralClass (TopCat.of (ComplexPoint Y)) 2 aZ) =
      fieldToDeRhamCohomologyLinear ℚ Y 2
        (letI : ∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U :=
            fun U => openParacompactSpace Y U
         (rationalCohomologyLinearEquivSingularCohomology Y 2).symm
          (integralToRationalCohomology (TopCat.of (ComplexPoint Y)) 2 aZ)) := by
  classical
  letI : ∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U :=
    fun U => openParacompactSpace Y U
  let T : TopCat := TopCat.of (ComplexPoint Y)
  have habstr1 : ∀ {M₁ M₂ M₃ M₄ : Type} {M₅ : Type 1} {_ : AddCommGroup M₁} {_ : Module ℂ M₁}
      {_ : AddCommGroup M₂} {_ : Module ℂ M₂} {_ : AddCommGroup M₃} {_ : Module ℂ M₃}
      {_ : AddCommGroup M₄} {_ : Module ℂ M₄} {_ : AddCommGroup M₅} {_ : Module ℂ M₅}
      (a : M₁ ≃ₗ[ℂ] M₂) (b : M₂ ≃ₗ[ℂ] M₁) (s : M₃ ≃ₗ[ℂ] M₁) (t : M₃ ≃ₗ[ℂ] M₄)
      (u : M₄ ≃ₗ[ℂ] M₅) (w : M₁) (v : M₃),
      b (a w) = w → s v = w → (b.trans (s.symm.trans (t.trans u))) (a w) = u (t v) := by
    intro M₁ M₂ M₃ M₄ M₅ _ _ _ _ _ _ _ _ _ _ a b s t u w v hb hs
    simp only [LinearEquiv.trans_apply, hb]
    rw [← hs, LinearEquiv.symm_apply_apply]
  have habstr2 : ∀ {P R : Type} {D : Type 1} {_ : AddCommGroup P} {_ : Module ℚ P}
      {_ : AddCommGroup R} {_ : Module ℚ R} {_ : AddCommGroup D} {_ : Module ℂ D}
      {_ : Module ℚ D} {_ : IsScalarTower ℚ ℂ D}
      (t₀ : P ≃ₗ[ℚ] R) (f : R →ₗ[ℚ] D) (hf : Function.Bijective (f.liftBaseChange ℂ))
      (c : ℂ) (q : P) (r : R), t₀ q = r →
      LinearEquiv.ofBijective (f.liftBaseChange ℂ) hf ((t₀.baseChange ℚ ℂ P R) (c ⊗ₜ q)) =
        c • f r := by
    intro P R D _ _ _ _ _ _ _ _ t₀ f hf c q r h
    subst h
    simp [LinearMap.liftBaseChange_tmul]
  have hULiftU : (actualComplexPointSingularCohomologyULiftIso Y ℂ 2).toLinearEquiv.trans
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ T).1).symm).toLinearEquiv) =
      LinearEquiv.refl ℂ _ := by
    have hactualU : (actualComplexPointSingularCohomologyULiftIso Y ℂ 2).toLinearEquiv =
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ T).1).toLinearEquiv) := rfl
    rw [hactualU]
    exact LinearEquiv.self_trans_symm _
  let xQ : AlgebraicTopology.Singular.Cohomology ℚ T 2 :=
    integralToRationalCohomology T 2 aZ
  let qval := (integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom aZ)
  have hxQeq : xQ = (cochainModelComparison ℚ T 2).inv.hom qval :=
    integralToRationalCohomology_apply T 2 aZ
  have hhomxQ : (cochainModelComparison ℚ T 2).hom.hom xQ = qval := by
    rw [hxQeq]
    exact Iso.inv_hom_id_apply (cochainModelComparison ℚ T 2) qval
  set eU := ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
    (singularCochainULiftIso ℚ T).1).toLinearEquiv with heU
  set eT := ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
    (bettiHcCochainIso ℚ T)).toLinearEquiv with heT
  have hB : (cochainModelComparison ℚ T 2).toLinearEquiv = eT.symm := rfl
  have hQ : (actualComplexPointSingularCohomologyULiftIso Y ℚ 2).toLinearEquiv = eU := rfl
  let rkx : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) 2).obj (Opposite.op T) : Type) :=
    (cochainModelComparison ℚ T 2).toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y ℚ 2).symm.toLinearEquiv xQ
  have hrk : rkx = eU.symm (eT.symm xQ) := rfl
  have hrkq : rkx =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom qval := by
    rw [hrk, ← hB]
    show eU.symm ((cochainModelComparison ℚ T 2).toLinearEquiv xQ) = _
    rw [show (cochainModelComparison ℚ T 2).toLinearEquiv xQ = qval from hhomxQ]
    rfl
  have harg : complexIntegralClass T 2 aZ =
      (actualComplexPointSingularCohomologyULiftIso Y ℂ 2).toLinearEquiv
        (((rationalToComplexBettiCoefficients T).val.2.1 2).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom
            qval)) := rfl
  rw [harg]
  rw [singularToDeRhamComparison_eq]
  refine (habstr1 _ _ _ _ _ _ ((1 : ℂ) ⊗ₜ[ℚ] rkx) ?_ ?_).trans ?_
  · exact LinearEquiv.congr_fun hULiftU _
  · rw [hrkq]
    exact (LinearMap.liftBaseChange_tmul ℂ
      (ModuleCat.Hom.hom (((rationalToComplexBettiCoefficients T).val.2.1 2))) (1 : ℂ)
      ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom
        qval)).trans (one_smul ℂ _)
  · refine (habstr2 _ _ _ (1 : ℂ) _
      ((rationalCohomologyLinearEquivSingularCohomology Y 2).symm xQ) ?_).trans ?_
    · have h1 : eT (eU rkx) = xQ := by
        rw [hrk, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [← heU, ← heT]
      change (rationalCohomologyLinearEquivSingularCohomology Y 2).symm (eT (eU rkx)) = _
      rw [h1]
    · simp only [one_smul]
      congr 1

/-- The rational first Chern class of an algebraic line bundle on a smooth
projective complex variety lies in the `(1, 1)` piece of its smooth projective
Betti Hodge structure. -/
theorem lineBundleFirstChernPiece
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom]
    [∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U] (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) k) 2
        (integralToRationalCohomology (TopCat.of (ComplexPoint Y)) 2
          (algebraicLineBundleFirstChernClass Y d L))) ∈
      (TwistInvariance.smoothProjectiveBettiHodgeStructure Y).piece (1, 1) := by
  haveI : IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint Y) := inferInstance
  haveI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint Y) :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint Y))
  haveI : CompactSpace (ComplexPoint Y) := inferInstance
  rw [TwistInvariance.smoothProjectiveBettiHodgeStructure_piece,
    TwistInvariance.componentwiseBettiIntegral]
  refine hodgeClassesCanonicalPiece Y 1 _ ?_
  simp only [hodgeClasses, Submodule.mem_comap]
  rw [← singularToDeRhamIntegralClassEq Y (algebraicLineBundleFirstChernClass Y d L),
    ← singularToDeRhamComparison_hodgePiece d Y 1 1]
  exact Submodule.mem_map_of_mem (exceptional_hyperplane_hodge Y d L)

end HodgeAtoms
