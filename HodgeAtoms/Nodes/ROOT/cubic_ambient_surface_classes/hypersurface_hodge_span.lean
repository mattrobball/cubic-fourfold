module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.hypersurface_hodge_span.cycle_class
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.hypersurface_hodge_span.complexification
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.hypersurface_hodge_span.hyperplane_class
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv.hodge_pullback
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power_cup_compatibility
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The hyperplane square and the transported Poincaré dual of a rational surface cycle
span classes whose complexifications have type (2,2) on the embedded fourfold. -/
@[blueprint "cubic_hypersurface_surface_span_hodge"]
theorem cubicHypersurface_surfaceSpanHodge
    (X Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [Smooth Y.hom] [SmoothOfRelativeDimension 4 Y.hom]
    (e : X ≅ Y) {N : ℕ} (i : Y ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (a : TensorProduct ℤ ℚ (ChowGroup X.left 2)) :
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.hom)
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Y) :=
      IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by norm_num) inferInstance
    let T := TopCat.of (ComplexPoint Y)
    let hs := (singularCohomologyCupPower T (hyperplaneClass Y i)).1 2
    let z := (fourfoldIsoSingularCohomologyEquiv X Y 4 e).symm
      (projectiveCohomologicalClass X 4 2 a)
    ∀ v ∈ Submodule.span ℚ ({hs, z} : Set _),
      rationalToComplexCohomology T 4 v ∈
        (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 2 2 := by
  let _ : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
  let _ : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  let _ : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Y) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by norm_num) inferInstance
  have : LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.hom)
  intro T hs z v hv
  have hsq : rationalToComplexCohomology T 4 hs ∈
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 2 2 :=
    cupByHodgeClassPowerCupCompatibility Y ⟨inferInstance, inferInstance⟩ 4
      (hyperplaneClass Y i) (rationalToComplex_hyperplaneClass_mem Y 4 i) 2
  have : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
    ComplexPoint.openParacompactSpace X
  have : ∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U :=
    ComplexPoint.openParacompactSpace Y
  let c := projectiveCohomologicalClass X 4 2 a
  have hzc : z = (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap e.inv)) 4).hom c :=
    fourfoldIsoSingularCohomologyEquiv_symm_eq_pullback X Y 4 e c
  have hzh : (fourfoldSheafToSingularCohomologyEquiv Y 4).symm z ∈
      AlgebraicGeometry.ComplexPoint.hodgeClasses ℚ Y 2 := by
    have h := fourfoldSheafToSingular_pullback_mem_hodgeClasses X Y e.inv 2
      ((fourfoldSheafToSingularCohomologyEquiv X 4).symm c)
      (by with_reducible_and_instances exact fourfoldSurfaceCycle_mem_hodgeClasses X a)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [hzc]
    with_reducible_and_instances exact h
  have hz : rationalToComplexCohomology T 4 z ∈
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 2 2 :=
    rationalToComplex_mem_two_two_of_hodgeClass Y z hzh
  refine Submodule.span_induction
    (p := fun w _ => rationalToComplexCohomology T 4 w ∈
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 2 2) ?_ ?_ ?_ ?_ hv
  · intro w hw
    rcases hw with hw | hw
    · exact hw ▸ hsq
    · exact (Set.mem_singleton_iff.mp hw) ▸ hz
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro w₁ w₂ _ _ h₁ h₂
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro q w _ hw
    let _ : Module ℚ (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4) :=
      Module.compHom _ (algebraMap ℚ ℂ)
    have hq : rationalToComplexCohomology T 4 (q • w) =
        (algebraMap ℚ ℂ q) • rationalToComplexCohomology T 4 w :=
      map_rat_smul (rationalToComplexCohomology T 4) q w
    rw [hq]
    exact Submodule.smul_mem _ _ hw

end HodgeAtoms
