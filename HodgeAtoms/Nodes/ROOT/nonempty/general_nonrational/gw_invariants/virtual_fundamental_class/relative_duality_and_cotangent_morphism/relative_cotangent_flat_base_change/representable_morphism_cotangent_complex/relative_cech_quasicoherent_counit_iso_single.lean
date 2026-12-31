module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.single_degree_descent_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_pullback_single_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

/-- If two adjunctions share the same right adjoint, the counit of one is invertible at an
object as soon as the counit of the other is. -/
private theorem counitIsoOfSameRightAdjoint {C D : Type*} [Category C] [Category D]
    {F F' : C ⥤ D} {G : D ⥤ C} (A : F ⊣ G) (A' : F' ⊣ G) (N : D) [IsIso (A'.counit.app N)] :
    IsIso (A.counit.app N) := by
  -- Left adjoints of `G` are unique up to isomorphism, and the comparison isomorphism
  -- carries the counit of one adjunction to the counit of the other.
  haveI : IsIso ((Adjunction.leftAdjointUniq A A').hom.app (G.obj N)) :=
    ⟨(Adjunction.leftAdjointUniq A A').inv.app (G.obj N), by simp, by simp⟩
  rw [← Adjunction.leftAdjointUniq_hom_app_counit A A' N]
  infer_instance

/-- Cohomological descent for a quasi-coherent module, placed in any single degree, along
the smooth Čech presentation, counit form. -/
@[blueprint "relative_cech_quasicoherent_counit_iso_single"]
theorem relativeCechQuasicoherentSingleCounitIso
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
    letI := _root_.Child1 ε
    let G := unboundedTotalDirectImage ε
    ∀ A : F ⊣ G, ∀ i : ℤ,
      IsIso (A.counit.app ((DerivedCategory.singleFunctor _ i).obj N)) := by
  intro ε F
  letI := _root_.Child1 ε
  intro G A i
  let T := strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
  let K := SimplicialSpaceEtaleSite.topology T
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map ε.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
      (ringCatSheaf (TotalRing X hS f hf a))
  let _ : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let _ : (SheafOfModules.pushforward (F := 𝟭 _) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction (F := 𝟭 _) (J := K) (K := K) α).isRightAdjoint
  have hFlat := relativeCotangentAugmentation_flat hS f hf a hX
  have hPullExact := (modulePullback_preserves_flat
    (SmallRing X) (TotalRing X hS f hf a) ε).2 hFlat
  -- Transfer from the canonical adjunction.
  haveI hcan : IsIso
      ((derivedPullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).derivedAdj.counit.app
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) i).obj N)) :=
    singleDegreeDescentCounitIso ε N i
      (relativeCechDescentModuleCounitIso hS f hf a hX N hN)
      (fun q hq => relativeCechDescentModuleHigherVanishing hS f hf a hX N hN q hq)
      (relativeCechPullbackSingleComparisonIso (SmallRing X) (TotalRing X hS f hf a) ε
        hPullExact.1 hPullExact.2
        ((HomologicalComplex.single (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
          (ComplexShape.up ℤ) 0).obj ((moduleDirectImage ε).obj N)))
      ((derivedPullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).derivedAdj)
  exact counitIsoOfSameRightAdjoint A
    (derivedPullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).derivedAdj
    ((DerivedCategory.singleFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) i).obj N)

end HodgeAtoms.Stack
