module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.single_degree_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_higher_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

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

/-- If two adjunctions have the same left adjoint, the unit of one is invertible at an
object as soon as the unit of the other is. -/
private theorem unit_iso_of_same_leftAdjoint {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (A A' : F ⊣ G) (M : C) [IsIso (A'.unit.app M)] :
    IsIso (A.unit.app M) := by
  have hσ : A'.unit.app M ≫ G.map ((A'.homEquiv M (F.obj M)).symm (A.unit.app M))
      = A.unit.app M := by
    rw [← Adjunction.homEquiv_apply A' M (F.obj M), Equiv.apply_symm_apply]
  have hτ : A.unit.app M ≫ G.map ((A.homEquiv M (F.obj M)).symm (A'.unit.app M))
      = A'.unit.app M := by
    rw [← Adjunction.homEquiv_apply A M (F.obj M), Equiv.apply_symm_apply]
  have hσiso : IsIso ((A'.homEquiv M (F.obj M)).symm (A.unit.app M)) := by
    refine ⟨(A.homEquiv M (F.obj M)).symm (A'.unit.app M), ?_, ?_⟩
    · have h9 : A'.homEquiv M (F.obj M)
          ((A'.homEquiv M (F.obj M)).symm (A.unit.app M) ≫
            (A.homEquiv M (F.obj M)).symm (A'.unit.app M)) =
        A'.unit.app M := by
        rw [Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc, hσ, hτ]
      exact (A'.homEquiv M (F.obj M)).injective
        (h9.trans (Adjunction.homEquiv_id A' M).symm)
    · have h9 : A.homEquiv M (F.obj M)
          ((A.homEquiv M (F.obj M)).symm (A'.unit.app M) ≫
            (A'.homEquiv M (F.obj M)).symm (A.unit.app M)) =
        A.unit.app M := by
        rw [Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc, hτ, hσ]
      exact (A.homEquiv M (F.obj M)).injective
        (h9.trans (Adjunction.homEquiv_id A M).symm)
  have hcomp : A.unit.app M = A'.unit.app M ≫ G.map _ := hσ.symm
  rw [hcomp]
  exact inferInstanceAs (IsIso (A'.unit.app M ≫ G.map _))

/-- Cohomological descent for a quasi-coherent module, placed in any single degree, along
the smooth Čech presentation. -/
@[blueprint "relative_cech_quasicoherent_unit_iso_single"]
theorem relativeCechQuasicoherentSingleUnitIso
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) N) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
    letI := _root_.Child1 ε
    let G := unboundedTotalDirectImage ε
    ∀ A : F ⊣ G, ∀ i : ℤ,
      IsIso (A.unit.app ((DerivedCategory.singleFunctor _ i).obj N)) := by
  intro ε F
  letI := _root_.Child1 ε
  intro G A i
  -- Transfer from the canonical adjunction.
  let T := strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
  let K := SimplicialSpaceEtaleSite.topology T
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map ε.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
      (ringCatSheaf (TotalRing X hS f hf a))
  haveI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  haveI : (SheafOfModules.pushforward (F := 𝟭 _) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction (F := 𝟭 _) (J := K) (K := K) α).isRightAdjoint
  have hFlat := relativeCotangentAugmentation_flat hS f hf a hX
  have hPullExact := ((modulePullback_preserves_flat
    (SmallRing X) (TotalRing X hS f hf a) ε).2 hFlat).1
  haveI hcan : IsIso
      ((derivedPullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).derivedAdj.unit.app
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) i).obj N)) :=
    singleDegreeDescentUnitIso ε N i
      (relativeCechDescentModuleUnitIso hS f hf a hX N)
      hPullExact
      (fun q hq => relativeCechDescentHigherVanishing hS f hf a hX N hN q hq)
      (derivedPullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).derivedAdj
  exact unit_iso_of_same_leftAdjoint A
    (derivedPullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).derivedAdj
    ((DerivedCategory.singleFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) i).obj N)

end HodgeAtoms.Stack
