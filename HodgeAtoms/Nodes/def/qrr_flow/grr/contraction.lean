module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import StacksFrontier.CategoryTheory.Abelian.SerreClass.AdjunctionEssentialImage
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.BoundedBelowSplitting
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback


local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Taking degree zero of the derived contraction unit identifies the
bundle on the contracted curve with the direct image of its pullback. -/
theorem qrrFlowGRRContractionUnit {P Q : StackInGroupoids.{0}}
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (ρ : StackInGroupoids.Hom P Q)
    (W : ModEt[Q]) (hW : SheafOfModules.isFiniteLocallyFree (Oet[Q]) W)
    (hu : IsIso ((derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism ρ hQ hP)).derivedAdj.unit.app
        ((DerivedCategory.singleFunctor _ 0).obj W))) :
    let φ := inducedEtaleRingedToposMorphism ρ hQ hP
    Nonempty (W ≅ (moduleDirectImage φ).obj ((modulePullback.{1} _ _ φ).obj W)) := by
  intro φ
  let R := moduleDirectImage φ
  have : R.IsRightAdjoint := (modulePullbackDirectImageAdjunction _ _ φ).isRightAdjoint
  have : EnoughInjectives (ModEt[P]) := inferInstance
  have := singlePullbackIsIsoOfFiniteLocallyFree _ _ φ W hW
  let e := (@asIso _ _ _ _ _ hu) ≪≫
    (unboundedTotalDirectImage φ).mapIso (asIso (ringedToposSinglePullbackComparison φ 0 W))
  let N := (modulePullback.{1} _ _ φ).obj W
  obtain ⟨i⟩ := homologyUnboundedTotalDirectImageSingle φ N 0
  exact ⟨((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModEt[Q]) 0).app W).symm ≪≫
    (DerivedCategory.homologyFunctor (ModEt[Q]) 0).mapIso e ≪≫ i ≪≫
    R.rightDerivedZeroIsoSelf.app N⟩

/-- A contraction over a common base preserving evaluation and with
invertible bundle unit leaves the ordinary evaluation direct image unchanged. -/
theorem qrrFlowGRRContractPush {P Q T Y : StackInGroupoids.{0}}
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (hT : IsDeligneMumford T)
    (hY : IsDeligneMumford Y) (ρ : StackInGroupoids.Hom P Q)
    (p : StackInGroupoids.Hom P T) (q : StackInGroupoids.Hom Q T)
    (a : StackInGroupoids.Hom P Y) (b : StackInGroupoids.Hom Q Y)
    (base : Cell(P,T; p,ρ.vcomp q)) (top : Cell(P,Y; a,ρ.vcomp b))
    (hu : ∀ (W : ModEt[Q]), SheafOfModules.isFiniteLocallyFree (Oet[Q]) W →
      IsIso ((derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism ρ hQ hP)).derivedAdj.unit.app
          ((DerivedCategory.singleFunctor _ 0).obj W)))
    (V : ModEt[Y]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[Y]) V) :
    let A := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism a hY hP)
    let B := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism b hY hQ)
    let F := moduleDirectImage (inducedEtaleRingedToposMorphism p hT hP)
    let G := moduleDirectImage (inducedEtaleRingedToposMorphism q hT hQ)
    Nonempty (G.obj (B.obj V) ≅ F.obj (A.obj V)) := by
  intro A B F G
  have hW : SheafOfModules.isFiniteLocallyFree (Oet[Q]) (B.obj V) :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism b hY hQ) hV
  obtain ⟨e⟩ := qrrFlowGRRContractionUnit hP hQ ρ (B.obj V) hW (hu _ hW)
  let j := etaleModuleTwoIso top hY hP ≪≫ etaleModuleCompIso b ρ hY hQ hP
  obtain ⟨i⟩ := qrrFlowGRRBranchPush hQ hT hP q ρ p base
    ((modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism ρ hQ hP)).obj (B.obj V))
  exact ⟨G.mapIso e ≪≫ i ≪≫ F.mapIso (j.symm.app V)⟩

end HodgeAtoms
