module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjNativeComparison
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_section_formula_universe
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_lift_pullback_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_etale_base_change_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_zariski_base_change_comp
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_etale_square_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedTwoMorphism_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_ring_map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import TauCeti.CategoryTheory.Sites.Pullback
import StacksFrontier.CategoryTheory.Sites.AbelianSectionsTransport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_etale_base_change_id

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

variable {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- The dual test module used as input to the scheme projective-bundle construction. -/
abbrev projectiveBundleTestDual (x : Y.toSchPseudofunctor.CoGrothendieck) :
    FiniteLocallyFreeSheaf x.base :=
  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).dual

instance projectiveBundleTestDual_quasiCoherent (x : Y.toSchPseudofunctor.CoGrothendieck) :
    (projectiveBundleTestDual hY F hF x).obj.IsQuasicoherent :=
  let D := projectiveBundleTestDual hY F hF x
  let M : SheafOfModules x.base.ringCatSheaf := D.obj
  letI : M.IsLocallyFree := D.property.1
  inferInstanceAs M.IsQuasicoherent

/-- Canonical isomorphism from the pullback along `a.base` of the underlying module of the
dual test module at `x` to the underlying module of the dual test module at `x'`. It is the
native test-module comparison along `a`, dualized by `FiniteLocallyFreeSheaf.dualFunctor`
and `FiniteLocallyFreeSheaf.pullbackDualIso`, then transported through the inclusion
`Scheme.Modules.isFiniteLocallyFree`. -/
def projectiveBundleTestDualIso {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (Scheme.Modules.pullback a.base).obj (projectiveBundleTestDual hY F hF x).obj ≅
      (projectiveBundleTestDual hY F hF x').obj := by
  let E := projectiveBundleTestModule hY F hF (projectiveBundlePoint x)
  let E' := projectiveBundleTestModule hY F hF (projectiveBundlePoint x')
  let c := projectiveBundleNativeComparison hY F hF a
  let d : (FiniteLocallyFreeSheaf.pullback a.base).obj E ≅ E' :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base E) ≪≫ c)
  let e := FiniteLocallyFreeSheaf.pullbackDualIso a.base E ≪≫
    (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm
  exact (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base E.dual)).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso e

/-- The scheme projective-bundle map associated to a morphism of scheme test objects.
It is the canonical projective-bundle map of the underlying arrow of the pullback
isomorphism of the dual test modules. -/
def projectiveBundleTestMap {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (projectiveBundleTestDual hY F hF x').obj.projectiveBundle ⟶
      (projectiveBundleTestDual hY F hF x).obj.projectiveBundle :=
  let D := (projectiveBundleTestDual hY F hF x).obj
  let D' := (projectiveBundleTestDual hY F hF x').obj
  let e : (Scheme.Modules.pullback a.base).obj D ≅ D' := projectiveBundleTestDualIso hY F hF a
  @Scheme.Modules.projectiveBundleMap.{u} x.base x'.base a.base D D'
    (projectiveBundleTestDual_quasiCoherent hY F hF x)
    (projectiveBundleTestDual_quasiCoherent hY F hF x')
    e.hom (IsIso.epi_of_iso e.hom)

@[blueprint "projective_bundle_test_map_formula"]
private theorem projectiveBundleTestMap_formula
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    projectiveBundleTestMap hY F hF a =
      @Scheme.Modules.projectiveBundleMap.{u} x.base x'.base a.base
        (projectiveBundleTestDual hY F hF x).obj
        (projectiveBundleTestDual hY F hF x').obj
        (projectiveBundleTestDual_quasiCoherent hY F hF x)
        (projectiveBundleTestDual_quasiCoherent hY F hF x')
        (projectiveBundleTestDualIso hY F hF a).hom
        (IsIso.epi_of_iso (projectiveBundleTestDualIso hY F hF a).hom) := by
  rfl

private theorem zariskiLiftedRingedToposMorphism_id_iso_nonempty (X : Scheme.{u}) :
    Nonempty (Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) := by
  let J : GrothendieckTopology (AsSmall.{u + 1} X.Opens) :=
    (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology X)
  letI : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let U := (CategoryTheory.Sheaf.sheafCommRingEquivCommRingObj J).functor ⋙
    CommRingObjCat.forget (Sheaf J (Type (u + 1)))
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  -- section formula for the transpose of the lifted identity morphism
  have hTsec : ∀ (V : (AsSmall.{u + 1} X.Opens)ᵒᵖ)
      (s : (U.obj R).obj.obj V),
      ((zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.adj.homEquiv
        (U.obj R) (U.obj R)
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).hom.app R ≫
          U.map (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).structureMap)).hom.app V s =
        ULift.up (((𝟙 X : X ⟶ X).toLRSHom.c.app
          (Opposite.op (AsSmall.down.obj V.unop))).hom s.down) := by
    intro V s
    have hagree := (Sheaf.RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric R R).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).structureMap
    have hDinv : (Sheaf.RingedToposMorphism.underlyingDirectImageIdentification
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).inv.app R = 𝟙 _ := rfl
    have hagree' : U.map
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).homEquiv R R
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).structureMap) ≫
        (Sheaf.RingedToposMorphism.underlyingDirectImageIdentification
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).inv.app R =
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.adj.homEquiv
        (U.obj R) (U.obj R)
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).hom.app R ≫
          U.map (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).structureMap) := hagree
    have hT : (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.adj.homEquiv
        (U.obj R) (U.obj R)
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).hom.app R ≫
          U.map (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).structureMap) =
      U.map
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).homEquiv R R
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).structureMap) := by
      rw [← hagree', hDinv]
      exact Category.comp_id _
    rw [hT]
    exact zariskiLiftedModuleDirectImageRingMap_app (𝟙 X) V s
  -- composite for the identity ringed morphism is the identity, via agreement
  have hagree2 := (Sheaf.RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement
    (GeometricMorphism.id J) R R).1 (Sheaf.RingedToposMorphism.id R).structureMap
  have hDinv2 : (Sheaf.RingedToposMorphism.underlyingDirectImageIdentification
      (GeometricMorphism.id J)).inv.app R = 𝟙 _ := rfl
  rw [hDinv2] at hagree2
  -- alpha and t
  let α : (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.L ≅
      (Sheaf.RingedToposMorphism.id R).geometric.L :=
    Functor.sheafPullbackId (Type (u + 1)) J
  let t := Sheaf.RingedToposMorphism.geometricIsoFromInverseImage α
  have htα : t.alpha = α := rfl
  have hα : (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.adj.homEquiv
      (U.obj R) (U.obj R) (α.hom.app (U.obj R)) = 𝟙 _ := by
    have h := unit_conjugateEquiv (CategoryTheory.Adjunction.id (C := Sheaf J (Type (u + 1))))
      ((Functor.id _).sheafAdjunctionContinuous (Type (u + 1)) J J) α.hom (U.obj R)
    have hαeq : α = Functor.sheafPullbackId (Type (u + 1)) J := rfl
    rw [hαeq] at h
    simp only [CategoryTheory.Functor.conjugateEquiv_sheafPullbackId_hom] at h
    have hunitid : (CategoryTheory.Adjunction.id (C := Sheaf J (Type (u + 1)))).unit.app
          (U.obj R) ≫
        (Functor.sheafPushforwardContinuousId (Type (u + 1)) J).inv.app (U.obj R) = 𝟙 _ := by
      show (𝟙 _) ≫ (𝟙 _) = 𝟙 _
      exact CategoryTheory.Category.id_comp _
    show ((Functor.id _).sheafAdjunctionContinuous (Type (u + 1)) J J).unit.app (U.obj R) ≫
        ((Functor.id _).sheafPushforwardContinuous (Type (u + 1)) J J).map
          (α.hom.app (U.obj R)) = 𝟙 _
    rw [hαeq]
    exact h.symm.trans hunitid
  have hfaith : ∀ {A B : Sheaf J CommRingCat.{u + 1}} (u v : A ⟶ B),
      U.map u = U.map v → u = v := by
    intro A B u v huv
    ext W x
    exact ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom huv) W) x
  refine ⟨Sheaf.RingedToposMorphism.Iso.mk t ?_⟩
  apply hfaith
  rw [Functor.map_comp]
  haveI : Epi ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).hom.app R) :=
    IsIso.epi_of_iso _
  apply (cancel_epi ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).hom.app R)).mp
  rw [← CategoryTheory.Category.assoc, ringedTwoMorphism_underlying t, htα]
  apply ((zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.adj.homEquiv
    (U.obj R) (U.obj R)).injective
  ext V s
  have hid : (𝟙 X : X ⟶ X).toLRSHom.c.app (Opposite.op (AsSmall.down.obj V.unop)) = 𝟙 _ := rfl
  have hRHS : ∀ (W : (AsSmall.{u + 1} X.Opens)ᵒᵖ) (t : (U.obj R).obj.obj W),
      ((zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.adj.homEquiv
        (U.obj R) (U.obj R)
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric).hom.app R ≫
          U.map (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).structureMap)).hom.app W t =
        t := by
    intro W t
    rw [hTsec W t]
    have hidW : (𝟙 X : X ⟶ X).toLRSHom.c.app (Opposite.op (AsSmall.down.obj W.unop)) = 𝟙 _ := rfl
    rw [hidW]
    exact ULift.up_down t
  have hsec : ∀ (W : (AsSmall.{u + 1} X.Opens)ᵒᵖ) (t : (U.obj R).obj.obj W),
      (U.map ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        (GeometricMorphism.id J)).homEquiv R R
        (Sheaf.RingedToposMorphism.id R).structureMap)).hom.app W t = t := by
    intro W t
    have h3 := congrArg (fun φ => φ.hom.app W t) (Sheaf.ringedDirectImage_adjMap_laws.1 R)
    exact h3
  have hcompsec := fun (W : (AsSmall.{u + 1} X.Opens)ᵒᵖ) (t : (U.obj R).obj.obj W) =>
    (congrArg (fun φ => φ.hom.app W t) hagree2).symm.trans (hsec W t)
  have hαsec := congrArg (fun φ => φ.hom.app V s) hα
  exact ((hcompsec V _).trans hαsec).trans (hRHS V s).symm


private theorem zariskiLifted_id_beta_inv_apply {X : Scheme.{u}}
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (Y' : Sheaf ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology X)) (Type (u + 1)))
    (W : (AsSmall.{u + 1} X.Opens)ᵒᵖ) (x : Y'.obj.obj W) :
    (zZ.toGeometricIso.beta.inv.app Y').hom.app W x = x := by
  let J : GrothendieckTopology (AsSmall.{u + 1} X.Opens) :=
    (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology X)
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let F : AsSmall.{u + 1} X.Opens ⥤ AsSmall.{u + 1} X.Opens :=
    e.inverse ⋙ TopologicalSpace.Opens.map (𝟙 X : X ⟶ X).base ⋙ e.functor
  haveI : (TopologicalSpace.Opens.map (𝟙 X : X ⟶ X).base ⋙ e.functor).IsContinuous
      (Opens.grothendieckTopology X) J :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology X) J
  haveI : F.IsContinuous J J :=
    Functor.isContinuous_comp _ _ J (Opens.grothendieckTopology X) J
  haveI : J.Subcanonical := asSmallOpens_subcanonical X
  let W0 : AsSmall.{u + 1} X.Opens := F.obj W.unop
  let hx : Y'.obj.obj (op W0) := x
  let Yrep : Sheaf J (Type (u + 1)) :=
    ⟨uliftYoneda.{u + 1}.obj W0,
      (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mpr
        (Presieve.isSheaf_comp_uliftFunctor _
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
            (yoneda.obj W0)))⟩
  let η : Yrep ⟶ Y' := ObjectProperty.homMk (CategoryTheory.uliftYonedaEquiv.{u + 1}.symm hx)
  have hη : η.hom.app (op W0) (ULift.up (𝟙 W0)) = hx := by
    have h := (CategoryTheory.uliftYonedaEquiv.{u + 1}).apply_symm_apply hx
    rw [CategoryTheory.uliftYonedaEquiv_apply] at h
    exact h
  let idsec : ((Sheaf.RingedToposMorphism.id R).geometric.R.obj Yrep).obj.obj W :=
    ULift.up (𝟙 W0)
  have hIdη : (((Sheaf.RingedToposMorphism.id R).geometric.R.map η).hom.app W idsec) = x := hη
  have hZη : (((zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.R.map η).hom.app W
      idsec) = x := by
    show ((F.sheafPushforwardContinuous (Type (u + 1)) J J).map η).hom.app W idsec = x
    rw [Functor.sheafPushforwardContinuous_map_hom_app]
    exact hη
  have hmid : ((zZ.toGeometricIso.beta.inv.app Yrep).hom.app W idsec) = idsec := by
    haveI : Subsingleton (W0 ⟶ W0) :=
      ⟨fun a b => by cases a; cases b; exact congrArg ULift.up (Subsingleton.elim _ _)⟩
    haveI : Subsingleton (((zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.R.obj
        Yrep).obj.obj W) :=
      inferInstanceAs (Subsingleton (ULift (W0 ⟶ W0)))
    haveI : Subsingleton (((Sheaf.RingedToposMorphism.id R).geometric.R.obj
        Yrep).obj.obj W) :=
      inferInstanceAs (Subsingleton (ULift (W0 ⟶ W0)))
    exact Subsingleton.elim _ _
  have happ := congrArg (fun φ => φ.hom.app W idsec) (zZ.toGeometricIso.beta.inv.naturality η)
  have happ' : (zZ.toGeometricIso.beta.inv.app Y').hom.app W
        (((Sheaf.RingedToposMorphism.id R).geometric.R.map η).hom.app W idsec) =
      (((zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)).geometric.R.map η).hom.app W
        ((zZ.toGeometricIso.beta.inv.app Yrep).hom.app W idsec)) := happ
  rw [hIdη, hmid, hZη] at happ'
  exact happ'

private theorem nativeZariskiLift_pushforward_id_choose_hom_app {X : Scheme.{u}}
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (P : X.Modules) :
    (nativeZariskiModuleLift_pushforward (𝟙 X)).choose.hom.app P =
      (nativeZariskiModuleLift X).map ((Scheme.Modules.pushforwardId X).hom.app P) ≫
        ((Sheaf.moduleDirectImageIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).symm ≪≫
          Sheaf.moduleDirectImageTwoIso zZ).hom.app
          ((nativeZariskiModuleLift X).obj P) := by
  refine Stacks.PresheafOfModules.sheafification_hom_ext ?_
  ext W s
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply]
  show ((nativeZariskiModuleLift_pushforward (𝟙 X)).choose.hom.app P).val.app W
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app _).app W s) =
    ((nativeZariskiModuleLift X).map ((Scheme.Modules.pushforwardId X).hom.app P) ≫
      ((Sheaf.moduleDirectImageIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).symm ≪≫
        Sheaf.moduleDirectImageTwoIso zZ).hom.app
        ((nativeZariskiModuleLift X).obj P)).val.app W
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app _).app W s)
  have hspec := (nativeZariskiModuleLift_pushforward (𝟙 X)).choose_spec
  dsimp only at hspec
  have hα : ((nativeZariskiPresheafLift_pushforward (𝟙 X)).choose.hom.app P).app W s = s :=
    eq_of_heq ((nativeZariskiPresheafLift_pushforward (𝟙 X)).choose_spec P W s)
  have hL : ((nativeZariskiModuleLift_pushforward (𝟙 X)).choose.hom.app P).val.app W
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app _).app W s) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app _).app W s) := by
    have h := eq_of_heq (hspec P W s)
    rw [hα] at h
    exact h
  rw [hL]
  have hpres : ((nativeZariskiPresheafLift X).map
        ((Scheme.Modules.pushforwardId X).hom.app P)).app W s = s := by
    show ULift.up (((Scheme.Modules.pushforwardId X).hom.app P).app
      (AsSmall.down.obj W.unop) s.down) = s
    rw [Scheme.Modules.pushforwardId_hom_app_app]
    exact ULift.up_down s
  have hmap : ((nativeZariskiModuleLift X).map
        ((Scheme.Modules.pushforwardId X).hom.app P)).val.app W
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app _).app W s) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
        ((nativeZariskiPresheafLift X).obj P)).app W s) := by
    have step1 : ((nativeZariskiModuleLift X).map
          ((Scheme.Modules.pushforwardId X).hom.app P)).val.app W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app _).app W s) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
        ((nativeZariskiPresheafLift X).obj P)).app W
        (((nativeZariskiPresheafLift X).map
          ((Scheme.Modules.pushforwardId X).hom.app P)).app W s)) := by
      have hnat := (PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.naturality
        ((nativeZariskiPresheafLift X).map ((Scheme.Modules.pushforwardId X).hom.app P))
      have happ := congrArg (fun φ => φ.app W s) hnat
      simp only [NatTrans.comp_app, PresheafOfModules.comp_app, ModuleCat.comp_apply,
        Functor.id_map, Functor.id_obj] at happ
      exact happ.symm
    rw [step1, hpres]
  have hDirId : ∀ {Y : SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
      (W : (AsSmall.{u + 1} X.Opens)ᵒᵖ) (t : Y.val.obj W),
      ((Sheaf.moduleDirectImageIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).inv.app
        Y).val.app W t = t :=
    fun W t => rfl
  have hDirTwo : ∀ {Y : SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
      (W : (AsSmall.{u + 1} X.Opens)ᵒᵖ) (t : Y.val.obj W),
      ((Sheaf.moduleDirectImageTwoIso zZ).hom.app Y).val.app W t = t := by
    intro Y W t
    show (zZ.toGeometricIso.beta.inv.app
      ((SheafOfModules.toSheaf
          (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) ⋙
        CategoryTheory.sheafCompose _
          (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj Y)).hom.app W t = t
    exact zariskiLifted_id_beta_inv_apply zZ
      ((SheafOfModules.toSheaf
          (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) ⋙
        CategoryTheory.sheafCompose _
          (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj Y) W t
  have hC : ((Sheaf.moduleDirectImageTwoIso zZ).hom.app
            ((nativeZariskiModuleLift X).obj P)).val.app W
          (((Sheaf.moduleDirectImageIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).inv.app
            ((nativeZariskiModuleLift X).obj P)).val.app W
            (((nativeZariskiModuleLift X).map ((Scheme.Modules.pushforwardId X).hom.app P)).val.app W
              (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app _).app W s))) =
          (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app _).app W s) := by
    rw [hmap]
    exact (congrArg (fun t => ((Sheaf.moduleDirectImageTwoIso zZ).hom.app
        ((nativeZariskiModuleLift X).obj P)).val.app W t) (hDirId W _)).trans (hDirTwo W _)
  exact hC.symm

private theorem nativeZariskiLift_pullback_homEquiv_id {X : Scheme.{u}} (M : X.Modules) :
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))).homEquiv _ _
      ((nativeZariskiLift_pullback (𝟙 X)).app M) =
    (nativeZariskiModuleLift X).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M) ≫
      (nativeZariskiModuleLift_pushforward (𝟙 X)).choose.hom.app
        ((Scheme.Modules.pullback (𝟙 X)).obj M) := by
  have hmate := nativeZariskiLift_pullback_mateEquiv (𝟙 X)
  have hunit := unit_mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)))
    (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback (𝟙 X))) M
  rw [hmate] at hunit
  rw [Adjunction.homEquiv_unit]
  exact hunit.symm

private theorem scheme_pullback_unit_id_comp_id {X : Scheme.{u}} (M : X.Modules) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫
      (Scheme.Modules.pushforwardId X).hom.app ((Scheme.Modules.pullback (𝟙 X)).obj M)) ≫
      (Scheme.Modules.pullbackId X).hom.app M = 𝟙 M := by
  have hconj := unit_conjugateEquiv (CategoryTheory.Adjunction.id (C := X.Modules))
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Scheme.Modules.pullbackId X).hom M
  have hconj' : CategoryTheory.conjugateEquiv (CategoryTheory.Adjunction.id (C := X.Modules))
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
      (Scheme.Modules.pullbackId X).hom = (Scheme.Modules.pushforwardId X).inv :=
    Scheme.Modules.conjugateEquiv_pullbackId_hom X
  rw [hconj'] at hconj
  have h2 : (Scheme.Modules.pushforwardId X).inv.app M =
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫
        (Scheme.Modules.pushforward (𝟙 X)).map ((Scheme.Modules.pullbackId X).hom.app M) := by
    simpa using hconj
  have hnat := (Scheme.Modules.pushforwardId X).hom.naturality
    ((Scheme.Modules.pullbackId X).hom.app M)
  simp only [Functor.id_map] at hnat
  calc ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫
        (Scheme.Modules.pushforwardId X).hom.app ((Scheme.Modules.pullback (𝟙 X)).obj M)) ≫
        (Scheme.Modules.pullbackId X).hom.app M
      = (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫
          ((Scheme.Modules.pushforward (𝟙 X)).map
            ((Scheme.Modules.pullbackId X).hom.app M) ≫
            (Scheme.Modules.pushforwardId X).hom.app M) := by
        simp only [CategoryTheory.Category.assoc, ← hnat, Functor.id_obj]
    _ = (Scheme.Modules.pushforwardId X).inv.app M ≫
          (Scheme.Modules.pushforwardId X).hom.app M := by
        rw [h2, CategoryTheory.Category.assoc]
    _ = 𝟙 M := Iso.inv_hom_id_app _ M

private theorem modulePullbackTwoIso_unit_id {X : Scheme.{u}}
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (M : X.Modules) :
    (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))).unit.app
        ((nativeZariskiModuleLift X).obj M) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))).map
        ((Sheaf.modulePullbackTwoIso zZ).hom.app ((nativeZariskiModuleLift X).obj M)) =
    (Sheaf.modulePullbackDirectImageAdjunction _ _
        (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)).unit.app
        ((nativeZariskiModuleLift X).obj M) ≫
      (Sheaf.moduleDirectImageTwoIso zZ).hom.app
        ((Sheaf.modulePullback _ _ (Sheaf.RingedToposMorphism.id
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)).obj
          ((nativeZariskiModuleLift X).obj M)) := by
  have h := unit_conjugateEquiv
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)))
    (Sheaf.modulePullbackTwoIso zZ).hom ((nativeZariskiModuleLift X).obj M)
  have hconj : CategoryTheory.conjugateEquiv
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X)))
      (Sheaf.modulePullbackTwoIso zZ).hom =
      (Sheaf.moduleDirectImageTwoIso zZ).hom := by
    have hh := congrArg Iso.hom (Equiv.apply_symm_apply
      (CategoryTheory.conjugateIsoEquiv
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))))
      (Sheaf.moduleDirectImageTwoIso zZ))
    simpa [Sheaf.modulePullbackTwoIso_def] using hh
  rw [hconj] at h
  exact h.symm

private theorem modulePullbackIdIso_unit_id {X : Scheme.{u}} (M : X.Modules) :
    (Sheaf.modulePullbackDirectImageAdjunction _ _
        (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)).unit.app
        ((nativeZariskiModuleLift X).obj M) ≫
      (Sheaf.moduleDirectImage
        (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)).map
        ((Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom.app
          ((nativeZariskiModuleLift X).obj M)) =
    (Sheaf.moduleDirectImageIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).inv.app
      ((nativeZariskiModuleLift X).obj M) := by
  have h := unit_conjugateEquiv (CategoryTheory.Adjunction.id (C := SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)))
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom
    ((nativeZariskiModuleLift X).obj M)
  have hconj : CategoryTheory.conjugateEquiv (CategoryTheory.Adjunction.id (C := SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)))
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
      (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom =
      (Sheaf.moduleDirectImageIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).inv := by
    simp only [Sheaf.modulePullbackIdIso_def,
      CategoryTheory.Adjunction.conjugateEquiv_leftAdjointIdIso_hom]
  rw [hconj] at h
  simpa using h.symm

private theorem nativeZariskiLift_pullback_id_rhs_transpose {X : Scheme.{u}}
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (M : X.Modules) :
    (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))).homEquiv _
        ((nativeZariskiModuleLift X).obj ((𝟭 X.Modules).obj M))
        ((Sheaf.modulePullbackTwoIso zZ).hom.app ((nativeZariskiModuleLift X).obj M) ≫
          (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom.app
            ((nativeZariskiModuleLift X).obj M)) =
      ((Sheaf.moduleDirectImageIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).symm ≪≫
        Sheaf.moduleDirectImageTwoIso zZ).hom.app
        ((nativeZariskiModuleLift X).obj M) := by
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    modulePullbackTwoIso_unit_id zZ M,
    CategoryTheory.Category.assoc,
    ← (Sheaf.moduleDirectImageTwoIso zZ).hom.naturality
      ((Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom.app
        ((nativeZariskiModuleLift X).obj M)),
    ← CategoryTheory.Category.assoc, modulePullbackIdIso_unit_id M]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, CategoryTheory.Category.assoc,
    Functor.id_obj]

private theorem nativeZariskiLift_pullback_id {X : Scheme.{u}}
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (M : X.Modules) :
    (nativeZariskiLift_pullback (𝟙 X)).app M ≫
        (nativeZariskiModuleLift X).map ((Scheme.Modules.pullbackId X).hom.app M) =
      (Sheaf.modulePullbackTwoIso.{u + 1} zZ).hom.app
          ((nativeZariskiModuleLift X).obj M) ≫
        (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom.app
          ((nativeZariskiModuleLift X).obj M) := by
  have hnatDirComp : ((Sheaf.moduleDirectImageIdIso
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).symm ≪≫
        Sheaf.moduleDirectImageTwoIso zZ).hom.app
        ((nativeZariskiModuleLift X).obj ((Scheme.Modules.pullback (𝟙 X)).obj M)) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))).map
        ((nativeZariskiModuleLift X).map ((Scheme.Modules.pullbackId X).hom.app M)) =
      (nativeZariskiModuleLift X).map ((Scheme.Modules.pullbackId X).hom.app M) ≫
        ((Sheaf.moduleDirectImageIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).symm ≪≫
          Sheaf.moduleDirectImageTwoIso zZ).hom.app
          ((nativeZariskiModuleLift X).obj M) := by
    have h := (((Sheaf.moduleDirectImageIdIso
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).symm ≪≫
      Sheaf.moduleDirectImageTwoIso zZ).hom).naturality
      ((nativeZariskiModuleLift X).map ((Scheme.Modules.pullbackId X).hom.app M))
    simpa using h.symm
  apply ((Sheaf.modulePullbackDirectImageAdjunction _ _
    (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))).homEquiv _ _).injective
  rw [nativeZariskiLift_pullback_id_rhs_transpose zZ M, Adjunction.homEquiv_naturality_right, nativeZariskiLift_pullback_homEquiv_id,
    nativeZariskiLift_pushforward_id_choose_hom_app zZ]
  simp only [CategoryTheory.Category.assoc]
  rw [hnatDirComp, ← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, scheme_pullback_unit_id_comp_id]
  simp

/-- The canonical invertible ring-compatible 2-cell from the induced étale ringed-topos
morphism of the scheme-stack map of the identity of `X` to the identity ringed-topos morphism
on the small étale site of `X`: transport of the étale identity comparison along the equality
of the scheme-stack map of the identity with the identity 1-cell. -/
private def inducedEtaleIdIso (X : Scheme.{u}) :
    Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
        (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))
      (Sheaf.RingedToposMorphism.id
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) :=
  Sheaf.RingedToposMorphism.Iso.trans
    (etaleRingedToposTwoCellIso (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X)
      (eqToIso (show schemeStackMap (𝟙 X) =
          Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor from
        strongTrans_eq_of_pt (P := yoneda.obj X) (fun _ _ => by
          rw [HodgeAtoms.schemeStackMap_def, yoneda.map_id]; rfl))))
    (etaleRingedToposIdentityIso (schemeStack X) (schemeStack_isDeligneMumford X))

/-- The composite comparison for the identity Zariski–étale square at a module `E'` on the
small étale site: the étale-to-Zariski pullback of the module-pullback comparisons of `zZ`
and of the identity, then the inverse identity comparison and the inverse module-pullback
comparison of `inducedEtaleIdIso`, then the pullback along the induced étale identity of
the counit. -/
private def pullbackSquareIdComp {X : Scheme.{u}}
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (E' : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) :
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
        ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))).obj
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ⟶
      (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
          (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))).obj E' :=
  (Sheaf.modulePullback.{u + 1} _ _
      (etaleZariskiRingedToposMorphism X)).map
      ((Sheaf.modulePullbackTwoIso.{u + 1} zZ).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
      (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫
    (Sheaf.modulePullbackIdIso
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)).inv.app
      ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫
    (Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso X)).inv.app
      ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫
    (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
        (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))).map
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X)).counit.app E')

/-- The Zariski base-change mate for the identity scheme morphism at a module `E'` on the
small étale site is the transpose, under the étale-to-Zariski adjunction, of
`pullbackSquareIdComp` at `E'`. -/
private theorem projectiveBundleZariskiBaseChange_id_transpose {X : Scheme.{u}}
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
        (etaleZariskiRingedToposMorphism X))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism X)
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
          (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))))
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (E' : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) :
    (projectiveBundleZariskiBaseChange (𝟙 X) sq).app E' =
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X)).homEquiv
        ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))).obj
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E'))
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
            (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))).obj E')
        (pullbackSquareIdComp zZ E') := by
  obtain ⟨c1, -, hc1⟩ := (Sheaf.modulePullback_coherence.2.2.2.2
    (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
    (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
    (etaleZariskiRingedToposMorphism X) (etaleZariskiRingedToposMorphism X)).1 zZ
  obtain ⟨c2, -, hc2⟩ := (Sheaf.modulePullback_coherence.2.2.2.2
    (etaleZariskiRingedToposMorphism X) (etaleZariskiRingedToposMorphism X)
    (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
      (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))
    (Sheaf.RingedToposMorphism.id
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor))).2 (inducedEtaleIdIso X)
  haveI : Subsingleton (Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
        (etaleZariskiRingedToposMorphism X))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism X)
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
          (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X)))) :=
    zariskiEtaleSquare_subsingleton (𝟙 X)
  set sqc : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
        (etaleZariskiRingedToposMorphism X))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism X)
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
          (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))) :=
    (c1.trans (Sheaf.RingedToposMorphism.leftUnitor
      (etaleZariskiRingedToposMorphism X))).trans
      ((ringedToposIsoSymm (Sheaf.RingedToposMorphism.rightUnitor
        (etaleZariskiRingedToposMorphism X))).trans (ringedToposIsoSymm c2)) with hsqc
  have hsq : sq = sqc := Subsingleton.elim _ _
  rw [hsq, projectiveBundleZariskiBaseChange_eq_mate, Adjunction.homEquiv_unit]
  refine (Adjunction.eq_unit_comp_map_iff
    (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism X))
    (pullbackSquareIdComp zZ E') _).mpr ?_
  rw [mateEquiv_counit]
  have hc1app := congrArg (fun i => i.hom.app
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) hc1
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app] at hc1app
  have hc2inv := congrArg (fun i => i.inv.app
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) hc2
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app] at hc2inv
  have hunitL := congrArg (fun i => i.hom.app
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E'))
    (Sheaf.modulePullback_coherence.2.2.2.1 (etaleZariskiRingedToposMorphism X)).1
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app, CategoryTheory.Category.comp_id]
    at hunitL
  have hunitRinv := congrArg (fun i => i.inv.app
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E'))
    (Sheaf.modulePullback_coherence.2.2.2.1 (etaleZariskiRingedToposMorphism X)).2
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, CategoryTheory.Category.id_comp]
    at hunitRinv
  have step1 : (Sheaf.modulePullbackCompIso.{u + 1}
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
        (etaleZariskiRingedToposMorphism X)).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
      (Sheaf.modulePullbackTwoIso c1).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') =
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).map
        ((Sheaf.modulePullbackTwoIso zZ).hom.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫
      (Sheaf.modulePullbackCompIso.{u + 1}
        (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        (etaleZariskiRingedToposMorphism X)).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') := by
    apply (cancel_epi ((Sheaf.modulePullbackCompIso.{u + 1}
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
      (etaleZariskiRingedToposMorphism X)).hom.app
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E'))).mp
    simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id_app_assoc, CategoryTheory.Category.id_comp]
    rw [← CategoryTheory.Category.assoc, ← hc1app, CategoryTheory.Category.assoc,
      Iso.hom_inv_id_app, CategoryTheory.Category.comp_id]
  have step2 : (Sheaf.modulePullbackCompIso.{u + 1}
        (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        (etaleZariskiRingedToposMorphism X)).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
      (Sheaf.modulePullbackTwoIso (Sheaf.RingedToposMorphism.leftUnitor
        (etaleZariskiRingedToposMorphism X))).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') =
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).map
      ((Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) := by
    apply (cancel_epi ((Sheaf.modulePullbackCompIso.{u + 1}
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      (etaleZariskiRingedToposMorphism X)).hom.app
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E'))).mp
    simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id_app_assoc, CategoryTheory.Category.id_comp]
    rw [← hunitL]
    exact CategoryTheory.Category.comp_id
      ((Sheaf.modulePullbackCompIso.{u + 1}
          (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
          (etaleZariskiRingedToposMorphism X)).hom.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
        (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).map
          ((Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom.app
            ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')))
  have step3 : (Sheaf.modulePullbackTwoIso (Sheaf.RingedToposMorphism.rightUnitor
        (etaleZariskiRingedToposMorphism X))).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
      (Sheaf.modulePullbackTwoIso c2).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
      (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism X)
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
          (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') =
    (Sheaf.modulePullbackIdIso
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)).inv.app
      ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫
      (Sheaf.modulePullbackTwoIso (inducedEtaleIdIso X)).inv.app
        ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) := by
    rw [← hunitRinv]
    simp only [← CategoryTheory.Category.assoc]
    rw [CategoryTheory.Category.assoc
      ((Sheaf.modulePullbackIdIso
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor)).inv.app
        ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')))
      ((Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism X)
        (Sheaf.RingedToposMorphism.id
          (structureSheafCommRing (schemeStack X).toSchPseudofunctor))).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E'))
      ((Sheaf.modulePullbackTwoIso c2).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')), hc2inv]
    simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
      CategoryTheory.Category.comp_id]
  have step1g : ∀ {Q : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}
      (w : (Sheaf.modulePullback.{u + 1} _ _
          (Sheaf.RingedToposMorphism.comp
            (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
            (etaleZariskiRingedToposMorphism X))).obj
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ⟶ Q),
      (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 X))
          (etaleZariskiRingedToposMorphism X)).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
        (Sheaf.modulePullbackTwoIso c1).hom.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫ w =
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).map
          ((Sheaf.modulePullbackTwoIso zZ).hom.app
            ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫
        (Sheaf.modulePullbackCompIso.{u + 1}
          (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
          (etaleZariskiRingedToposMorphism X)).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫ w := by
    intro Q w
    rw [← CategoryTheory.Category.assoc _
      ((Sheaf.modulePullbackTwoIso c1).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) w, step1,
      CategoryTheory.Category.assoc]
  have step2g : ∀ {Q : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}
      (w : (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ⟶ Q),
      (Sheaf.modulePullbackCompIso.{u + 1}
          (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
          (etaleZariskiRingedToposMorphism X)).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
        (Sheaf.modulePullbackTwoIso (Sheaf.RingedToposMorphism.leftUnitor
          (etaleZariskiRingedToposMorphism X))).hom.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫ w =
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).map
          ((Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).hom.app
            ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫ w := by
    intro Q w
    rw [← CategoryTheory.Category.assoc _
      ((Sheaf.modulePullbackTwoIso (Sheaf.RingedToposMorphism.leftUnitor
        (etaleZariskiRingedToposMorphism X))).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) w, step2]
  have step3g : ∀ {Q : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}
      (w : (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X) ⋙
          Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
              (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))).obj
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ⟶ Q),
      (Sheaf.modulePullbackTwoIso (Sheaf.RingedToposMorphism.rightUnitor
          (etaleZariskiRingedToposMorphism X))).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
        (Sheaf.modulePullbackTwoIso c2).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
        (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism X)
          (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
            (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))).hom.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫ w =
      (Sheaf.modulePullbackIdIso
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor)).inv.app
        ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫
        (Sheaf.modulePullbackTwoIso (inducedEtaleIdIso X)).inv.app
          ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism X)).obj
            ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) ≫ w := by
    intro Q w
    rw [← CategoryTheory.Category.assoc
      ((Sheaf.modulePullbackTwoIso c2).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E'))
      ((Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism X)
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
          (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) w,
      ← CategoryTheory.Category.assoc
      ((Sheaf.modulePullbackTwoIso (Sheaf.RingedToposMorphism.rightUnitor
          (etaleZariskiRingedToposMorphism X))).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E'))
      ((Sheaf.modulePullbackTwoIso c2).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E') ≫
        (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism X)
          (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X))
            (schemeStack_isDeligneMumford X) (schemeStack_isDeligneMumford X))).hom.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj E')) w,
      step3, CategoryTheory.Category.assoc]
  rw [hsqc, HodgeAtoms.SchemeEtaleZariski.schemeCurveIndexPullbackSquare_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Sheaf.modulePullbackTwoIso_trans_app, Sheaf.modulePullbackTwoIso_ringedToposIsoSymm,
    CategoryTheory.Category.assoc, pullbackSquareIdComp, step1g, step2g, step3g,
    ← Functor.map_comp]
  conv_lhs => rw [← CategoryTheory.Category.assoc, ← Functor.map_comp]

/-- The ordinary étale pullback comparison along the identity test arrow is the identity
comparison on the étale site followed by the inverse module-pullback comparison of
`inducedEtaleIdIso`, at the test étale pullback. -/
private theorem projectiveBundleEtaleBaseChange_id_hom_universe
    (x : Y.toSchPseudofunctor.CoGrothendieck) :
    (projectiveBundleEtaleBaseChange hY F (𝟙 x)).hom =
      (Sheaf.modulePullbackIdIso
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)).inv.app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) := by
  let p : (schemeStack x.base).toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
    projectiveBundlePoint x
  let hX := schemeStack_isDeligneMumford x.base
  let A := inducedEtaleRingedToposMorphism p hY hX
  have hg_id : schemeStackMap (𝟙 x.base) =
      Pseudofunctor.StrongTrans.id (schemeStack x.base).toSchPseudofunctor :=
    strongTrans_eq_of_pt (P := yoneda.obj x.base) (fun _ _ => by
      rw [HodgeAtoms.schemeStackMap_def, yoneda.map_id]; rfl)
  have hfun_app := congrArg (fun i => i.hom.app
    ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F))
    (projectiveBundleEtaleBaseChange_id_functor_iso hY x.base p (schemeStackMap (𝟙 x.base))
      hg_id (projectiveBundlePointIso (𝟙 x)) (projectiveBundlePointIso_id_eq x hg_id))
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, CategoryTheory.Category.id_comp]
    at hfun_app
  have hinduced_eq : (etaleRingedToposTwoCellIso hX hX (eqToIso hg_id)).trans
      (etaleRingedToposIdentityIso (schemeStack x.base) hX) =
      inducedEtaleIdIso x.base := rfl
  rw [hinduced_eq] at hfun_app
  have hmid : (Sheaf.modulePullbackIdIso
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)).inv.app
        ((Sheaf.modulePullback.{u + 1} _ _ A).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.app
        ((Sheaf.modulePullback.{u + 1} _ _ A).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)) ≫
      (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 x.base)) hX hX)).map
        (projectiveBundleTestEtalePullbackIso hY F p).inv =
      (projectiveBundleTestEtalePullbackIso hY F p).inv ≫
      (Sheaf.modulePullbackIdIso
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)).inv.app
        (projectiveBundleTestEtalePullback hY F p) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.app
        (projectiveBundleTestEtalePullback hY F p) := by
    have hnat1 := (Sheaf.modulePullbackIdIso
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)).inv.naturality
      (projectiveBundleTestEtalePullbackIso hY F p).inv
    have hnat2 := (Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.naturality
      (projectiveBundleTestEtalePullbackIso hY F p).inv
    simp only [Functor.id_map] at hnat1
    rw [← hnat2, ← CategoryTheory.Category.assoc _ _
      ((Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.app _),
      ← hnat1, CategoryTheory.Category.assoc]
  rw [projectiveBundleEtaleBaseChange_def hY F (𝟙 x)]
  simp only [Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom, Iso.symm_hom,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_base, CategoryTheory.Category.assoc]
  rw [← CategoryTheory.Category.assoc _
    ((Sheaf.modulePullbackCompIso A _).hom.app _) _, hfun_app,
    CategoryTheory.Category.assoc, hmid, ← CategoryTheory.Category.assoc,
    ← CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.id_comp]

set_option synthInstance.maxSize 512 in
private theorem projectiveBundleZariskiBaseChange_id_transpose_testModule_aux
    (x : Y.toSchPseudofunctor.CoGrothendieck)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))
        (etaleZariskiRingedToposMorphism x.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 x.base))
          (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x.base))))
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1)) :
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism x.base)).map
        ((projectiveBundleZariskiBaseChange (𝟙 x.base) sq).app (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x))) ≫
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism x.base)).map
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
          (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv) ≫
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism x.base)).counit.app (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) =
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism x.base)).map
        ((Sheaf.modulePullbackTwoIso.{u + 1} zZ).hom.app ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).obj (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x))) ≫
        (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).obj (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))) ≫
      (Sheaf.modulePullbackIdIso
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)).inv.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base) ⋙
          (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism x.base))).obj (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x))) ≫
      (Sheaf.modulePullback.{u + 1} _ _
        (Sheaf.RingedToposMorphism.id
          (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor))).map
        ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism x.base)).counit.app (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x))) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.app (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) ≫
      (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv := by
  have hnatCounit := (Sheaf.modulePullbackDirectImageAdjunction _ _
    (etaleZariskiRingedToposMorphism x.base)).counit.naturality
    (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv
  have hsq0 := projectiveBundleZariskiBaseChange_id_transpose sq zZ
    (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x))
  have hε := projectiveBundleEtaleBaseChange_id_hom_universe hY F x
  simp only [Functor.comp_map, Functor.id_map] at hnatCounit
  rw [hnatCounit, ← CategoryTheory.Category.assoc, hsq0]
  have hcomp := ((Sheaf.modulePullbackDirectImageAdjunction _ _
    (etaleZariskiRingedToposMorphism x.base)).homEquiv _ _).symm_apply_apply
    (pullbackSquareIdComp zZ (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))
  rw [Adjunction.homEquiv_symm_apply] at hcomp
  refine Eq.trans (congrArg (· ≫ (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv) hcomp) ?_
  simp only [pullbackSquareIdComp, Iso.trans_hom, NatTrans.comp_app,
    CategoryTheory.Category.assoc, ← Functor.comp_obj]
  simp only [← (Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.naturality_assoc
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism x.base)).counit.app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))
      (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv, Functor.id_obj]

set_option synthInstance.maxSize 512 in
private theorem projectiveBundleZariskiBaseChange_id_transpose_testModule
    (x : Y.toSchPseudofunctor.CoGrothendieck)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))
        (etaleZariskiRingedToposMorphism x.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 x.base))
          (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x.base))))
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1)) :
    (projectiveBundleZariskiBaseChange (𝟙 x.base) sq).app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
        (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv =
    ((Sheaf.modulePullbackTwoIso.{u + 1} zZ ≪≫
      Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom.app
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).obj
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))) := by
  apply ((Sheaf.modulePullbackDirectImageAdjunction _ _
    (etaleZariskiRingedToposMorphism x.base)).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_symm_apply, Functor.map_comp, Iso.trans_hom,
    NatTrans.comp_app, CategoryTheory.Category.assoc]
  refine Eq.trans (projectiveBundleZariskiBaseChange_id_transpose_testModule_aux hY F x sq zZ) ?_
  have h2 := (Sheaf.modulePullbackIdIso
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)).inv.naturality_assoc
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism x.base)).counit.app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))
      (((Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x))) ≫
        (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv)
  refine Eq.trans (congrArg (fun t => (Sheaf.modulePullback.{u + 1} _ _
      (etaleZariskiRingedToposMorphism x.base)).map
      ((Sheaf.modulePullbackTwoIso.{u + 1} zZ).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).obj
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x))) ≫
      (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).obj
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))) ≫ t) h2.symm) ?_
  simp only [Functor.id_map, Functor.id_obj]
  rw [← CategoryTheory.Category.assoc
      ((Sheaf.modulePullbackIdIso
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)).inv.app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))
      ((Sheaf.modulePullbackTwoIso.{u + 1} (inducedEtaleIdIso x.base)).inv.app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))
      (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv,
    ← projectiveBundleEtaleBaseChange_id_hom_universe hY F x, Iso.hom_inv_id]
  have hcompid : ∀ {P Q R : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor))}
      (f : P ⟶ Q) (g : Q ⟶ R), f ≫ g ≫ 𝟙 R = f ≫ g :=
    fun f g => by rw [CategoryTheory.Category.comp_id]
  simp only [Functor.id_obj, hcompid, Functor.map_comp, CategoryTheory.Category.assoc]

private theorem projectiveBundleZariskiBaseChange_id_testModule
    (x : Y.toSchPseudofunctor.CoGrothendieck)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))
        (etaleZariskiRingedToposMorphism x.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 x.base))
          (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x.base))))
    (zZ : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))
      (Sheaf.RingedToposMorphism.id (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1)) :
    (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))).map
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x)).hom ≫
      (projectiveBundleZariskiBaseChange (𝟙 x.base) sq).app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
        (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv ≫
      (projectiveBundleTestModule_liftIso hY F hF
        (projectiveBundlePoint x)).inv =
    (Sheaf.modulePullbackTwoIso.{u + 1} zZ).hom.app
        ((nativeZariskiModuleLift x.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj) ≫
      (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom.app
        ((nativeZariskiModuleLift x.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj) := by
  have hstar := projectiveBundleZariskiBaseChange_id_transpose_testModule hY F x sq zZ
  have hnatη := ((Sheaf.modulePullbackTwoIso.{u + 1} zZ ≪≫
    Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom).naturality
    (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x)).hom
  simp only [Functor.id_map] at hnatη
  calc
    (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))).map
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x)).hom ≫
      (projectiveBundleZariskiBaseChange (𝟙 x.base) sq).app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
        (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv ≫
      (projectiveBundleTestModule_liftIso hY F hF
        (projectiveBundlePoint x)).inv =
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (𝟙 x.base))).map
          (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x)).hom ≫
        ((Sheaf.modulePullbackTwoIso.{u + 1} zZ ≪≫
          Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).obj
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))) ≫
        (projectiveBundleTestModule_liftIso hY F hF
          (projectiveBundlePoint x)).inv := by
      rw [← CategoryTheory.Category.assoc
        ((projectiveBundleZariskiBaseChange (𝟙 x.base) sq).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)))
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
          (projectiveBundleEtaleBaseChange hY F (𝟙 x)).inv)
        (projectiveBundleTestModule_liftIso hY F hF
          (projectiveBundlePoint x)).inv, hstar]
    _ =
        ((Sheaf.modulePullbackTwoIso.{u + 1} zZ ≪≫
          Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom.app
          ((nativeZariskiModuleLift x.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj)) ≫
        (projectiveBundleTestModule_liftIso hY F hF
          (projectiveBundlePoint x)).hom ≫
        (projectiveBundleTestModule_liftIso hY F hF
          (projectiveBundlePoint x)).inv := by
      rw [← CategoryTheory.Category.assoc, hnatη, CategoryTheory.Category.assoc]
    _ =
        ((Sheaf.modulePullbackTwoIso.{u + 1} zZ ≪≫
          Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom.app
          ((nativeZariskiModuleLift x.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj)) := by
      rw [Iso.hom_inv_id, CategoryTheory.Category.comp_id]
    _ =
        (Sheaf.modulePullbackTwoIso.{u + 1} zZ).hom.app
          ((nativeZariskiModuleLift x.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj) ≫
        (Sheaf.modulePullbackIdIso (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).hom.app
          ((nativeZariskiModuleLift x.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj) := by
      simp only [Iso.trans_hom, NatTrans.comp_app]

@[blueprint "HodgeAtoms.Stack.projectiveBundleNativeComparison_id"]
theorem projectiveBundleNativeComparison_id
    (x : Y.toSchPseudofunctor.CoGrothendieck) :
    (projectiveBundleNativeComparison hY F hF (𝟙 x)).hom =
      (Scheme.Modules.pullbackId x.base).hom.app
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj := by
  obtain ⟨zZ⟩ := zariskiLiftedRingedToposMorphism_id_iso_nonempty x.base
  obtain ⟨sq, -⟩ := schemeEtaleZariskiRingedSquare (𝟙 x.base)
  haveI : (nativeZariskiModuleLift x.base).Faithful :=
    (nativeZariskiModuleLift_full_and_faithful x.base).2
  apply (nativeZariskiModuleLift x.base).map_injective
  rw [projectiveBundleNativeComparison_map hY F hF (𝟙 x) sq,
    projectiveBundleLiftedComparison_eq hY F hF (𝟙 x) sq]
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_base,
    CategoryTheory.Category.assoc]
  have hmate := projectiveBundleZariskiBaseChange_id_testModule hY F hF x sq zZ
  have hnat := nativeZariskiLift_pullback_id zZ
    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj
  rw [hmate, ← hnat, ← CategoryTheory.Category.assoc]
  have hcancel : (asIso (nativeZariskiLift_pullback (𝟙 x.base))).inv.app
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj ≫
      (nativeZariskiLift_pullback (𝟙 x.base)).app
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj =
      𝟙 ((nativeZariskiModuleLift x.base).obj
        ((Scheme.Modules.pullback (𝟙 x.base)).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj)) := by
    have h := Iso.inv_hom_id_app (asIso (nativeZariskiLift_pullback (𝟙 x.base)))
      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj
    simpa using h
  rw [hcancel, CategoryTheory.Category.id_comp]

@[blueprint "projective_bundle_test_dual_iso_id"]
private theorem projectiveBundleTestDualIso_identity :
    ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
      (projectiveBundleTestDualIso hY F hF (𝟙 x)).hom =
        (Scheme.Modules.pullbackId x.base).hom.app
          (projectiveBundleTestDual hY F hF x).obj := by
  intro x
  have hd_hom : (ObjectProperty.isoMk _
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 x.base)
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x))) ≪≫
          projectiveBundleNativeComparison hY F hF (𝟙 x))).hom =
      (FiniteLocallyFreeSheaf.pullbackId x.base).hom.app
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)) := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, eqToIso.hom,
      FiniteLocallyFreeSheaf.pullbackId_app_hom_hom,
      projectiveBundleNativeComparison_id hY F hF x]
  have hd_iso : (ObjectProperty.isoMk _
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 x.base)
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x))) ≪≫
          projectiveBundleNativeComparison hY F hF (𝟙 x))) =
      (FiniteLocallyFreeSheaf.pullbackId x.base).app
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)) :=
    Iso.ext hd_hom
  have he : (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 x.base)
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)) ≪≫
      ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
        ((ObjectProperty.isoMk _
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 x.base)
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x))) ≪≫
            projectiveBundleNativeComparison hY F hF (𝟙 x))).op)).symm)).hom =
      (FiniteLocallyFreeSheaf.pullbackId x.base).hom.app
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).dual := by
    erw [Iso.trans_hom, hd_iso]
    simp only [Iso.symm_hom, Iso.op_inv, Functor.mapIso_inv, Iso.app_inv]
    exact FiniteLocallyFreeSheaf.pullbackDualIso_hom_id _
  have htIso : projectiveBundleTestDualIso hY F hF (𝟙 x) =
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 x.base)
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).dual)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 x.base)
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)) ≪≫
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
              ((ObjectProperty.isoMk _
                (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 x.base)
                    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x))) ≪≫
                  projectiveBundleNativeComparison hY F hF (𝟙 x))).op)).symm)) := rfl
  rw [htIso]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.inv, Functor.mapIso_hom, he]
  show eqToHom _ ≫ ((FiniteLocallyFreeSheaf.pullbackId x.base).hom.app
      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).dual).hom = _
  rw [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, ← CategoryTheory.Category.assoc, eqToHom_trans]
  exact CategoryTheory.Category.id_comp _

private theorem projectiveBundleMap_chart_universe
    {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (G : Y.Modules)
    [E.IsQuasicoherent] [G.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ G) [Epi φ]
    (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    ∃ m : Γ(E, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(G, (V : Y.Opens)),
      (∀ s, m s = (φ.app (V : Y.Opens))
        (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s)) ∧
      ∃ hs : Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range m) = ⊤,
        colimit.ι (projectiveBundleGluingData G).functor V ≫
            Scheme.Modules.projectiveBundleMap f E G φ =
          affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
              m hs ≫
            colimit.ι (projectiveBundleGluingData E).functor U := by
  have chartData : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      ∃ chartMap : Γ(E, (U : X.Opens)) →ₛₗ[
          (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
          Γ(G, (V : Y.Opens)),
        (∀ s, chartMap s =
          (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
              (U : X.Opens) s))) ∧
        Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range chartMap) = ⊤ := by
    intro U V hVU
    obtain ⟨m₁, hm₁, hs₁, -⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1.projectiveBundle_map_affine_refinements_agree
        f E G φ U U U.2 U.2 V V V.2 V.2 hVU hVU
        U U.2 le_rfl le_rfl V V.2 le_rfl le_rfl hVU
    exact ⟨m₁, hm₁, hs₁⟩
  let chartMap : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      Γ(E, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(G, (V : Y.Opens)) := fun U V hVU => Classical.choose (chartData U V hVU)
  have chartMap_spec : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) (s : Γ(E, (U : X.Opens))),
      chartMap U V hVU s =
        (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
          (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
            (U : X.Opens) s)) := by
    intro U V hVU s
    exact (Classical.choose_spec (chartData U V hVU)).1 s
  have chartMap_agrees_on_overlaps :
      ∀ (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
        (V₁ V₂ : Y.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
        (hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ f ⁻¹ᵁ U₂),
        ∃ hspan₁ : Submodule.span (Γ(Y, V₁))
            (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤,
        ∃ hspan₂ : Submodule.span (Γ(Y, V₂))
            (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤,
          pullback.fst
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₁U₁).op).hom.comp (f.app U₁).hom))
                (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁) hspan₁ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₁, hU₁⟩) =
          pullback.snd
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app U₂).hom))
                (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂) hspan₂ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₂, hU₂⟩) := by
    intro U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, heq⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.projectiveBundle_map_agrees_on_overlaps
        f E G φ U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    have hEq₁ : m₁ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ := by
      ext s
      calc
        m₁ s = (φ.app V₁) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hV₁U₁).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U₁ s)) := hm₁ s
        _ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s := (chartMap_spec ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s).symm
    have hEq₂ : m₂ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ := by
      ext s
      calc
        m₂ s = (φ.app V₂) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hV₂U₂).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U₂ s)) := hm₂ s
        _ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s := (chartMap_spec ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s).symm
    have hsMap₁ : Submodule.span (Γ(Y, V₁))
        (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤ := by
      simpa only [hEq₁] using hs₁
    have hsMap₂ : Submodule.span (Γ(Y, V₂))
        (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤ := by
      simpa only [hEq₂] using hs₂
    exact ⟨hsMap₁, hsMap₂, by simpa only [hEq₁, hEq₂] using heq⟩
  refine ⟨chartMap U V hVU, ?_, ?_⟩
  · intro s
    rw [chartMap_spec U V hVU s]
    simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  · have hchartFun : ∃ hs, colimit.ι (projectiveBundleGluingData G).functor V ≫
          Scheme.Modules.projectiveBundleMap f E G φ =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
            (chartMap U V hVU) hs ≫
          colimit.ι (projectiveBundleGluingData E).functor U := by
      unfold Scheme.Modules.projectiveBundleMap
      dsimp only
      exact (Classical.choose_spec (ExistsUnique.exists
        (Scheme.Modules.existsUnique_projectiveBundleMap_canonical f E G φ chartMap
          chartMap_spec chartMap_agrees_on_overlaps))).2 U V hVU
    exact hchartFun

private theorem projectiveBundleMap_of_pullbackId_section_universe
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] :
    ∀ (U V : X.affineOpens)
      (hVU : (V : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens))
      (s : Γ(E, (U : X.Opens))),
      (((Scheme.Modules.pullbackId X).hom.app E).app (V : X.Opens))
        (((Scheme.Modules.pullback (𝟙 X)).obj E).presheaf.map (homOfLE hVU).op
          (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app E).app
            (U : X.Opens) s))
      = E.presheaf.map (homOfLE hVU).op s := by
  intro U V hVU s
  have hLE : (((Scheme.Modules.pullback (𝟙 X)).obj E).presheaf.map (homOfLE hVU).op
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app E).app
        (U : X.Opens) s))
    = Scheme.Hom.pullbackSectionsLE (𝟙 X) E (U : X.Opens) (V : X.Opens) hVU s := by
    simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  rw [hLE]
  have hLE2 : Scheme.Hom.pullbackSectionsLE (𝟙 X) E (U : X.Opens) (V : X.Opens) hVU s
    = ((Scheme.Modules.pullback (𝟙 X)).obj E).presheaf.map (homOfLE hVU).op
        (Scheme.Hom.pullbackSections (𝟙 X) E (U : X.Opens) s) := by
    simp only [Scheme.Hom.pullbackSectionsLE_apply]
  rw [hLE2]
  have hnat := Scheme.Modules.Hom.naturality_apply ((Scheme.Modules.pullbackId X).hom.app E)
    (homOfLE hVU) (Scheme.Hom.pullbackSections (𝟙 X) E (U : X.Opens) s)
  have hId : (((Scheme.Modules.pullbackId X).hom.app E).app ((𝟙 X) ⁻¹ᵁ (U : X.Opens))
      (Scheme.Hom.pullbackSections (𝟙 X) E (U : X.Opens) s) = s) :=
    Scheme.Hom.pullbackSections_id E (U : X.Opens) s
  rw [hnat, hId]
  simp only [Functor.id_obj]

private theorem projectiveBundleMap_of_pullbackId_chartwise_universe
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]
    (hsections :
      ∀ (U V : X.affineOpens)
        (hVU : (V : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens))
        (s : Γ(E, (U : X.Opens))),
        (((Scheme.Modules.pullbackId X).hom.app E).app (V : X.Opens))
          (((Scheme.Modules.pullback (𝟙 X)).obj E).presheaf.map (homOfLE hVU).op
            (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app E).app
              (U : X.Opens) s))
        = E.presheaf.map (homOfLE hVU).op s) :
    Scheme.Modules.projectiveBundleMap (𝟙 X) E E
      ((Scheme.Modules.pullbackId X).hom.app E) = 𝟙 E.projectiveBundle := by
  apply (projectiveBundleGluingData E).cover.hom_ext
  intro V
  let W : X.affineOpens := V
  show colimit.ι (projectiveBundleGluingData E).functor W ≫
      Scheme.Modules.projectiveBundleMap (𝟙 X) E E ((Scheme.Modules.pullbackId X).hom.app E) =
    colimit.ι (projectiveBundleGluingData E).functor W ≫ 𝟙 E.projectiveBundle
  haveI : Epi ((Scheme.Modules.pullbackId X).hom.app E) := IsIso.epi_of_iso _
  have hVU : (W : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (W : X.Opens) := by simp
  have hhom : homOfLE hVU = 𝟙 (W : X.Opens) := Subsingleton.elim _ _
  obtain ⟨m, hm, hs, hchart⟩ := projectiveBundleMap_chart_universe (𝟙 X) E E
    ((Scheme.Modules.pullbackId X).hom.app E) W W hVU
  have hχ : CommRingCat.ofHom
      ((X.presheaf.map (homOfLE hVU).op).hom.comp
        (Scheme.Hom.app (𝟙 X) (W : X.Opens)).hom) = 𝟙 _ := by
    ext r
    rw [hhom]
    simp only [RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply]
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (Opposite.op (W : X.Opens))) r
  have hm_id : ∀ s, m s = s := by
    intro s
    rw [hm s]
    have h1 : Scheme.Hom.pullbackSectionsLE (𝟙 X) E (W : X.Opens) (W : X.Opens) hVU s =
        (((Scheme.Modules.pullback (𝟙 X)).obj E).presheaf.map (homOfLE hVU).op
          (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app E).app
            (W : X.Opens) s)) := by
      simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rw [h1, hsections W W hVU s, hhom]
    exact ConcreteCategory.congr_hom (E.presheaf.map_id (Opposite.op (W : X.Opens))) s
  rw [hchart, affineProjectiveBundle.mapHom_eq_id hχ m hm_id hs]
  exact (CategoryTheory.Category.id_comp _).trans (CategoryTheory.Category.comp_id _).symm

@[blueprint "projective_bundle_map_of_pullback_id_universe"]
private theorem projectiveBundleMap_of_pullbackId_universe
    {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] :
    Scheme.Modules.projectiveBundleMap (𝟙 X) E E
      ((Scheme.Modules.pullbackId X).hom.app E) = 𝟙 E.projectiveBundle := by
  exact projectiveBundleMap_of_pullbackId_chartwise_universe E
    (projectiveBundleMap_of_pullbackId_section_universe E)

/-- The scheme projective-bundle maps induced by `FiniteLocallyFreeSheaf.pullbackDualIso` and
the inverse dual of the native base-change isomorphism preserve identity arrows and composition
of arrows between test objects. -/
private theorem projectiveBundleTestMap_identity :
    ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestMap hY F hF (𝟙 x) = 𝟙 _ := by
  intro x
  have hFormula := projectiveBundleTestMap_formula hY F hF (𝟙 x)
  have hDual := projectiveBundleTestDualIso_identity hY F hF x
  have hProj := projectiveBundleMap_of_pullbackId_universe
    (projectiveBundleTestDual hY F hF x).obj
  rw [hFormula]
  simp only [hDual] at *
  exact hProj

private theorem projectiveBundleZariskiBaseChange_comp_segment
    {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a.base ≫ b.base))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)))
    (sq_a : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)
        (etaleZariskiRingedToposMorphism x₀.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x₁.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x₁.base) (schemeStack_isDeligneMumford x₀.base))))
    (sq_b : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
        (etaleZariskiRingedToposMorphism x₁.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x₂.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap b.base)
          (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₁.base))))
    (sq_ab : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (a.base ≫ b.base))
        (etaleZariskiRingedToposMorphism x₀.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x₂.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap (a.base ≫ b.base))
          (schemeStack_isDeligneMumford x₂.base) (schemeStack_isDeligneMumford x₀.base)))) :
    (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
        ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)).map
          (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₂)).hom) ≫
      (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
        ((projectiveBundleZariskiBaseChange b.base sq_b).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
      (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₁.base)).map
          (projectiveBundleEtaleBaseChange hY F b).inv) ≫
      (projectiveBundleZariskiBaseChange a.base sq_a).app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₁)) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
        (projectiveBundleEtaleBaseChange hY F a).inv =
    (Sheaf.modulePullbackCompIso.{u + 1}
        (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).inv.app
        ((nativeZariskiModuleLift x₂.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
        ((nativeZariskiModuleLift x₂.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
      (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (a.base ≫ b.base))).map
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₂)).hom ≫
      (projectiveBundleZariskiBaseChange (a.base ≫ b.base) sq_ab).app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
        (projectiveBundleEtaleBaseChange hY F (a ≫ b)).inv := by
  have hchild := projectiveBundleZariskiBaseChange_comp a.base b.base z sq_a sq_b sq_ab
    (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))
  have hchild' := congrArg
    (fun t => t ≫ ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
            (schemeStack_isDeligneMumford x₁.base)
            (schemeStack_isDeligneMumford x₀.base))).map
          (projectiveBundleEtaleBaseChange hY F b).inv) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
        (projectiveBundleEtaleBaseChange hY F a).inv)) hchild
  simp only [CategoryTheory.Category.assoc] at hchild'
  have het : (projectiveBundleEtaleBaseChange hY F (a ≫ b)).inv =
      (projectiveBundleInducedEtaleCompIso a.base b.base).hom.app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
            (schemeStack_isDeligneMumford x₁.base)
            (schemeStack_isDeligneMumford x₀.base))).map
          (projectiveBundleEtaleBaseChange hY F b).inv ≫
        (projectiveBundleEtaleBaseChange hY F a).inv := by
    have h := projectiveBundleEtaleBaseChange_comp hY F a b
    have hiso : projectiveBundleEtaleBaseChange hY F (a ≫ b) =
        projectiveBundleEtaleBaseChange hY F a ≪≫
          (Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
              (schemeStack_isDeligneMumford x₁.base)
              (schemeStack_isDeligneMumford x₀.base))).mapIso
            (projectiveBundleEtaleBaseChange hY F b) ≪≫
          ((projectiveBundleInducedEtaleCompIso a.base b.base).symm.app
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) := by
      apply Iso.ext
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
      exact h
    rw [hiso]
    simp only [CategoryTheory.Category.assoc, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
      Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom]
  have hnat_a' :
      (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₁.base)).map
            (projectiveBundleEtaleBaseChange hY F b).inv) ≫
        (projectiveBundleZariskiBaseChange a.base sq_a).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₁)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv =
      (projectiveBundleZariskiBaseChange a.base sq_a).app
          ((Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap b.base)
              (schemeStack_isDeligneMumford x₂.base)
              (schemeStack_isDeligneMumford x₁.base))).obj
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
              (schemeStack_isDeligneMumford x₁.base)
              (schemeStack_isDeligneMumford x₀.base))).map
            (projectiveBundleEtaleBaseChange hY F b).inv) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv :=
    (projectiveBundleZariskiBaseChange a.base sq_a).naturality_assoc
      (projectiveBundleEtaleBaseChange hY F b).inv _
  have hnatComp' :
      (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((Sheaf.modulePullback.{u + 1} _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)).map
            (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₂)).hom) ≫
        (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₂.base)).obj
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₂.base)).obj
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (projectiveBundleZariskiBaseChange (a.base ≫ b.base) sq_ab).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((projectiveBundleInducedEtaleCompIso a.base b.base).hom.app
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
              (schemeStack_isDeligneMumford x₁.base)
              (schemeStack_isDeligneMumford x₀.base))).map
            (projectiveBundleEtaleBaseChange hY F b).inv) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv =
      (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).inv.app
          ((nativeZariskiModuleLift x₂.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (Sheaf.RingedToposMorphism.comp
            (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base))).map
          (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₂)).hom ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₂.base)).obj
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (projectiveBundleZariskiBaseChange (a.base ≫ b.base) sq_ab).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((projectiveBundleInducedEtaleCompIso a.base b.base).hom.app
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
              (schemeStack_isDeligneMumford x₁.base)
              (schemeStack_isDeligneMumford x₀.base))).map
            (projectiveBundleEtaleBaseChange hY F b).inv) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv :=
    (Sheaf.modulePullbackCompIso.{u + 1}
      (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
      (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).inv.naturality_assoc
      (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₂)).hom _
  have hnatTwo' :
      (Sheaf.modulePullback.{u + 1} _ _
          (Sheaf.RingedToposMorphism.comp
            (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base))).map
          (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₂)).hom ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₂.base)).obj
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (projectiveBundleZariskiBaseChange (a.base ≫ b.base) sq_ab).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((projectiveBundleInducedEtaleCompIso a.base b.base).hom.app
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
              (schemeStack_isDeligneMumford x₁.base)
              (schemeStack_isDeligneMumford x₀.base))).map
            (projectiveBundleEtaleBaseChange hY F b).inv) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv =
      (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
          ((nativeZariskiModuleLift x₂.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (a.base ≫ b.base))).map
          (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₂)).hom ≫
        (projectiveBundleZariskiBaseChange (a.base ≫ b.base) sq_ab).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((projectiveBundleInducedEtaleCompIso a.base b.base).hom.app
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          ((Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
              (schemeStack_isDeligneMumford x₁.base)
              (schemeStack_isDeligneMumford x₀.base))).map
            (projectiveBundleEtaleBaseChange hY F b).inv) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv :=
    (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.naturality_assoc
      (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₂)).hom _
  simp only [CategoryTheory.Category.assoc, hnat_a', hchild', hnatComp', hnatTwo', het,
    Functor.map_comp, Functor.comp_map]

private theorem projectiveBundleNativeComparison_comp
    {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck}
    (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) :
    (projectiveBundleNativeComparison hY F hF (a ≫ b)).hom =
      (Scheme.Modules.pullbackComp a.base b.base).inv.app
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj ≫
        (Scheme.Modules.pullback a.base).map
          (projectiveBundleNativeComparison hY F hF b).hom ≫
        (projectiveBundleNativeComparison hY F hF a).hom := by
  obtain ⟨z⟩ := zariskiLiftedRingedToposMorphism_comp_iso_nonempty a.base b.base
  obtain ⟨sq_a, -⟩ := schemeEtaleZariskiRingedSquare a.base
  obtain ⟨sq_b, -⟩ := schemeEtaleZariskiRingedSquare b.base
  obtain ⟨sq_ab, -⟩ := schemeEtaleZariskiRingedSquare (a.base ≫ b.base)
  have hmid :
      (nativeZariskiModuleLift x₀.base).map
          ((Scheme.Modules.pullback a.base).map
            (projectiveBundleNativeComparison hY F hF b).hom) =
        (asIso (nativeZariskiLift_pullback a.base)).inv.app
            ((Scheme.Modules.pullback b.base).obj
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (Sheaf.modulePullback.{u + 1} _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
            (projectiveBundleLiftedComparison hY F hF b sq_b) ≫
          (nativeZariskiLift_pullback a.base).app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)).obj := by
    have hnat := (nativeZariskiLift_pullback a.base).naturality
      (projectiveBundleNativeComparison hY F hF b).hom
    simp only [Functor.comp_map] at hnat
    rw [projectiveBundleNativeComparison_map hY F hF b sq_b] at hnat
    rw [hnat]
    simp [CategoryTheory.Category.assoc]
  have hθinv :
      (asIso (nativeZariskiLift_pullback (a.base ≫ b.base))).inv.app
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj =
        (nativeZariskiModuleLift x₀.base).map
            ((Scheme.Modules.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (asIso (nativeZariskiLift_pullback a.base)).inv.app
            ((Scheme.Modules.pullback b.base).obj
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (Sheaf.modulePullback.{u + 1} _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
            ((asIso (nativeZariskiLift_pullback b.base)).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (Sheaf.modulePullbackCompIso.{u + 1}
            (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).inv.app
            ((nativeZariskiModuleLift x₂.base).obj
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
            ((nativeZariskiModuleLift x₂.base).obj
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) := by
    have hθ := nativeZariskiLift_pullback_comp a.base b.base z
      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj
    have hcomp :
        ((nativeZariskiModuleLift x₀.base).map
            ((Scheme.Modules.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (asIso (nativeZariskiLift_pullback a.base)).inv.app
            ((Scheme.Modules.pullback b.base).obj
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (Sheaf.modulePullback.{u + 1} _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
            ((asIso (nativeZariskiLift_pullback b.base)).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (Sheaf.modulePullbackCompIso.{u + 1}
            (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).inv.app
            ((nativeZariskiModuleLift x₂.base).obj
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
            ((nativeZariskiModuleLift x₂.base).obj
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj)) ≫
          (nativeZariskiLift_pullback (a.base ≫ b.base)).app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj = 𝟙 _ := by
      rw [hθ]
      simp [CategoryTheory.Category.assoc, ← Functor.map_comp]
    have h2 := congrArg
      (fun t => t ≫ (asIso (nativeZariskiLift_pullback (a.base ≫ b.base))).inv.app
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) hcomp
    simpa [CategoryTheory.Category.assoc] using h2.symm
  have hzbcseg := projectiveBundleZariskiBaseChange_comp_segment hY F hF a b z sq_a sq_b sq_ab
  have hzbcseg_full :
      (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((Sheaf.modulePullback.{u + 1} _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)).map
            (projectiveBundleTestModule_liftIso hY F hF
              (projectiveBundlePoint x₂)).hom) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((projectiveBundleZariskiBaseChange b.base sq_b).app
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₁.base)).map
            (projectiveBundleEtaleBaseChange hY F b).inv) ≫
        (projectiveBundleZariskiBaseChange a.base sq_a).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₁)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv ≫
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₀)).inv =
      (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).inv.app
          ((nativeZariskiModuleLift x₂.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
          ((nativeZariskiModuleLift x₂.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (a.base ≫ b.base))).map
          (projectiveBundleTestModule_liftIso hY F hF
            (projectiveBundlePoint x₂)).hom ≫
        (projectiveBundleZariskiBaseChange (a.base ≫ b.base) sq_ab).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F (a ≫ b)).inv ≫
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₀)).inv :=
    congrArg (· ≫ (projectiveBundleTestModule_liftIso hY F hF
      (projectiveBundlePoint x₀)).inv) hzbcseg
  have hfront_full :
      (asIso (nativeZariskiLift_pullback (a.base ≫ b.base))).inv.app
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (a.base ≫ b.base))).map
          (projectiveBundleTestModule_liftIso hY F hF
            (projectiveBundlePoint x₂)).hom ≫
        (projectiveBundleZariskiBaseChange (a.base ≫ b.base) sq_ab).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F (a ≫ b)).inv ≫
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₀)).inv =
      (nativeZariskiModuleLift x₀.base).map
          ((Scheme.Modules.pullbackComp a.base b.base).inv.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (asIso (nativeZariskiLift_pullback a.base)).inv.app
          ((Scheme.Modules.pullback b.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((asIso (nativeZariskiLift_pullback b.base)).inv.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).inv.app
          ((nativeZariskiModuleLift x₂.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
          ((nativeZariskiModuleLift x₂.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (a.base ≫ b.base))).map
          (projectiveBundleTestModule_liftIso hY F hF
            (projectiveBundlePoint x₂)).hom ≫
        (projectiveBundleZariskiBaseChange (a.base ≫ b.base) sq_ab).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F (a ≫ b)).inv ≫
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₀)).inv := by
    rw [hθinv]
    simp only [CategoryTheory.Category.assoc]
  have hmidseg :
      (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((asIso (nativeZariskiLift_pullback b.base)).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj ≫
            (Sheaf.modulePullback.{u + 1} _ _
              (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)).map
              (projectiveBundleTestModule_liftIso hY F hF
                (projectiveBundlePoint x₂)).hom ≫
            (projectiveBundleZariskiBaseChange b.base sq_b).app
              (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂)) ≫
            (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₁.base)).map
              (projectiveBundleEtaleBaseChange hY F b).inv ≫
            (projectiveBundleTestModule_liftIso hY F hF
              (projectiveBundlePoint x₁)).inv) ≫
        (nativeZariskiLift_pullback a.base).app
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)).obj ≫
        (asIso (nativeZariskiLift_pullback a.base)).inv.app
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)).obj ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          (projectiveBundleTestModule_liftIso hY F hF
            (projectiveBundlePoint x₁)).hom ≫
        (projectiveBundleZariskiBaseChange a.base sq_a).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₁)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv ≫
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₀)).inv =
      (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((asIso (nativeZariskiLift_pullback b.base)).inv.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((Sheaf.modulePullback.{u + 1} _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} b.base)).map
            (projectiveBundleTestModule_liftIso hY F hF
              (projectiveBundlePoint x₂)).hom) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((projectiveBundleZariskiBaseChange b.base sq_b).app
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₂))) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
          ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₁.base)).map
            (projectiveBundleEtaleBaseChange hY F b).inv) ≫
        (projectiveBundleZariskiBaseChange a.base sq_a).app
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x₁)) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x₀.base)).map
          (projectiveBundleEtaleBaseChange hY F a).inv ≫
        (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x₀)).inv := by
    simp only [Functor.map_comp]
    simp [CategoryTheory.Category.assoc]
  haveI : (nativeZariskiModuleLift x₀.base).Faithful :=
    (nativeZariskiModuleLift_full_and_faithful x₀.base).2
  apply (nativeZariskiModuleLift x₀.base).map_injective
  rw [Functor.map_comp, Functor.map_comp,
    projectiveBundleNativeComparison_map hY F hF (a ≫ b) sq_ab,
    projectiveBundleNativeComparison_map hY F hF a sq_a, hmid,
    projectiveBundleLiftedComparison_eq hY F hF (a ≫ b) sq_ab,
    projectiveBundleLiftedComparison_eq hY F hF a sq_a,
    projectiveBundleLiftedComparison_eq hY F hF b sq_b]
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, CategoryTheory.Category.assoc]
  rw [hfront_full, hmidseg, hzbcseg_full]

/-- The native test-module transitions compose as finite locally free sheaf isomorphisms. -/
@[blueprint "native_test_module_transition_comp"]
theorem stackProjNativeComparison_comp_hom
    {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck}
    (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) :
    (stackProjNativeComparison Y hY F hF (a ≫ b)).hom =
      (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (stackProjNativeComparison Y hY F hF b).hom ≫
        (stackProjNativeComparison Y hY F hF a).hom := by
  apply ObjectProperty.hom_ext
  simp only [stackProjNativeComparison_hom_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    projectiveBundleNativeComparison_comp hY F hF a b, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem projectiveBundleTestDualIso_comp_of_native
    {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck}
    (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂)
    (hNative : (projectiveBundleNativeComparison hY F hF (a ≫ b)).hom =
      (Scheme.Modules.pullbackComp a.base b.base).inv.app
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).obj ≫
        (Scheme.Modules.pullback a.base).map
          (projectiveBundleNativeComparison hY F hF b).hom ≫
        (projectiveBundleNativeComparison hY F hF a).hom) :
    (projectiveBundleTestDualIso hY F hF (a ≫ b)).hom =
      (Scheme.Modules.pullbackComp a.base b.base).inv.app
          (projectiveBundleTestDual hY F hF x₂).obj ≫
        (Scheme.Modules.pullback a.base).map
          (projectiveBundleTestDualIso hY F hF b).hom ≫
        (projectiveBundleTestDualIso hY F hF a).hom := by
  have htIso : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (u : y' ⟶ y),
      projectiveBundleTestDualIso hY F hF u =
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj u.base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint y)).dual)).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso u.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint y)) ≪≫
              ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
                ((ObjectProperty.isoMk _
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj u.base
                      (projectiveBundleTestModule hY F hF (projectiveBundlePoint y))) ≪≫
                    projectiveBundleNativeComparison hY F hF u)).op)).symm)) := by
    intro y' y u
    rfl
  have hdFLFS :
      ((Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (a ≫ b).base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
          projectiveBundleNativeComparison hY F hF (a ≫ b))).hom =
        (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≫
          (FiniteLocallyFreeSheaf.pullback a.base).map
            ((Scheme.Modules.isFiniteLocallyFree x₁.base).isoMk
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                projectiveBundleNativeComparison hY F hF b)).hom ≫
          ((Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
              projectiveBundleNativeComparison hY F hF a)).hom := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom,
      ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, eqToIso.hom,
      hNative, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  have hdIso :
      (Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (a ≫ b).base
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
            projectiveBundleNativeComparison hY F hF (a ≫ b)) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).symm ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso
            ((Scheme.Modules.isFiniteLocallyFree x₁.base).isoMk
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                projectiveBundleNativeComparison hY F hF b)) ≪≫
          (Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
              projectiveBundleNativeComparison hY F hF a) := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    exact hdFLFS
  have hdInv :
      ((Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (a ≫ b).base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
          projectiveBundleNativeComparison hY F hF (a ≫ b))).inv =
        ((Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
            projectiveBundleNativeComparison hY F hF a)).inv ≫
          (FiniteLocallyFreeSheaf.pullback a.base).map
            (((Scheme.Modules.isFiniteLocallyFree x₁.base).isoMk
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                projectiveBundleNativeComparison hY F hF b)).inv) ≫
          (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).hom.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) := by
    rw [hdIso]
    simp [Category.assoc]
  have hdInv' :
      ((Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (a.base ≫ b.base)
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
          projectiveBundleNativeComparison hY F hF (a ≫ b))).inv =
        ((Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
            projectiveBundleNativeComparison hY F hF a)).inv ≫
          (FiniteLocallyFreeSheaf.pullback a.base).map
            (((Scheme.Modules.isFiniteLocallyFree x₁.base).isoMk
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                projectiveBundleNativeComparison hY F hF b)).inv) ≫
          (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).hom.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) := hdInv
  have he :
      (FiniteLocallyFreeSheaf.pullbackDualIso (a.base ≫ b.base)
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≪≫
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
            ((ObjectProperty.isoMk _
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (a.base ≫ b.base)
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                projectiveBundleNativeComparison hY F hF (a ≫ b))).op)).symm)).hom =
        (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual ≫
          (FiniteLocallyFreeSheaf.pullback a.base).map
            ((FiniteLocallyFreeSheaf.pullbackDualIso b.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≪≫
              ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
                ((ObjectProperty.isoMk _
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                    projectiveBundleNativeComparison hY F hF b)).op)).symm)).hom) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)) ≪≫
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
              ((ObjectProperty.isoMk _
                (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
                    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
                  projectiveBundleNativeComparison hY F hF a)).op)).symm)).hom := by
    set dA : (FiniteLocallyFreeSheaf.pullback a.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)) ≅
        projectiveBundleTestModule hY F hF (projectiveBundlePoint x₀) :=
      (Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
          projectiveBundleNativeComparison hY F hF a) with hdAdef
    set dB : (FiniteLocallyFreeSheaf.pullback b.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≅
        projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁) :=
      (Scheme.Modules.isFiniteLocallyFree x₁.base).isoMk
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
          projectiveBundleNativeComparison hY F hF b) with hdBdef
    set dAB : (FiniteLocallyFreeSheaf.pullback (a.base ≫ b.base)).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≅
        projectiveBundleTestModule hY F hF (projectiveBundlePoint x₀) :=
      (Scheme.Modules.isFiniteLocallyFree x₀.base).isoMk
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (a.base ≫ b.base)
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
          projectiveBundleNativeComparison hY F hF (a ≫ b)) with hdABdef
    have hdInv'' : dAB.inv = dA.inv ≫ (FiniteLocallyFreeSheaf.pullback a.base).map dB.inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).hom.app
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) := hdInv'
    set Hcomp : ((FiniteLocallyFreeSheaf.pullback (a.base ≫ b.base)).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).dual ⟶
        ((FiniteLocallyFreeSheaf.pullback a.base).obj
          ((FiniteLocallyFreeSheaf.pullback b.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)))).dual :=
      ObjectProperty.homMk
        ((MonoidalClosed.pre
          ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).hom.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom).app
          (MonoidalCategoryStruct.tensorUnit x₀.base.Modules)) with hHcompDef
    set HmapB : ((FiniteLocallyFreeSheaf.pullback a.base).obj
          ((FiniteLocallyFreeSheaf.pullback b.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)))).dual ⟶
        ((FiniteLocallyFreeSheaf.pullback a.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))).dual :=
      ObjectProperty.homMk
        ((MonoidalClosed.pre
          ((FiniteLocallyFreeSheaf.pullback a.base).map dB.inv).hom).app
          (MonoidalCategoryStruct.tensorUnit x₀.base.Modules)) with hHmapBDef
    set HA : ((FiniteLocallyFreeSheaf.pullback a.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))).dual ⟶
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₀)).dual :=
      ObjectProperty.homMk
        ((MonoidalClosed.pre dA.inv.hom).app (MonoidalCategoryStruct.tensorUnit x₀.base.Modules)) with hHADef
    set HB : ((FiniteLocallyFreeSheaf.pullback b.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).dual ⟶
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)).dual :=
      ObjectProperty.homMk
        ((MonoidalClosed.pre dB.inv.hom).app (MonoidalCategoryStruct.tensorUnit x₁.base.Modules)) with hHBDef
    set HAB : ((FiniteLocallyFreeSheaf.pullback (a.base ≫ b.base)).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).dual ⟶
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₀)).dual :=
      ObjectProperty.homMk
        ((MonoidalClosed.pre dAB.inv.hom).app (MonoidalCategoryStruct.tensorUnit x₀.base.Modules)) with hHABDef
    have hcompH :
        (FiniteLocallyFreeSheaf.pullbackDualIso (a.base ≫ b.base)
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫ Hcomp =
          (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map
              (FiniteLocallyFreeSheaf.pullbackDualIso b.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              ((FiniteLocallyFreeSheaf.pullback b.base).obj
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)))).hom :=
      FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp a.base b.base
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))
    have hnatH :
        (FiniteLocallyFreeSheaf.pullback a.base).map HB ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))).hom =
          (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              ((FiniteLocallyFreeSheaf.pullback b.base).obj
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)))).hom ≫
            HmapB :=
      FiniteLocallyFreeSheaf.pullbackDualIso_naturality a.base dB.inv
    have hHcomp : HAB = Hcomp ≫ HmapB ≫ HA := by
      rw [hHABDef, hdInv'']
      apply ObjectProperty.hom_ext
      simp only [hHcompDef, hHmapBDef, hHADef, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.homMk_hom, MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]
    have he' :
        (FiniteLocallyFreeSheaf.pullbackDualIso (a.base ≫ b.base)
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫ HAB =
          (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map
              ((FiniteLocallyFreeSheaf.pullbackDualIso b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫ HB) ≫
            ((FiniteLocallyFreeSheaf.pullbackDualIso a.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))).hom ≫ HA) := by
      calc
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso (a.base ≫ b.base)
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫
              (Hcomp ≫ HmapB ≫ HA) := by rw [hHcomp]
        _ = ((FiniteLocallyFreeSheaf.pullbackDualIso (a.base ≫ b.base)
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫
              Hcomp) ≫ HmapB ≫ HA := by simp only [Category.assoc]
        _ = ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual ≫
              (FiniteLocallyFreeSheaf.pullback a.base).map
                (FiniteLocallyFreeSheaf.pullbackDualIso b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso a.base
                ((FiniteLocallyFreeSheaf.pullback b.base).obj
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)))).hom) ≫
              HmapB ≫ HA := by rw [hcompH]
        _ = (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual ≫
              (FiniteLocallyFreeSheaf.pullback a.base).map
                (FiniteLocallyFreeSheaf.pullbackDualIso b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫
              ((FiniteLocallyFreeSheaf.pullbackDualIso a.base
                  ((FiniteLocallyFreeSheaf.pullback b.base).obj
                    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)))).hom ≫
                HmapB) ≫ HA := by simp only [Category.assoc]
        _ = (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual ≫
              (FiniteLocallyFreeSheaf.pullback a.base).map
                (FiniteLocallyFreeSheaf.pullbackDualIso b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫
              ((FiniteLocallyFreeSheaf.pullback a.base).map HB ≫
                (FiniteLocallyFreeSheaf.pullbackDualIso a.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))).hom) ≫
              HA := by rw [← hnatH]
        _ = (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual ≫
              ((FiniteLocallyFreeSheaf.pullback a.base).map
                  (FiniteLocallyFreeSheaf.pullbackDualIso b.base
                    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫
                (FiniteLocallyFreeSheaf.pullback a.base).map HB) ≫
              ((FiniteLocallyFreeSheaf.pullbackDualIso a.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))).hom ≫
                HA) := by simp only [Category.assoc]
        _ = (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual ≫
              (FiniteLocallyFreeSheaf.pullback a.base).map
                ((FiniteLocallyFreeSheaf.pullbackDualIso b.base
                    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))).hom ≫
                  HB) ≫
              ((FiniteLocallyFreeSheaf.pullbackDualIso a.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))).hom ≫
                HA) := by rw [Functor.map_comp]
    exact he'
  rw [htIso a, htIso b, htIso (a ≫ b), Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom, ObjectProperty.ι_map,
    ObjectProperty.ι_map, ObjectProperty.ι_map, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom,
    eqToIso.inv, eqToIso.inv, eqToIso.inv]
  have he_hh :
      (FiniteLocallyFreeSheaf.pullbackDualIso (a ≫ b).base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≪≫
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
            ((ObjectProperty.isoMk _
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (a ≫ b).base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                projectiveBundleNativeComparison hY F hF (a ≫ b))).op)).symm)).hom.hom =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual).hom ≫
          ((FiniteLocallyFreeSheaf.pullback a.base).map
            (FiniteLocallyFreeSheaf.pullbackDualIso b.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≪≫
              ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
                ((ObjectProperty.isoMk _
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                    projectiveBundleNativeComparison hY F hF b)).op)).symm)).hom).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)) ≪≫
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
              ((ObjectProperty.isoMk _
                (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
                    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
                  projectiveBundleNativeComparison hY F hF a)).op)).symm)).hom.hom :=
    congrArg (fun φ => φ.hom) he
  rw [he_hh]
  simp only [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hmap :
      (Scheme.Modules.pullback a.base).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual).symm ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso b.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≪≫
              ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
                ((ObjectProperty.isoMk _
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                    projectiveBundleNativeComparison hY F hF b)).op)).symm)).hom.hom) =
        eqToHom (congrArg (Scheme.Modules.pullback a.base).obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual).symm) ≫
          (Scheme.Modules.pullback a.base).map
            (FiniteLocallyFreeSheaf.pullbackDualIso b.base
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≪≫
              ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
                ((ObjectProperty.isoMk _
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                    projectiveBundleNativeComparison hY F hF b)).op)).symm)).hom.hom :=
    (Functor.map_comp _ _ _).trans
      (congrArg (fun ψ => ψ ≫ (Scheme.Modules.pullback a.base).map
        (FiniteLocallyFreeSheaf.pullbackDualIso b.base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≪≫
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
            ((ObjectProperty.isoMk _
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                projectiveBundleNativeComparison hY F hF b)).op)).symm)).hom.hom)
        (eqToHom_map _ _))
  have hmid :
      eqToHom (show (Scheme.Modules.pullback b.base ⋙ Scheme.Modules.pullback a.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual.obj =
          ((FiniteLocallyFreeSheaf.pullback b.base ⋙ FiniteLocallyFreeSheaf.pullback a.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual).obj by
          simp only [Functor.comp_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          ((FiniteLocallyFreeSheaf.pullback b.base).obj
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual)) =
      eqToHom (congrArg (Scheme.Modules.pullback a.base).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual).symm) :=
    (eqToHom_trans _ _).trans rfl
  exact congrArg (fun ψ => (Scheme.Modules.pullbackComp a.base b.base).inv.app
      ((projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)).dual).obj ≫ ψ)
    ((congrArg (fun ψ => ψ ≫ (Scheme.Modules.pullback a.base).map
        (FiniteLocallyFreeSheaf.pullbackDualIso b.base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂)) ≪≫
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
            ((ObjectProperty.isoMk _
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₂))) ≪≫
                projectiveBundleNativeComparison hY F hF b)).op)).symm)).hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)).dual).symm ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso a.base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)) ≪≫
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
            ((ObjectProperty.isoMk _
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
                  (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
                projectiveBundleNativeComparison hY F hF a)).op)).symm)).hom.hom) hmid).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun ψ => ψ ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)).dual).symm ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁)) ≪≫
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
              ((ObjectProperty.isoMk _
                (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
                    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x₁))) ≪≫
                  projectiveBundleNativeComparison hY F hF a)).op)).symm)).hom.hom)
          hmap).symm))

@[blueprint "projective_bundle_test_dual_iso_comp"]
private theorem projectiveBundleTestDualIso_comp :
    ∀ {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck}
      (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂),
      (projectiveBundleTestDualIso hY F hF (a ≫ b)).hom =
        (Scheme.Modules.pullbackComp a.base b.base).inv.app
            (projectiveBundleTestDual hY F hF x₂).obj ≫
          (Scheme.Modules.pullback a.base).map
            (projectiveBundleTestDualIso hY F hF b).hom ≫
          (projectiveBundleTestDualIso hY F hF a).hom := by
  intro x₀ x₁ x₂ a b
  exact projectiveBundleTestDualIso_comp_of_native hY F hF a b
    (projectiveBundleNativeComparison_comp hY F hF a b)

private theorem projectiveBundleMap_comp_pullback_chartwise_universe
    {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (E : X.Modules) (F : Y.Modules) (H : Z.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F)
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ H)
    [Epi φ] [Epi ψ]
    [Epi ((Scheme.Modules.pullbackComp g f).inv.app E ≫
      (Scheme.Modules.pullback g).map φ ≫ ψ)]
    (hsections :
      ∀ (U : X.affineOpens) (V : Y.affineOpens) (W : Z.affineOpens)
        (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
        (hWV : (W : Z.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens))
        (hWU : (W : Z.Opens) ≤ (g ≫ f) ⁻¹ᵁ (U : X.Opens))
        (s : Γ(E, (U : X.Opens))),
        (ψ.app (W : Z.Opens))
            (g.pullbackSectionsLE F (V : Y.Opens) (W : Z.Opens) hWV
              ((φ.app (V : Y.Opens))
                (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s))) =
          (((Scheme.Modules.pullbackComp g f).inv.app E ≫
            (Scheme.Modules.pullback g).map φ ≫ ψ).app (W : Z.Opens))
            ((g ≫ f).pullbackSectionsLE E (U : X.Opens) (W : Z.Opens) hWU s)) :
    Scheme.Modules.projectiveBundleMap g F H ψ ≫
        Scheme.Modules.projectiveBundleMap f E F φ =
      Scheme.Modules.projectiveBundleMap (g ≫ f) E H
        ((Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ) := by
  let 𝒰 : Scheme.OpenCover H.projectiveBundle :=
    { I₀ := {p : X.affineOpens × Y.affineOpens × Z.affineOpens //
        (p.2.1 : Y.Opens) ≤ f ⁻¹ᵁ (p.1 : X.Opens) ∧
          (p.2.2 : Z.Opens) ≤ g ⁻¹ᵁ (p.2.1 : Y.Opens)}
      X := fun p => (projectiveBundleFunctor H).obj p.1.2.2
      f := fun p => colimit.ι (projectiveBundleGluingData H).functor p.1.2.2
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun q => ?_, fun p => ?_⟩
        · obtain ⟨U, hU, hfgyU, -⟩ :=
            exists_isAffineOpen_mem_and_subset
              (show f (g (H.projectiveBundleπ q)) ∈ (⊤ : X.Opens) from trivial)
          obtain ⟨V, hV, hgzV, hVU⟩ :=
            exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U) hfgyU
          obtain ⟨W, hW, hzW, hWV⟩ :=
            exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ V) hgzV
          have hVU' : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens) := fun a ha => hVU ha
          have hWV' : (W : Z.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens) := fun a ha => hWV ha
          refine ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩, ⟨W, hW⟩), hVU', hWV'⟩, ?_⟩
          have hxrange : q ∈ (projectiveBundleGluingData H).toBase ⁻¹'
              Set.range (Z.directedAffineCover.f ⟨W, hW⟩) :=
            ⟨⟨H.projectiveBundleπ q, hzW⟩, rfl⟩
          rwa [(projectiveBundleGluingData H).preimage_toBase_eq_range_ι ⟨W, hW⟩] at hxrange
        · exact (projectiveBundleGluingData H).cover.map_prop p.1.2.2 }
  apply 𝒰.hom_ext
  rintro ⟨⟨U, V, W⟩, hVU, hWV⟩
  show colimit.ι (projectiveBundleGluingData H).functor W ≫
      (Scheme.Modules.projectiveBundleMap g F H ψ ≫
        Scheme.Modules.projectiveBundleMap f E F φ) =
    colimit.ι (projectiveBundleGluingData H).functor W ≫
      Scheme.Modules.projectiveBundleMap (g ≫ f) E H
        ((Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ)
  have hWU : (W : Z.Opens) ≤ (g ≫ f) ⁻¹ᵁ (U : X.Opens) :=
    fun a ha => hVU (hWV ha)
  obtain ⟨m_f, hm_f, hs_f, hchart_f⟩ :=
    projectiveBundleMap_chart_universe f E F φ U V hVU
  obtain ⟨m_g, hm_g, hs_g, hchart_g⟩ :=
    projectiveBundleMap_chart_universe g F H ψ V W hWV
  obtain ⟨m_c, hm_c, hs_c, hchart_c⟩ :=
    projectiveBundleMap_chart_universe (g ≫ f) E H
      ((Scheme.Modules.pullbackComp g f).inv.app E ≫
        (Scheme.Modules.pullback g).map φ ≫ ψ) U W hWU
  have hχ : CommRingCat.ofHom
        (((Z.presheaf.map (homOfLE hWU).op).hom.comp
          ((g ≫ f).app (U : X.Opens)).hom)) =
      CommRingCat.ofHom
          (((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)) ≫
        CommRingCat.ofHom
          (((Z.presheaf.map (homOfLE hWV).op).hom.comp (g.app (V : Y.Opens)).hom)) := by
    ext r
    show ((g ≫ f).appLE (U : X.Opens) (W : Z.Opens) hWU) r =
      g.appLE (V : Y.Opens) (W : Z.Opens) hWV (f.appLE (U : X.Opens) (V : Y.Opens) hVU r)
    rw [Scheme.Hom.comp_appLE]
    simp only [ConcreteCategory.comp_apply, Scheme.Hom.appLE]
    have hnat := ConcreteCategory.congr_hom (g.naturality (homOfLE hVU).op)
      ((f.app (U : X.Opens)).hom r)
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [hnat]
    conv_rhs => rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    congr 2
  have hk : ∀ s, m_c s = m_g (m_f s) := by
    intro s
    rw [hm_c s, hm_g (m_f s), hm_f s]
    exact (hsections U V W hVU hWV hWU s).symm
  have hmap := affineProjectiveBundle.mapHom_eq_comp hχ m_f m_g m_c hk hs_f hs_g hs_c
  conv_lhs =>
    erw [← CategoryTheory.Category.assoc, hchart_g, CategoryTheory.Category.assoc, hchart_f,
      ← CategoryTheory.Category.assoc, ← hmap]
  exact hchart_c.symm

@[blueprint "stack_projective_bundle_map_comp_pullback_universe"]
private theorem projectiveBundleMap_comp_pullback_universe
    {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (E : X.Modules) (F : Y.Modules) (H : Z.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F)
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ H)
    [Epi φ] [Epi ψ]
    [Epi ((Scheme.Modules.pullbackComp g f).inv.app E ≫
      (Scheme.Modules.pullback g).map φ ≫ ψ)] :
    Scheme.Modules.projectiveBundleMap g F H ψ ≫
        Scheme.Modules.projectiveBundleMap f E F φ =
      Scheme.Modules.projectiveBundleMap (g ≫ f) E H
        ((Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ) := by
  classical
  exact projectiveBundleMap_comp_pullback_chartwise_universe g f E F H φ ψ
    (HodgeAtoms.projectiveBundleMap_comp_pullback_section_formula_universe g f E F H φ ψ)

private theorem projectiveBundleTestMap_composition :
    ∀ {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck}
      (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂),
      projectiveBundleTestMap hY F hF (a ≫ b) =
        projectiveBundleTestMap hY F hF a ≫ projectiveBundleTestMap hY F hF b := by
  intro x₀ x₁ x₂ a b
  let D₀ := (projectiveBundleTestDual hY F hF x₀).obj
  let D₁ := (projectiveBundleTestDual hY F hF x₁).obj
  let D₂ := (projectiveBundleTestDual hY F hF x₂).obj
  letI : D₀.IsQuasicoherent := projectiveBundleTestDual_quasiCoherent hY F hF x₀
  letI : D₁.IsQuasicoherent := projectiveBundleTestDual_quasiCoherent hY F hF x₁
  letI : D₂.IsQuasicoherent := projectiveBundleTestDual_quasiCoherent hY F hF x₂
  have hMapComp := projectiveBundleTestMap_formula hY F hF (a ≫ b)
  have hMapA := projectiveBundleTestMap_formula hY F hF a
  have hMapB := projectiveBundleTestMap_formula hY F hF b
  rw [hMapComp, hMapA, hMapB]
  classical
  have hIsoComp := projectiveBundleTestDualIso_comp hY F hF a b
  let eₐ := projectiveBundleTestDualIso hY F hF a
  let eᵦ := projectiveBundleTestDualIso hY F hF b
  let pbComp := (Scheme.Modules.pullbackComp a.base b.base).inv.app D₂
  let pbEᵦ := (Scheme.Modules.pullback a.base).map eᵦ.hom
  let χ := pbComp ≫ pbEᵦ ≫ eₐ.hom
  letI : Epi eᵦ.hom := IsIso.epi_of_iso eᵦ.hom
  letI : Epi eₐ.hom := IsIso.epi_of_iso eₐ.hom
  have hχIso : IsIso χ := by
    dsimp [χ, pbComp, pbEᵦ, eₐ, eᵦ]
    infer_instance
  letI : Epi χ := IsIso.epi_of_iso χ
  have hmap := projectiveBundleMap_comp_pullback_universe
    a.base b.base D₂ D₁ D₀ eᵦ.hom eₐ.hom
  simpa [χ, pbComp, pbEᵦ, eₐ, eᵦ, hIsoComp] using hmap.symm

@[blueprint "stack_projective_bundle_test_map_laws"]
theorem projectiveBundleTestMap_laws :
    (∀ x : Y.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestMap hY F hF (𝟙 x) = 𝟙 _) ∧
    (∀ {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂),
      projectiveBundleTestMap hY F hF (a ≫ b) =
        projectiveBundleTestMap hY F hF a ≫ projectiveBundleTestMap hY F hF b) := by
  constructor
  · exact projectiveBundleTestMap_identity hY F hF
  · exact projectiveBundleTestMap_composition hY F hF

/-- The projective schemes of the dual test modules form a functor on the test category. -/
def projectiveBundleTestFun : Y.toSchPseudofunctor.CoGrothendieck ⥤ Scheme.{u} where
  obj x := (projectiveBundleTestDual hY F hF x).obj.projectiveBundle
  map a := projectiveBundleTestMap hY F hF a
  map_id := (projectiveBundleTestMap_laws hY F hF).1
  map_comp := (projectiveBundleTestMap_laws hY F hF).2

end HodgeAtoms.Stack
