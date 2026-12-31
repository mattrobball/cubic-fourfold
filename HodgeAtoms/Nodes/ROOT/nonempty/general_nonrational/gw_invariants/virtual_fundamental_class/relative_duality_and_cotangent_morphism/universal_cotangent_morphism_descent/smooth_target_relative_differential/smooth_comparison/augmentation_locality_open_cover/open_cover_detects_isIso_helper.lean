module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.OpenCoverDetectsIso

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-! ## Section 0: Small transport utilities -/

private lemma schemeStack_hom_subsingleton {Z : Scheme.{u}} {T : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {a b : (schemeStack Z).toSchPseudofunctor.obj T} (h₁ h₂ : a ⟶ b) : h₁ = h₂ :=
  uliftDiscrete_hom_subsingleton h₁ h₂

private lemma typeMap_comp_app {C : Type*} [Category C] (F : C ⥤ Type*)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) :=
  ConcreteCategory.congr_hom (F.map_comp f g) x

private lemma typeMap_id_app {C : Type*} [Category C] (F : C ⥤ Type*)
    {X : C} (x : F.obj X) : F.map (𝟙 X) x = x :=
  ConcreteCategory.congr_hom (F.map_id X) x

private lemma addMap_comp_app {C : Type*} [Category C] (F : C ⥤ AddCommGrpCat.{u + 1})
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) :=
  ConcreteCategory.congr_hom (F.map_comp f g) x

private lemma addMap_id_app {C : Type*} [Category C] (F : C ⥤ AddCommGrpCat.{u + 1})
    {X : C} (x : F.obj X) : F.map (𝟙 X) x = x :=
  ConcreteCategory.congr_hom (F.map_id X) x

/-! ## Section 1: Open immersion pushforward functor `j : V_et ⥤ Y_et` -/

section OpenImmersionFunctor

variable {Y : Scheme.{u}} (V : Y.Opens)

/-- Pushforward of étale charts along an open immersion `V ↪ Y`: the slice-chart functor of the
étale chart `V ↪ Y` of `schemeStack Y`, followed by forgetting the slice. On objects it composes
the structure map with `schemeStackMap V.ι`; on morphisms it keeps the underlying map of spaces. -/
private def openChartPushforward (hY : IsDeligneMumford (schemeStack Y)) :
    AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor :=
  sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙ Over.forget (schemeEtaleObj Y V.ι)

/-- `openChartPushforward V hY` is continuous for the étale topologies: the slice-chart functor is
a dense subsite and `Over.forget` is continuous. -/
private lemma openChartPushforward_isContinuous (hY : IsDeligneMumford (schemeStack Y)) :
    (openChartPushforward V hY).IsContinuous
      (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
      (etaleTopology (schemeStack Y).toSchPseudofunctor) := by
  let Z := schemeEtaleObj Y V.ι
  let J := etaleTopology (schemeStack Y).toSchPseudofunctor
  let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
  have hD : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z) := sliceChartDense hY Z
  haveI h1 : (sliceChartFunctor hY Z).IsContinuous K (J.over Z) :=
    @Functor.IsDenseSubsite.instIsContinuous _ _ _ _ K (J.over Z) (sliceChartFunctor hY Z) hD
  exact Functor.isContinuous_comp (sliceChartFunctor hY Z) (Over.forget Z) K (J.over Z) J

/-! ## Section 2: Exact adjunction `j^* ⊣ φ.geometric.R` and `RingedToposMorphism.Iso` -/

private def secPairToOpenHom
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    {W : AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
    (p : ((sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm).obj U).obj.obj (op W)) :
    (openChartPushforward V hY).obj W ⟶ U :=
  ⟨p.1, p.2.symm⟩

private def idSecPair
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (W : AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor) :
    ((sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm).obj
      ((openChartPushforward V hY).obj W)).obj.obj (op W) :=
  ⟨𝟙 W.V,
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => schemeStack_hom_subsingleton _ _)))
      (fun _ => by apply Cat.Hom₂.ext; ext _; exact schemeStack_hom_subsingleton _ _)⟩

private lemma secPairToOpenHom_map
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    {W W' : AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
    (k : W' ⟶ W)
    (p : ((sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm).obj U).obj.obj (op W)) :
    secPairToOpenHom V hY hVdm
      (((sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm).obj U).obj.map k.op p) =
      (openChartPushforward V hY).map k ≫ secPairToOpenHom V hY hVdm p :=
  schemeEtaleHom_ext _ _ _ rfl

private lemma secPairToOpenHom_postcomp
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    {W : AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor}
    {U₁ U₂ : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
    (f : U₁ ⟶ U₂)
    (p : ((sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm).obj U₁).obj.obj (op W)) :
    secPairToOpenHom V hY hVdm
      (((sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm).map f).hom.app (op W) p) =
      secPairToOpenHom V hY hVdm p ≫ f :=
  schemeEtaleHom_ext _ _ _ rfl

private lemma secPairToOpenHom_idSecPair
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (W : AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor) :
    secPairToOpenHom V hY hVdm (idSecPair V hY hVdm W) = 𝟙 ((openChartPushforward V hY).obj W) :=
  schemeEtaleHom_ext _ _ _ rfl

private lemma postcomp_idSecPair
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    {W : AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
    (p : ((sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm).obj U).obj.obj (op W)) :
    ((sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm).map
        (secPairToOpenHom V hY hVdm p)).hom.app (op W) (idSecPair V hY hVdm W) = p := by
  refine Sigma.ext (Category.id_comp p.1) ?_
  refine heq_of_eq ?_
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  ext x
  exact schemeStack_hom_subsingleton _ _

/-- The explicit adjunction `j^* ⊣ φ.geometric.R`. -/
private def openPushforwardAdjunction
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    letI := openChartPushforward_isContinuous V hY
    (openChartPushforward V hY).sheafPushforwardContinuous (Type (u + 1))
      (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
      (etaleTopology (schemeStack Y).toSchPseudofunctor) ⊣
    (inducedEtaleGeometricMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm).R := by
  letI := openChartPushforward_isContinuous V hY
  let J := etaleTopology (schemeStack Y).toSchPseudofunctor
  let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
  let u := sectionPairFunctor (HodgeAtoms.schemeStackMap V.ι) hY hVdm
  exact Adjunction.mkOfHomEquiv
    { homEquiv := fun F G =>
        { toFun := fun α =>
            ObjectProperty.homMk
              { app := fun U => TypeCat.ofHom fun s =>
                  ObjectProperty.homMk
                    { app := fun W => TypeCat.ofHom fun p =>
                        α.hom.app W (F.obj.map (secPairToOpenHom V hY hVdm p).op s)
                      naturality := fun W W' k => by
                        ext p
                        change α.hom.app W' (F.obj.map
                            (secPairToOpenHom V hY hVdm ((u.obj U.unop).obj.map k.unop.op p)).op s) =
                          G.obj.map k (α.hom.app W (F.obj.map (secPairToOpenHom V hY hVdm p).op s))
                        rw [secPairToOpenHom_map V hY hVdm k.unop p, op_comp, typeMap_comp_app]
                        exact ConcreteCategory.congr_hom (α.hom.naturality k) _ }
                naturality := fun U₁ U₂ f => by
                  ext s
                  apply Sheaf.hom_ext
                  ext W p
                  refine congrArg (α.hom.app W) ?_
                  change F.obj.map (secPairToOpenHom V hY hVdm p).op (F.obj.map f.unop.op s) =
                    F.obj.map
                      (secPairToOpenHom V hY hVdm ((u.map f.unop).hom.app W p)).op s
                  rw [secPairToOpenHom_postcomp V hY hVdm f.unop p, op_comp, typeMap_comp_app] }
          invFun := fun β =>
            ObjectProperty.homMk
              { app := fun W => TypeCat.ofHom fun t =>
                  (β.hom.app (op ((openChartPushforward V hY).obj W.unop)) t).hom.app W
                    (idSecPair V hY hVdm W.unop)
                naturality := fun W W' k => by
                  ext t
                  change (β.hom.app (op ((openChartPushforward V hY).obj W'.unop))
                      (F.obj.map ((openChartPushforward V hY).map k.unop).op t)).hom.app W'
                      (idSecPair V hY hVdm W'.unop) =
                    G.obj.map k ((β.hom.app (op ((openChartPushforward V hY).obj W.unop)) t).hom.app W
                      (idSecPair V hY hVdm W.unop))
                  have hβnat := ConcreteCategory.congr_hom
                    (β.hom.naturality ((openChartPushforward V hY).map k.unop).op) t
                  have h1 := congrArg (fun m : u.obj _ ⟶ G => m.hom.app W' (idSecPair V hY hVdm W'.unop)) hβnat
                  change (β.hom.app (op ((openChartPushforward V hY).obj W'.unop))
                      (F.obj.map ((openChartPushforward V hY).map k.unop).op t)).hom.app W'
                      (idSecPair V hY hVdm W'.unop) =
                    (β.hom.app (op ((openChartPushforward V hY).obj W.unop)) t).hom.app W'
                      ((u.map ((openChartPushforward V hY).map k.unop)).hom.app W'
                        (idSecPair V hY hVdm W'.unop)) at h1
                  have h2 := ConcreteCategory.congr_hom
                    ((β.hom.app (op ((openChartPushforward V hY).obj W.unop)) t).hom.naturality k)
                    (idSecPair V hY hVdm W.unop)
                  change (β.hom.app (op ((openChartPushforward V hY).obj W.unop)) t).hom.app W'
                      ((u.obj ((openChartPushforward V hY).obj W.unop)).obj.map k
                        (idSecPair V hY hVdm W.unop)) =
                    G.obj.map k ((β.hom.app (op ((openChartPushforward V hY).obj W.unop)) t).hom.app W
                      (idSecPair V hY hVdm W.unop)) at h2
                  refine h1.trans (Eq.trans ?_ h2)
                  congr 1
                  refine Sigma.ext ?_ ?_
                  · exact (Category.id_comp k.unop.φ).trans (Category.comp_id k.unop.φ).symm
                  · refine heq_of_eq ?_
                    apply Iso.ext
                    apply Pseudofunctor.StrongTrans.homCategory.ext
                    intro T
                    apply Cat.Hom₂.ext
                    ext x
                    exact schemeStack_hom_subsingleton _ _ }
          left_inv := fun α => by
            apply Sheaf.hom_ext
            ext W t
            let t' : F.obj.obj (op ((openChartPushforward V hY).obj W.unop)) := t
            refine congrArg (α.hom.app W) ?_
            change F.obj.map (secPairToOpenHom V hY hVdm (idSecPair V hY hVdm W.unop)).op t' = t'
            rw [secPairToOpenHom_idSecPair, op_id, typeMap_id_app F.obj]
          right_inv := fun β => by
            apply Sheaf.hom_ext
            ext U s
            apply Sheaf.hom_ext
            ext W p
            change (β.hom.app (op ((openChartPushforward V hY).obj W.unop))
                (F.obj.map (secPairToOpenHom V hY hVdm p).op s)).hom.app W
                (idSecPair V hY hVdm W.unop) =
              (β.hom.app U s).hom.app W p
            have hβnat := ConcreteCategory.congr_hom
              (β.hom.naturality (secPairToOpenHom V hY hVdm p).op) s
            have h1 := congrArg (fun m : u.obj _ ⟶ G => m.hom.app W (idSecPair V hY hVdm W.unop)) hβnat
            exact h1.trans (congrArg ((β.hom.app U s).hom.app W) (postcomp_idSecPair V hY hVdm p)) }
      homEquiv_naturality_left_symm := fun {F' F G} f β => by
        apply Sheaf.hom_ext; ext W t; rfl
      homEquiv_naturality_right := fun {F G G'} α k => by
        apply Sheaf.hom_ext; ext U s; apply Sheaf.hom_ext; ext W p; rfl }

private lemma openChartPushforward_preservesFiniteLimits
    (hY : IsDeligneMumford (schemeStack Y)) :
    letI := openChartPushforward_isContinuous V hY
    Limits.PreservesFiniteLimits
      ((openChartPushforward V hY).sheafPushforwardContinuous (Type (u + 1))
        (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
        (etaleTopology (schemeStack Y).toSchPseudofunctor)) := by
  letI := openChartPushforward_isContinuous V hY
  let J := etaleTopology (schemeStack Y).toSchPseudofunctor
  let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
  let L := (openChartPushforward V hY).sheafPushforwardContinuous (Type (u + 1)) K J
  have : PreservesLimitsOfSize.{0, 0} L := by
    refine ⟨fun {I} _ => ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩⟩
    refine ⟨isLimitOfReflects (sheafToPresheaf K (Type (u + 1)))
      (evaluationJointlyReflectsLimits _ fun W => ?_)⟩
    exact IsLimit.ofIsoLimit
      (isLimitOfPreserves (sheafToPresheaf J (Type (u + 1)) ⋙
        (evaluation _ _).obj (op ((openChartPushforward V hY).obj W.unop))) hc)
      (Cone.ext (Iso.refl _) (fun _ => (Category.id_comp _).symm))
  exact inferInstance

/-- The direct geometric morphism whose inverse image is `j^*` and whose direct image is `φ.geometric.R`. -/
private def openDirectGeometricMorphism
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    GeometricMorphism
      (etaleTopology (schemeStack Y).toSchPseudofunctor)
      (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor) :=
  letI := openChartPushforward_isContinuous V hY
  { L := (openChartPushforward V hY).sheafPushforwardContinuous (Type (u + 1))
      (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
      (etaleTopology (schemeStack Y).toSchPseudofunctor)
    R := (inducedEtaleGeometricMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm).R
    adj := openPushforwardAdjunction V hY hVdm
    preservesFiniteLimits := openChartPushforward_preservesFiniteLimits V hY }

/-- The canonical isomorphism between `φ.geometric` and `openDirectGeometricMorphism`, chosen
so that its `beta` component is `Iso.refl _`. -/
private def openGeometricIso
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    GeometricMorphism.Iso
      (inducedEtaleGeometricMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm)
      (openDirectGeometricMorphism V hY hVdm) :=
  let φg := inducedEtaleGeometricMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm
  let ψg := openDirectGeometricMorphism V hY hVdm
  Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
    ((conjugateIsoEquiv φg.adj ψg.adj).symm (Iso.refl φg.R)).symm

private lemma openGeometricIso_beta_eq_refl
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    (openGeometricIso V hY hVdm).beta = Iso.refl _ :=
  Equiv.apply_symm_apply _ _

/-- Transported ringed-topos morphism with `openDirectGeometricMorphism`. -/
private def openDirectRingedMorphism
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    Sheaf.RingedToposMorphism
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor) :=
  let φ := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm
  let e := openGeometricIso V hY hVdm
  { geometric := openDirectGeometricMorphism V hY hVdm
    structureMap :=
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison e).inv.app
          (structureSheafCommRing (schemeStack Y).toSchPseudofunctor) ≫
        φ.structureMap }

private def openRingedIso
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm)
      (openDirectRingedMorphism V hY hVdm) where
  toGeometricIso := openGeometricIso V hY hVdm
  structureMap_compat := by
    dsimp only [openDirectRingedMorphism]
    erw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

open MonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of a commutative ring sheaf along the direct open
ringed morphism is the slice-chart transport of its restriction to the slice
at the open chart, sectionwise by the identity. -/
private theorem openDirectRingInvSliceIso_exists
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (A : Sheaf (etaleTopology (schemeStack Y).toSchPseudofunctor) CommRingCat.{u + 1}) :
    let Z := schemeEtaleObj Y V.ι
    let J := etaleTopology (schemeStack Y).toSchPseudofunctor
    let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
    letI : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z) := sliceChartDense hY Z
    ∃ e : (Sheaf.ringedInverseImage (openDirectRingedMorphism V hY hVdm).geometric).obj A ≅
        ((sliceChartFunctor hY Z).sheafPushforwardContinuous CommRingCat.{u + 1} K (J.over Z)).obj
          ((J.overPullback CommRingCat.{u + 1} Z).obj A),
      ∀ (W : (AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget CommRingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage (openDirectRingedMorphism V hY hVdm).geometric).obj A)).obj.obj W),
        ((sheafCompose K (forget CommRingCat.{u + 1})).map e.hom).hom.app W y = y := by
  intro Z J K
  letI : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z) := sliceChartDense hY Z
  let ψ := openDirectRingedMorphism V hY hVdm
  letI : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits ψ.geometric.L := ψ.geometric.preservesFiniteLimits
  letI : ψ.geometric.L.Braided := Functor.Braided.ofChosenFiniteProducts ψ.geometric.L
  have hμ (X Y' : Sheaf J (Type (u + 1))) :
      Functor.LaxMonoidal.μ ψ.geometric.L X Y' =
        𝟙 (ψ.geometric.L.obj X ⊗ ψ.geometric.L.obj Y') := by
    refine CartesianMonoidalCategory.hom_ext (X := ψ.geometric.L.obj X)
      (Y := ψ.geometric.L.obj Y')
      (Functor.LaxMonoidal.μ ψ.geometric.L X Y') (𝟙 _) ?_ ?_
    · exact (Functor.Monoidal.μ_fst ψ.geometric.L X Y').trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd ψ.geometric.L X Y').trans (Category.id_comp _).symm
  let Aobj := (Sheaf.sheafCommRingEquivCommRingObj J).functor.obj A
  letI : CommRingObj Aobj.X := Aobj.commRingObj
  let B := (Sheaf.ringedInverseImage ψ.geometric).obj A
  let TA := ((sliceChartFunctor hY Z).sheafPushforwardContinuous CommRingCat.{u + 1} K
    (J.over Z)).obj ((J.overPullback CommRingCat.{u + 1} Z).obj A)
  refine ⟨ObjectProperty.isoMk _ (NatIso.ofComponents (fun W =>
    RingEquiv.toCommRingCatIso (R := B.obj.obj W) (S := TA.obj.obj W)
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := by
          intro a b
          change (Functor.LaxMonoidal.μ ψ.geometric.L Aobj.X Aobj.X ≫
            ψ.geometric.L.map (MonObj.mul (X := Aobj.X))).hom.app W (a, b) = _
          rw [hμ]
          rfl
        map_add' := by
          intro a b
          change (Functor.LaxMonoidal.μ ψ.geometric.L Aobj.X Aobj.X ≫
            ψ.geometric.L.map (AddMonObj.add (X := Aobj.X))).hom.app W (a, b) = _
          rw [hμ]
          rfl })
    (by
      intro W W' f
      ext x
      have harr : (openChartPushforward V hY).map f.unop =
          ((sliceChartFunctor hY Z).map f.unop).left :=
        schemeEtaleHom_ext _ _ _ rfl
      change A.obj.map ((openChartPushforward V hY).map f.unop).op x =
        A.obj.map (((sliceChartFunctor hY Z).map f.unop).left).op x
      rw [harr]
      rfl)), fun W y => rfl⟩

private lemma ringedIso_forget_eq_of_beta_refl
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R S)
    (Lψ : Sheaf J (Type (u + 1)) ⥤ Sheaf K (Type (u + 1)))
    (adjψ : Lψ ⊣ φ.geometric.R)
    (hfin : Limits.PreservesFiniteLimits Lψ)
    (ψ_str : (Sheaf.ringedInverseImage
      ({ L := Lψ, R := φ.geometric.R, adj := adjψ, preservesFiniteLimits := hfin } :
        GeometricMorphism J K)).obj R ⟶ S)
    (t : Sheaf.RingedToposMorphism.Iso φ
      ⟨({ L := Lψ, R := φ.geometric.R, adj := adjψ, preservesFiniteLimits := hfin } :
        GeometricMorphism J K), ψ_str⟩)
    (hβ : t.toGeometricIso.beta = Iso.refl φ.geometric.R)
    (m₀ : R ⟶ (Sheaf.ringedDirectImage φ.geometric).obj S)
    (hm₀ : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S
      φ.structureMap = m₀) :
    (sheafCompose K (forget CommRingCat.{u + 1})).map ψ_str =
      (adjψ.homEquiv ((sheafCompose J (forget CommRingCat.{u + 1})).obj R)
        ((sheafCompose K (forget CommRingCat.{u + 1})).obj S)).symm
        ((sheafCompose J (forget CommRingCat.{u + 1})).map m₀) := by
  let ψ : Sheaf.RingedToposMorphism R S :=
    ⟨{ L := Lψ, R := φ.geometric.R, adj := adjψ, preservesFiniteLimits := hfin }, ψ_str⟩
  have hAdjTwo := Sheaf.ringedDirectImage_adjMap_laws.2.2 t
  rw [hm₀, hβ, Iso.refl_hom, NatTrans.id_app] at hAdjTwo
  have hTr : (sheafCompose J (forget CommRingCat.{u + 1})).map
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ψ.geometric).homEquiv R S
          ψ.structureMap) =
      (sheafCompose J (forget CommRingCat.{u + 1})).map m₀ :=
    hAdjTwo.symm.trans (Category.comp_id _)
  have hUnderInvId : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification ψ.geometric).hom.app R =
      𝟙 (ψ.geometric.L.obj ((sheafCompose J (forget CommRingCat.{u + 1})).obj R)) := by
    apply InducedCategory.hom_ext; ext W x
    dsimp [Sheaf.RingedToposMorphism.underlyingInverseImageIdentification,
      Sheaf.sheafCommRingEquivCommRingObj]
    rfl
  have hUnderDirId : (Sheaf.RingedToposMorphism.underlyingDirectImageIdentification ψ.geometric).inv.app S =
      𝟙 (ψ.geometric.R.obj ((sheafCompose K (forget CommRingCat.{u + 1})).obj S)) := by
    apply InducedCategory.hom_ext; ext W x
    dsimp [Sheaf.RingedToposMorphism.underlyingDirectImageIdentification,
      Sheaf.sheafCommRingEquivCommRingObj]
    rfl
  have hRingAdjUnder : (sheafCompose J (forget CommRingCat.{u + 1})).map
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ψ.geometric).homEquiv R S
          ψ.structureMap) =
      adjψ.homEquiv ((sheafCompose J (forget CommRingCat.{u + 1})).obj R)
        ((sheafCompose K (forget CommRingCat.{u + 1})).obj S)
        ((sheafCompose K (forget CommRingCat.{u + 1})).map ψ_str) := by
    have hag := (Sheaf.RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement ψ.geometric R S).1
      ψ.structureMap
    rw [hUnderDirId, hUnderInvId] at hag
    erw [Category.comp_id, Category.id_comp] at hag
    exact hag
  let e := adjψ.homEquiv ((sheafCompose J (forget CommRingCat.{u + 1})).obj R)
    ((sheafCompose K (forget CommRingCat.{u + 1})).obj S)
  exact (e.symm_apply_apply ((sheafCompose K (forget CommRingCat.{u + 1})).map ψ_str)).symm.trans
    (congrArg e.symm (hRingAdjUnder.symm.trans hTr))

private lemma openDirectRingedMorphism_structureMap_forget
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    let J := etaleTopology (schemeStack Y).toSchPseudofunctor
    let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
    let RY := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
    let RV := structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor
    let ψ := openDirectRingedMorphism V hY hVdm
    (sheafCompose K (forget CommRingCat.{u + 1})).map ψ.structureMap =
      (ψ.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{u + 1})).obj RY)
        ((sheafCompose K (forget CommRingCat.{u + 1})).obj RV)).symm
        ((sheafCompose J (forget CommRingCat.{u + 1})).map
          (structureSheafRingMap (HodgeAtoms.schemeStackMap V.ι) hY hVdm)) :=
  ringedIso_forget_eq_of_beta_refl
    (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm)
    (openDirectGeometricMorphism V hY hVdm).L
    (openDirectGeometricMorphism V hY hVdm).adj
    (openDirectGeometricMorphism V hY hVdm).preservesFiniteLimits
    (openDirectRingedMorphism V hY hVdm).structureMap
    (openRingedIso V hY hVdm)
    (openGeometricIso_beta_eq_refl V hY hVdm)
    (structureSheafRingMap (HodgeAtoms.schemeStackMap V.ι) hY hVdm)
    (Equiv.apply_symm_apply _ _)

/-- The structure map on a direct open chart sends a section of the structure
presheaf, mapped into its sheafification, to the same section on the open chart. -/
private lemma openDirectStructureMap_unit
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (W : (AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor)ᵒᵖ) :
    let J := etaleTopology (schemeStack Y).toSchPseudofunctor
    let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
    let ψ := openDirectRingedMorphism V hY hVdm
    ∀ s : (structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor).obj W,
      ψ.structureMap.hom.app W
        (((sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
          (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app
          (op ((openChartPushforward V hY).obj W.unop)) s) =
      ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor)).app W s := by
  intro J K ψ s
  have hForget := openDirectRingedMorphism_structureMap_forget V hY hVdm
  have hF := ConcreteCategory.congr_hom
    (congrArg (fun m => m.hom.app W) hForget)
    (((sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
      (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app
      (op ((openChartPushforward V hY).obj W.unop)) s)
  have hUnit : (structureSheafRingMap (HodgeAtoms.schemeStackMap V.ι) hY hVdm).hom.app
      (op ((openChartPushforward V hY).obj W.unop))
      (((sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
        (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app
        (op ((openChartPushforward V hY).obj W.unop)) s) =
      sectionwiseValue (HodgeAtoms.schemeStackMap V.ι) hY hVdm
        ((openChartPushforward V hY).obj W.unop) s :=
    structureSheafRingMap_toSheafify_app (HodgeAtoms.schemeStackMap V.ι) hY hVdm
      ((openChartPushforward V hY).obj W.unop) s
  refine hF.trans ?_
  change ((structureSheafRingMap (HodgeAtoms.schemeStackMap V.ι) hY hVdm).hom.app
      (op ((openChartPushforward V hY).obj W.unop))
      (((sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
        (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app
        (op ((openChartPushforward V hY).obj W.unop)) s)).hom.app W (idSecPair V hY hVdm W.unop) = _
  rw [hUnit]
  change ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
      (structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor)).app W
      (globalFunctionsMap (𝟙 W.unop.V : W.unop.V ⟶ W.unop.V).hom s) = _
  have hid : globalFunctionsMap (𝟙 W.unop.V : W.unop.V ⟶ W.unop.V).hom s = s :=
    ConcreteCategory.congr_hom
      ((structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor).map_id W) s
  rw [hid]

set_option backward.isDefEq.respectTransparency false in
/-- On an open chart, restriction of a map into the structure sheaf agrees
with its inverse image followed by the structure map of the open immersion. -/
public theorem openInverseImageSliceMap
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    {A : Sheaf (etaleTopology (schemeStack Y).toSchPseudofunctor) CommRingCat.{u + 1}}
    (α : A ⟶ structureSheafCommRing (schemeStack Y).toSchPseudofunctor) :
    let Z := schemeEtaleObj Y V.ι
    let J := etaleTopology (schemeStack Y).toSchPseudofunctor
    let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
    letI : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z) := sliceChartDense hY Z
    let T := J.overPullback CommRingCat.{u + 1} Z ⋙
      (sliceChartFunctor hY Z).sheafPushforwardContinuous CommRingCat.{u + 1} K (J.over Z)
    let η := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm
    ∃ j : (Sheaf.ringedInverseImage η.geometric).obj A ≅ T.obj A,
      j.hom ≫ T.map α ≫ (normalChartSliceStructureIso hY Z).hom =
        (Sheaf.ringedInverseImage η.geometric).map α ≫ η.structureMap := by
  intro Z J K
  letI : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z) := sliceChartDense hY Z
  intro T η
  let R := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let ψ := openDirectRingedMorphism V hY hVdm
  let ι := openRingedIso V hY hVdm
  let c := Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison ι.toGeometricIso
  let b := normalChartSliceStructureIso hY Z
  obtain ⟨a, ha⟩ := openDirectRingInvSliceIso_exists V hY hVdm A
  obtain ⟨r, hr⟩ := openDirectRingInvSliceIso_exists V hY hVdm R
  have hn : a.hom ≫ T.map α = (Sheaf.ringedInverseImage ψ.geometric).map α ≫ r.hom := by
    ext W x
    exact (congrArg (fun y => (T.map α).hom.app W y) (ha W x)).trans
      (hr W (((Sheaf.ringedInverseImage ψ.geometric).map α).hom.app W x)).symm
  have hb : r.hom ≫ b.hom = ψ.structureMap := by
    apply (cancel_mono b.inv).mp
    rw [Category.assoc, b.hom_inv_id]
    refine (Category.comp_id r.hom).trans ?_
    ext W x
    let hY' := EtaleDiffLF.structurePresheaf_isSheaf_commRing (schemeStack Y) hY
    let hV' := EtaleDiffLF.structurePresheaf_isSheaf_commRing (schemeStack V.toScheme) hVdm
    let D := op ((openChartPushforward V hY).obj W.unop)
    let eY := isoSheafify J hY'
    let eV := isoSheafify K hV'
    have hy : Function.Bijective (eY.hom.app D) :=
      (ConcreteCategory.isIso_iff_bijective (eY.hom.app D)).1 (NatIso.isIso_app_of_isIso eY.hom D)
    have hi : Function.Injective (eY.inv.app D) :=
      ((ConcreteCategory.isIso_iff_bijective (eY.inv.app D)).1 (NatIso.isIso_app_of_isIso eY.inv D)).1
    obtain ⟨s, hs⟩ := hy.2 x
    have hu : ψ.structureMap.hom.app W x = eV.hom.app W s := by
      exact (congrArg (fun y => ψ.structureMap.hom.app W y) hs.symm).trans
        (openDirectStructureMap_unit V hY hVdm W s)
    refine (hr W x).trans (hi ?_)
    have hleft : eY.inv.app D x = s :=
      (congrArg (fun y => eY.inv.app D y) hs.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app eY.hom_inv_id D) s)
    have hright : eY.inv.app D (b.inv.hom.app W (ψ.structureMap.hom.app W x)) = s :=
      (normalChartSliceStructureIso_inv_inv_app_apply hY Z hY' hV' W.unop
        (ψ.structureMap.hom.app W x)).trans
        ((congrArg (fun y => eV.inv.app W y) hu).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app eV.hom_inv_id W) s))
    exact hleft.trans hright.symm
  refine ⟨c.app A ≪≫ a, ?_⟩
  change (c.hom.app A ≫ a.hom) ≫ T.map α ≫ b.hom = _
  rw [Category.assoc, ← Category.assoc a.hom, hn, Category.assoc, hb,
    ← Category.assoc, ← c.hom.naturality, Category.assoc]
  exact congrArg ((Sheaf.ringedInverseImage η.geometric).map α ≫ ·) ι.structureMap_compat

/-- The structure map of `openDirectRingedMorphism` is an isomorphism of sheaves of commutative rings. -/
private lemma isIso_openDirectRingedMorphism_structureMap
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    IsIso (openDirectRingedMorphism V hY hVdm).structureMap := by
  let J := etaleTopology (schemeStack Y).toSchPseudofunctor
  let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
  let ψ := openDirectRingedMorphism V hY hVdm
  have hηY : IsIso ((sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
      (structurePresheaf (schemeStack Y).toSchPseudofunctor)) :=
    isIso_toSheafify J (EtaleDiffLF.structurePresheaf_isSheaf_commRing (schemeStack Y) hY)
  have hηV : IsIso ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
      (structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor)) :=
    isIso_toSheafify K (EtaleDiffLF.structurePresheaf_isSheaf_commRing (schemeStack V.toScheme) hVdm)
  have hCompIso : ∀ W : (AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor)ᵒᵖ,
      IsIso (ψ.structureMap.hom.app W) := by
    intro W
    have hEqApp := openDirectStructureMap_unit V hY hVdm W
    have hηY_bij : Function.Bijective (((sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
        (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app
        (op ((openChartPushforward V hY).obj W.unop))) :=
      (ConcreteCategory.isIso_iff_bijective _).1 (NatIso.isIso_app_of_isIso _ _)
    have hηV_bij : Function.Bijective (((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor)).app W) :=
      (ConcreteCategory.isIso_iff_bijective _).1 (NatIso.isIso_app_of_isIso _ _)
    have hψ_bij : Function.Bijective (ψ.structureMap.hom.app W) := by
      constructor
      · intro x₁ x₂ hx
        obtain ⟨s₁, rfl⟩ := hηY_bij.2 x₁
        obtain ⟨s₂, rfl⟩ := hηY_bij.2 x₂
        have h1 : ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
              (structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor)).app W s₁ =
            ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
              (structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor)).app W s₂ :=
          (hEqApp s₁).symm.trans (hx.trans (hEqApp s₂))
        exact congrArg _ (hηV_bij.1 h1)
      · intro y
        obtain ⟨s, rfl⟩ := hηV_bij.2 y
        exact ⟨_, hEqApp s⟩
    exact (ConcreteCategory.isIso_iff_bijective (ψ.structureMap.hom.app W)).2 hψ_bij
  have : IsIso ((sheafToPresheaf K CommRingCat.{u + 1}).map ψ.structureMap) :=
    NatIso.isIso_of_isIso_app ψ.structureMap.hom
  exact isIso_of_fully_faithful (sheafToPresheaf K CommRingCat.{u + 1}) ψ.structureMap

/-- The structure map of the induced étale ringed-topos morphism of an open
inclusion is an isomorphism, transported from the structure map of
`openDirectRingedMorphism` along `openRingedIso`. -/
public theorem isIso_openInducedEtaleRingedToposMorphism_structureMap
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    IsIso (inducedEtaleRingedToposMorphism
      (HodgeAtoms.schemeStackMap V.ι) hY hVdm).structureMap := by
  haveI : IsIso (openDirectRingedMorphism V hY hVdm).structureMap :=
    isIso_openDirectRingedMorphism_structureMap V hY hVdm
  rw [← (openRingedIso V hY hVdm).structureMap_compat]
  infer_instance

/-! ## Section 3: Pullback along an iso of ring sheaves reflects isomorphisms -/

private lemma sheafOfModules_pullback_reflects_isIso
    {D : Type (u + 1)} [Category.{u + 1} D] {K : GrothendieckTopology D}
    [HasWeakSheafify K AddCommGrpCat.{u + 1}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ R₂ : Sheaf K RingCat.{u + 1}}
    (α : R₁ ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{u + 1} K K).obj R₂)
    [IsIso α]
    [(PresheafOfModules.pushforward.{u + 1} (F := 𝟭 D) α.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint]
    {M N : SheafOfModules.{u + 1} R₁} (f : M ⟶ N)
    (hf : IsIso ((SheafOfModules.pullback.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).map f)) :
    IsIso f := by
  let eId := Functor.sheafPushforwardContinuousId RingCat.{u + 1} K
  let α_raw : R₁ ⟶ R₂ := α ≫ eId.hom.app R₂
  haveI : IsIso α_raw := inferInstance
  let α_inv : R₂ ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{u + 1} K K).obj R₁ :=
    inv α_raw ≫ eId.inv.app R₁
  let P := SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) (J := K) (K := K) α
  let Q := SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) (J := K) (K := K) α_inv
  have hα_inv_α : ∀ (W : Dᵒᵖ) (r : R₁.obj.obj W),
      α_inv.hom.app W (α.hom.app W r) = r := fun W r =>
    ConcreteCategory.congr_hom (congrArg (fun m => m.hom.app W) (IsIso.hom_inv_id α_raw)) r
  have hα_α_inv : ∀ (W : Dᵒᵖ) (r : R₂.obj.obj W),
      α.hom.app W (α_inv.hom.app W r) = r := fun W r =>
    ConcreteCategory.congr_hom (congrArg (fun m => m.hom.app W) (IsIso.inv_hom_id α_raw)) r
  let ePQ : P ⋙ Q ≅ 𝟭 (SheafOfModules.{u + 1} R₂) :=
    NatIso.ofComponents
      (fun X =>
        { hom :=
            { val :=
                { app := fun W =>
                    ModuleCat.ofHom (R := R₂.obj.obj W)
                      (X := (Q.obj (P.obj X)).val.obj W) (Y := X.val.obj W)
                      { toFun := fun x => x
                        map_add' := fun _ _ => rfl
                        map_smul' := fun r x => by
                          let r' : R₂.obj.obj W := α.hom.app W (α_inv.hom.app W r)
                          let x' : X.val.obj W := x
                          change r' • x' = r • x'
                          rw [show r' = r from hα_α_inv W r] }
                  naturality := fun {_ _} _ => by ext _; rfl } }
          inv :=
            { val :=
                { app := fun W =>
                    ModuleCat.ofHom (R := R₂.obj.obj W)
                      (X := X.val.obj W) (Y := (Q.obj (P.obj X)).val.obj W)
                      { toFun := fun x => x
                        map_add' := fun _ _ => rfl
                        map_smul' := fun r x => by
                          let r' : R₂.obj.obj W := α.hom.app W (α_inv.hom.app W r)
                          change r • x = r' • x
                          rw [show r' = r from hα_α_inv W r] }
                  naturality := fun {_ _} _ => by ext _; rfl } }
          hom_inv_id := by
            apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro W; ext x; rfl
          inv_hom_id := by
            apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro W; ext x; rfl })
      (fun _ => by
        apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro W; ext x; rfl)
  let eQP : Q ⋙ P ≅ 𝟭 (SheafOfModules.{u + 1} R₁) :=
    NatIso.ofComponents
      (fun X =>
        { hom :=
            { val :=
                { app := fun W =>
                    ModuleCat.ofHom (R := R₁.obj.obj W)
                      (X := (P.obj (Q.obj X)).val.obj W) (Y := X.val.obj W)
                      { toFun := fun x => x
                        map_add' := fun _ _ => rfl
                        map_smul' := fun r x => by
                          let r' : R₁.obj.obj W := α_inv.hom.app W (α.hom.app W r)
                          let x' : X.val.obj W := x
                          change r' • x' = r • x'
                          rw [show r' = r from hα_inv_α W r] }
                  naturality := fun {_ _} _ => by ext _; rfl } }
          inv :=
            { val :=
                { app := fun W =>
                    ModuleCat.ofHom (R := R₁.obj.obj W)
                      (X := X.val.obj W) (Y := (P.obj (Q.obj X)).val.obj W)
                      { toFun := fun x => x
                        map_add' := fun _ _ => rfl
                        map_smul' := fun r x => by
                          let r' : R₁.obj.obj W := α_inv.hom.app W (α.hom.app W r)
                          change r • x = r' • x
                          rw [show r' = r from hα_inv_α W r] }
                  naturality := fun {_ _} _ => by ext _; rfl } }
          hom_inv_id := by
            apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro W; ext x; rfl
          inv_hom_id := by
            apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro W; ext x; rfl })
      (fun _ => by
        apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro W; ext x; rfl)
  let eqv : SheafOfModules.{u + 1} R₁ ≌ SheafOfModules.{u + 1} R₂ :=
    CategoryTheory.Equivalence.mk Q P eQP.symm ePQ
  have ePullQ : SheafOfModules.pullback.{u + 1} (F := 𝟭 D) (J := K) (K := K) α ≅ Q :=
    Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint P) eqv.toAdjunction
  have hQ : IsIso (Q.map f) := by
    have hnat : Q.map f = ePullQ.inv.app M ≫
        (SheafOfModules.pullback.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).map f ≫
        ePullQ.hom.app N := by
      rw [← Category.assoc, ← ePullQ.inv.naturality f, Category.assoc, Iso.inv_hom_id_app,
        Category.comp_id]
    rw [hnat]
    haveI := hf
    infer_instance
  haveI : Q.IsEquivalence := eqv.isEquivalence_functor
  haveI := hQ
  exact isIso_of_reflects_iso f Q

/-- From `IsIso ((modulePullback _ _ φ).map g)` we obtain bijectivity of `g.val.app (op (j W))`
for every étale chart `W` of `V`. -/
private lemma bijective_on_openPushforward
    (hY : IsDeligneMumford (schemeStack Y))
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))}
    (g : M ⟶ N)
    (hg : IsIso ((Sheaf.modulePullback
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm)).map g))
    (W : AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor) :
    Function.Bijective (g.val.app (op ((openChartPushforward V hY).obj W))) := by
  let RY := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let RV := structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm
  let ψ := openDirectRingedMorphism V hY hVdm
  let ePull : Sheaf.modulePullback RY RV φ ≅ Sheaf.modulePullback RY RV ψ :=
    Sheaf.modulePullbackTwoIso.{u + 1} (openRingedIso V hY hVdm)
  have hψg : IsIso ((Sheaf.modulePullback RY RV ψ).map g) := by
    have hnat : (Sheaf.modulePullback RY RV ψ).map g =
        ePull.inv.app M ≫ (Sheaf.modulePullback RY RV φ).map g ≫ ePull.hom.app N := by
      rw [← Category.assoc, ← ePull.inv.naturality g, Category.assoc, Iso.inv_hom_id_app,
        Category.comp_id]
    rw [hnat]
    haveI := hg
    infer_instance
  haveI : IsIso ψ.structureMap := isIso_openDirectRingedMorphism_structureMap V hY hVdm
  let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map ψ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app (ringCatSheaf RV)
  haveI : IsIso α := inferInstance
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := K) (K := K) α).isRightAdjoint
  have hInv : IsIso ((Sheaf.moduleInverseImage ψ.geometric RY).map g) :=
    sheafOfModules_pullback_reflects_isIso α _ hψg
  have hAppIso : IsIso (((Sheaf.moduleInverseImage ψ.geometric RY).map g).val.app (op W)) := by
    letI := hInv
    exact (PresheafOfModules.evaluation _ (op W)).map_isIso
      ((SheafOfModules.forget _).map ((Sheaf.moduleInverseImage ψ.geometric RY).map g))
  exact (ConcreteCategory.isIso_iff_bijective
    (((Sheaf.moduleInverseImage ψ.geometric RY).map g).val.app (op W))).1 hAppIso

end OpenImmersionFunctor

/-! ## Section 4: Open-cover refinement on `Y_et` and sheaf detection of isomorphisms -/

private lemma exists_openCover_point_lift {F : SchemePresheaf.{u}} {S Y : Scheme.{u}}
    {a : yoneda.obj S ⟶ F} (ha : EtaleAtlas a) (f : S ⟶ Y)
    {ι : Type*} (V : ι → Y.Opens) (hCover : ∀ y : Y, ∃ i, y ∈ V i)
    (x : Points F) :
    ∃ (i : ι) (y : Points (yoneda.obj (f ⁻¹ᵁ V i).toScheme)),
      Points.map (yoneda.map (f ⁻¹ᵁ V i).ι ≫ a) y = x := by
  induction x using Points.ind with
  | _ p =>
  obtain ⟨Sx, hSx, xv⟩ := p
  let g : yoneda.obj Sx ⟶ F := yonedaEquiv.symm xv
  have hr := ha.relativelyRepresentable
  have hs : Surjective (hr.snd g) := ha.surjective_snd g
  obtain ⟨K, hK, ⟨e⟩⟩ := id hSx
  letI : Field K := hK.toField
  obtain ⟨s₀⟩ : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨y₀, -⟩ := hs.surj (e.inv s₀)
  let ι₀ := (hr.pullback g).fromSpecResidueField y₀
  obtain ⟨i, hi⟩ := hCover (f.base (hr.fst' g y₀))
  have hrange : Set.range (ι₀ ≫ hr.fst' g) ⊆ Set.range (f ⁻¹ᵁ V i).ι := by
    rintro _ ⟨l, rfl⟩
    have hl : ι₀ l = y₀ := by
      have : ι₀ l ∈ Set.range ι₀ := ⟨l, rfl⟩
      rwa [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at this
    rw [Scheme.Opens.range_ι]
    simpa [hl] using hi
  let ℓ := IsOpenImmersion.lift (f ⁻¹ᵁ V i).ι (ι₀ ≫ hr.fst' g) hrange
  have hℓ : ℓ ≫ (f ⁻¹ᵁ V i).ι = ι₀ ≫ hr.fst' g := IsOpenImmersion.lift_fac _ _ _
  have hL : IsSpecOfField (Spec ((hr.pullback g).residueField y₀)) :=
    ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩
  refine ⟨i, Points.mk ⟨_, hL, ℓ⟩, ?_⟩
  rw [Points.map_mk]
  refine Points.sound ⟨_, hL, 𝟙 _, ι₀ ≫ hr.snd g, ?_⟩
  have hw := congrArg (fun m => m.app (op (Spec ((hr.pullback g).residueField y₀))) ι₀)
    (hr.isPullback' g).w
  have h0 : ∀ z : F.obj (op (Spec ((hr.pullback g).residueField y₀))),
      F.map (𝟙 (Spec ((hr.pullback g).residueField y₀))).op z = z := fun z => by simp
  have h1 : (yoneda.map (f ⁻¹ᵁ V i).ι ≫ a).app _ ℓ = a.app _ (ι₀ ≫ hr.fst' g) :=
    congrArg (fun m => a.app (op (Spec ((hr.pullback g).residueField y₀))) m) hℓ
  have h3 : (yoneda.map (hr.snd g) ≫ g).app (op (Spec ((hr.pullback g).residueField y₀))) ι₀ =
      F.map (ι₀ ≫ hr.snd g).op xv :=
    yonedaEquiv_symm_app_apply xv (op (Spec ((hr.pullback g).residueField y₀))) (ι₀ ≫ hr.snd g)
  exact (h0 _).trans (h1.trans (Eq.trans hw h3))

end HodgeAtoms.Stack.OpenCoverDetectsIso
