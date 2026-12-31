module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_ring_map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_square_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Compatibility of Zariski chart pullback models along scheme morphisms
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "εP" X:arg => etaleZariskiRingedToposMorphism X

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

/-- The action on Zariski sections of a map into the étale module direct image along an
arbitrary morphism of schemes `r : Y ⟶ X`. -/
def chartMateSection {X Y : Scheme.{u}} (r : Y ⟶ X)
    {P : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y))}
    (m : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (SDM X) (SDM Y))).obj Q) (W : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op W)) :
    (schemeEtaleZariskiModulePresheaf Y Q).obj (op ((Opens.map r.base).obj W)) :=
  ((schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta.inv.app
      ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing Y)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Q)).hom.app
      (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj W))
    (((εP X).geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing X)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).map m)).hom.app
      (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj W)) x)

/-- Defining equation of `chartMateSection`. -/
theorem chartMateSection_def {X Y : Scheme.{u}} (r : Y ⟶ X)
    {P : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y))}
    (m : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (SDM X) (SDM Y))).obj Q) (W : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op W)) :
    chartMateSection r m W x =
      ((schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta.inv.app
          ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing Y)) ⋙
              sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Q)).hom.app
          (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj W))
        (((εP X).geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing X)) ⋙
              sheafCompose _ (forget AddCommGrpCat.{u + 1})).map m)).hom.app
          (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj W)) x) := by
  rfl

set_option cleanup.letToHave false in
/-- `chartMateSection` respects composition of arbitrary scheme morphisms. -/
theorem chartMateSection_comp {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (P : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))
    (R : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))
    (mf : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (SDM X) (SDM Y))).obj Q)
    (mg : Q ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (SDM Y) (SDM Z))).obj R)
    (mgf : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f))
      (SDM X) (SDM Z))).obj R)
    (hmgf : mgf = mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM X) (SDM Y))
      (inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM Z))
      (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f)) (SDM X) (SDM Z))
      ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq g f))).trans
        (etaleRingedToposCompositionIso (schemeStackMap f) (schemeStackMap g)
          (SDM X) (SDM Y) (SDM Z))) mf mg)
    (W : X.Opens) (x : (schemeEtaleZariskiModulePresheaf X P).obj (op W)) :
    chartMateSection g mg ((Opens.map f.base).obj W) (chartMateSection f mf W x) =
      chartMateSection (g ≫ f) mgf W x := by
  have isoHomInv : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {F G : Sheaf J (Type (u + 1))} (e : F ≅ G) (U : Cᵒᵖ) (y : G.obj.obj U),
      e.hom.hom.app U (e.inv.hom.app U y) = y :=
    fun {C _ J F G} e U y =>
      ConcreteCategory.congr_hom (congrArg (fun φ : G ⟶ G => φ.hom.app U) e.inv_hom_id) y
  have isoInvHom : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {F G : Sheaf J (Type (u + 1))} (e : F ≅ G) (U : Cᵒᵖ) (y : F.obj.obj U),
      e.inv.hom.app U (e.hom.hom.app U y) = y :=
    fun {C _ J F G} e U y =>
      ConcreteCategory.congr_hom (congrArg (fun φ : F ⟶ F => φ.hom.app U) e.hom_inv_id) y
  have natApp : ∀ {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      {F G : Sheaf K (Type (u + 1)) ⥤ Sheaf J (Type (u + 1))} (α : F ⟶ G)
      {M N : Sheaf K (Type (u + 1))} (m : M ⟶ N) (U : Cᵒᵖ) (y : (F.obj M).obj.obj U),
      (α.app N).hom.app U ((F.map m).hom.app U y) = (G.map m).hom.app U ((α.app M).hom.app U y) :=
    fun {C D _ _ J K F G} α {M N} m U y =>
      ConcreteCategory.congr_hom
        (congrArg (fun φ : F.obj M ⟶ G.obj N => φ.hom.app U) (α.naturality m)) y
  rw [chartMateSection_def, chartMateSection_def, chartMateSection_def]
  let JX' : GrothendieckTopology (AsSmall.{u + 1} X.Opens) :=
    AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X)
  let JY' : GrothendieckTopology (AsSmall.{u + 1} Y.Opens) :=
    AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology Y)
  let JZ' : GrothendieckTopology (AsSmall.{u + 1} Z.Opens) :=
    AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology Z)
  let Fg' : AsSmall.{u + 1} X.Opens ⥤ AsSmall.{u + 1} Y.Opens :=
    AsSmall.equiv.inverse ⋙ (TopologicalSpace.Opens.map f.base ⋙ AsSmall.equiv.functor)
  let Ff' : AsSmall.{u + 1} Y.Opens ⥤ AsSmall.{u + 1} Z.Opens :=
    AsSmall.equiv.inverse ⋙ (TopologicalSpace.Opens.map g.base ⋙ AsSmall.equiv.functor)
  have : (TopologicalSpace.Opens.map f.base ⋙ AsSmall.equiv.functor).IsContinuous
      (Opens.grothendieckTopology X) JY' :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) JY'
  have : (TopologicalSpace.Opens.map g.base ⋙ AsSmall.equiv.functor).IsContinuous
      (Opens.grothendieckTopology Y) JZ' :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z) JZ'
  have : Fg'.IsContinuous JX' JY' :=
    Functor.isContinuous_comp _ _ JX' (Opens.grothendieckTopology X) JY'
  have : Ff'.IsContinuous JY' JZ' :=
    Functor.isContinuous_comp _ _ JY' (Opens.grothendieckTopology Y) JZ'
  obtain ⟨ziso, hziso⟩ := compZisoExists f g
  let U := op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj W)
  let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
  let ηf := inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM X) (SDM Y)
  let ηg := inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM Z)
  let ec := etaleRingedToposCompositionIso (schemeStackMap f) (schemeStackMap g)
    (SDM X) (SDM Y) (SDM Z)
  let two := etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq g f))
  let cf := (schemeEtaleZariskiRingedSquare f).choose
  let cg := (schemeEtaleZariskiRingedSquare g).choose
  let gf := (schemeEtaleZariskiRingedSquare (g ≫ f)).choose
  let hgf := compPasteEq f g (SDM X) (SDM Y) (SDM Z) ziso hziso
  let flatX := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing X)) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u + 1})
  let flatY := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing Y)) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u + 1})
  let flatZ := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing Z)) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u + 1})
  let y := ((εP X).geometric.R.map (flatX.map mf)).hom.app U x
  let w := (cf.toGeometricIso.beta.inv.app (flatY.obj Q)).hom.app U y
  let v := (fZ.geometric.R.map ((εP Y).geometric.R.map (flatY.map mg))).hom.app U w
  let t := (fZ.geometric.R.map (cg.toGeometricIso.beta.inv.app (flatZ.obj R))).hom.app U v
  have hz : (ziso.toGeometricIso.beta.inv.app ((εP Z).geometric.R.obj (flatZ.obj R))).hom.app U t =
      t := by
    rw [hziso]; rfl
  have hz' := isoHomInv (ziso.toGeometricIso.beta.app ((εP Z).geometric.R.obj (flatZ.obj R))) U t
  have hg' := isoHomInv (fZ.geometric.R.mapIso (cg.toGeometricIso.beta.app (flatZ.obj R))) U v
  have hnat := natApp cf.toGeometricIso.beta.hom (flatY.map mg) U w
  have hf' := isoHomInv (cf.toGeometricIso.beta.app (flatY.obj Q)) U y
  have hβ : (gf.toGeometricIso.beta.hom.app (flatZ.obj R)).hom.app U
      ((ziso.toGeometricIso.beta.inv.app ((εP Z).geometric.R.obj (flatZ.obj R))).hom.app U t) =
      ((εP X).geometric.R.map (flatX.map mgf)).hom.app U x := by
    rw [show gf = _ from hgf]
    refine (ringedToposPasting_beta_apply ziso cg cf ec two (flatZ.obj R) U _).trans ?_
    refine (congrArg (fun s => ((εP X).geometric.R.map (two.toGeometricIso.beta.inv.app _)).hom.app U
      (((εP X).geometric.R.map (ec.toGeometricIso.beta.inv.app _)).hom.app U
        ((cf.toGeometricIso.beta.hom.app _).hom.app U s)))
      ((congrArg (fun s => (fZ.geometric.R.map (cg.toGeometricIso.beta.hom.app _)).hom.app U s)
        hz').trans hg')).trans ?_
    refine (congrArg (fun s => ((εP X).geometric.R.map (two.toGeometricIso.beta.inv.app _)).hom.app U
      (((εP X).geometric.R.map (ec.toGeometricIso.beta.inv.app _)).hom.app U s))
      (hnat.trans (congrArg (fun s => ((εP X).geometric.R.map (ηf.geometric.R.map
        (flatY.map mg))).hom.app U s) hf'))).trans ?_
    have hmate_flat : ∀ {C₁ C₂ C₃ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
        [Category.{u + 1} C₃] {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
        {J₃ : GrothendieckTopology C₃}
        [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
        [HasWeakSheafify J₁ AddCommGrpCat.{u + 1}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
        [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
        [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
        [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
        [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
        {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
        {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
        (φ : Sheaf.RingedToposMorphism R₁ R₂) (ψ : Sheaf.RingedToposMorphism R₂ R₃)
        (χ χ' : Sheaf.RingedToposMorphism R₁ R₃)
        (t₁ : Sheaf.RingedToposMorphism.Iso χ χ')
        (t₂ : Sheaf.RingedToposMorphism.Iso χ' (φ.comp ψ))
        {P' : SheafOfModules.{u + 1} (ringCatSheaf R₁)}
        {Q' : SheafOfModules.{u + 1} (ringCatSheaf R₂)}
        {R' : SheafOfModules.{u + 1} (ringCatSheaf R₃)}
        (a : P' ⟶ (Sheaf.moduleDirectImage φ).obj Q')
        (b : Q' ⟶ (Sheaf.moduleDirectImage ψ).obj R')
        (c : P' ⟶ (Sheaf.moduleDirectImage χ).obj R')
        (hc : c = mateComposite φ ψ χ (t₁.trans t₂) a b)
        (G : Sheaf J₁ (Type (u + 1)) ⥤ Sheaf JX' (Type (u + 1)))
        (V : (AsSmall.{u + 1} X.Opens)ᵒᵖ)
        (z : (G.obj ((SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
          sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).obj P')).obj.obj V),
        (G.map (t₁.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R₃) ⋙
            sheafCompose J₃ (forget AddCommGrpCat.{u + 1})).obj R'))).hom.app V
          ((G.map (t₂.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R₃) ⋙
              sheafCompose J₃ (forget AddCommGrpCat.{u + 1})).obj R'))).hom.app V
            ((G.map (φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf R₂) ⋙
                sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).map b))).hom.app V
              ((G.map ((SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
                  sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map a)).hom.app V z))) =
          (G.map ((SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
              sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map c)).hom.app V z := by
      intro C₁ C₂ C₃ _ _ _ J₁ J₂ J₃ _ _ _ _ _ _ _ _ _ R₁ R₂ R₃ φ ψ χ χ' t₁ t₂ P' Q' R' a b c hc G V z
      subst hc
      have htwo : (SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
            sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map
            ((Sheaf.moduleDirectImageTwoIso (t₁.trans t₂)).hom.app R') =
          t₂.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R₃) ⋙
            sheafCompose J₃ (forget AddCommGrpCat.{u + 1})).obj R') ≫
          t₁.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R₃) ⋙
            sheafCompose J₃ (forget AddCommGrpCat.{u + 1})).obj R') := by
        change (t₁.trans t₂).toGeometricIso.beta.inv.app _ = _
        rw [ringedIso_trans_beta]; rfl
      have hT : (SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
            sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map
            (mateComposite φ ψ χ (t₁.trans t₂) a b) =
          (SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
              sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map a ≫
            φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf R₂) ⋙
              sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).map b) ≫
            t₂.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R₃) ⋙
              sheafCompose J₃ (forget AddCommGrpCat.{u + 1})).obj R') ≫
            t₁.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R₃) ⋙
              sheafCompose J₃ (forget AddCommGrpCat.{u + 1})).obj R') := by
        rw [mateComposite_def, Functor.map_comp, Functor.map_comp, Functor.map_comp, htwo]
        rfl
      rw [hT]
      simp only [Functor.map_comp]
      rfl
    exact hmate_flat ηf ηg
      (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f)) (SDM X) (SDM Z))
      (inducedEtaleRingedToposMorphism ((schemeStackMap g).vcomp (schemeStackMap f)) (SDM X) (SDM Z))
      two ec mf mg mgf hmgf (εP X).geometric.R U x
  refine hz.symm.trans ?_
  exact (isoInvHom (gf.toGeometricIso.beta.app (flatZ.obj R)) U _).symm.trans
    (congrArg (fun s => (gf.toGeometricIso.beta.inv.app (flatZ.obj R)).hom.app U s) hβ)

end HodgeAtoms.Stack
