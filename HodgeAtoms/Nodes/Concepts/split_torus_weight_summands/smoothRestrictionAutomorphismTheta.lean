module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasDerivedRestriction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismAux
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothChartSheafDescent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_iso_of_iso_underlying

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

section

variable {X Z : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (τ : p ≅ p) (c : Small X ⥤ Lisse Z)
    [hc : c.IsContinuous (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)]
    (hobj : ∀ U : Small X, c.obj U = (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z))
    (hmap : ∀ (U V : Small X) (g : U ⟶ V),
      HEq (c.map g) (show (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z) ⟶
          (⟨V.V, V.v.vcomp p, smoothStackEtaleChartComp p hp V⟩ : Lisse Z) from
          let m := HodgeAtoms.Stack.ofPresheafHom g.φ.hom
          ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso p ≪≫
            Bicategory.associator (B := SchPseudofunctor.{u}) m V.v p⟩))
    (η : structureSheaf X.toSchPseudofunctor ⟶
      (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor)
        (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth))

/-- The chart automorphism transported to the chosen chart functor. -/
noncomputable def chartFaut (U : Small X)
    (hobjU : c.obj U = (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z)) :
    c.obj U ⟶ c.obj U :=
  let W : Lisse Z := ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
  let β : W ⟶ W :=
    ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v τ ≪≫
      (show EtaleSiteHom W W from 𝟙 W).iso⟩
  eqToHom hobjU ≫ β ≫ eqToHom hobjU.symm

omit hc in
theorem chartFaut_φ_aux (U : Small X)
    (hobjU : c.obj U = (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z)) :
    EtaleSiteHom.φ (chartFaut hp τ c U hobjU) = 𝟙 (c.obj U).V := by
  simp only [chartFaut]
  rw [EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ]
  have hq : ∀ {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
      {A B : AlgebraicSpaceEtaleObject X P} (h : A = B),
      (eqToHom h).φ = eqToHom (congrArg AlgebraicSpaceEtaleObject.V h) := by
    intro X P A B h
    cases h
    rw [eqToHom_refl]
    rfl
  have h1 := hq hobjU
  have h2 : (eqToHom hobjU.symm).φ =
      eqToHom (congrArg AlgebraicSpaceEtaleObject.V hobjU).symm := hq hobjU.symm
  rw [h1, h2]
  dsimp only
  rw [Category.id_comp]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

instance chartFaut_isIso (U : Small X)
    (hobjU : c.obj U = (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z)) :
    IsIso (chartFaut hp τ c U hobjU) :=
  chart_iso_of_iso_underlying _ (by rw [chartFaut_φ_aux hp τ c U hobjU]; infer_instance)

/-- The inverse of the transported chart automorphism. -/
noncomputable def chartFautInv (U : Small X)
    (hobjU : c.obj U = (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z)) :
    c.obj U ⟶ c.obj U :=
  inv (chartFaut hp τ c U hobjU)

omit hc in
theorem chartFautInv_φ (U : Small X)
    (hobjU : c.obj U = (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Z)) :
    EtaleSiteHom.φ (chartFautInv hp τ c U hobjU) = 𝟙 (c.obj U).V := by
  have h := congrArg (EtaleSiteHom.φ) (IsIso.hom_inv_id (chartFaut hp τ c U hobjU))
  rw [EtaleSiteHom.comp_φ, chartFaut_φ_aux] at h
  have h2 : EtaleSiteHom.φ (𝟙 (c.obj U)) = 𝟙 (c.obj U).V := rfl
  rw [h2, Category.id_comp] at h
  exact h

include hmap in
omit hc in
theorem chartFautInv_natural (U V : Small X) (g : U ⟶ V) :
    c.map g ≫ chartFautInv hp τ c V (hobj V) = chartFautInv hp τ c U (hobj U) ≫ c.map g := by
  have hnat : c.map g ≫ chartFaut hp τ c V (hobj V) =
      chartFaut hp τ c U (hobj U) ≫ c.map g :=
    chartAlpha_natural hp τ c hobj hmap U V g
  have h2 : inv (chartFaut hp τ c U (hobj U)) ≫ c.map g ≫ chartFaut hp τ c V (hobj V) =
      c.map g := by
    rw [hnat, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have h3 : inv (chartFaut hp τ c U (hobj U)) ≫ c.map g =
      c.map g ≫ inv (chartFaut hp τ c V (hobj V)) := by
    calc inv (chartFaut hp τ c U (hobj U)) ≫ c.map g
        = (inv (chartFaut hp τ c U (hobj U)) ≫ c.map g ≫ chartFaut hp τ c V (hobj V)) ≫
            inv (chartFaut hp τ c V (hobj V)) := by
          simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      _ = c.map g ≫ inv (chartFaut hp τ c V (hobj V)) := by rw [h2]
  exact h3.symm

/-- The pointwise component of the candidate natural automorphism. -/
noncomputable def thetaValHom
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth)))
    (E : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) :
    ((SheafOfModules.pushforward.{u + 1} φ).obj E).val ⟶
      ((SheafOfModules.pushforward.{u + 1} φ).obj E).val where
  app X :=
    { hom' :=
      { toFun := fun z => E.val.map (chartFaut hp τ c X.unop (hobj X.unop)).op
            (show E.val.obj (c.op.obj X) from z)
        map_add' := by intro x y; exact LinearMap.map_add (E.val.map (chartFaut hp τ c X.unop (hobj X.unop)).op).hom x y
        map_smul' := by
          intro r z
          have hkey : (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map
              (chartFaut hp τ c X.unop (hobj X.unop)).op = 𝟙 _ :=
            chartStructureSheaf_obj_map_eq_id (c.obj X.unop) _
              (chartFaut_φ_aux hp τ c X.unop (hobj X.unop))
          change E.val.map (chartFaut hp τ c X.unop (hobj X.unop)).op
              ((φ.hom.app X).hom r • (show E.val.obj (c.op.obj X) from z)) =
            (φ.hom.app X).hom r •
              (show E.val.obj (c.op.obj X) from
                E.val.map (chartFaut hp τ c X.unop (hobj X.unop)).op (show E.val.obj (c.op.obj X) from z))
          rw [PresheafOfModules.map_smul]
          have hfa : (ConcreteCategory.hom
                ((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map
                  (chartFaut hp τ c X.unop (hobj X.unop)).op))
                ((φ.hom.app X).hom r) = ((φ.hom.app X).hom r) := by
            rw [hkey]
            rfl
          rw [hfa] } }
  naturality := by
    intro X Y k
    apply ModuleCat.hom_ext
    ext z
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply]
    change E.val.map (chartFaut hp τ c Y.unop (hobj Y.unop)).op
        ((ConcreteCategory.hom (((SheafOfModules.pushforward φ).obj E).val.map k)) z) =
      (ConcreteCategory.hom (((SheafOfModules.pushforward φ).obj E).val.map k))
        (E.val.map (chartFaut hp τ c X.unop (hobj X.unop)).op z)
    have h1 : ∀ w : ↥(((SheafOfModules.pushforward φ).obj E).val.obj X),
        (ConcreteCategory.hom (((SheafOfModules.pushforward φ).obj E).val.map k)) w =
          (ConcreteCategory.hom (E.val.map (c.map k.unop).op)) w :=
      fun w => PresheafOfModules.pushforward_obj_map_apply φ.hom E.val k w
    rw [h1]
    have h2 := h1 ((show ↥(((SheafOfModules.pushforward φ).obj E).val.obj X) from
      (ConcreteCategory.hom (E.val.map (chartFaut hp τ c X.unop (hobj X.unop)).op)) z))
    rw [h2]
    have hmap1 : (ConcreteCategory.hom (E.val.map (chartFaut hp τ c (unop Y) (hobj Y.unop)).op))
        ((ConcreteCategory.hom (E.val.map (c.map k.unop).op)) z) =
        (ConcreteCategory.hom (E.val.map ((c.map k.unop).op ≫
          (chartFaut hp τ c (unop Y) (hobj Y.unop)).op))) z :=
      (PresheafOfModules.map_comp_apply (M := E.val) (c.map k.unop).op
        (chartFaut hp τ c (unop Y) (hobj Y.unop)).op z).symm
    have hmap2 : (ConcreteCategory.hom (E.val.map (c.map k.unop).op))
        (show ↥(E.val.obj (c.op.obj X)) from
          (ConcreteCategory.hom (E.val.map (chartFaut hp τ c (unop X) (hobj X.unop)).op)) z) =
        (ConcreteCategory.hom (E.val.map ((chartFaut hp τ c (unop X) (hobj X.unop)).op ≫
          (c.map k.unop).op))) z :=
      (PresheafOfModules.map_comp_apply (M := E.val) (chartFaut hp τ c (unop X) (hobj X.unop)).op
        (c.map k.unop).op z).symm
    have hcomp : (c.map k.unop).op ≫ (chartFaut hp τ c (unop Y) (hobj Y.unop)).op =
        (chartFaut hp τ c (unop X) (hobj X.unop)).op ≫ (c.map k.unop).op := by
      have hnat := chartAlpha_natural hp τ c hobj hmap Y.unop X.unop k.unop
      exact (congrArg (fun m : c.obj Y.unop ⟶ c.obj X.unop => m.op) hnat).symm
    rw [hmap1, hmap2, hcomp]

/-- The pointwise component of the inverse candidate natural automorphism. -/
noncomputable def thetaValHomInv
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth)))
    (E : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) :
    ((SheafOfModules.pushforward.{u + 1} φ).obj E).val ⟶
      ((SheafOfModules.pushforward.{u + 1} φ).obj E).val where
  app X :=
    { hom' :=
      { toFun := fun z => E.val.map (chartFautInv hp τ c X.unop (hobj X.unop)).op
            (show E.val.obj (c.op.obj X) from z)
        map_add' := by intro x y; exact LinearMap.map_add (E.val.map (chartFautInv hp τ c X.unop (hobj X.unop)).op).hom x y
        map_smul' := by
          intro r z
          have hkey : (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map
              (chartFautInv hp τ c X.unop (hobj X.unop)).op = 𝟙 _ :=
            chartStructureSheaf_obj_map_eq_id (c.obj X.unop) _
              (chartFautInv_φ hp τ c X.unop (hobj X.unop))
          change E.val.map (chartFautInv hp τ c X.unop (hobj X.unop)).op
              ((φ.hom.app X).hom r • (show E.val.obj (c.op.obj X) from z)) =
            (φ.hom.app X).hom r •
              (show E.val.obj (c.op.obj X) from
                E.val.map (chartFautInv hp τ c X.unop (hobj X.unop)).op (show E.val.obj (c.op.obj X) from z))
          rw [PresheafOfModules.map_smul]
          have hfa : (ConcreteCategory.hom
                ((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map
                  (chartFautInv hp τ c X.unop (hobj X.unop)).op))
                ((φ.hom.app X).hom r) = ((φ.hom.app X).hom r) := by
            rw [hkey]
            rfl
          rw [hfa] } }
  naturality := by
    intro X Y k
    apply ModuleCat.hom_ext
    ext z
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply]
    change E.val.map (chartFautInv hp τ c Y.unop (hobj Y.unop)).op
        ((ConcreteCategory.hom (((SheafOfModules.pushforward φ).obj E).val.map k)) z) =
      (ConcreteCategory.hom (((SheafOfModules.pushforward φ).obj E).val.map k))
        (E.val.map (chartFautInv hp τ c X.unop (hobj X.unop)).op z)
    have h1 : ∀ w : ↥(((SheafOfModules.pushforward φ).obj E).val.obj X),
        (ConcreteCategory.hom (((SheafOfModules.pushforward φ).obj E).val.map k)) w =
          (ConcreteCategory.hom (E.val.map (c.map k.unop).op)) w :=
      fun w => PresheafOfModules.pushforward_obj_map_apply φ.hom E.val k w
    rw [h1]
    have h2 := h1 ((show ↥(((SheafOfModules.pushforward φ).obj E).val.obj X) from
      (ConcreteCategory.hom (E.val.map (chartFautInv hp τ c X.unop (hobj X.unop)).op)) z))
    rw [h2]
    have hmap1 : (ConcreteCategory.hom (E.val.map (chartFautInv hp τ c (unop Y) (hobj Y.unop)).op))
        ((ConcreteCategory.hom (E.val.map (c.map k.unop).op)) z) =
        (ConcreteCategory.hom (E.val.map ((c.map k.unop).op ≫
          (chartFautInv hp τ c (unop Y) (hobj Y.unop)).op))) z :=
      (PresheafOfModules.map_comp_apply (M := E.val) (c.map k.unop).op
        (chartFautInv hp τ c (unop Y) (hobj Y.unop)).op z).symm
    have hmap2 : (ConcreteCategory.hom (E.val.map (c.map k.unop).op))
        (show ↥(E.val.obj (c.op.obj X)) from
          (ConcreteCategory.hom (E.val.map (chartFautInv hp τ c (unop X) (hobj X.unop)).op)) z) =
        (ConcreteCategory.hom (E.val.map ((chartFautInv hp τ c (unop X) (hobj X.unop)).op ≫
          (c.map k.unop).op))) z :=
      (PresheafOfModules.map_comp_apply (M := E.val) (chartFautInv hp τ c (unop X) (hobj X.unop)).op
        (c.map k.unop).op z).symm
    have hcomp : (c.map k.unop).op ≫ (chartFautInv hp τ c (unop Y) (hobj Y.unop)).op =
        (chartFautInv hp τ c (unop X) (hobj X.unop)).op ≫ (c.map k.unop).op := by
      have hnat := chartFautInv_natural hp τ c hobj hmap Y.unop X.unop k.unop
      exact (congrArg (fun m : c.obj Y.unop ⟶ c.obj X.unop => m.op) hnat).symm
    rw [hmap1, hmap2, hcomp]

/-- The candidate natural automorphism on a sheaf of modules. -/
noncomputable def thetaHom
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth)))
    (E : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) :
    (SheafOfModules.pushforward.{u + 1} φ).obj E ⟶ (SheafOfModules.pushforward.{u + 1} φ).obj E :=
  ⟨thetaValHom hp τ c hobj hmap φ E⟩

noncomputable def thetaNatTrans
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth))) :
    SheafOfModules.pushforward.{u + 1} φ ⟶ SheafOfModules.pushforward.{u + 1} φ where
  app E := thetaHom hp τ c hobj hmap φ E
  naturality := by
    intro E E' σ
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro X₀
    apply ModuleCat.hom_ext
    ext z
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp]
    change E'.val.map (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op
        ((ConcreteCategory.hom (σ.val.app (c.op.obj X₀))) z) =
      (ConcreteCategory.hom (σ.val.app (c.op.obj X₀)))
        (E.val.map (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op z)
    exact (PresheafOfModules.naturality_apply σ.val
      (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op z).symm

noncomputable def thetaHomInv
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth)))
    (E : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) :
    (SheafOfModules.pushforward.{u + 1} φ).obj E ⟶ (SheafOfModules.pushforward.{u + 1} φ).obj E :=
  ⟨thetaValHomInv hp τ c hobj hmap φ E⟩

noncomputable def thetaInvNatTrans
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth))) :
    SheafOfModules.pushforward.{u + 1} φ ⟶ SheafOfModules.pushforward.{u + 1} φ where
  app E := thetaHomInv hp τ c hobj hmap φ E
  naturality := by
    intro E E' σ
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro X₀
    apply ModuleCat.hom_ext
    ext z
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp]
    change E'.val.map (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op
        ((ConcreteCategory.hom (σ.val.app (c.op.obj X₀))) z) =
      (ConcreteCategory.hom (σ.val.app (c.op.obj X₀)))
        (E.val.map (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op z)
    exact (PresheafOfModules.naturality_apply σ.val
      (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op z).symm

theorem thetaNatTrans_comp_inv
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth))) :
    thetaNatTrans hp τ c hobj hmap φ ≫ thetaInvNatTrans hp τ c hobj hmap φ = 𝟙 _ := by
  apply NatTrans.ext
  funext E
  rw [NatTrans.comp_app, NatTrans.id_app]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro X₀
  apply ModuleCat.hom_ext
  ext x
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id]
  change (ConcreteCategory.hom (E.val.map (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op))
      ((ConcreteCategory.hom (E.val.map (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op)) x) = x
  rw [← PresheafOfModules.map_comp_apply (M := E.val)
    (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op x]
  have h1 : (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op ≫
      (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op = 𝟙 _ := by
    change (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op ≫
      (inv (chartFaut hp τ c X₀.unop (hobj X₀.unop))).op = 𝟙 _
    exact congrArg (fun m : c.obj X₀.unop ⟶ c.obj X₀.unop => m.op)
      (IsIso.inv_hom_id (chartFaut hp τ c X₀.unop (hobj X₀.unop)))
  rw [h1]
  simp

theorem thetaInvNatTrans_comp
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth))) :
    thetaInvNatTrans hp τ c hobj hmap φ ≫ thetaNatTrans hp τ c hobj hmap φ = 𝟙 _ := by
  apply NatTrans.ext
  funext E
  rw [NatTrans.comp_app, NatTrans.id_app]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro X₀
  apply ModuleCat.hom_ext
  ext x
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id]
  change (ConcreteCategory.hom (E.val.map (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op))
      ((ConcreteCategory.hom (E.val.map (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op)) x) = x
  rw [← PresheafOfModules.map_comp_apply (M := E.val)
    (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op x]
  have h1 : (chartFautInv hp τ c X₀.unop (hobj X₀.unop)).op ≫
      (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op = 𝟙 _ := by
    change (inv (chartFaut hp τ c X₀.unop (hobj X₀.unop))).op ≫
      (chartFaut hp τ c X₀.unop (hobj X₀.unop)).op = 𝟙 _
    exact congrArg (fun m : c.obj X₀.unop ⟶ c.obj X₀.unop => m.op)
      (IsIso.hom_inv_id (chartFaut hp τ c X₀.unop (hobj X₀.unop)))
  rw [h1]
  simp

noncomputable def thetaIso
    (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth))) :
    SheafOfModules.pushforward.{u + 1} φ ≅ SheafOfModules.pushforward.{u + 1} φ :=
  { hom := thetaNatTrans hp τ c hobj hmap φ
    inv := thetaInvNatTrans hp τ c hobj hmap φ
    hom_inv_id := thetaNatTrans_comp_inv hp τ c hobj hmap φ
    inv_hom_id := thetaInvNatTrans_comp hp τ c hobj hmap φ }

/-- The component of the constructed automorphism at a chart has underlying map given by the
transported chart automorphism on the module. -/
theorem thetaNatTrans_heq (φ : ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ (c.sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj (chartStructureSheaf Z.toSchPseudofunctor @Smooth)))
    (E : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) (U : Small X) :
    let W : Lisse Z := ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
    let β : W ⟶ W :=
      ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v τ ≪≫
        (show EtaleSiteHom W W from 𝟙 W).iso⟩
    let f : c.obj U ⟶ c.obj U := eqToHom (hobj U) ≫ β ≫ eqToHom (hobj U).symm
    HEq (⇑((thetaIso hp τ c hobj hmap φ).hom.app E |>.val.app (op U))) (⇑(E.val.map f.op)) := by
  intro W β f
  apply heq_of_eq
  funext z
  rfl

end

end HodgeAtoms.Stack
