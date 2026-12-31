module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_torsor_identification
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma discreteCat_eq_of_hom' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (f : a ⟶ b) : a.down.as = b.down.as :=
  Discrete.eq_of_hom f

private lemma functor_map_comp_apply {C : Type*} [Category C] (F : C ⥤ Type u)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    F.map g (F.map f x) = F.map (f ≫ g) x :=
  (ConcreteCategory.congr_hom (F.map_comp f g) x).symm

section UnderlyingOpenImmersion


lemma schemeStackMap_representableOpenImmersion {U V : Scheme.{u}}
    (eps : U ⟶ V) [IsOpenImmersion eps] :
    representableOpenImmersion _ _ (schemeStackMap eps) := by
  refine ⟨(schemeStack U).isGroupoid, (schemeStack V).isGroupoid, fun T t => ?_⟩
  let tSch : T ⟶ V := (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ |>.down.as
  let PB := pullback eps tSch
  let fstPB : PB ⟶ U := pullback.fst eps tSch
  let sndPB : PB ⟶ T := pullback.snd eps tSch
  have hPB_open : IsOpenImmersion sndPB := inferInstance
  have ht_eq : ∀ (W : Scheme.{u}) (g : W ⟶ T),
      ((t.app ⟨op W⟩).toFunctor.obj ⟨⟨g⟩⟩).down.as = g ≫ tSch := fun W g => by
    have hnat := (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).hom.app ⟨⟨𝟙 T⟩⟩
    have h1 := Discrete.eq_of_hom hnat
    change ((t.app ⟨op W⟩).toFunctor.obj ⟨⟨g ≫ 𝟙 T⟩⟩).down.as = g ≫ tSch at h1
    simpa [Category.comp_id] using h1
  let equivFun : ∀ (W : Scheme.{u}ᵒᵖ),
      ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj PB)).obj ⟨W⟩) ⥤
        Limits.CategoricalPullback ((schemeStackMap eps).app ⟨W⟩).toFunctor (t.app ⟨W⟩).toFunctor :=
    fun W =>
      { obj := fun x =>
          { fst := ⟨⟨x.down.as ≫ fstPB⟩⟩
            snd := ⟨⟨x.down.as ≫ sndPB⟩⟩
            iso := discreteCat_iso_of_eq (by
              change (x.down.as ≫ fstPB) ≫ eps =
                ((t.app ⟨W⟩).toFunctor.obj ⟨⟨x.down.as ≫ sndPB⟩⟩).down.as
              rw [ht_eq, Category.assoc, pullback.condition, ← Category.assoc]) }
        map := fun {x y} φ =>
          ⟨discreteCat_hom_of_eq (congrArg (· ≫ fstPB) (Discrete.eq_of_hom φ)),
            discreteCat_hom_of_eq (congrArg (· ≫ sndPB) (Discrete.eq_of_hom φ)),
            Discrete.hom_eq⟩
        map_id := fun _ => by
          apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq
        map_comp := fun _ _ => by
          apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq }
  let R : SpaceRep (schemeStackMap eps) t :=
    { space := yoneda.obj PB
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj PB
      equiv := equivFun
      isEquivalence := fun W => by
        let bwd : Limits.CategoricalPullback ((schemeStackMap eps).app ⟨W⟩).toFunctor
              (t.app ⟨W⟩).toFunctor ⥤
              ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj PB)).obj ⟨W⟩) :=
          { obj := fun z =>
              ULift.up (Discrete.mk (pullback.lift z.fst.down.as z.snd.down.as (by
                have h := Discrete.eq_of_hom z.iso.hom
                change z.fst.down.as ≫ eps = ((t.app ⟨W⟩).toFunctor.obj z.snd).down.as at h
                exact h.trans (ht_eq W.unop z.snd.down.as))))
            map := fun {z₁ z₂} φ =>
              discreteCat_hom_of_eq (by
                apply pullback.hom_ext
                · simp [Discrete.eq_of_hom φ.fst]
                · simp [Discrete.eq_of_hom φ.snd])
            map_id := fun _ => Discrete.hom_eq
            map_comp := fun _ _ => Discrete.hom_eq }
        refine (CategoryTheory.Equivalence.mk (equivFun W) bwd
          (NatIso.ofComponents (fun x => discreteCat_iso_of_eq (by
              apply pullback.hom_ext <;> simp [equivFun, bwd, fstPB, sndPB]))
            (fun _ => Discrete.hom_eq))
          (NatIso.ofComponents (fun z =>
            { hom := ⟨discreteCat_hom_of_eq (pullback.lift_fst _ _ _),
                discreteCat_hom_of_eq (pullback.lift_snd _ _ _),
                Discrete.hom_eq⟩
              inv := ⟨discreteCat_hom_of_eq (pullback.lift_fst _ _ _).symm,
                discreteCat_hom_of_eq (pullback.lift_snd _ _ _).symm,
                Discrete.hom_eq⟩
              hom_inv_id := by
                apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq
              inv_hom_id := by
                apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq })
            (fun _ => by
              apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq))).isEquivalence_functor
      naturality := fun {W₁ W₂} u => NatIso.ofComponents
        (fun x =>
          { hom := ⟨discreteCat_hom_of_eq (Category.assoc u.unop x.down.as fstPB),
              discreteCat_hom_of_eq (Category.assoc u.unop x.down.as sndPB),
              Discrete.hom_eq⟩
            inv := ⟨discreteCat_hom_of_eq (Category.assoc u.unop x.down.as fstPB).symm,
              discreteCat_hom_of_eq (Category.assoc u.unop x.down.as sndPB).symm,
              Discrete.hom_eq⟩
            hom_inv_id := by
              apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq
            inv_hom_id := by
              apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq })
        (fun _ => by
          apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq) }
  refine ⟨R, PB, Iso.refl _, ?_⟩
  have hbase : yoneda.preimage ((Iso.refl (yoneda.obj PB)).inv ≫ R.toBase) = sndPB := by
    apply yoneda.map_injective
    rw [Functor.map_preimage, Iso.refl_inv, Category.id_comp]
    ext W x
    exact rfl
  rw [hbase]
  exact hPB_open

lemma whiskerLeft_coGrothendieck_map_obj_aux
    {B : Type*} [Category B] {C : Type*} [Bicategory C]
    (J : LocallyDiscrete Bᵒᵖ ⥤ᵖ C)
    {FU FV P_U P_V : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {AU AV Q_U Q_V : C ⥤ᵖ Cat.{u, u + 1}}
    (resU : J.comp AU = FU) (resV : J.comp AV = FV)
    (hXU : FU = P_U) (hXV : FV = P_V)
    (hAU : AU = Q_U) (hAV : AV = Q_V)
    (g : Q_U ⟶ Q_V) (f : AU ⟶ AV)
    (hf : f = eqToHom hAU ≫ g ≫ eqToHom hAV.symm)
    (W : B)
    (hobjU : (Q_U.obj (J.obj ⟨op W⟩) : Type _) = (P_U.obj ⟨op W⟩ : Type _))
    (hobjV : (Q_V.obj (J.obj ⟨op W⟩) : Type _) = (P_V.obj ⟨op W⟩ : Type _))
    (x : Q_U.obj (J.obj ⟨op W⟩)) (y : Q_V.obj (J.obj ⟨op W⟩))
    (hxy : (g.app (J.obj ⟨op W⟩)).toFunctor.obj x = y) :
    (Pseudofunctor.CoGrothendieck.map (resU ▸ resV ▸ J.whiskerLeft f : FU ⟶ FV)).obj
      ⟨W, hXU.symm ▸ (cast hobjU x)⟩ =
      ⟨W, hXV.symm ▸ (cast hobjV y)⟩ := by
  subst hXU; subst hXV; subst hAU; subst hAV; subst hf
  have hmap_cast : ∀ {F₁ F₂ H₁ H₂ : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (hF : F₁ = F₂) (hH : H₁ = H₂) (k : F₁ ⟶ H₁) (a : F₁.obj ⟨op W⟩),
      (Pseudofunctor.CoGrothendieck.map (hF ▸ hH ▸ k : F₂ ⟶ H₂)).obj ⟨W, hF ▸ a⟩ =
        ⟨W, hH ▸ ((k.app ⟨op W⟩).toFunctor.obj a)⟩ := by
    rintro _ _ _ _ rfl rfl k a; rfl
  have hobj_cast : ∀ {F₁ F₂ : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (h : F₁ = F₂) (hobj : (F₁.obj ⟨op W⟩ : Type _) = (F₂.obj ⟨op W⟩ : Type _))
      (a : F₁.obj ⟨op W⟩),
      (h ▸ a : F₂.obj ⟨op W⟩) = cast hobj a := by
    rintro _ _ rfl _ a; rfl
  have hLHS := hmap_cast resU resV (J.whiskerLeft (eqToHom rfl ≫ g ≫ eqToHom rfl)) x
  rw [hobj_cast resU hobjU x] at hLHS
  rw [hobj_cast resV hobjV] at hLHS
  have hstep : ((J.whiskerLeft (eqToHom rfl ≫ g ≫ eqToHom rfl)).app ⟨op W⟩).toFunctor.obj x =
      (g.app (J.obj ⟨op W⟩)).toFunctor.obj x := rfl
  rw [hstep, hxy] at hLHS
  exact hLHS

lemma coherentActionUnderlyingMap_map_obj
    {S : Scheme.{u}} (G : Grp (Over S))
    {U V : Over S} [ModObj G.X U] [ModObj G.X V]
    (eps : U ⟶ V) [IsModHom G.X eps]
    {FU FV : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) FU)
    (A_V : CoherentGroupPresheafAction (yonedaGrp.obj G) FV)
    (hXU : FU = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
    (hXV : FV = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
    (hAU : A_U.action = (schemeActionPoints G U ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hAV : A_V.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (f : A_U.action ⟶ A_V.action)
    (hf : f = eqToHom hAU ≫ schemeActionMapStrongTrans G eps ≫ eqToHom hAV.symm)
    (W : Over S) (a : W ⟶ U) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let f' : FU ⟶ FV := A_U.restrict ▸ A_V.restrict ▸ J.whiskerLeft f
    (Pseudofunctor.CoGrothendieck.map f').obj
      ⟨W, hXU.symm ▸ (ULift.up (Discrete.mk a) :
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op W⟩)⟩ =
      ⟨W, hXV.symm ▸ (ULift.up (Discrete.mk (a ≫ eps)) :
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op W⟩)⟩ :=
  whiskerLeft_coGrothendieck_map_obj_aux
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    A_U.restrict A_V.restrict hXU hXV hAU hAV (schemeActionMapStrongTrans G eps) f hf W
    rfl rfl (ULift.up (Discrete.mk a)) (ULift.up (Discrete.mk (a ≫ eps)))
    (schemeActionMapStrongTrans_app_obj G eps ⟨op W, SingleObj.star _⟩ a)

lemma coherentActionUnderlyingMap_target
    {S : Scheme.{u}} (G : Grp (Over S))
    {U V : Over S} [ModObj G.X U] [ModObj G.X V]
    (eps : U ⟶ V) [IsModHom G.X eps]
    (X_U X_V : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (A_V : CoherentGroupPresheafAction (yonedaGrp.obj G) X_V.val)
    (hXU : X_U.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
    (hXV : X_V.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
    (hAU : A_U.action = (schemeActionPoints G U ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hAV : A_V.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (f : A_U.action ⟶ A_V.action)
    (hf : f = eqToHom hAU ≫ schemeActionMapStrongTrans G eps ≫ eqToHom hAV.symm) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let f' : X_U.val ⟶ X_V.val := A_U.restrict ▸ A_V.restrict ▸ J.whiskerLeft f
    let hFU_grp : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨W⟩) :=
      fun W => hXU ▸ X_U.property.1 W
    let hFU_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).IsStack (Scheme.fppfTopology.over S) :=
      hXU ▸ X_U.property.2
    let hFV_grp : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨W⟩) :=
      fun W => hXV ▸ X_V.property.1 W
    let hFV_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).IsStack (Scheme.fppfTopology.over S) :=
      hXV ▸ X_V.property.2
    let eU : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom)))
        (StackOver.ofSlice X_U.val X_U.property.1 X_U.property.2) :=
      (ofSlice_eq_of_eq hXU.symm hFU_grp hFU_stack X_U.property.1 X_U.property.2) ▸
        ofAlgSpace_to_ofSlice U hFU_grp hFU_stack
    let eV : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom)))
        (StackOver.ofSlice X_V.val X_V.property.1 X_V.property.2) :=
      (ofSlice_eq_of_eq hXV.symm hFV_grp hFV_stack X_V.property.1 X_V.property.2) ▸
        ofAlgSpace_to_ofSlice V hFV_grp hFV_stack
    (Pseudofunctor.CoGrothendieck.map f').obj
      ((sliceExtensionTotalComparison X_U.val).obj
        ⟨U.left, (eU.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩⟩) =
      (sliceExtensionTotalComparison X_V.val).obj
        ⟨U.left, (((schemeStackMap eps.left).vcomp eV.left).app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩⟩ := by
  intro J f' hFU_grp hFU_stack hFV_grp hFV_stack eU eV
  have hL1 := ofAlgSpace_to_ofSlice_cast_eval U X_U hXU (𝟙 U.left)
  have hR1 := ofAlgSpace_to_ofSlice_vcomp_cast_eval eps X_V hXV
  have hMap := coherentActionUnderlyingMap_map_obj G eps A_U A_V hXU hXV hAU hAV f hf
    (Over.mk (𝟙 U.left ≫ U.hom)) (Over.homMk (𝟙 U.left) rfl)
  have hgen : ∀ {FV : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (h : FV = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
      (w₁ w₂ : U.left ⟶ S) (_ : w₁ = w₂)
      (f₁ : Over.mk w₁ ⟶ V) (f₂ : Over.mk w₂ ⟶ V),
      f₁.left = f₂.left →
      (⟨Over.mk w₁, h.symm ▸ (ULift.up (Discrete.mk f₁) :
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op (Over.mk w₁)⟩)⟩ :
          FV.CoGrothendieck) =
        ⟨Over.mk w₂, h.symm ▸ (ULift.up (Discrete.mk f₂) :
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op (Over.mk w₂)⟩)⟩ := by
    rintro _ rfl w₁ _ rfl f₁ f₂ hf
    have : f₁ = f₂ := Over.OverMorphism.ext hf
    subst this; rfl
  have hMid := hgen hXV (𝟙 U.left ≫ U.hom) ((𝟙 U.left ≫ eps.left) ≫ V.hom)
    (by rw [Category.id_comp, Category.id_comp, Over.w eps])
    (Over.homMk (𝟙 U.left) rfl ≫ eps)
    (Over.homMk (𝟙 U.left ≫ eps.left) rfl) rfl
  exact (congrArg (Pseudofunctor.CoGrothendieck.map f').obj hL1).trans
    (hMap.trans (hMid.trans hR1.symm))

lemma ofSlice_comm_square_aux
    {S : Scheme.{u}} (U : Over S)
    {FU FV : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hGU : ∀ W : (Over S)ᵒᵖ, IsGroupoid (FU.obj ⟨W⟩))
    (hSU : FU.IsStack (Scheme.fppfTopology.over S))
    (hGV : ∀ W : (Over S)ᵒᵖ, IsGroupoid (FV.obj ⟨W⟩))
    (hSV : FV.IsStack (Scheme.fppfTopology.over S))
    (f' : FU ⟶ FV)
    (j : StackOver.Hom (StackOver.ofSlice FU hGU hSU) (StackOver.ofSlice FV hGV hSV))
    (eComp : Pseudofunctor.CoGrothendieck.map j.left ⋙ sliceExtensionTotalComparison FV ≅
      sliceExtensionTotalComparison FU ⋙ Pseudofunctor.CoGrothendieck.map f')
    (heComp : ∀ x, (Pseudofunctor.CoGrothendieck.forget FV).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison FU).obj x).base) (eComp.hom.app x))
    (eU : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom)))
      (StackOver.ofSlice FU hGU hSU))
    (g : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice FV hGV hSV).X.toSchPseudofunctor)
    (hTarget : (Pseudofunctor.CoGrothendieck.map f').obj
      ((sliceExtensionTotalComparison FU).obj
        ⟨U.left, (eU.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩⟩) =
      (sliceExtensionTotalComparison FV).obj
        ⟨U.left, (g.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩⟩) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X.toSchPseudofunctor)
      (G := (StackOver.ofSlice FV hGV hSV).X.toSchPseudofunctor))
      (eU.left.vcomp j.left) g) := by
  let x0 : (StackOver.ofSlice FU hGU hSU).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨U.left, (eU.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩⟩
  let yL : (StackOver.ofSlice FV hGV hSV).X.toSchPseudofunctor.obj ⟨op U.left⟩ :=
    ((eU.left.vcomp j.left).app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩
  let yR : (StackOver.ofSlice FV hGV hSV).X.toSchPseudofunctor.obj ⟨op U.left⟩ :=
    (g.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩
  let isoTot : yL.1 ≅ yR.1 := eComp.app x0 ≪≫ eqToIso hTarget
  have hlift : isoTot.hom.base.left = eqToHom (yL.2.trans yR.2.symm) := by
    have hx0_eq : ((sliceExtensionTotalComparison FU).obj x0).base.left = U.left := x0.fiber.2
    have h2 : (eComp.hom.app x0).base.left = eqToHom (yL.2.trans hx0_eq.symm) :=
      forget_isHomLift_id_base_left (eComp.hom.app x0) yL.2 hx0_eq (heComp x0)
    have h3 : (eqToHom hTarget).base.left = eqToHom (hx0_eq.trans yR.2.symm) := by
      have h : ∀ {p q : FV.CoGrothendieck} (hpq : p = q)
          (hp : p.base.left = U.left) (hq : q.base.left = U.left),
          (eqToHom hpq).base.left = eqToHom (hp.trans hq.symm) := by
        rintro p _ rfl _ _; simp
      exact h hTarget hx0_eq yR.2
    change (eComp.hom.app x0).base.left ≫ (eqToHom hTarget).base.left = eqToHom (yL.2.trans yR.2.symm)
    exact (congrArg₂ (· ≫ ·) h2 h3).trans (eqToHom_trans _ _)
  exact ⟨strongTrans_iso_of_schemeStack U _ _ (sliceExtension_iso_of_total_iso isoTot hlift)⟩

end UnderlyingOpenImmersion

end HodgeAtoms.Stack
