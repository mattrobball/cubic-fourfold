module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiber_pull_obj
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiber_pull_map
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.torusStableMapDescendedActionMorphism
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.fibre_values.api
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "sCart[" F ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (F).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

set_option backward.isDefEq.respectTransparency false in
theorem sliceExtensionActionMorphism_comp_sliceExtensionMap_eq_proj
    {S : Scheme.{u}} {T : Grp (Over S)}
    {F B : CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete (CategoryTheory.Over S)ᵒᵖ)
      CategoryTheory.Cat.{u, u + 1}}
    (hG : ∀ U : (CategoryTheory.Over S)ᵒᵖ, CategoryTheory.IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (AlgebraicGeometry.Scheme.fppfTopology.over S))
    (act : HodgeAtoms.StrictSliceGroupAction T F)
    (p₀ : F ⟶ B)
    (hp_obj : ∀ (U : CategoryTheory.Over S) (g : (yonedaGrp.obj T).obj (Opposite.op U))
        (ξ : F.obj ⟨Opposite.op U⟩),
      (p₀.app ⟨Opposite.op U⟩).toFunctor.obj
        (((act.fiberAction_V U ▸ (act.fiberAction U).ρ g).asHom).toFunctor.obj ξ) =
      (p₀.app ⟨Opposite.op U⟩).toFunctor.obj ξ)
    (hp_map : ∀ (U : CategoryTheory.Over S) (g : (yonedaGrp.obj T).obj (Opposite.op U))
        {ξ η : F.obj ⟨Opposite.op U⟩} (φ : ξ ⟶ η),
      HEq ((p₀.app ⟨Opposite.op U⟩).toFunctor.map
        (((act.fiberAction_V U ▸ (act.fiberAction U).ρ g).asHom).toFunctor.map φ))
        ((p₀.app ⟨Opposite.op U⟩).toFunctor.map φ))
    (hp_nat : ∀ {U' U : CategoryTheory.Over S} (a : U' ⟶ U)
        (g : (yonedaGrp.obj T).obj (Opposite.op U)) (ξ : F.obj ⟨Opposite.op U⟩),
      HEq ((p₀.naturality a.op.toLoc).hom.toNatTrans.app
        (((act.fiberAction_V U ▸ (act.fiberAction U).ρ g).asHom).toFunctor.obj ξ))
        ((p₀.naturality a.op.toLoc).hom.toNatTrans.app ξ)) :
    (HodgeAtoms.sliceExtensionActionMorphism hG hS act).vcomp
      (HodgeAtoms.Stack.sliceExtensionMap p₀) =
    (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor T.X
      (HodgeAtoms.Stack.StackOver.ofSlice F hG hS)).vcomp
      (HodgeAtoms.Stack.sliceExtensionMap p₀) := by
  have hCG_obj : ∀ (a : Pseudofunctor.CoGrothendieck F)
      (g : (yonedaGrp.obj T).obj (op a.base)),
      (Pseudofunctor.CoGrothendieck.map p₀).obj (act.totalObj a g) =
        (Pseudofunctor.CoGrothendieck.map p₀).obj a := by
    intro a g
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · exact heq_of_eq (hp_obj a.base g a.fiber)
  have hCG_map : ∀ {a b : Pseudofunctor.CoGrothendieck F}
      (φ : a ⟶ b)
      {ga : (yonedaGrp.obj T).obj (op a.base)}
      {gb : (yonedaGrp.obj T).obj (op b.base)}
      (hga : (yonedaGrp.obj T).map φ.base.op gb = ga),
      HEq ((Pseudofunctor.CoGrothendieck.map p₀).map (act.totalMap φ hga))
        ((Pseudofunctor.CoGrothendieck.map p₀).map φ) := by
    intro a b φ ga gb hga
    have heq_comp_eqToHom_comp :
        ∀ {x0 x0' y1 y2 y' z1 z2 : B.obj ⟨op a.base⟩}
          {f : x0 ⟶ y1} {g : y2 ⟶ z1} {f' : x0' ⟶ y'} {g' : y' ⟶ z2}
          (ha : x0 = x0') (hb₁ : y1 = y') (hb₂ : y2 = y') (hc : z1 = z2),
          HEq f f' → HEq g g' →
          HEq (f ≫ eqToHom (hb₁.trans hb₂.symm) ≫ g) (f' ≫ g') := by
      intro x0 x0' y1 y2 y' z1 z2 f g f' g' ha hb₁ hb₂ hc hf hg
      subst ha; subst hb₁; subst hb₂; subst hc
      cases hf; cases hg; simp
    let Aa : F.obj ⟨op a.base⟩ ⥤ F.obj ⟨op a.base⟩ :=
      ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor
    let Ab : F.obj ⟨op b.base⟩ ⥤ F.obj ⟨op b.base⟩ :=
      ((act.fiberAction_V b.base ▸ (act.fiberAction b.base).ρ gb).asHom).toFunctor
    let e : Aa.obj ((F.map φ.base.op.toLoc).toFunctor.obj b.fiber) =
        (F.map φ.base.op.toLoc).toFunctor.obj (Ab.obj b.fiber) := by
      have h := congrArg (fun H => H.obj b.fiber) (act.act_pull φ.base gb)
      rw [hga] at h
      exact h.symm
    have hfiber : HEq ((Pseudofunctor.CoGrothendieck.map p₀).map (act.totalMap φ hga)).fiber
        ((Pseudofunctor.CoGrothendieck.map p₀).map φ).fiber := by
      have hL : ((Pseudofunctor.CoGrothendieck.map p₀).map (act.totalMap φ hga)).fiber =
          (p₀.app ⟨op a.base⟩).toFunctor.map (Aa.map φ.fiber) ≫
            eqToHom (congrArg (p₀.app ⟨op a.base⟩).toFunctor.obj e) ≫
            (p₀.naturality φ.base.op.toLoc).hom.toNatTrans.app (Ab.obj b.fiber) := by
        rw [Pseudofunctor.CoGrothendieck.map_map_fiber]
        change (p₀.app ⟨op a.base⟩).toFunctor.map (Aa.map φ.fiber ≫ eqToHom e) ≫
            (p₀.naturality φ.base.op.toLoc).hom.toNatTrans.app (Ab.obj b.fiber) = _
        rw [Functor.map_comp, Category.assoc, CategoryTheory.eqToHom_map]
      have hR : ((Pseudofunctor.CoGrothendieck.map p₀).map φ).fiber =
          (p₀.app ⟨op a.base⟩).toFunctor.map φ.fiber ≫
            (p₀.naturality φ.base.op.toLoc).hom.toNatTrans.app b.fiber := by
        rw [Pseudofunctor.CoGrothendieck.map_map_fiber]
      rw [hL, hR]
      let b₁ := (p₀.app ⟨op a.base⟩).toFunctor.obj
        (Aa.obj ((F.map φ.base.op.toLoc).toFunctor.obj b.fiber))
      let b₂ := (p₀.app ⟨op a.base⟩).toFunctor.obj
        ((F.map φ.base.op.toLoc).toFunctor.obj (Ab.obj b.fiber))
      let b' := (p₀.app ⟨op a.base⟩).toFunctor.obj
        ((F.map φ.base.op.toLoc).toFunctor.obj b.fiber)
      have hb₁ : b₁ = b' := hp_obj a.base ga ((F.map φ.base.op.toLoc).toFunctor.obj b.fiber)
      have hb₂ : b₂ = b' := (congrArg (p₀.app ⟨op a.base⟩).toFunctor.obj e).symm.trans hb₁
      have ha : (p₀.app ⟨op a.base⟩).toFunctor.obj (Aa.obj a.fiber) =
          (p₀.app ⟨op a.base⟩).toFunctor.obj a.fiber :=
        hp_obj a.base ga a.fiber
      have hc : (B.map φ.base.op.toLoc).toFunctor.obj
            ((p₀.app ⟨op b.base⟩).toFunctor.obj (Ab.obj b.fiber)) =
          (B.map φ.base.op.toLoc).toFunctor.obj
            ((p₀.app ⟨op b.base⟩).toFunctor.obj b.fiber) :=
        congrArg (B.map φ.base.op.toLoc).toFunctor.obj (hp_obj b.base gb b.fiber)
      exact heq_comp_eqToHom_comp ha hb₁ hb₂ hc
        (hp_map a.base ga φ.fiber) (hp_nat φ.base gb b.fiber)
    have hHomHeq : ∀ {X X' Y Y' : B.CoGrothendieck} (hX : X = X') (hY : Y = Y')
        (f : X ⟶ Y) (g : X' ⟶ Y'),
        HEq f.base g.base → HEq f.fiber g.fiber → HEq f g := by
      intro X X' Y Y' hX hY f g hb hf
      cases hX; cases hY
      have hbeq : f.base = g.base := eq_of_heq hb
      apply heq_of_eq
      refine Pseudofunctor.CoGrothendieck.Hom.ext f g hbeq ?_
      have htar : (B.map f.base.op.toLoc).toFunctor.obj Y.fiber =
          (B.map g.base.op.toLoc).toFunctor.obj Y.fiber := by rw [hbeq]
      have h := (CategoryTheory.conj_eqToHom_iff_heq f.fiber g.fiber rfl htar).mpr hf
      simpa using h
    exact hHomHeq (hCG_obj a ga) (hCG_obj b gb) _ _ HEq.rfl hfiber
  have hslice : ∀ (R Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      (γ : R ⟶ Q) {T' T : Scheme.{u}} (f : T' ⟶ T)
      (x : (totalProj R).Fiber T),
      (sliceMapPsi γ f x).1 ≫ sCart[Q, f, (sliceMapFib γ T).obj x] =
        (Pseudofunctor.CoGrothendieck.map γ).map sCart[R, f, x] := by
    intro R Q γ T' T f x
    exact @HasFibers.inducedMap_comp Scheme.{u} Q.CoGrothendieck _ _
      (totalProj Q) (HasFibers.canonical (totalProj Q)) T' T
      ((sliceMapFib γ T).obj x).1
      ((sliceMapFib γ T').obj ((SliceExtension.pull f).obj x))
      ((SliceExtension.pull f).obj ((sliceMapFib γ T).obj x)) f
      sCart[Q, f, (sliceMapFib γ T).obj x]
      (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj Q) f
        sCart[Q, f, (sliceMapFib γ T).obj x])
      ((Pseudofunctor.CoGrothendieck.map γ).map sCart[R, f, x])
      (sliceMap_isHomLift γ f sCart[R, f, x])
  have hTotalMapCart : ∀ {V V' : Scheme.{u}} (a : (totalProj F).Fiber V)
      (k : V' ⟶ V) (g : (yonedaGrp.obj T).obj (op a.1.base))
      (g' : (yonedaGrp.obj T).obj (op ((SliceExtension.pull k).obj a).1.base))
      (h_g : (yonedaGrp.obj T).map (sCart[F, k, a]).base.op g = g')
      (h_act : act.fiberObj ((SliceExtension.pull k).obj a) g' =
        (SliceExtension.pull k).obj (act.fiberObj a g)),
      eqToHom (congrArg Subtype.val h_act) ≫ sCart[F, k, act.fiberObj a g] =
        act.totalMap sCart[F, k, a] h_g := by
    intro V V' a k g g' h_g h_act
    rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hU⟩
    change U = V at hU
    cases hU
    let a0 : (totalProj F).Fiber V := ⟨⟨⟨V, ⟨⟨⟩⟩, fU⟩, ξ⟩, rfl⟩
    let f : Over.mk (k ≫ fU) ⟶ Over.mk fU := Over.homMk k rfl
    let y : F.obj ⟨op (Over.mk fU)⟩ :=
      ((act.fiberAction_V (Over.mk fU) ▸ (act.fiberAction (Over.mk fU)).ρ g).asHom).toFunctor.obj ξ
    have eqToHom_comp_cartesianLift :
        ∀ {U' U : Over S} (f : U' ⟶ U)
          (y : F.obj ⟨op U⟩) {x₁ x₂ : F.obj ⟨op U'⟩}
          (hx : x₁ = x₂) (hx₂ : x₂ = (F.map f.op.toLoc).toFunctor.obj y)
          (e : (⟨U', x₁⟩ : F.CoGrothendieck) =
            Pseudofunctor.CoGrothendieck.domainCartesianLift y f),
          eqToHom e ≫ Pseudofunctor.CoGrothendieck.cartesianLift y f =
            (⟨f, eqToHom (hx.trans hx₂)⟩ :
              (⟨U', x₁⟩ : F.CoGrothendieck) ⟶ ⟨U, y⟩) := by
      intro U' U f y x₁ x₂ hx hx₂ e
      subst hx; subst hx₂
      rw [eqToHom_refl, Category.id_comp]
      rfl
    let x₁ : F.obj ⟨op (Over.mk (k ≫ fU))⟩ :=
      (act.totalObj ((SliceExtension.pull k).obj a0).1 g').fiber
    let x₂ : F.obj ⟨op (Over.mk (k ≫ fU))⟩ :=
      (F.map f.op.toLoc).toFunctor.obj y
    let e : (⟨Over.mk (k ≫ fU), x₁⟩ : F.CoGrothendieck) =
        Pseudofunctor.CoGrothendieck.domainCartesianLift y f :=
      congrArg Subtype.val h_act
    have hx : x₁ = x₂ := by
      have h : (⟨Over.mk (k ≫ fU), x₁⟩ : F.CoGrothendieck) =
          ⟨Over.mk (k ≫ fU), x₂⟩ := by
        change (act.totalObj ((SliceExtension.pull k).obj a0).1 g') =
          Pseudofunctor.CoGrothendieck.domainCartesianLift y f
        exact congrArg Subtype.val h_act
      injection h with _ hfib
    have hx₂ : x₂ = (F.map f.op.toLoc).toFunctor.obj y := rfl
    have hsCart : sCart[F, k, act.fiberObj a0 g] =
        Pseudofunctor.CoGrothendieck.cartesianLift y f := rfl
    rw [hsCart]
    have hcomp := eqToHom_comp_cartesianLift (U' := Over.mk (k ≫ fU))
      (U := Over.mk fU) f y hx hx₂ e
    rw [hcomp]
    apply Pseudofunctor.CoGrothendieck.Hom.ext
    case hfg₁ => rfl
    case hfg₂ =>
      simp [GroupPresheafSliceAction.totalMap, Pseudofunctor.CoGrothendieck.cartesianLift]
      erw [Category.id_comp]
  apply HodgeAtoms.cat_strongTrans_ext
  · intro V
    letI : CategoryStruct
        { x : B.CoGrothendieck // (totalProj B).obj x = V.as.unop } :=
      (CategoryTheory.Functor.Fiber.fiberCategory (p := totalProj B)
        (S := V.as.unop)).toCategoryStruct
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext
      (fun x => Subtype.ext (hCG_obj x.snd.1 (HodgeAtoms.sliceExtensionActionGroupPoint hG hS V.as.unop x)))
      (fun x y φ => ?_)
    apply SliceExtension.hom_ext
    rw [SliceExtension.comp_val, SliceExtension.comp_val,
      SliceExtension.eqToHom_val, SliceExtension.eqToHom_val]
    let hxs := hCG_obj x.snd.1
      (HodgeAtoms.sliceExtensionActionGroupPoint hG hS V.as.unop x)
    let hys := hCG_obj y.snd.1
      (HodgeAtoms.sliceExtensionActionGroupPoint hG hS V.as.unop y)
    refine (CategoryTheory.conj_eqToHom_iff_heq
      (((sliceMapFib p₀ V.as.unop).map
        (act.fiberMap φ.snd (HodgeAtoms.sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ))).1)
      (((sliceMapFib p₀ V.as.unop).map φ.snd).1) hxs hys).mpr ?_
    have hL := HodgeAtoms.Stack.sliceMapFib_map_val p₀ V.as.unop
      (act.fiberMap φ.snd (HodgeAtoms.sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ))
    have hR := HodgeAtoms.Stack.sliceMapFib_map_val p₀ V.as.unop φ.snd
    exact hL.trans ((hCG_map φ.snd.1
      (HodgeAtoms.sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ)).trans hR.symm)
  · intro V W v x
    let k : W.as.unop ⟶ V.as.unop := v.as.unop
    let g := HodgeAtoms.sliceExtensionActionGroupPoint hG hS V.as.unop x
    let x' := ((groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map v).toFunctor.obj x
    let g' := HodgeAtoms.sliceExtensionActionGroupPoint hG hS W.as.unop x'
    have h_pull : HEq ((yonedaGrp.obj T).map
        (Over.homMk (k ≫ eqToHom x.snd.2.symm) (by
          rcases x.snd with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V.as.unop at hleft
          subst U
          change (k ≫ eqToHom (rfl : V.as.unop = V.as.unop)) ≫ fU = k ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull k).obj x.snd).1.base ⟶ x.snd.1.base).op g) g' :=
      HodgeAtoms.sliceExtensionActionGroupPoint_pull_heq hG hS v x
    have h_act : act.fiberObj ((SliceExtension.pull k).obj x.snd) g' =
        (SliceExtension.pull k).obj (act.fiberObj x.snd g) :=
      (act.fiber_pull_obj_of_eq k x.snd rfl g g' h_pull).symm
    have h_g : (yonedaGrp.obj T).map (sCart[F, k, x.snd]).base.op g = g' := by
      have h_base : (sCart[F, k, x.snd]).base =
          (Over.homMk (k ≫ eqToHom x.snd.2.symm) (by
            rcases x.snd with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
            change U = V.as.unop at hleft
            subst U
            change (k ≫ eqToHom (rfl : V.as.unop = V.as.unop)) ≫ fU = k ≫ fU
            rw [eqToHom_refl, Category.comp_id]) :
            ((SliceExtension.pull k).obj x.snd).1.base ⟶ x.snd.1.base) := by
        rcases x.snd with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
        change U = V.as.unop at hleft
        cases hleft
        apply Over.OverMorphism.ext
        simp
      have hmap := congrArg (fun m => (yonedaGrp.obj T).map m.op g) h_base
      exact hmap.trans (eq_of_heq h_pull)
    have hnatt := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (HodgeAtoms.sliceExtensionActionMorphism hG hS act)
      (HodgeAtoms.Stack.sliceExtensionMap p₀) v x
    have hnatt' := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor T.X
        (HodgeAtoms.Stack.StackOver.ofSlice F hG hS))
      (HodgeAtoms.Stack.sliceExtensionMap p₀) v x
    erw [hnatt, hnatt']
    have hA_nat :
        ((HodgeAtoms.sliceExtensionActionMorphism hG hS act).naturality v).hom.toNatTrans.app x =
          eqToHom h_act := rfl
    have hS_nat :
        ((HodgeAtoms.Stack.sliceExtensionMap p₀).naturality v).hom.toNatTrans.app
          (((HodgeAtoms.sliceExtensionActionMorphism hG hS act).app V).toFunctor.obj x) =
          sliceMapPsi p₀ k (act.fiberObj x.snd g) := rfl
    have hS_nat2 :
        ((HodgeAtoms.Stack.sliceExtensionMap p₀).naturality v).hom.toNatTrans.app
          (((HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor T.X
            (HodgeAtoms.Stack.StackOver.ofSlice F hG hS)).app V).toFunctor.obj x) =
          sliceMapPsi p₀ k x.snd := rfl
    have hProj_nat :
        (((HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor T.X
          (HodgeAtoms.Stack.StackOver.ofSlice F hG hS)).naturality v).hom.toNatTrans.app x) =
          𝟙 x'.snd := rfl
    erw [hA_nat, hS_nat, hProj_nat, hS_nat2]
    erw [CategoryTheory.eqToHom_map, CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    let aF : (totalProj F).Fiber V.as.unop := act.fiberObj x.snd g
    let bF : (totalProj B).Fiber V.as.unop :=
      (sliceMapFib p₀ V.as.unop).obj aF
    let yB : (totalProj B).Fiber V.as.unop :=
      (sliceMapFib p₀ V.as.unop).obj x.snd
    have hInner : bF = yB := Subtype.ext (hCG_obj x.snd.1 g)
    have hDom :
        ((HodgeAtoms.Stack.sliceExtensionMap p₀).app W).toFunctor.obj
            (act.fiberObj ((SliceExtension.pull k).obj x.snd) g') =
          ((HodgeAtoms.Stack.sliceExtensionMap p₀).app W).toFunctor.obj x'.snd :=
      Subtype.ext (hCG_obj ((SliceExtension.pull k).obj x.snd).1 g')
    have hCod : (SliceExtension.pull k).obj bF =
        (SliceExtension.pull k).obj yB := congrArg (SliceExtension.pull k).obj hInner
    have hcartEq : ∀ (xx yy : (totalProj B).Fiber V.as.unop) (e : xx = yy),
        eqToHom (congrArg Subtype.val
          (congrArg (fun z => (SliceExtension.pull k).obj z) e).symm) ≫
          sCart[B, k, xx] =
        sCart[B, k, yy] ≫ eqToHom (congrArg Subtype.val e.symm) := by
      intro xx yy e
      cases e
      simp
    have hLHScomp :
        (eqToHom (congrArg
            ((HodgeAtoms.Stack.sliceExtensionMap p₀).app W).toFunctor.obj h_act) ≫
          sliceMapPsi p₀ k aF).1 ≫ sCart[B, k, bF] =
        (Pseudofunctor.CoGrothendieck.map p₀).map
          (act.totalMap (sCart[F, k, x.snd]) h_g) := by
      rw [SliceExtension.comp_val, SliceExtension.eqToHom_val]
      have hEqVal : eqToHom (congrArg Subtype.val
          (congrArg ((HodgeAtoms.Stack.sliceExtensionMap p₀).app W).toFunctor.obj h_act)) =
          (Pseudofunctor.CoGrothendieck.map p₀).map (eqToHom (congrArg Subtype.val h_act)) := by
        rw [CategoryTheory.eqToHom_map]
      rw [hEqVal, Category.assoc]
      rw [hslice F B p₀ k aF]
      rw [← Functor.map_comp]
      congr 1
      exact hTotalMapCart x.snd k g g' h_g h_act
    have hRHScomp :
        (((eqToHom hDom ≫ sliceMapPsi p₀ k x.snd ≫ eqToHom hCod.symm).1) ≫
          sCart[B, k, bF]) =
        eqToHom (hCG_obj ((SliceExtension.pull k).obj x.snd).1 g') ≫
          (Pseudofunctor.CoGrothendieck.map p₀).map (sCart[F, k, x.snd]) ≫
          eqToHom (hCG_obj x.snd.1 g).symm := by
      rw [SliceExtension.comp_val, SliceExtension.comp_val,
        SliceExtension.eqToHom_val, SliceExtension.eqToHom_val]
      simp only [Category.assoc]
      have hcodval : congrArg Subtype.val hCod.symm =
          congrArg Subtype.val
            (congrArg (fun z => (SliceExtension.pull k).obj z) hInner).symm := rfl
      rw [hcodval, hcartEq bF yB hInner]
      conv_lhs =>
        enter [2]
        rw [← Category.assoc]
      rw [hslice F B p₀ k x.snd]
    have hmapEq := (CategoryTheory.conj_eqToHom_iff_heq
      ((Pseudofunctor.CoGrothendieck.map p₀).map
        (act.totalMap (sCart[F, k, x.snd]) h_g))
      ((Pseudofunctor.CoGrothendieck.map p₀).map (sCart[F, k, x.snd]))
      (hCG_obj ((SliceExtension.pull k).obj x.snd).1 g')
      (hCG_obj x.snd.1 g)).mpr (hCG_map (sCart[F, k, x.snd]) h_g)
    refine (CategoryTheory.conj_eqToHom_iff_heq _ _ hDom hCod).mp ?_
    apply SliceExtension.ext_of_cart k (sCart[B, k, bF])
    rw [hLHScomp, hRHScomp]
    exact hmapEq

end HodgeAtoms.Stack
