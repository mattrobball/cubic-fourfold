module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliProperness.ModuliSpaceProper
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_isomSpace_iso_spaceRestriction
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import StacksFrontier.AlgebraicGeometry.Stacks.InertiaAutomorphismCriterion
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductClopenSubspaces
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteSchemeCoverChartSquares
import StacksFrontier.AlgebraicGeometry.Quot.PicardForgetTrivializationRepresentable

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

attribute [local instance] CategoryTheory.uliftCategory

/-- Finiteness of inertia is preserved by restriction to the bounded big fppf site. -/
@[blueprint "def.stack_layer.stacks_bridge.finite_inertia_restriction"]
theorem isFinite_inertiaProjection_toAlgebraicStack {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (hXalg : IsAlgebraicStack X.X)
    (hAX : ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hI : HasFiniteInertia X.X.toSchPseudofunctor) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFinite B S hS
      (Stacks.AlgebraicGeometry.Stack.inertiaProjectionAlgebraicStacks B S hS
        (toAlgebraicStack.{u, w} B S hS X hXalg hAX)) := by
  rw [toAlgebraicStack_eq]
  let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS :=
    ⟨toCatFiberedInGroupoids B S hS X,
      isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS X hXalg hAX⟩
  change Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFinite B S hS
    (Stacks.AlgebraicGeometry.Stack.inertiaProjectionAlgebraicStacks B S hS Xb)
  refine ⟨Stacks.AlgebraicGeometry.Stack.isRepresentableByAlgebraicSpaces_inertiaProjection_of_isAlgebraicStack.{u, u, u, w}
    B S hS Xb.val Xb.property, ?_⟩
  intro U y hy F hF hE
  have : Xb.val.val.p.IsFibered := Xb.val.isFiberedInGroupoids.isFibered
  -- The fibre of the inertia projection is the automorphism space of the point.
  obtain ⟨iF⟩ := Stacks.AlgebraicGeometry.Stack.nonempty_iso_isomSpace_of_inertia B S hS Xb U y hy F hE
  let x := Stacks.CategoryTheory.Functor.sliceValue Xb.val.val.p U y hy
  let G := toCatFiberedInGroupoidsToObj B S hS X
  obtain ⟨β, hβ⟩ : ∃ β : ToBigFppfObj B S hS X, G.obj x.val = β := ⟨_, rfl⟩
  have hb : β.base = U := by
    rw [← toBigFppfProj_obj B S hS X β, ← hβ]
    exact (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS X) x.val).trans
      x.property
  obtain ⟨⟨T, b⟩, hbstr⟩ := β
  dsimp only at hb
  subst T
  let a := pointTrans X.X.toSchPseudofunctor U.left.obj b
  let b' := (a.app (.mk (op U.left.obj))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)
  have e₀ : b ≅ b' :=
    (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).symm.app b
  have hbstr' : X.str b' = U.hom.hom := (hom_eq (yoneda.obj S)
    ((X.toBase.app (.mk (op U.left.obj))).toFunctor.map e₀.inv)).trans hbstr
  let bObj := toCatFiberedInGroupoidsObj B S hS (⟨⟨U, b⟩, hbstr⟩ : ToBigFppfObj B S hS X)
  have hobj : G.obj x.val = G.obj bObj := by
    rw [toCatFiberedInGroupoidsToObj_obj]
    exact hβ
  let iObj : x.val ≅ bObj := G.preimageIso (eqToIso hobj)
  have hiObj : Xb.val.val.p.IsHomLift (𝟙 U) iObj.hom := by
    refine IsHomLift.of_fac' Xb.val.val.p _ _ x.property
      (toCatFiberedInGroupoids_p_obj B S hS _) ?_
    change (toCatFiberedInGroupoids B S hS X).val.p.map iObj.hom = _
    have hmap := Functor.congr_hom
      (toCatFiberedInGroupoidsToObj_comp_proj B S hS X).symm iObj.hom
    have hmG : G.map iObj.hom = eqToHom hobj := by simp [iObj]
    rw [Functor.comp_map, hmG, eqToHom_map] at hmap
    rw [hmap]
    simp only [Category.id_comp, eqToHom_trans]
  obtain ⟨φ, hφ⟩ := (toCatFiberedInGroupoids_exists_isHomLift_id_iff
    B S hS (𝒳 := X) b b' hbstr hbstr').mpr ⟨e₀⟩
  let m : x.val ⟶ toCatFiberedInGroupoidsObj B S hS ⟨⟨U, b'⟩, hbstr'⟩ :=
    iObj.hom ≫ φ
  have hm : Xb.val.val.p.IsHomLift (𝟙 U) m := by
    have := hiObj
    have := hφ
    exact CategoryTheory.IsHomLift.comp_lift_id_right' Xb.val.val.p (𝟙 U) iObj.hom U φ
  have := hm
  have : Xb.val.val.p.IsStronglyCartesian (𝟙 U) m :=
    Xb.val.isFiberedInGroupoids.isStronglyCartesian_homLift (𝟙 U) m
  have : IsIso m := Functor.IsStronglyCartesian.isIso_of_base_isIso Xb.val.val.p (𝟙 U) m
  obtain ⟨R, -⟩ := (hXalg.diagonal U.left.obj a).2.2 U.left.obj a
  obtain ⟨iR⟩ := isomSpace_iso_spaceRestriction_isomSpace B S hS X U x x a a
    hbstr' hbstr' (asIso m) (asIso m) hm hm R
  -- The finite scheme representing the automorphism space lies in the same site.
  have hfin := hI U.left.obj a R
  obtain ⟨W, q, i, hpb⟩ := hfin.1 (𝟙 (yoneda.obj U.left.obj))
  have hq : IsFinite q := hfin.2 _ _ _ hpb
  have := hq
  have hW : B.Contains W := Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact q
    U.left.property
  have : IsIso i := hpb.isIso_fst_of_isIso
  let V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property := Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hW q
  let iV : yoneda.obj V ⟶
      (spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor :=
    { app T := ↾fun k => ⟨i.app (op T.unop.left.obj) k.left.hom,
        (mem_spaceRestriction_iff B U.left.obj U.left.property R.isomSpace R.isomToBase T _).2
          ((congrArg (fun n => n.app (op T.unop.left.obj) k.left.hom) hpb.w).trans
            (congrArg (fun n => n.hom) (Over.w k)))⟩
      naturality T T' f := by
        apply ConcreteCategory.hom_ext
        intro k
        apply Subtype.ext
        exact NatTrans.naturality_apply i f.unop.left.hom.op k.left.hom }
  have hV (T : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ) :
      Function.Bijective (iV.app T) := by
    have hi := (CategoryTheory.isIso_iff_bijective (i.app (op T.unop.left.obj))).mp inferInstance
    refine ⟨fun k l h => Over.OverMorphism.ext (ObjectProperty.hom_ext _
      (hi.1 (congrArg Subtype.val h))), ?_⟩
    intro z
    obtain ⟨k, hk⟩ := hi.2 z.1
    have hstruct := (mem_spaceRestriction_iff B U.left.obj U.left.property
      R.isomSpace R.isomToBase T _).1 z.property
    have hkq : k ≫ q = T.unop.hom.hom := by
      rw [← hk] at hstruct
      exact (congrArg (fun n => n.app (op T.unop.left.obj) k) hpb.w).symm.trans hstruct
    let k' : T.unop ⟶ V := Over.homMk (ObjectProperty.homMk k)
      (ObjectProperty.hom_ext _ hkq)
    exact ⟨k', Subtype.ext hk⟩
  have := (NatTrans.isIso_iff_isIso_app iV).2
    (fun T => (CategoryTheory.isIso_iff_bijective (iV.app T)).2 (hV T))
  let P : MorphismProperty (Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) := fun _ _ g => Stacks.AlgebraicGeometry.Space.IsFinite B S hS g.hom
  have : P.RespectsIso := MorphismProperty.RespectsIso.mk P
    (by
      intro A C _ e f hf
      let e' : A.obj ≅ C.obj := (ObjectProperty.ι _).mapIso e
      exact Stacks.AlgebraicGeometry.Space.isFinite_isIso_comp e'.hom hf)
    (by
      intro _ C D e f hf
      let e' : C.obj ≅ D.obj := (ObjectProperty.ι _).mapIso e
      change Stacks.AlgebraicGeometry.Space.IsFinite B S hS (f.hom ≫ e'.hom)
      intro T hT ξ
      obtain ⟨A, p, j, hA, hp, hsq⟩ := hf T hT (ξ ≫ e'.inv)
      exact ⟨A, p, j, hA, hp,
        hsq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e'
          (by simp) (by simp) (by simp) (by simp)⟩)
  apply Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_of_iso_yoneda B S hS P U F hF V
    (iF ≪≫ iR ≪≫ (asIso iV).symm)
  exact (Stacks.AlgebraicGeometry.Space.isFinite_yoneda_map_iff B S hS _).mpr hq

end HodgeAtoms.Stack.StacksBridge
