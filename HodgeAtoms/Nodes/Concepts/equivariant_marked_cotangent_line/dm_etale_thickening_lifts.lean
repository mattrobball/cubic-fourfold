module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_lift_object
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A representable étale chart of a stack by a scheme lifts points along square-zero
thickenings: a point of the stack on the thickening whose restriction is lifted to the chart
has a lift on the thickening, compatible with the given one. -/
@[blueprint "dm_etale_thickening_lifts"]
theorem etaleStackPoint_exists_lift {A : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (w : StackInGroupoids.Hom (schemeStack A) Z)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w) {T0 T : Scheme.{u}} (j : T0 ⟶ T)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    (x0 : (schemeStack A).toSchPseudofunctor.obj (.mk (op T0)))
    (y : Z.toSchPseudofunctor.obj (.mk (op T)))
    (τ : (w.app (.mk (op T0))).toFunctor.obj x0 ≅
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y) :
    ∃ (x : (schemeStack A).toSchPseudofunctor.obj (.mk (op T)))
      (h : ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x = x0)
      (β : (w.app (.mk (op T))).toFunctor.obj x ≅ y),
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β.hom =
        (w.naturality j.op.toLoc).inv.toNatTrans.app x ≫
          eqToHom (congrArg (w.app (.mk (op T0))).toFunctor.obj h) ≫ τ.hom := by
  let i : (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).symm (𝟙 T)
  -- the morphism from `h_T` classifying `y`
  obtain ⟨t, ⟨c⟩⟩ : ∃ t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor,
      Nonempty ((t.app (.mk (op T))).toFunctor.obj i ≅ y) :=
    ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T Z).inverse.obj y,
      ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T Z).counitIso.app y⟩⟩
  obtain ⟨R, hR⟩ := ((isRepresentableWith_iff w).1 hw).2.2 T t
  let i0 := ((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj i
  let P0 : CategoricalPullback (w.app (.mk (op T0))).toFunctor (t.app (.mk (op T0))).toFunctor :=
    ⟨x0, i0, τ ≪≫ (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso c.symm ≪≫
      ((Cat.Hom.toNatIso (t.naturality j.op.toLoc)).app i).symm⟩
  have := R.isEquivalence (op T0)
  obtain ⟨σ0, ⟨m0⟩⟩ : ∃ σ0 : R.space.obj (op T0), Nonempty (R.objOf σ0 ≅ P0) := by
    refine ⟨((R.equiv (op T0)).objPreimage P0).down.as, ⟨?_⟩⟩
    rw [R.objOf_eq]
    exact (R.equiv (op T0)).objObjPreimageIso P0
  have hi0 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T0) i0 = j := by
    refine (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj j.op.toLoc i).trans ?_
    simp only [i, Equiv.apply_symm_apply]
    exact Category.comp_id j
  have hσ0 : R.toBase.app (op T0) σ0 = j := by
    rw [SpaceRep.toBase_app]
    have hm : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T0) (R.objOf σ0).snd =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T0) i0 :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) m0.hom.snd
    exact hm.trans hi0
  let q : (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ AlgSpace.ofScheme.obj T :=
    ObjectProperty.homMk R.toBase
  obtain ⟨⟨s, hs⟩, hres⟩ :=
    (HodgeAtoms.thickeningEtaleSectionBijective j hj ⟨R.space, R.isAlgebraicSpace⟩ q hR).2
      ⟨σ0, hσ0⟩
  have hs1 : R.toBase.app (op T) s = 𝟙 T := hs
  have hres1 : R.space.map j.op s = σ0 := congrArg Subtype.val hres
  have hsnd : (R.objOf s).snd = i := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).injective
    rw [← SpaceRep.toBase_app, hs1]
    simp only [i, Equiv.apply_symm_apply]
  let P1 := R.objOf s
  let M := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} w t j.op
  have n : R.objOf (R.space.map j.op s) ≅ M.obj P1 := by
    dsimp only [P1]
    rw [R.objOf_eq, R.objOf_eq]
    exact (R.naturality j.op).app
      (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨s⟩⟩)
  let e : M.obj P1 ≅ P0 := n.symm ≪≫ eqToIso (congrArg R.objOf hres1) ≪≫ m0
  have h : ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj P1.fst = x0 :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T0)).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A) e.hom.fst)
  let β : (w.app (.mk (op T))).toFunctor.obj P1.fst ≅ y :=
    P1.iso ≪≫ (t.app (.mk (op T))).toFunctor.mapIso (eqToIso hsnd) ≪≫ c
  refine ⟨P1.fst, h, β, ?_⟩
  have htwo : (M.obj P1).iso.hom =
      (w.naturality j.op.toLoc).hom.toNatTrans.app P1.fst ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map P1.iso.hom ≫
          (t.naturality j.op.toLoc).inv.toNatTrans.app P1.snd := by
    dsimp [M, TauCeti.Stack.twoFiberProduct.map]
    simp
  have hfst : e.hom.fst = eqToHom h := by
    have sd : ∀ {B : Type u} {a b : ULift.{u + 1} (Discrete B)} (p q : a ⟶ b), p = q :=
      fun _ _ => Discrete.hom_eq
    exact sd _ _
  have hsnd' : e.hom.snd =
      ((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.map (eqToHom hsnd) := by
    have sd : ∀ {B : Type u} {a b : ULift.{u + 1} (Discrete B)} (p q : a ⟶ b), p = q :=
      fun _ _ => Discrete.hom_eq
    exact sd _ _
  have hnat : (t.naturality j.op.toLoc).inv.toNatTrans.app P1.snd ≫
        (t.app (.mk (op T0))).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.map (eqToHom hsnd)) =
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          ((t.app (.mk (op T))).toFunctor.map (eqToHom hsnd)) ≫
        (t.naturality j.op.toLoc).inv.toNatTrans.app i :=
    ((t.naturality j.op.toLoc).inv.toNatTrans.naturality (eqToHom hsnd)).symm
  have hw' := e.hom.w
  rw [htwo, hfst, hsnd'] at hw'
  have hw'' : (w.app (.mk (op T0))).toFunctor.map (eqToHom h) ≫
        (τ.hom ≫ (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map c.inv) ≫
          (t.naturality j.op.toLoc).inv.toNatTrans.app i =
      ((w.naturality j.op.toLoc).hom.toNatTrans.app P1.fst ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          (P1.iso.hom ≫ (t.app (.mk (op T))).toFunctor.map (eqToHom hsnd))) ≫
          (t.naturality j.op.toLoc).inv.toNatTrans.app i := by
    have hP0 : P0.iso.hom = (τ.hom ≫
          (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map c.inv) ≫
        (t.naturality j.op.toLoc).inv.toNatTrans.app i := by
      simp only [P0, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
      rfl
    rw [hP0] at hw'
    refine hw'.trans ?_
    generalize (t.app (.mk (op T))).toFunctor.map (eqToHom hsnd) = m2 at hnat ⊢
    rw [CategoryTheory.Functor.map_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (fun m => _ ≫ m)
      (Category.assoc _ _ _)).trans ((congrArg (fun m => _ ≫ _ ≫ m) hnat).trans ?_))
    exact ((Category.assoc _ _ _).trans
      (congrArg (fun m => _ ≫ m) (Category.assoc _ _ _))).symm
  have htn : IsIso ((t.naturality j.op.toLoc).inv.toNatTrans.app i) :=
    ((Cat.Hom.toNatIso (t.naturality j.op.toLoc)).app i).isIso_inv
  have h3 : (w.app (.mk (op T0))).toFunctor.map (eqToHom h) ≫
        τ.hom ≫ (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map c.inv =
      (w.naturality j.op.toLoc).hom.toNatTrans.app P1.fst ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          (P1.iso.hom ≫ (t.app (.mk (op T))).toFunctor.map (eqToHom hsnd)) := by
    rw [← cancel_mono ((t.naturality j.op.toLoc).inv.toNatTrans.app i), Category.assoc]
    exact hw''
  have hβ : β.hom = (P1.iso.hom ≫ (t.app (.mk (op T))).toFunctor.map (eqToHom hsnd)) ≫
      c.hom := by
    simp only [β, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  let N := (Cat.Hom.toNatIso (w.naturality j.op.toLoc)).app P1.fst
  have hN : (w.naturality j.op.toLoc).inv.toNatTrans.app P1.fst ≫
      (w.naturality j.op.toLoc).hom.toNatTrans.app P1.fst = 𝟙 _ := N.inv_hom_id
  have hc : (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map c.inv ≫
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map c.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, c.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [hβ, CategoryTheory.Functor.map_comp]
  have h4 := congrArg (fun m => (w.naturality j.op.toLoc).inv.toNatTrans.app P1.fst ≫ m ≫
    (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map c.hom) h3
  simp only [Category.assoc, hc, Category.comp_id, reassoc_of% hN] at h4
  exact h4.symm.trans (by rw [eqToHom_map])

end HodgeAtoms.Stack
