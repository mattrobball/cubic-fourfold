module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.terminalized_quotient_descent_data
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A descent datum of quotient objects induces one for a terminal target by retaining its
torsors and transporting its transition maps. -/
@[blueprint "slice_descent_terminalized_data"]
theorem quotientSlice_terminalizedDescentData
    (G P Q : Over S) [GrpObj G] [ModObj G P] [ModObj G Q]
    (hQ : IsTerminal Q) {T : Over S} {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (D : (quotientSlice G P).DescentData f) :
    TerminalizedQuotientDescentData G P Q hQ U f D := by
  let terminalizeObj : {T : Over S} → QuotientStackObj G P T → QuotientStackObj G Q T :=
    fun {T} x =>
      { E := x.E
        π := x.π
        act := x.act
        isTorsor := x.isTorsor
        eps := hQ.from x.E
        isEquivariant := ⟨hQ.hom_ext _ _⟩ }
  let terminalizeHom {T : Over S} {x y : QuotientStackObj G P T} (g : x ⟶ y) :
      terminalizeObj x ⟶ terminalizeObj y :=
    { u := g.u
      overT := g.overT
      isIso := g.isIso
      equivariant := g.equivariant
      commutes := hQ.hom_ext _ _ }
  let terminalizeFunctor (T : Over S) : QuotientStackObj G P T ⥤ QuotientStackObj G Q T :=
    { obj := terminalizeObj
      map := fun g => terminalizeHom g
      map_id := by intro x; apply QuotientStackHom.ext; rfl
      map_comp := by intro x y z g₁ g₂; apply QuotientStackHom.ext; rfl }
  let terminalizePullbackIso {T T' : Over S} (t : T' ⟶ T) (x : QuotientStackObj G P T) :
      terminalizeObj ((QuotientStack.pullbackFunctor t).obj x) ≅
        (QuotientStack.pullbackFunctor t).obj (terminalizeObj x) :=
    eqToIso (by
      cases x
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj])
  have hEqToHom_u : ∀ {T' : Over S} {x y : QuotientStackObj G Q T'} (h : x = y),
      (eqToHom h).u = eqToHom (congrArg QuotientStackObj.E h) := by
    rintro T' x _ rfl
    rfl
  have hIso_hom_u : ∀ {T₁ T₂ : Over S} (t : T₂ ⟶ T₁) (x : QuotientStackObj G P T₁),
      (terminalizePullbackIso t x).hom.u = 𝟙 (pullback x.π t) := by
    intro T₁ T₂ t x
    have h : terminalizeObj ((QuotientStack.pullbackFunctor t).obj x) =
        (QuotientStack.pullbackFunctor t).obj (terminalizeObj x) := by
      cases x
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj]
    exact (hEqToHom_u h).trans rfl
  have hIso_inv_u : ∀ {T₁ T₂ : Over S} (t : T₂ ⟶ T₁) (x : QuotientStackObj G P T₁),
      (terminalizePullbackIso t x).inv.u = 𝟙 (pullback x.π t) := by
    intro T₁ T₂ t x
    have h : (QuotientStack.pullbackFunctor t).obj (terminalizeObj x) =
        terminalizeObj ((QuotientStack.pullbackFunctor t).obj x) := by
      cases x
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj]
    exact (hEqToHom_u h).trans rfl
  let xObj (i : I) : QuotientStackObj G P (U i) := D.obj i
  let dHom {Y : Over S} (q : Y ⟶ T) {i₁ i₂ : I} (f₁ : Y ⟶ U i₁) (f₂ : Y ⟶ U i₂)
      (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
      (QuotientStack.pullbackFunctor f₁).obj (xObj i₁) ⟶
        (QuotientStack.pullbackFunctor f₂).obj (xObj i₂) :=
    D.hom q f₁ f₂ hf₁ hf₂
  have hDQHom_u : ∀ {Y : Over S} (q : Y ⟶ T) {i₁ i₂ : I} (f₁ : Y ⟶ U i₁) (f₂ : Y ⟶ U i₂)
      (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
      ((terminalizePullbackIso f₁ (xObj i₁)).inv ≫
        (terminalizeFunctor Y).map (dHom q f₁ f₂ hf₁ hf₂) ≫
        (terminalizePullbackIso f₂ (xObj i₂)).hom).u =
      (dHom q f₁ f₂ hf₁ hf₂).u := by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    change (terminalizePullbackIso f₁ (xObj i₁)).inv.u ≫
        (dHom q f₁ f₂ hf₁ hf₂).u ≫
        (terminalizePullbackIso f₂ (xObj i₂)).hom.u = (dHom q f₁ f₂ hf₁ hf₂).u
    rw [hIso_inv_u, hIso_hom_u]
    exact (Category.id_comp _).trans (Category.comp_id _)
  let DQ : (quotientSlice G Q).DescentData f :=
    { obj := fun i => terminalizeObj (xObj i)
      hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ =>
        (terminalizePullbackIso f₁ (xObj i₁)).inv ≫
        (terminalizeFunctor Y).map (dHom q f₁ f₂ hf₁ hf₂) ≫
        (terminalizePullbackIso f₂ (xObj i₂)).hom
      pullHom_hom := by
        intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        subst hgf₁ hgf₂ hq
        have hD := congrArg QuotientStackHom.u
          (D.pullHom_hom g q (g ≫ q) rfl f₁ f₂ hf₁ hf₂ (g ≫ f₁) (g ≫ f₂) rfl rfl)
        apply QuotientStackHom.ext
        dsimp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at hD ⊢
        simp only [Pseudofunctor.mapComp'_eq_mapComp] at hD ⊢
        change (((quotientSlice G Q).mapComp f₁.op.toLoc g.op.toLoc).hom.toNatTrans.app _).u ≫
            (((quotientSlice G Q).map g.op.toLoc).toFunctor.map
              ((terminalizePullbackIso f₁ (xObj i₁)).inv ≫
                (terminalizeFunctor Y).map (dHom q f₁ f₂ hf₁ hf₂) ≫
                (terminalizePullbackIso f₂ (xObj i₂)).hom)).u ≫
            (((quotientSlice G Q).mapComp f₂.op.toLoc g.op.toLoc).inv.toNatTrans.app _).u =
          ((terminalizePullbackIso (g ≫ f₁) (xObj i₁)).inv ≫
            (terminalizeFunctor Y').map (dHom (g ≫ q) (g ≫ f₁) (g ≫ f₂) _ _) ≫
            (terminalizePullbackIso (g ≫ f₂) (xObj i₂)).hom).u
        rw [hDQHom_u]
        have hmap_u :
            (((quotientSlice G Q).map g.op.toLoc).toFunctor.map
              ((terminalizePullbackIso f₁ (xObj i₁)).inv ≫
                (terminalizeFunctor Y).map (dHom q f₁ f₂ hf₁ hf₂) ≫
                (terminalizePullbackIso f₂ (xObj i₂)).hom)).u =
            (((quotientSlice G P).map g.op.toLoc).toFunctor.map (dHom q f₁ f₂ hf₁ hf₂)).u := by
          apply pullback.hom_ext
          · exact (pullback.lift_fst _ _ _).trans
              ((congrArg (pullback.fst _ _ ≫ ·) (hDQHom_u q f₁ f₂ hf₁ hf₂)).trans
                (pullback.lift_fst _ _ _).symm)
          · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
        rw [hmap_u]
        exact hD
      hom_self := by
        intro Y q i g hg
        have hD := congrArg QuotientStackHom.u (D.hom_self q g hg)
        apply QuotientStackHom.ext
        exact (hDQHom_u q g g hg hg).trans hD
      hom_comp := by
        intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
        have hD := congrArg QuotientStackHom.u (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃)
        apply QuotientStackHom.ext
        change ((terminalizePullbackIso f₁ (xObj i₁)).inv ≫
              (terminalizeFunctor Y).map (dHom q f₁ f₂ hf₁ hf₂) ≫
              (terminalizePullbackIso f₂ (xObj i₂)).hom).u ≫
            ((terminalizePullbackIso f₂ (xObj i₂)).inv ≫
              (terminalizeFunctor Y).map (dHom q f₂ f₃ hf₂ hf₃) ≫
              (terminalizePullbackIso f₃ (xObj i₃)).hom).u =
          ((terminalizePullbackIso f₁ (xObj i₁)).inv ≫
            (terminalizeFunctor Y).map (dHom q f₁ f₃ hf₁ hf₃) ≫
            (terminalizePullbackIso f₃ (xObj i₃)).hom).u
        rw [hDQHom_u, hDQHom_u, hDQHom_u]
        exact hD }
  refine ⟨DQ, fun _ => rfl, ?_⟩
  intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  change (terminalizePullbackIso f₁ (xObj i₁)).inv ≫
      (terminalizeFunctor Y).map (dHom q f₁ f₂ hf₁ hf₂) ≫
      (terminalizePullbackIso f₂ (xObj i₂)).hom =
    ((quotientSlice G Q).map f₁.op.toLoc).toFunctor.map (eqToHom rfl) ≫
      (terminalizePullbackIso f₁ (xObj i₁)).inv ≫
      (terminalizeFunctor Y).map (dHom q f₁ f₂ hf₁ hf₂) ≫
      (terminalizePullbackIso f₂ (xObj i₂)).hom ≫
      ((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (eqToHom rfl)
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
