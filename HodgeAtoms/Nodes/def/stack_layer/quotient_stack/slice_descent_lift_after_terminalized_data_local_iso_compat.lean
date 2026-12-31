module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.terminalized_quotient_descent_data

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Local quotient-stack isomorphisms lying over the specified isomorphism of terminalized data
satisfy the descent compatibility equation. -/
@[blueprint "slice_descent_lift_after_terminalized_data_local_iso_compat"]
theorem quotientSlice_liftAfterTerminalizedData_localIsoCompat
    (G P Q : Over S) [GrpObj G] [ModObj G P] [ModObj G Q]
    (hQ : IsTerminal Q) {T : Over S} {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (D : (quotientSlice G P).DescentData f)
    (hTerm : TerminalizedQuotientDescentData G P Q hQ U f D)
    (y : QuotientStackObj G Q T)
    (hIso : ((quotientSlice G Q).toDescentData f).obj y ≅ Classical.choose hTerm)
    (eps : y.E ⟶ P) (hEquiv : letI := y.act; IsModHom G eps)
    (hLocal :
      let DQ := Classical.choose hTerm
      let hObj := Classical.choose (Classical.choose_spec hTerm)
      let x : QuotientStackObj G P T :=
        { E := y.E
          π := y.π
          act := y.act
          isTorsor := y.isTorsor
          eps := eps
          isEquivariant := hEquiv }
      ∀ i, ∃ e : pullbackObj (f i) x ≅ D.obj i,
        e.hom.u = (hIso.hom.hom i).u ≫ eqToHom (congrArg QuotientStackObj.E (hObj i))) :
    let DQ := Classical.choose hTerm
    let hObj := Classical.choose (Classical.choose_spec hTerm)
    let x : QuotientStackObj G P T :=
      { E := y.E
        π := y.π
        act := y.act
        isTorsor := y.isTorsor
        eps := eps
        isEquivariant := hEquiv }
    let e : ∀ i, pullbackObj (f i) x ≅ D.obj i :=
      fun i => Classical.choose (hLocal i)
    ∀ (Y : Over S) (q : Y ⟶ T) (i₁ i₂ : I)
      (f₁ : Y ⟶ U i₁) (f₂ : Y ⟶ U i₂)
      (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
      ((quotientSlice G P).map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
          D.hom q f₁ f₂ hf₁ hf₂ =
        (((quotientSlice G P).toDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂ ≫
          ((quotientSlice G P).map f₂.op.toLoc).toFunctor.map (e i₂).hom := by
  intro DQ hObj x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  have hHom := Classical.choose_spec (Classical.choose_spec hTerm)
  have he : ∀ i, (e i).hom.u =
      (hIso.hom.hom i).u ≫ eqToHom (congrArg QuotientStackObj.E (hObj i)) :=
    fun i => Classical.choose_spec (hLocal i)
  have hEqToHom_u : ∀ {T' : Over S} {a b : QuotientStackObj G Q T'} (h : a = b),
      (eqToHom h).u = eqToHom (congrArg QuotientStackObj.E h) := by
    rintro T' a _ rfl
    rfl
  have hmapComp'_hom_u : ∀ {A B C : Over S} (g₁ : B ⟶ A) (g₂ : C ⟶ B) (g₃ : C ⟶ A)
      (hg : g₂ ≫ g₁ = g₃) (xA : QuotientStackObj G P A) (yA : QuotientStackObj G Q A)
      (hE : xA.E = yA.E) (hπ : HEq xA.π yA.π),
      HEq (((quotientSlice G P).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).hom.toNatTrans.app xA).u
          (((quotientSlice G Q).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).hom.toNatTrans.app yA).u := by
    rintro A B C g₁ g₂ _ rfl ⟨EA, πA, actA, tA, epsA, eqA⟩ ⟨EB, πB, actB, tB, epsB, eqB⟩ rfl hπ
    cases hπ
    rfl
  have hmapComp'_inv_u : ∀ {A B C : Over S} (g₁ : B ⟶ A) (g₂ : C ⟶ B) (g₃ : C ⟶ A)
      (hg : g₂ ≫ g₁ = g₃) (xA : QuotientStackObj G P A) (yA : QuotientStackObj G Q A)
      (hE : xA.E = yA.E) (hπ : HEq xA.π yA.π),
      HEq (((quotientSlice G P).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).inv.toNatTrans.app xA).u
          (((quotientSlice G Q).mapComp' g₁.op.toLoc g₂.op.toLoc g₃.op.toLoc
            (by rw [← hg]; rfl)).inv.toNatTrans.app yA).u := by
    rintro A B C g₁ g₂ _ rfl ⟨EA, πA, actA, tA, epsA, eqA⟩ ⟨EB, πB, actB, tB, epsB, eqB⟩ rfl hπ
    cases hπ
    rfl
  have hofObj_u :
      ((((quotientSlice G P).toDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂).u =
        ((((quotientSlice G Q).toDescentData f).obj y).hom q f₁ f₂ hf₁ hf₂).u := by
    change (((quotientSlice G P).mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc _).inv.toNatTrans.app x).u ≫
        (((quotientSlice G P).mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc _).hom.toNatTrans.app x).u =
      (((quotientSlice G Q).mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc _).inv.toNatTrans.app y).u ≫
        (((quotientSlice G Q).mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc _).hom.toNatTrans.app y).u
    have h1 := eq_of_heq (hmapComp'_inv_u (f i₁) f₁ q hf₁ x y rfl HEq.rfl)
    have h2 := eq_of_heq (hmapComp'_hom_u (f i₂) f₂ q hf₂ x y rfl HEq.rfl)
    rw [h1, h2]
  have hcomm := hIso.hom.comm q f₁ f₂ hf₁ hf₂
  have hDQ := hHom Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  rw [hDQ] at hcomm
  have hcomm' := congrArg (· ≫ ((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (eqToHom (hObj i₂))) hcomm
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id] at hcomm'
  have hcomm_u := congrArg QuotientStackHom.u hcomm'
  have hcomp_f₁ :
      (((quotientSlice G Q).map f₁.op.toLoc).toFunctor.map (hIso.hom.hom i₁ ≫ eqToHom (hObj i₁))).u =
      (((quotientSlice G P).map f₁.op.toLoc).toFunctor.map (e i₁).hom).u := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans
        ((congrArg (pullback.fst _ _ ≫ ·) (by
          change (hIso.hom.hom i₁).u ≫ (eqToHom (hObj i₁)).u = (e i₁).hom.u
          rw [hEqToHom_u (hObj i₁), ← he i₁])).trans
          (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have hcomp_f₂ :
      (((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (hIso.hom.hom i₂ ≫ eqToHom (hObj i₂))).u =
      (((quotientSlice G P).map f₂.op.toLoc).toFunctor.map (e i₂).hom).u := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans
        ((congrArg (pullback.fst _ _ ≫ ·) (by
          change (hIso.hom.hom i₂).u ≫ (eqToHom (hObj i₂)).u = (e i₂).hom.u
          rw [hEqToHom_u (hObj i₂), ← he i₂])).trans
          (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  let terminalizeObj : {T' : Over S} → QuotientStackObj G P T' → QuotientStackObj G Q T' :=
    fun {T'} z =>
      { E := z.E
        π := z.π
        act := z.act
        isTorsor := z.isTorsor
        eps := hQ.from z.E
        isEquivariant := ⟨hQ.hom_ext _ _⟩ }
  let terminalizePullbackIso {T₁ T₂ : Over S} (t : T₂ ⟶ T₁) (z : QuotientStackObj G P T₁) :
      terminalizeObj ((QuotientStack.pullbackFunctor t).obj z) ≅
        (QuotientStack.pullbackFunctor t).obj (terminalizeObj z) :=
    eqToIso (by
      cases z
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj])
  have hIso_hom_u : ∀ {T₁ T₂ : Over S} (t : T₂ ⟶ T₁) (z : QuotientStackObj G P T₁),
      (terminalizePullbackIso t z).hom.u = 𝟙 (pullback z.π t) := by
    intro T₁ T₂ t z
    have h : terminalizeObj ((QuotientStack.pullbackFunctor t).obj z) =
        (QuotientStack.pullbackFunctor t).obj (terminalizeObj z) := by
      cases z
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj]
    exact (hEqToHom_u h).trans rfl
  have hIso_inv_u : ∀ {T₁ T₂ : Over S} (t : T₂ ⟶ T₁) (z : QuotientStackObj G P T₁),
      (terminalizePullbackIso t z).inv.u = 𝟙 (pullback z.π t) := by
    intro T₁ T₂ t z
    have h : (QuotientStack.pullbackFunctor t).obj (terminalizeObj z) =
        terminalizeObj ((QuotientStack.pullbackFunctor t).obj z) := by
      cases z
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj]
    exact (hEqToHom_u h).trans rfl
  have hcomm_u' :
      (((quotientSlice G Q).map f₁.op.toLoc).toFunctor.map (hIso.hom.hom i₁ ≫ eqToHom (hObj i₁))).u ≫
        (terminalizePullbackIso f₁ (D.obj i₁)).inv.u ≫
        (D.hom q f₁ f₂ hf₁ hf₂).u ≫
        (terminalizePullbackIso f₂ (D.obj i₂)).hom.u ≫
        𝟙 _ =
      ((((quotientSlice G Q).toDescentData f).obj y).hom q f₁ f₂ hf₁ hf₂).u ≫
        (((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (hIso.hom.hom i₂ ≫ eqToHom (hObj i₂))).u :=
    hcomm_u
  rw [hIso_inv_u, hIso_hom_u] at hcomm_u'
  simp only [Category.comp_id] at hcomm_u'
  apply QuotientStackHom.ext
  change (((quotientSlice G P).map f₁.op.toLoc).toFunctor.map (e i₁).hom).u ≫
      (D.hom q f₁ f₂ hf₁ hf₂).u =
    ((((quotientSlice G P).toDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂).u ≫
      (((quotientSlice G P).map f₂.op.toLoc).toFunctor.map (e i₂).hom).u
  rw [hofObj_u, ← hcomp_f₁, ← hcomp_f₂]
  exact hcomm_u'

end HodgeAtoms.Stack
