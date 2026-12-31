module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.move_iso
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.from_labelled.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (hG : ∀ X : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨X⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)

/-- For a stack action on a slice extension, the extracted point on the multiplication face is the product of the points on the outer and inner action faces, with the slice bases identified. -/
theorem frameProductGroupPoints
    (a : DmStackGroupAction (G := T.X) (StackOver.ofSlice F hG hs).X (StackOver.ofSlice F hG hs).toBase)
    (ha : a.smul = sliceExtensionActionMorphism hG hs act) :
    let M := StackOver.ofSlice F hG hs
    let Z := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor
    let q := groupSchemeActionProjectionPseudofunctor T.X M
    let P := map q ⋙ sliceExtensionTotalComparison F
    let t : ∀ z : Z.CoGrothendieck, (yonedaGrp.obj T).obj (op (P.obj z).base) :=
      fun z => sliceExtensionActionGroupPoint hG hs z.base z.fiber
    ∀ x : (tripDom (G := T.X) M.toBase).toSchPseudofunctor.CoGrothendieck,
      let m := (map a.mulWhisker).obj x
      let r := (map a.faceDrop).obj x
      let b := (map (a.assoc.vcomp a.actWhisker)).obj x
      ∃ g h : (yonedaGrp.obj T).obj (op (P.obj m).base),
        HEq (t b) g ∧ HEq (t r) h ∧ t m = g * h := by
  intro M Z q P t x m r b
  -- Step 1: snd coordinates. `m` and `r` have snd `x.fiber.snd`; `b` has snd the
  -- action applied to `r`.
  have hsnd_m : m.fiber.snd = x.fiber.snd :=
    congrArg (fun k => (k.app ⟨op x.base⟩).toFunctor.obj x.fiber) a.mulWhisker_snd
  have hsnd_r : r.fiber.snd = x.fiber.snd :=
    congrArg (fun k => (k.app ⟨op x.base⟩).toFunctor.obj x.fiber) a.faceDrop_snd
  have hb_snd0 : b.fiber.snd = (a.smul.app ⟨op x.base⟩).toFunctor.obj r.fiber :=
    congrArg (fun k => (k.app ⟨op x.base⟩).toFunctor.obj x.fiber)
      (equivariantLinearization_hbq S T.X a)
  have hb_snd : b.fiber.snd = act.fiberObj r.fiber.snd (t r) := by
    calc b.fiber.snd = (a.smul.app ⟨op x.base⟩).toFunctor.obj r.fiber := hb_snd0
      _ = ((sliceExtensionActionMorphism hG hs act).app ⟨op x.base⟩).toFunctor.obj r.fiber := by
            rw [ha]
      _ = act.fiberObj r.fiber.snd (t r) := rfl
  -- Step 2: fst (group) coordinates.
  have hfst_r : r.fiber.fst.down.as = x.fiber.fst.snd.down.as :=
    congrArg (fun k => ((k.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as) a.faceDrop_fst
  have hfst_b : b.fiber.fst.down.as = x.fiber.fst.fst.down.as := by
    calc b.fiber.fst.down.as
        = ((a.assoc.app ⟨op x.base⟩).toFunctor.obj x.fiber).fst.down.as :=
          congrArg (fun k => ((k.app ⟨op x.base⟩).toFunctor.obj
            ((a.assoc.app ⟨op x.base⟩).toFunctor.obj x.fiber)).down.as) a.actWhisker_fst
      _ = x.fiber.fst.fst.down.as :=
          congrArg (fun k => ((k.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as) a.assoc_fst
  have hfst_m : m.fiber.fst.down.as =
      ((Over.homMk x.fiber.fst.fst.down.as rfl :
          Over.mk (x.fiber.fst.fst.down.as ≫ T.X.hom) ⟶ T.X) *
        (Over.homMk x.fiber.fst.snd.down.as (Discrete.eq_of_hom x.fiber.fst.iso.inv) :
          Over.mk (x.fiber.fst.fst.down.as ≫ T.X.hom) ⟶ T.X)).left := by
    calc m.fiber.fst.down.as
        = ((a.mulStack.app ⟨op x.base⟩).toFunctor.obj x.fiber.fst).down.as :=
          congrArg (fun k => ((k.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as) a.mulWhisker_fst
      _ = (((groupSquareMultiplication T.X).app ⟨op x.base⟩).toFunctor.obj x.fiber.fst).down.as :=
          dmStackGroupAction_mulStack_point a ⟨op x.base⟩ x.fiber.fst
      _ = ((Over.homMk x.fiber.fst.fst.down.as rfl :
              Over.mk (x.fiber.fst.fst.down.as ≫ T.X.hom) ⟶ T.X) *
            (Over.homMk x.fiber.fst.snd.down.as (Discrete.eq_of_hom x.fiber.fst.iso.inv) :
              Over.mk (x.fiber.fst.fst.down.as ≫ T.X.hom) ⟶ T.X)).left :=
          groupSquareMultiplication_point T.X ⟨op x.base⟩ x.fiber.fst _ _ rfl rfl
  -- Identifications of the three slice bases with `(P.obj m).base`.
  have e0 : ((P.obj m).base).left = x.base := m.fiber.snd.2
  have hzm : m.fiber.snd.1.base = (P.obj m).base := rfl
  have hzr : r.fiber.snd.1.base = (P.obj m).base :=
    (congrArg (fun s => s.1.base) hsnd_r).trans (congrArg (fun s => s.1.base) hsnd_m).symm
  have hzb : b.fiber.snd.1.base = (P.obj m).base :=
    (congrArg (fun s => s.1.base) hb_snd).trans
      ((congrArg (fun s => s.1.base) hsnd_r).trans (congrArg (fun s => s.1.base) hsnd_m).symm)
  have hcompat : r.fiber.fst.down.as ≫ T.X.hom = b.fiber.fst.down.as ≫ T.X.hom := by
    rw [hfst_r, hfst_b]
    exact Discrete.eq_of_hom x.fiber.fst.iso.inv
  -- Left component of a transported extracted point.
  have htrans_left : ∀ {V : Scheme.{u}}
      (z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op V⟩)
      {U : Over S} (h : z.snd.1.base = U) (e : U.left = V),
      (((yonedaGrp.obj T).map (eqToHom h.symm).op (sliceExtensionActionGroupPoint hG hs V z) :
        (yonedaGrp.obj T).obj (op U)) : U ⟶ T.X).left = eqToHom e ≫ z.fst.down.as := by
    intro V z U h e
    calc (((yonedaGrp.obj T).map (eqToHom h.symm).op (sliceExtensionActionGroupPoint hG hs V z) :
          (yonedaGrp.obj T).obj (op U)) : U ⟶ T.X).left
        = eqToHom (congrArg Over.left h.symm) ≫ (eqToHom z.snd.2 ≫ z.fst.down.as) := by
          change (eqToHom h.symm).left ≫ (eqToHom z.snd.2 ≫ z.fst.down.as) = _
          rw [over_eqToHom_left_congr]
      _ = eqToHom e ≫ z.fst.down.as := by
          rw [← Category.assoc, eqToHom_trans]
  have hm : (((yonedaGrp.obj T).map (eqToHom hzm.symm).op
        (sliceExtensionActionGroupPoint hG hs x.base m.fiber) :
        (yonedaGrp.obj T).obj (op (P.obj m).base)) : (P.obj m).base ⟶ T.X).left =
      eqToHom e0 ≫ m.fiber.fst.down.as := htrans_left m.fiber hzm e0
  have hp : (((yonedaGrp.obj T).map (eqToHom hzb.symm).op
        (sliceExtensionActionGroupPoint hG hs x.base b.fiber) :
        (yonedaGrp.obj T).obj (op (P.obj m).base)) : (P.obj m).base ⟶ T.X).left =
      eqToHom e0 ≫ x.fiber.fst.fst.down.as :=
    (htrans_left b.fiber hzb e0).trans (congrArg (fun f => eqToHom e0 ≫ f) hfst_b)
  have hq : (((yonedaGrp.obj T).map (eqToHom hzr.symm).op
        (sliceExtensionActionGroupPoint hG hs x.base r.fiber) :
        (yonedaGrp.obj T).obj (op (P.obj m).base)) : (P.obj m).base ⟶ T.X).left =
      eqToHom e0 ≫ x.fiber.fst.snd.down.as :=
    (htrans_left r.fiber hzr e0).trans (congrArg (fun f => eqToHom e0 ≫ f) hfst_r)
  have hmul_gen : ∀ {W : Over S} (k₁ k₂ : (yonedaGrp.obj T).obj (op W)),
      ((k₁ * k₂ : (yonedaGrp.obj T).obj (op W)) : W ⟶ T.X) =
        CartesianMonoidalCategory.lift (k₁ : W ⟶ T.X) (k₂ : W ⟶ T.X) ≫ μ[T.X] :=
    fun k₁ k₂ => rfl
  -- Step 4: the product law for transported points over a common base `U`.
  have key : ∀ {U : Over S} {V : Scheme.{u}} (e : U.left = V)
      {zm zr zb : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op V⟩}
      (hzm : zm.snd.1.base = U) (hzr : zr.snd.1.base = U) (hzb : zb.snd.1.base = U)
      {a0 : V ⟶ S} {p q : Over.mk a0 ⟶ T.X}
      (hm : (((yonedaGrp.obj T).map (eqToHom hzm.symm).op
          (sliceExtensionActionGroupPoint hG hs V zm) :
          (yonedaGrp.obj T).obj (op U)) : U ⟶ T.X).left = eqToHom e ≫ zm.fst.down.as)
      (hp : (((yonedaGrp.obj T).map (eqToHom hzb.symm).op
          (sliceExtensionActionGroupPoint hG hs V zb) :
          (yonedaGrp.obj T).obj (op U)) : U ⟶ T.X).left = eqToHom e ≫ p.left)
      (hq : (((yonedaGrp.obj T).map (eqToHom hzr.symm).op
          (sliceExtensionActionGroupPoint hG hs V zr) :
          (yonedaGrp.obj T).obj (op U)) : U ⟶ T.X).left = eqToHom e ≫ q.left)
      (hfm : zm.fst.down.as = (p * q).left),
      (yonedaGrp.obj T).map (eqToHom hzm.symm).op (sliceExtensionActionGroupPoint hG hs V zm) =
        (yonedaGrp.obj T).map (eqToHom hzb.symm).op (sliceExtensionActionGroupPoint hG hs V zb) *
        (yonedaGrp.obj T).map (eqToHom hzr.symm).op (sliceExtensionActionGroupPoint hG hs V zr) := by
    intro U V e zm zr zb hzm hzr hzb a0 p q hm hp hq hfm
    have hmul2 : ∀ {V : Scheme.{u}} {a : V ⟶ S} (p q : Over.mk a ⟶ T.X),
        ((p * q : Over.mk a ⟶ T.X)).left =
          (CartesianMonoidalCategory.lift p q).left ≫ μ[T.X].left := by
      intro V a p q
      exact congrArg Over.Hom.left (hmul_gen p q)
    have proofCast : eqToHom e ≫ a0 = U.hom := by
      calc eqToHom e ≫ a0 = (eqToHom e ≫ p.left) ≫ T.X.hom := by
            rw [Category.assoc, Over.w p]
            rfl
        _ = U.hom := by
            rw [← hp]
            exact Over.w _
    have hlift : (Over.homMk (eqToHom e) proofCast : U ⟶ Over.mk a0) ≫
          CartesianMonoidalCategory.lift p q =
        CartesianMonoidalCategory.lift
          ((yonedaGrp.obj T).map (eqToHom hzb.symm).op (sliceExtensionActionGroupPoint hG hs V zb) :
            U ⟶ T.X)
          ((yonedaGrp.obj T).map (eqToHom hzr.symm).op (sliceExtensionActionGroupPoint hG hs V zr) :
            U ⟶ T.X) := by
      apply CategoryTheory.Limits.BinaryFan.IsLimit.hom_ext
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct T.X T.X)
      · simp only [CategoryTheory.Limits.BinaryFan.mk_fst, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
        apply Over.OverMorphism.ext
        exact hp.symm
      · simp only [CategoryTheory.Limits.BinaryFan.mk_snd, Category.assoc,
          CartesianMonoidalCategory.lift_snd]
        apply Over.OverMorphism.ext
        exact hq.symm
    apply Over.OverMorphism.ext
    rw [hm, hfm, hmul2 p q, hmul_gen, Over.comp_left, ← Category.assoc]
    congr 1
    exact congrArg Over.Hom.left hlift
  have transport_heq : ∀ {U V : Over S} (e : U = V) (y : (yonedaGrp.obj T).obj (op V)),
      HEq y ((yonedaGrp.obj T).map (eqToHom e).op y) := by
    intro U V e y
    subst e
    rw [eqToHom_refl]
    simp
  have htm : (yonedaGrp.obj T).map (eqToHom hzm.symm).op
        (sliceExtensionActionGroupPoint hG hs x.base m.fiber) = t m := by
    have h1 : eqToHom hzm.symm = 𝟙 (P.obj m).base := eqToHom_refl _ _
    rw [h1]
    show (yonedaGrp.obj T).map (𝟙 (op (P.obj m).base)) _ = t m
    rw [CategoryTheory.Functor.map_id]
    exact rfl
  refine ⟨(yonedaGrp.obj T).map (eqToHom hzb.symm).op
        (sliceExtensionActionGroupPoint hG hs x.base b.fiber),
    (yonedaGrp.obj T).map (eqToHom hzr.symm).op
        (sliceExtensionActionGroupPoint hG hs x.base r.fiber),
    transport_heq hzb.symm _, transport_heq hzr.symm _, ?_⟩
  rw [← htm]
  exact key e0 hzm hzr hzb hm hp hq hfst_m

end HodgeAtoms
