module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# The map of triple products of an equivariant morphism

An equivariant morphism `f : X ⟶ Y` induces `id × id × f` on the triple products of the two
actions. It is compatible with the three faces, and forms with the projections to `X` and `Y` a
2-Cartesian square.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackInGroupoids.{u}}
  {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
  {toBaseY : StackInGroupoids.Hom Y (schemeStack S)}

private theorem vcomp_assoc {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
    (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D) :
    (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
  Category.assoc (obj := StackInGroupoids.{u}) a b c

/-- The multiplication map on the stack square of `G` is the same for all actions of `G`. -/
private theorem mulStack_eq (action₁ : DmStackGroupAction (G := G) X toBaseX)
    (action₂ : DmStackGroupAction (G := G) Y toBaseY) : action₁.mulStack = action₂.mulStack := by
  apply strongTrans_eq_of_pt (P := yoneda.obj G.left)
  intro V x
  let g₁ : Over.mk (x.fst.down.as ≫ G.hom) ⟶ G := Over.homMk x.fst.down.as rfl
  let g₂ : Over.mk (x.fst.down.as ≫ G.hom) ⟶ G :=
    Over.homMk x.snd.down.as (Discrete.eq_of_hom x.iso.inv)
  let z : (overStack (G ⊗ G)).toSchPseudofunctor.obj (.mk (op V)) := ⟨⟨(lift g₁ g₂).left⟩⟩
  have z₁ : (lift g₁ g₂).left ≫ (fst G G).left = x.fst.down.as := by
    rw [← Over.comp_left, lift_fst]
    rfl
  have z₂ : (lift g₁ g₂).left ≫ (snd G G).left = x.snd.down.as := by
    rw [← Over.comp_left, lift_snd]
    rfl
  have hext : ∀ a b : (gSq (G := G)).toSchPseudofunctor.obj (.mk (op V)),
      a.fst = b.fst → a.snd = b.snd → a = b := by
    intro a b ha hb
    cases a
    cases b
    cases ha
    cases hb
    congr 1
    exact Iso.ext Discrete.hom_eq
  have hz : ∀ {Z : StackInGroupoids.{u}} {b : StackInGroupoids.Hom Z (schemeStack S)}
      (action : DmStackGroupAction (G := G) Z b),
      (action.schemeProdCompare.app (.mk (op V))).toFunctor.obj z = x := by
    intro Z b action
    refine hext _ _ ?_ ?_
    · have h1 := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
        action.schemeProdCompare_fst) z
      exact h1.trans (ULift.ext (Discrete.ext z₁))
    · have h1 := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
        action.schemeProdCompare_snd) z
      exact h1.trans (ULift.ext (Discrete.ext z₂))
  have hm : ∀ {Z : StackInGroupoids.{u}} {b : StackInGroupoids.Hom Z (schemeStack S)}
      (action : DmStackGroupAction (G := G) Z b),
      (action.mulStack.app (.mk (op V))).toFunctor.obj x =
        ((overStackMap (μ[G])).app (.mk (op V))).toFunctor.obj z := by
    intro Z b action
    have h3 := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
      action.mulStack_eq_monoidal) z
    exact (congrArg (action.mulStack.app (.mk (op V))).toFunctor.obj (hz action).symm).trans h3
  exact congrArg (fun w : ULift.{u + 1} (Discrete (V ⟶ G.left)) => w.down.as)
    ((hm action₁).trans (hm action₂).symm)

/-- The square defining a 2-fibre product is 2-Cartesian. -/
@[blueprint "two_fibre_product_square_cartesian"]
theorem isTwoCartesian_snd_fst {A B C : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A C) (g : StackInGroupoids.Hom B C) :
    IsTwoCartesian (A := twoFibreProductStack f g) (B := B) (C := A) (D := C)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) g f :=
  isTwoCartesian_swap (A := twoFibreProductStack f g)
    ⟨stackTwoFibreProductCartesianSquare f g, rfl, HEq.rfl, HEq.rfl⟩

variable {f : StackInGroupoids.Hom X Y} {actionX : DmStackGroupAction (G := G) X toBaseX}
  {actionY : DmStackGroupAction (G := G) Y toBaseY}

/-- The unit sections of two actions are compatible with an equivariant morphism. -/
@[blueprint "equivariant_morphism_unit_section"]
theorem EquivariantDmStackMorphism.unitMap_onProduct
    (m : EquivariantDmStackMorphism X Y toBaseX toBaseY f actionX actionY) :
    actionX.unitMap ≫ₛ m.onProduct = f ≫ₛ actionY.unitMap := by
  apply equivariantLinearization_hbq_action_product_hom_ext
  · refine (vcomp_assoc _ _ _).trans ((congrArg (actionX.unitMap ≫ₛ ·) m.onProduct_fst).trans ?_)
    refine actionX.unitMap_fst.trans (Eq.trans ?_
      ((vcomp_assoc _ _ _).trans (congrArg (f ≫ₛ ·) actionY.unitMap_fst)).symm)
    exact (congrArg (· ≫ₛ _) m.overBase.symm).trans (vcomp_assoc _ _ _)
  · refine (vcomp_assoc _ _ _).trans ((congrArg (actionX.unitMap ≫ₛ ·) m.onProduct_snd).trans ?_)
    refine (vcomp_assoc _ _ _).symm.trans ((congrArg (· ≫ₛ f) actionX.unitMap_snd).trans ?_)
    refine Eq.trans ?_ ((vcomp_assoc _ _ _).trans (congrArg (f ≫ₛ ·) actionY.unitMap_snd)).symm
    exact (Category.id_comp (obj := StackInGroupoids.{u}) f).trans
      (Category.comp_id (obj := StackInGroupoids.{u}) f).symm

/-- An equivariant morphism `f : X ⟶ Y` induces a map of triple products which commutes with
the multiplication, action and projection faces and with the projections to `G ×_S G`, and which
forms with `f` and the projections to `X` and `Y` a 2-Cartesian square. -/
@[blueprint "equivariant_morphism_triple_map"]
theorem EquivariantDmStackMorphism.exists_tripleMap
    (m : EquivariantDmStackMorphism X Y toBaseX toBaseY f actionX actionY) :
    ∃ k : StackInGroupoids.Hom (tripDom (G := G) toBaseX) (tripDom (G := G) toBaseY),
      actionX.mulWhisker ≫ₛ m.onProduct = k ≫ₛ actionY.mulWhisker ∧
      (actionX.assoc ≫ₛ actionX.actWhisker) ≫ₛ m.onProduct =
        k ≫ₛ (actionY.assoc ≫ₛ actionY.actWhisker) ∧
      actionX.faceDrop ≫ₛ m.onProduct = k ≫ₛ actionY.faceDrop ∧
      IsTwoCartesian (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseX) k f
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseY) ∧
      k ≫ₛ tripFst (G := G) toBaseY = tripFst toBaseX := by
  let tX : StackInGroupoids.Hom (tripDom (G := G) toBaseX) (gSq (G := G)) := tripFst toBaseX
  let sX : StackInGroupoids.Hom (tripDom (G := G) toBaseX) X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseX
  let tY : StackInGroupoids.Hom (tripDom (G := G) toBaseY) (gSq (G := G)) := tripFst toBaseY
  let sY : StackInGroupoids.Hom (tripDom (G := G) toBaseY) Y :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseY
  let prX : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBaseX⟩).X X :=
    groupSchemeActionProjectionPseudofunctor G ⟨X, toBaseX⟩
  let prY : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨Y, toBaseY⟩).X Y :=
    groupSchemeActionProjectionPseudofunctor G ⟨Y, toBaseY⟩
  let nX : StackInGroupoids.Hom (tripDom (G := G) toBaseX)
      (groupSchemeActionProduct G ⟨X, toBaseX⟩).X :=
    actionX.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
      (groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase
  let nY : StackInGroupoids.Hom (tripDom (G := G) toBaseY)
      (groupSchemeActionProduct G ⟨Y, toBaseY⟩).X :=
    actionY.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
      (groupSchemeActionProduct G ⟨Y, toBaseY⟩).toBase
  have h0 : tX ≫ₛ gSqToS (G := G) = (sX ≫ₛ f) ≫ₛ toBaseY := by
    refine Eq.trans ?_ ((vcomp_assoc _ _ _).trans (congrArg (sX ≫ₛ ·) m.overBase)).symm
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let k : StackInGroupoids.Hom (tripDom (G := G) toBaseX) (tripDom (G := G) toBaseY) :=
    schemeStackPullbackPair (f := gSqToS (G := G)) (g := toBaseY) tX (sX ≫ₛ f) h0
  have kt : k ≫ₛ tY = tX := schemeStackPullbackPair_fst _ _ h0
  have ks : k ≫ₛ sY = sX ≫ₛ f := schemeStackPullbackPair_snd _ _ h0
  -- a map into the product `G ×_S X` followed by `id × f`
  have fstX : ∀ {W : StackInGroupoids.{u}}
      (c : StackInGroupoids.Hom W (groupSchemeActionProduct G ⟨X, toBaseX⟩).X),
      (c ≫ₛ m.onProduct) ≫ₛ actFst (G := G) toBaseY = c ≫ₛ actFst (G := G) toBaseX := fun c =>
    (vcomp_assoc _ _ _).trans (congrArg (c ≫ₛ ·) m.onProduct_fst)
  have sndX : ∀ {W : StackInGroupoids.{u}}
      (c : StackInGroupoids.Hom W (groupSchemeActionProduct G ⟨X, toBaseX⟩).X),
      (c ≫ₛ m.onProduct) ≫ₛ prY = (c ≫ₛ prX) ≫ₛ f := fun c =>
    (vcomp_assoc _ _ _).trans ((congrArg (c ≫ₛ ·) m.onProduct_snd).trans (vcomp_assoc _ _ _).symm)
  have hn : nX ≫ₛ m.onProduct = k ≫ₛ nY := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · refine (fstX nX).trans (actionX.assoc_snd_fst.trans ?_)
      refine Eq.trans ?_ ((vcomp_assoc _ _ _).trans
        (congrArg (k ≫ₛ ·) actionY.assoc_snd_fst)).symm
      exact (congrArg (· ≫ₛ gSqSnd (G := G)) kt.symm).trans (vcomp_assoc _ _ _)
    · refine (sndX nX).trans ((congrArg (· ≫ₛ f) actionX.assoc_snd_snd).trans ?_)
      exact ks.symm.trans ((vcomp_assoc _ _ _).trans
        (congrArg (k ≫ₛ ·) actionY.assoc_snd_snd)).symm
  refine ⟨k, ?_, ?_, ?_, ?_, kt⟩
  · apply equivariantLinearization_hbq_action_product_hom_ext
    · refine (fstX _).trans (actionX.mulWhisker_fst.trans ?_)
      refine Eq.trans ?_ ((vcomp_assoc _ _ _).trans
        (congrArg (k ≫ₛ ·) actionY.mulWhisker_fst)).symm
      refine Eq.trans ?_ (vcomp_assoc _ _ _)
      exact (congrArg (tX ≫ₛ ·) (mulStack_eq actionX actionY)).trans
        (congrArg (· ≫ₛ actionY.mulStack) kt.symm)
    · refine (sndX _).trans ((congrArg (· ≫ₛ f) actionX.mulWhisker_snd).trans ?_)
      exact ks.symm.trans ((vcomp_assoc _ _ _).trans
        (congrArg (k ≫ₛ ·) actionY.mulWhisker_snd)).symm
  · apply equivariantLinearization_hbq_action_product_hom_ext
    · have hX : (actionX.assoc ≫ₛ actionX.actWhisker) ≫ₛ actFst (G := G) toBaseX =
          tX ≫ₛ gSqFst (G := G) :=
        (vcomp_assoc _ _ _).trans ((congrArg (actionX.assoc ≫ₛ ·) actionX.actWhisker_fst).trans
          actionX.assoc_fst)
      have hY : (actionY.assoc ≫ₛ actionY.actWhisker) ≫ₛ actFst (G := G) toBaseY =
          tY ≫ₛ gSqFst (G := G) :=
        (vcomp_assoc _ _ _).trans ((congrArg (actionY.assoc ≫ₛ ·) actionY.actWhisker_fst).trans
          actionY.assoc_fst)
      refine (fstX _).trans (hX.trans ?_)
      refine Eq.trans ?_ ((vcomp_assoc _ _ _).trans (congrArg (k ≫ₛ ·) hY)).symm
      exact (congrArg (· ≫ₛ gSqFst (G := G)) kt.symm).trans (vcomp_assoc _ _ _)
    · have hX : (actionX.assoc ≫ₛ actionX.actWhisker) ≫ₛ prX = nX ≫ₛ actionX.smul :=
        (vcomp_assoc _ _ _).trans ((congrArg (actionX.assoc ≫ₛ ·) actionX.actWhisker_snd).trans
          (vcomp_assoc _ _ _).symm)
      have hY : (actionY.assoc ≫ₛ actionY.actWhisker) ≫ₛ prY = nY ≫ₛ actionY.smul :=
        (vcomp_assoc _ _ _).trans ((congrArg (actionY.assoc ≫ₛ ·) actionY.actWhisker_snd).trans
          (vcomp_assoc _ _ _).symm)
      refine (sndX _).trans ((congrArg (· ≫ₛ f) hX).trans ?_)
      refine Eq.trans ?_ ((vcomp_assoc _ _ _).trans (congrArg (k ≫ₛ ·) hY)).symm
      refine (vcomp_assoc _ _ _).trans ((congrArg (nX ≫ₛ ·) m.smul_hom).trans ?_)
      refine (vcomp_assoc _ _ _).symm.trans ((congrArg (· ≫ₛ actionY.smul) hn).trans ?_)
      exact vcomp_assoc _ _ _
  · apply equivariantLinearization_hbq_action_product_hom_ext
    · refine (fstX _).trans (actionX.faceDrop_fst.trans ?_)
      refine Eq.trans ?_ ((vcomp_assoc _ _ _).trans
        (congrArg (k ≫ₛ ·) actionY.faceDrop_fst)).symm
      exact (congrArg (· ≫ₛ gSqSnd (G := G)) kt.symm).trans (vcomp_assoc _ _ _)
    · refine (sndX _).trans ((congrArg (· ≫ₛ f) actionX.faceDrop_snd).trans ?_)
      exact ks.symm.trans ((vcomp_assoc _ _ _).trans
        (congrArg (k ≫ₛ ·) actionY.faceDrop_snd)).symm
  · refine (exists_squareAt_of_outer (A := tripDom (G := G) toBaseX) (B := tripDom (G := G) toBaseY)
      (X := X) (Y := Y) (D := gSq (G := G)) sX k f sY tY toBaseY (gSqToS (G := G))
      (isTwoCartesian_snd_fst (gSqToS (G := G)) toBaseY) tX kt toBaseX m.overBase
      (isTwoCartesian_snd_fst (gSqToS (G := G)) toBaseX) (eqToIso ks.symm)).elim fun sq _ => ?_
    exact ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩

end HodgeAtoms
