module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Points of `Y` and `A` with the same image in `|Z|` give a point of the 2-fibre product
`Y x_Z A` over the point of `A`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift.fibre_point_exists"]
theorem chartRegularRep_openRestriction_factorThrough_pointLift_fibrePoint
    {Y Z A : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Y Z)
    (p : StackInGroupoids.Hom A Z)
    (v : dmFiniteTypeProperStacks.points Y) (a : dmFiniteTypeProperStacks.points A)
    (h : stackPointsMap φ v = stackPointsMap p a) :
    ∃ w : dmFiniteTypeProperStacks.points (twoFibreProductStack φ p),
      stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ p) w = a := by
  induction v using Quot.ind with
  | _ vy =>
  induction a using Quot.ind with
  | _ aa =>
  rcases vy with ⟨S, hS, y⟩
  rcases aa with ⟨T, hT, a0⟩
  rw [stackPointsMap_mk, stackPointsMap_mk] at h
  have collapse : ∀ {a b : StackFieldPoint Z.toSchPseudofunctor},
      Relation.EqvGen (fun a b : StackFieldPoint Z.toSchPseudofunctor =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
          Nonempty ((Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
            (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) a b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
    intro a b hg
    induction hg with
    | rel a b hr => exact hr
    | refl a' => exact ⟨a'.S, a'.isSpecOfField, 𝟙 a'.S, 𝟙 a'.S, ⟨Iso.refl _⟩⟩
    | symm a' b' _ ih =>
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
        exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans a' b' c' _ _ ih1 ih2 => exact StackPoints.rel_trans ih1 ih2
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := collapse (Quot.eqvGen_exact h)
  let yL := (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y
  let aL := (A.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj a0
  have eφ : (φ.app (.mk (op L))).toFunctor.obj yL ≅
      (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
        ((φ.app (.mk (op S))).toFunctor.obj y) :=
    (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).app y
  have ep : (p.app (.mk (op L))).toFunctor.obj aL ≅
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        ((p.app (.mk (op T))).toFunctor.obj a0) :=
    (Cat.Hom.toNatIso (p.naturality j.op.toLoc)).app a0
  let e' : (φ.app (.mk (op L))).toFunctor.obj yL ≅ (p.app (.mk (op L))).toFunctor.obj aL :=
    eφ ≪≫ e ≪≫ ep.symm
  refine ⟨Quot.mk _ (⟨L, hL, ⟨yL, aL, e'⟩⟩ :
    StackFieldPoint (twoFibreProductStack φ p).toSchPseudofunctor), ?_⟩
  have hw : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ p)
      (Quot.mk _ (⟨L, hL, ⟨yL, aL, e'⟩⟩ :
        StackFieldPoint (twoFibreProductStack φ p).toSchPseudofunctor)) =
      Quot.mk _ (⟨L, hL, aL⟩ : StackFieldPoint A.toSchPseudofunctor) :=
    stackPointsMap_mk (X := twoFibreProductStack φ p) (Y := A) _ L hL ⟨yL, aL, e'⟩
  rw [hw]
  apply Quot.sound
  refine ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (A.toSchPseudofunctor.mapId (.mk (op L)))).app aL

end HodgeAtoms.Stack.IntegralSubstack
