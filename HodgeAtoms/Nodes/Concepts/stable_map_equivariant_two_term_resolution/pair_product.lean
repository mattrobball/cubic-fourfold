module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_action
public import Mathlib.AlgebraicGeometry.Limits
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u w

variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u+1}}
    (A B : FrameTransportSystem.{u,w} F) {G H : Over S} [GrpObj G] [GrpObj H]

/-- The ordered pair of two frame systems on the same fibred category, with componentwise transport and pullback. -/
def FrameTransportSystem.pair (A B : FrameTransportSystem.{u,w} F) : FrameTransportSystem.{u,w} F where
  Fr T X := A.Fr T X × B.Fr T X
  push f v := (A.push f v.1, B.push f v.2)
  pull := fun {_ _} a {_} v => (A.pull a v.1, B.pull a v.2)
  push_id v := Prod.ext (A.push_id v.1) (B.push_id v.2)
  push_comp f g v := Prod.ext (A.push_comp f g v.1) (B.push_comp f g v.2)
  pull_push := fun {_ _} a {_ _} f v => Prod.ext (A.pull_push a f v.1) (B.pull_push a f v.2)
  pull_comp := fun {_ _ _} a b {_} v => Prod.ext (A.pull_comp a b v.1) (B.pull_comp a b v.2)

/-- The product group acts simply transitively on the pairs of frames by changing their two bases independently. -/
def FrameBasisAction.pair (X : FrameBasisAction A G) (Y : FrameBasisAction B H) :
    FrameBasisAction (A.pair B) (G ⊗ H) := by
  have pr₁ := (isMonHom_iff_forall_one_comp_mul_comp (fst G H)).mp inferInstance
  have pr₂ := (isMonHom_iff_forall_one_comp_mul_comp (snd G H)).mp inferInstance
  refine {
    act := fun {_ _} g v => (X.act (g ≫ fst G H) (Prod.fst v), Y.act (g ≫ snd G H) (Prod.snd v))
    one := ?_
    mul := ?_
    push := ?_
    pull := ?_
    torsor := ?_ }
  · intro T x v
    simp only [(pr₁ T).1, (pr₂ T).1, X.one, Y.one]
    rfl
  · intro T x g h v
    simp only [(pr₁ T).2, (pr₂ T).2, X.mul, Y.mul]
    rfl
  · intro T x y f g v
    exact Prod.ext (X.push f _ _) (Y.push f _ _)
  · intro T' T x a g v
    refine Prod.ext ?_ ?_ <;> dsimp only [FrameTransportSystem.pair]
    · rw [X.pull, Category.assoc]
    · rw [Y.pull, Category.assoc]
  · intro T x v z
    obtain ⟨g, hg, ug⟩ := X.torsor (Prod.fst v) (Prod.fst z)
    obtain ⟨h, hh, uh⟩ := Y.torsor (Prod.snd v) (Prod.snd z)
    refine ⟨lift g h, ?_, ?_⟩
    · simp only [lift_fst, lift_snd, hg, hh]
      rfl
    · intro k hk
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        exact ug _ (congrArg Prod.fst hk)
      · rw [lift_snd]
        exact uh _ (congrArg Prod.snd hk)

/-- A local frame restricts to a frame on any smaller open, with the pseudofunctor comparison identifying the iterated pullback. -/
theorem frameRestrictOpen (T : Over S) (x : F.obj ⟨op T⟩) {U V : T.left.Opens} (h : V ≤ U)
    (v : A.Fr (Over.mk (U.ι ≫ T.hom))
      ((F.map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj x)) :
    Nonempty (A.Fr (Over.mk (V.ι ≫ T.hom))
      ((F.map (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj x)) := by
  let a : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι
  let b : Over.mk (V.ι ≫ T.hom) ⟶ Over.mk (U.ι ≫ T.hom) :=
    Over.homMk (T.left.homOfLE h) (by simp)
  let c : Over.mk (V.ι ≫ T.hom) ⟶ T := Over.homMk V.ι
  have e : b ≫ a = c := by ext; simp [a, b, c]
  have he : a.op.toLoc ≫ b.op.toLoc = c.op.toLoc :=
    congrArg (fun f => Quiver.Hom.op f |>.toLoc) e
  exact ⟨A.push ((F.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc he).inv.toNatTrans.app x)
    (A.pull b v)⟩

/-- If both systems have frames locally around each point, pairs of frames exist locally around each point. -/
theorem framePairLocal (T : Over S) (x : F.obj ⟨op T⟩) (t : T.left)
    (ha : ∃ U : T.left.Opens, t ∈ U ∧ Nonempty (A.Fr (Over.mk (U.ι ≫ T.hom))
      ((F.map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj x)))
    (hb : ∃ U : T.left.Opens, t ∈ U ∧ Nonempty (B.Fr (Over.mk (U.ι ≫ T.hom))
      ((F.map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj x))) :
    ∃ U : T.left.Opens, t ∈ U ∧ Nonempty ((A.pair B).Fr (Over.mk (U.ι ≫ T.hom))
      ((F.map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj x)) := by
  obtain ⟨U, ht, ⟨v⟩⟩ := ha
  obtain ⟨V, ht', ⟨z⟩⟩ := hb
  obtain ⟨v'⟩ := frameRestrictOpen A T x (show U ⊓ V ≤ U from inf_le_left) v
  obtain ⟨z'⟩ := frameRestrictOpen B T x (show U ⊓ V ≤ V from inf_le_right) z
  exact ⟨U ⊓ V, ⟨ht, ht'⟩, ⟨(v', z')⟩⟩

end HodgeAtoms
