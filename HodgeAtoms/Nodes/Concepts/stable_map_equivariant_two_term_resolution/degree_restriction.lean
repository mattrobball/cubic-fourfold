module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system_frames

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
variable {B : Scheme.{0}} {Y : Over B} {n : ℕ}
  {P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty} [P.IsClosedUnderMapObj]
  {Q : (stableMapSlicePseudofunctor Y.hom n).ObjectProperty} [Q.IsClosedUnderMapObj]
  (hp : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩), (stableMapObjectProperty Y.hom n).prop ⟨op S⟩ x.obj)
  (hq : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩), Q.prop ⟨op S⟩ ⟨x.obj,hp S x⟩)
  (A : FrameTransportSystem.{0,0} Q.fullsubcategory)

set_option backward.isDefEq.respectTransparency false

/-- Restriction of a frame system on a full substack of stable maps to a full substack of marked maps whose objects lie in that stable substack. -/
def frameDegreeRestrict : FrameTransportSystem.{0,0} P.fullsubcategory where
  Fr S x := A.Fr S ⟨⟨x.obj,hp S x⟩,hq S x⟩
  push {S x y} f v := A.push (X := ⟨⟨x.obj,hp S x⟩,hq S x⟩)
    (Y := ⟨⟨y.obj,hp S y⟩,hq S y⟩) ⟨⟨f.hom⟩⟩ v
  pull {_S T} a {x} v := A.pull a (X := ⟨⟨x.obj,hp T x⟩,hq T x⟩) v
  push_id {S x} v := A.push_id (X := ⟨⟨x.obj,hp S x⟩,hq S x⟩) v
  push_comp {S x y z} f g v := A.push_comp (X := ⟨⟨x.obj,hp S x⟩,hq S x⟩)
    (Y := ⟨⟨y.obj,hp S y⟩,hq S y⟩) (Z := ⟨⟨z.obj,hp S z⟩,hq S z⟩) ⟨⟨f.hom⟩⟩ ⟨⟨g.hom⟩⟩ v
  pull_push {_S T} a {x y} f v := A.pull_push a (X := ⟨⟨x.obj,hp T x⟩,hq T x⟩)
    (Y := ⟨⟨y.obj,hp T y⟩,hq T y⟩) ⟨⟨f.hom⟩⟩ v
  pull_comp {_R _S T} a b {x} v := A.pull_comp a b (X := ⟨⟨x.obj,hp T x⟩,hq T x⟩) v

/-- Restrict changes of basis along the inclusion of the smaller full substack. -/
def frameDegreeBasis {G : Over B} [GrpObj G] (D : FrameBasisAction A G) :
    FrameBasisAction (frameDegreeRestrict hp hq A) G where
  act {S x} g v := D.act (X := ⟨⟨x.obj,hp S x⟩,hq S x⟩) g v
  one {S x} v := D.one (X := ⟨⟨x.obj,hp S x⟩,hq S x⟩) v
  mul {S x} g h v := D.mul (X := ⟨⟨x.obj,hp S x⟩,hq S x⟩) g h v
  push {S x y} f g v := D.push (X := ⟨⟨x.obj,hp S x⟩,hq S x⟩)
    (Y := ⟨⟨y.obj,hp S y⟩,hq S y⟩) ⟨⟨f.hom⟩⟩ g v
  pull {_S T x} a g v := D.pull (X := ⟨⟨x.obj,hp T x⟩,hq T x⟩) a g v
  torsor {S x} v w := D.torsor (X := ⟨⟨x.obj,hp S x⟩,hq S x⟩) v w

/-- Local existence of frames passes to the smaller full substack. -/
theorem frameDegreeLocal
    (h : ∀ (T : Over B) (ξ : Q.fullsubcategory.obj ⟨op T⟩) (t : T.left), ∃ V : T.left.Opens, t ∈ V ∧
      Nonempty (A.Fr (Over.mk (V.ι ≫ T.hom))
        ((Q.fullsubcategory.map (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj ξ)))
    (T : Over B) (x : P.fullsubcategory.obj ⟨op T⟩) (t : T.left) :
    ∃ V : T.left.Opens, t ∈ V ∧ Nonempty ((frameDegreeRestrict hp hq A).Fr (Over.mk (V.ι ≫ T.hom))
      ((P.fullsubcategory.map (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj x)) :=
  h T ⟨⟨x.obj,hp T x⟩,hq T x⟩ t

/-- A scheme representing second frames over a fixed family on the larger stack still represents the restricted second frames on that family. -/
theorem frameDegreeSecond {S U : Over B} (b : U ⟶ S) (x : P.fullsubcategory.obj ⟨op S⟩) :
    let y : Q.fullsubcategory.obj ⟨op S⟩ := ⟨⟨x.obj,hp S x⟩,hq S x⟩
    let D := frameDegreeRestrict hp hq A
    ∀ ψ : A.Fr U ((Q.fullsubcategory.map b.op.toLoc).toFunctor.obj y),
    (∀ T (p : T ⟶ S) (β : A.Fr T ((Q.fullsubcategory.map p.op.toLoc).toFunctor.obj y)),
      ∃! l : T ⟶ U, ∃ h : l ≫ b = p,
        A.push ((Q.fullsubcategory.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc (by subst h; rfl)).inv.toNatTrans.app y)
          (A.pull l ψ) = β) →
    ∃ φ : D.Fr U ((P.fullsubcategory.map b.op.toLoc).toFunctor.obj x),
      ∀ T (p : T ⟶ S) (β : D.Fr T ((P.fullsubcategory.map p.op.toLoc).toFunctor.obj x)),
        ∃! l : T ⟶ U, ∃ h : l ≫ b = p,
          D.push ((P.fullsubcategory.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc (by subst h; rfl)).inv.toNatTrans.app x)
            (D.pull l φ) = β := by
  intro y D ψ h
  refine ⟨ψ,fun T p β => ?_⟩
  have aux (l : T ⟶ U) (e : l ≫ b = p) :
      D.push ((P.fullsubcategory.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc (by subst e; rfl)).inv.toNatTrans.app x)
          (D.pull l ψ) =
      A.push ((Q.fullsubcategory.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc (by subst e; rfl)).inv.toNatTrans.app y)
          (A.pull l ψ) := by
    subst p
    rfl
  obtain ⟨l,⟨e,he⟩,hl⟩ := h T p β
  refine ⟨l,⟨e,(aux l e).trans he⟩,?_⟩
  rintro m ⟨em,hm⟩
  exact hl m ⟨em,(aux m em).symm.trans hm⟩

end HodgeAtoms
