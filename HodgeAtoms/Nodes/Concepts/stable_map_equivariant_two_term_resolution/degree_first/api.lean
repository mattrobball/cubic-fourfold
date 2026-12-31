module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.degree_restriction
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.degree_restriction

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A rigid universal frame restricts along a map of representing schemes for every object whose classifying maps factor uniquely through that map. -/
theorem frameUniversalBaseChange {B : Scheme.{0}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (A : FrameTransportSystem.{0,0} F) {S U : Over B} (m : U ⟶ S) (u : F.obj ⟨op S⟩) (φ : A.Fr S u)
    (T : Over B) (x : F.obj ⟨op T⟩)
    (univ : ∀ v : A.Fr T x, ∃! p : T ⟶ S,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj u ⟶ x, A.push f (A.pull p φ) = v)
    (rigid : ∀ (p : T ⟶ S) (f g : (F.map p.op.toLoc).toFunctor.obj u ⟶ x),
      A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g)
    (factor : ∀ p : T ⟶ S, ((F.map p.op.toLoc).toFunctor.obj u ⟶ x) → ∃! l : T ⟶ U, l ≫ m = p) :
    let y := (F.map m.op.toLoc).toFunctor.obj u
    let ψ := A.pull m φ
    (∀ v : A.Fr T x, ∃! l : T ⟶ U,
      ∃ f : (F.map l.op.toLoc).toFunctor.obj y ⟶ x, A.push f (A.pull l ψ) = v) ∧
    ∀ (l : T ⟶ U) (f g : (F.map l.op.toLoc).toFunctor.obj y ⟶ x),
      A.push f (A.pull l ψ) = A.push g (A.pull l ψ) → f = g := by
  intro y ψ
  let e (l : T ⟶ U) := (Cat.Hom.toNatIso (F.mapComp m.op.toLoc l.op.toLoc)).app u
  have eq (l : T ⟶ U) (f : (F.map l.op.toLoc).toFunctor.obj y ⟶ x) :
      A.push ((e l).hom ≫ f) (A.pull (l ≫ m) φ) = A.push f (A.pull l ψ) := by
    erw [A.pull_comp, A.push_comp]
    change A.push f (A.push (e l).hom (A.push (e l).inv _)) = _
    rw [← A.push_comp (e l).inv (e l).hom, Iso.inv_hom_id, A.push_id]
  constructor
  · intro v
    obtain ⟨p,⟨f,hf⟩,hp⟩ := univ v
    obtain ⟨l,hl,hu⟩ := factor p f
    subst p
    refine ⟨l,⟨(e l).inv ≫ f,?_⟩,?_⟩
    · rw [← eq, Iso.hom_inv_id_assoc]
      exact hf
    · rintro b ⟨g,hg⟩
      exact hu b (hp _ ⟨(e b).hom ≫ g,(eq b g).trans hg⟩)
  · intro l f g h
    exact (cancel_epi (e l).hom).mp (rigid _ _ _ ((eq l f).trans (h.trans (eq l g).symm)))

variable {B : Scheme.{0}} {Y : Over B} {n : ℕ}
  {P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty} [P.IsClosedUnderMapObj]
  {Q : (stableMapSlicePseudofunctor Y.hom n).ObjectProperty} [Q.IsClosedUnderMapObj]
  (hp : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩), (stableMapObjectProperty Y.hom n).prop ⟨op S⟩ x.obj)
  (hq : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩), Q.prop ⟨op S⟩ ⟨x.obj,hp S x⟩)
  (A : FrameTransportSystem.{0,0} Q.fullsubcategory)

/-- If membership of a pullback of the universal family in a smaller full substack is represented by a subscheme, then its pulled back frame is rigid universal on that substack. -/
theorem frameDegreeFirst {S U : Over B} (m : U ⟶ S) (u : Q.fullsubcategory.obj ⟨op S⟩)
    (φ : A.Fr S u)
    (univ : ∀ T x (v : A.Fr T x), ∃! p : T ⟶ S,
      ∃ f : (Q.fullsubcategory.map p.op.toLoc).toFunctor.obj u ⟶ x, A.push f (A.pull p φ) = v)
    (rigid : ∀ T x (p : T ⟶ S) (f g : (Q.fullsubcategory.map p.op.toLoc).toFunctor.obj u ⟶ x),
      A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g)
    (hm : P.prop ⟨op U⟩ ((markedMapPull Y.hom n m).obj u.obj.obj))
    (factor : ∀ (T : Over B) (x : P.fullsubcategory.obj ⟨op T⟩) (p : T ⟶ S),
      ((markedMapPull Y.hom n p).obj u.obj.obj ⟶ x.obj) → ∃! l : T ⟶ U, l ≫ m = p) :
    let F := P.fullsubcategory
    let D := frameDegreeRestrict hp hq A
    let y : F.obj ⟨op U⟩ := ⟨(markedMapPull Y.hom n m).obj u.obj.obj,hm⟩
    ∃ ψ : D.Fr U y,
      (∀ T x (v : D.Fr T x), ∃! l : T ⟶ U,
        ∃ f : (F.map l.op.toLoc).toFunctor.obj y ⟶ x, D.push f (D.pull l ψ) = v) ∧
      ∀ T x (l : T ⟶ U) (f g : (F.map l.op.toLoc).toFunctor.obj y ⟶ x),
        D.push f (D.pull l ψ) = D.push g (D.pull l ψ) → f = g := by
  intro F D y
  have key (T : Over B) (x : F.obj ⟨op T⟩) :=
    frameUniversalBaseChange A m u φ T ⟨⟨x.obj,hp T x⟩,hq T x⟩
      (univ T _) (rigid T _) (fun p f => factor T x p f.hom.hom)
  refine ⟨A.pull m φ,?_,?_⟩
  · intro T x v
    obtain ⟨l,⟨f,hf⟩,hl⟩ := (key T x).1 v
    refine ⟨l,⟨⟨f.hom.hom⟩,hf⟩,?_⟩
    rintro j ⟨g,hg⟩
    exact hl j ⟨⟨⟨g.hom⟩⟩,hg⟩
  · intro T x l f g h
    have e := (key T x).2 l ⟨⟨f.hom⟩⟩ ⟨⟨g.hom⟩⟩ h
    exact ObjectProperty.hom_ext _ (congrArg (fun v => v.hom.hom) e)

end HodgeAtoms
