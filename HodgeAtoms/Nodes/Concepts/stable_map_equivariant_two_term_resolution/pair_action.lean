module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_universal
import StacksFrontier.CategoryTheory.Monoidal.GroupObjectFromHoms

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u w

variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u+1}}
    (A : FrameTransportSystem.{u,w} F) {P G : Over S} [GrpObj G]

/-- A change of basis action on frames, compatible with transport of the object and pullback and simply transitive whenever frames exist. -/
structure FrameBasisAction (G : Over S) [GrpObj G] where
  act : ∀ {T X}, (T ⟶ G) → A.Fr T X → A.Fr T X
  one : ∀ {T X} (v : A.Fr T X), act 1 v = v
  mul : ∀ {T X} (g h : T ⟶ G) (v : A.Fr T X), act (g * h) v = act g (act h v)
  push : ∀ {T X Y} (f : X ⟶ Y) (g : T ⟶ G) (v : A.Fr T X),
    A.push f (act g v) = act g (A.push f v)
  pull : ∀ {T' T X} (a : T' ⟶ T) (g : T ⟶ G) (v : A.Fr T X),
    A.pull a (act g v) = act (a ≫ g) (A.pull a v)
  torsor : ∀ {T X} (v v' : A.Fr T X), ∃! g : T ⟶ G, act g v' = v

variable {x : F.obj ⟨op P⟩} (φ : A.Fr P x)

/-- A universal framed object gives classifying maps invariant under transport of the object and natural under change of test scheme. -/
theorem frameCoordinatesOfUniversal
    (univ : ∀ T Y (v : A.Fr T Y), ∃! p : T ⟶ P,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y, A.push f (A.pull p φ) = v) :
    ∃ c : ∀ T Y, A.Fr T Y → (T ⟶ P),
      (∀ T Y (v : A.Fr T Y), ∃ f : (F.map (c T Y v).op.toLoc).toFunctor.obj x ⟶ Y,
        A.push f (A.pull (c T Y v) φ) = v) ∧
      (∀ T (p : T ⟶ P), c T _ (A.pull p φ) = p) ∧
      (∀ T X Y (f : X ⟶ Y) (v : A.Fr T X), c T Y (A.push f v) = c T X v) ∧
      ∀ T' T (a : T' ⟶ T) X (v : A.Fr T X), c T' _ (A.pull a v) = a ≫ c T X v := by
  choose c hc hu using fun T Y v => (univ T Y v)
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · intro T p
    exact (hu T _ _ p ⟨𝟙 _, A.push_id _⟩).symm
  · intro T X Y f v
    obtain ⟨g, hg⟩ := hc T X v
    exact (hu T Y _ (c T X v) ⟨g ≫ f, by rw [A.push_comp, hg]⟩).symm
  · intro T' T a X v
    obtain ⟨g, hg⟩ := hc T X v
    symm
    apply hu
    let e := (Cat.Hom.toNatIso (F.mapComp (c T X v).op.toLoc a.op.toLoc)).app x
    refine ⟨e.hom ≫ (F.map a.op.toLoc).toFunctor.map g, ?_⟩
    erw [A.pull_comp, A.push_comp, ← A.push_comp e.inv e.hom, e.inv_hom_id, A.push_id,
      ← A.pull_push, hg]

/-- The change of basis action on a functor of frames induces an action on its universal parameter scheme satisfying the action comparison required for quotient presentation. -/
theorem frameModObjOfUniversal (B : FrameBasisAction A G)
    (univ : ∀ T Y (v : A.Fr T Y), ∃! p : T ⟶ P,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y, A.push f (A.pull p φ) = v) :
    ∃ act : ModObj G P, letI := act
    ∀ T (g : T ⟶ G) (p : T ⟶ P),
      ∃ f : (F.map (g • p).op.toLoc).toFunctor.obj x ⟶ (F.map p.op.toLoc).toFunctor.obj x,
        A.push f (A.pull (g • p) φ) = B.act g (A.pull p φ) := by
  obtain ⟨c, hc, hid, hpush, hpull⟩ := frameCoordinatesOfUniversal A φ univ
  let m : ∀ T : Over S, (T ⟶ G) → (T ⟶ P) → (T ⟶ P) :=
    fun T g p => c T _ (B.act g (A.pull p φ))
  have nat {T' T : Over S} (a : T' ⟶ T) (g : T ⟶ G) (p : T ⟶ P) :
      a ≫ m T g p = m T' (a ≫ g) (a ≫ p) := by
    unfold m
    erw [← hpull, B.pull, A.pull_comp, ← B.push, hpush]
    rfl
  have unit (T : Over S) (p : T ⟶ P) : m T 1 p = p := by
    unfold m
    rw [B.one, hid]
  have mul (T : Over S) (g h : T ⟶ G) (p : T ⟶ P) :
      m T (g * h) p = m T g (m T h p) := by
    obtain ⟨f, hf⟩ := hc T _ (B.act h (A.pull p φ))
    change c T _ (B.act (g * h) (A.pull p φ)) = c T _ (B.act g (A.pull (m T h p) φ))
    rw [B.mul]
    exact (congrArg (fun v => c T _ (B.act g v)) hf.symm).trans
      ((congrArg (c T _) (B.push f g _).symm).trans (hpush T _ _ f _))
  refine ⟨Stacks.CategoryTheory.modObjOfHoms P m nat unit mul, ?_⟩
  intro T g p
  rw [Stacks.CategoryTheory.modObjOfHoms_hom_smul P m nat unit mul T g p]
  exact hc T _ (B.act g (A.pull p φ))

end HodgeAtoms
