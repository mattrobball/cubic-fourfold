module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.InducedCategory
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.natural_descent

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A vertical comparison natural for all arrows between chart images respects
matching on the two lifts of any arrow, even if those lifts use different sections. -/
theorem verticalChartMatching {C : SchPseudofunctor.{0}} {M K : StackInGroupoids.{0}}
    (z : C ⟶ M.toSchPseudofunctor)
    (F G : M.toSchPseudofunctor ⟶ K.toSchPseudofunctor) :
    let L := map z
    let A := map F
    let B := map G
    let J := inducedFunctor L.obj
    ∀ (e : J ⋙ A ≅ J ⋙ B)
      (_ : ∀ w, (e.hom.app w).base = 𝟙 (J.obj w).base),
    ∃ t : L ⋙ A ≅ L ⋙ B, (∀ w, (t.hom.app w).base = 𝟙 w.base) ∧
      ∀ (w : C.CoGrothendieck) {x : M.toSchPseudofunctor.CoGrothendieck} (p : L.obj w ⟶ x)
        {u : K.toSchPseudofunctor.CoGrothendieck} (i j : u ⟶ A.obj (L.obj w)),
        i ≫ A.map p = j ≫ A.map p →
        i ≫ (t.hom.app w ≫ B.map p) = j ≫ (t.hom.app w ≫ B.map p) := by
  intro L A B J e he
  let E (w : C.CoGrothendieck) := e.app w
  have nat {v w : C.CoGrothendieck} (r : L.obj v ⟶ L.obj w) :
      A.map r ≫ (E w).hom = (E v).hom ≫ B.map r :=
    e.hom.naturality (show (show InducedCategory _ L.obj from v) ⟶ (show InducedCategory _ L.obj from w) from ⟨r⟩)
  refine ⟨NatIso.ofComponents E (fun f => nat (L.map f)), fun w => he w, ?_⟩
  intro w x p u i j hij
  let v : C.CoGrothendieck := ⟨u.base, (C.map i.base.op.toLoc).toFunctor.obj w.fiber⟩
  let a : L.obj v ⟶ L.obj w := L.map (show v ⟶ w from ⟨i.base, 𝟙 _⟩)
  have h : (a ≫ p).base = j.base ≫ p.base := congrArg (fun k => k.base) hij
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := total_arrow_factor_right (M := M) p j.base (a ≫ p) h
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := total_arrow_factor_right (M := K) (A.map a) (𝟙 u.base) i
    (Category.id_comp i.base).symm
  have hj : r ≫ A.map b = j := by
    have uniq := total_arrow_factor_right (M := K) (A.map p) j.base (j ≫ A.map p) rfl
    refine uniq.unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · change r.base ≫ b.base = j.base
      rw [hr, hb, Category.id_comp]
    · rw [Category.assoc, ← A.map_comp, hb', A.map_comp, ← Category.assoc, hr', hij]
  change i ≫ (E w).hom ≫ B.map p = j ≫ (E w).hom ≫ B.map p
  rw [← hr', ← hj, Category.assoc, Category.assoc, ← Category.assoc (A.map a),
    ← Category.assoc (A.map b), nat a, nat b, Category.assoc (E v).hom,
    Category.assoc (E v).hom, ← B.map_comp, ← B.map_comp, hb']

end HodgeAtoms
