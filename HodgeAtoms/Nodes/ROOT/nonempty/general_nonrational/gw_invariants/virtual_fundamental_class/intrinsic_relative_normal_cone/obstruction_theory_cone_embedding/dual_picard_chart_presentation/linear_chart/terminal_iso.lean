module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- A prescribed base isomorphism between two diagrams in a category
fibred in groupoids lifts as soon as its terminal component does.
The lift retains the given terminal marking. -/
theorem chartIsoOfTerminal {A B E : Type*} [Category A] [Category B] [Category E]
    (p : E ⥤ B) (hp : ∀ {x y : E} (f : x ⟶ y), p.IsStronglyCartesian (p.map f) f)
    {F G : A ⥤ E} (e : F ⋙ p ≅ G ⋙ p) {o : A} (ho : IsTerminal o)
    (k : F.obj o ⟶ G.obj o) (hk : p.map k = e.hom.app o) :
    ∃ i : F ≅ G, i.hom.app o = k ∧ ∀ a, p.map (i.hom.app a) = e.hom.app a := by
  have lift (a : A) : ∃ u : F.obj a ⟶ G.obj a, p.map u = e.hom.app a ∧
      u ≫ G.map (ho.from a) = F.map (ho.from a) ≫ k := by
    have := hp (G.map (ho.from a))
    have h : p.map (F.map (ho.from a) ≫ k) =
        e.hom.app a ≫ p.map (G.map (ho.from a)) := by
      rw [p.map_comp, hk]
      exact e.hom.naturality _
    let u := Functor.IsStronglyCartesian.map p _ (G.map (ho.from a)) h (F.map (ho.from a) ≫ k)
    have : p.IsHomLift (e.hom.app a) u := Functor.IsStronglyCartesian.map_isHomLift _ _ _ _ _
    exact ⟨u, (IsHomLift.eq_of_isHomLift p _ u).symm, Functor.IsStronglyCartesian.fac _ _ _ _ _⟩
  choose u hu hf using lift
  have nat {a b : A} (f : a ⟶ b) : F.map f ≫ u b = u a ≫ G.map f := by
    have := hp (G.map (ho.from b))
    have hl : p.map (F.map f ≫ u b) = p.map (u a ≫ G.map f) := by
      rw [p.map_comp, p.map_comp, hu, hu]
      exact e.hom.naturality f
    have : p.IsHomLift (p.map (F.map f ≫ u b)) (u a ≫ G.map f) := by
      rw [hl]
      infer_instance
    refine Functor.IsStronglyCartesian.ext p (p.map (G.map (ho.from b))) (G.map (ho.from b))
      (p.map (F.map f ≫ u b)) ?_
    rw [Category.assoc, hf, Category.assoc, ← G.map_comp, ← Category.assoc, ← F.map_comp,
      ho.hom_ext (f ≫ ho.from b) (ho.from a), hf]
  have hi (a : A) : IsIso (u a) := by
    have := hp (u a)
    have : IsIso (p.map (u a)) := by rw [hu]; infer_instance
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso p (p.map (u a)) (u a)
  refine ⟨NatIso.ofComponents (fun a => asIso (u a)) (fun f => nat f), ?_, hu⟩
  change u o = k
  simpa only [ho.hom_ext (ho.from o) (𝟙 o), Functor.map_id, Category.comp_id,
    Category.id_comp] using hf o

end HodgeAtoms.Stack
