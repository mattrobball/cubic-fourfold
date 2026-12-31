module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Transport a trace through an adjunction. Only the unit at the chosen
object after applying the base pushforward needs to be invertible. -/
theorem traceComparisonOfUnit
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (q : C ⥤ E) (p : D ⥤ E) (c : R ⋙ q ≅ p)
    {H : C} {K : D} {U : E} (t : q.obj H ⟶ U) (s : p.obj K ⟶ U)
    (hu : IsIso (q.map (adj.unit.app H)))
    (hs : Function.Bijective (fun a : L.obj H ⟶ K => p.map a ≫ s)) :
    ∃! b : H ⟶ R.obj K, q.map b ≫ c.hom.app K ≫ s = t := by
  let e : q.obj H ≅ p.obj (L.obj H) :=
    asIso (q.map (adj.unit.app H)) ≪≫ c.app (L.obj H)
  have eqn (a : L.obj H ⟶ K) :
      q.map (adj.homEquiv H K a) ≫ c.hom.app K ≫ s = t ↔
        p.map a ≫ s = e.inv ≫ t := by
    rw [e.eq_inv_comp, Adjunction.homEquiv_apply, Functor.map_comp_assoc,
      ← Functor.comp_map R q a, c.hom.naturality_assoc]
    change _ ↔ (q.map (adj.unit.app H) ≫ c.hom.app (L.obj H)) ≫ p.map a ≫ s = t
    rw [Category.assoc]
  obtain ⟨a, ha, uniq⟩ := hs.existsUnique (e.inv ≫ t)
  refine ⟨adj.homEquiv H K a, (eqn a).mpr ha, ?_⟩
  intro b hb
  obtain ⟨a', rfl⟩ := (adj.homEquiv H K).surjective b
  exact congrArg (adj.homEquiv H K) (uniq a' ((eqn a').mp hb))

end HodgeAtoms.Stack
