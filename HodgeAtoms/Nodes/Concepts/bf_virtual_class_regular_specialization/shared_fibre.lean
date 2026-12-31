module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_order
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType

public section

open AlgebraicGeometry CategoryTheory Order

namespace HodgeAtoms.Stack

/-- Shared branches of the two parameters are exactly the complete fibres
over ambient divisors contained in their common zero scheme. -/
theorem regularSpecialization_sharedFibre {K : Type} [Field K] {X Y T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian X]
    (p : X ⟶ Y) [IsFinite p] [IsDominant p] (k : Y ⟶ Spec (.of K)) [LocallyOfFiniteType k]
    (l : T ⟶ Y) [IsClosedImmersion l]
    (f g : Y.functionFieldˣ) (a b : ∀ y : Y, Y.presheaf.stalk y)
    (ha : ∀ y, algebraMap _ Y.functionField (a y) = f.val)
    (hb : ∀ y, algebraMap _ Y.functionField (b y) = g.val)
    (hl : ∀ y, y ∈ Set.range l ↔ ¬ IsUnit (a y) ∧ ¬ IsUnit (b y))
    (S : Finset X) (hS : ∀ x ∈ S, coheight x = 1)
    (hs : ∀ x : X, X.ord (p.functionFieldMap f.val) x ≠ 0 → x ∈ S) :
    let J := {x : S // X.ord (p.functionFieldMap f.val) x.val ≠ 0 ∧
      X.ord (p.functionFieldMap g.val) x.val ≠ 0}
    let I := {t : T // coheight (l t) = 1}
    Finite I ∧ ∃ q : J → I, (∀ j, p j.val.val = l (q j).val) ∧
      ∀ i z, p z = l i.val → ∃ j, q j = i ∧ j.val.val = z := by
  intro J I
  have := IsSchemeTheoreticallyDominant.of_isDominant p
  have van (x : X) (hx : coheight x = 1) :
      p x ∈ Set.range l ↔ X.ord (p.functionFieldMap f.val) x ≠ 0 ∧
        X.ord (p.functionFieldMap g.val) x ≠ 0 := by
    rw [hl, ne_eq, ne_eq, regularSpecialization_normalOrder p x hx f _ (ha _),
      regularSpecialization_normalOrder p x hx g _ (hb _)]
  have lift (j : J) : ∃ i : I, p j.val.val = l i.val := by
    obtain ⟨t, ht⟩ := (van j.val.val (hS _ j.val.property)).mpr j.property
    exact ⟨⟨t, ht ▸ (p.coheight_apply_eq K k j.val.val).trans (hS _ j.val.property)⟩, ht.symm⟩
  choose q hq using lift
  have full (i : I) (z : X) (hz : p z = l i.val) : ∃ j, q j = i ∧ j.val.val = z := by
    have hc : coheight z = 1 := by rw [← p.coheight_apply_eq K k z, hz]; exact i.property
    have h := (van z hc).mp ⟨i.val, hz.symm⟩
    let j : J := ⟨⟨z, hs z h.1⟩, h⟩
    exact ⟨j, Subtype.ext (l.isClosedEmbedding.injective ((hq j).symm.trans hz)), rfl⟩
  refine ⟨Finite.of_surjective q ?_, q, hq, full⟩
  intro i
  obtain ⟨z, hz⟩ := p.surjective (l i.val)
  obtain ⟨j, hj, _⟩ := full i z hz
  exact ⟨j, hj⟩

end HodgeAtoms.Stack
