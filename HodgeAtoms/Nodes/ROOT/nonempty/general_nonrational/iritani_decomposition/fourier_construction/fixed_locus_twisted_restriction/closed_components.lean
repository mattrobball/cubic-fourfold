module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_restrict

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

/-- Maximal integral substacks of C remain exactly the maximal integral
substacks contained in C after passing to the ambient stack. -/
theorem bigJFixed_closed_components {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (C : ClosedSubstack X.X) (hC : IsSeparatedDMFiniteType (C.toStackOver X))
    (hi : IsProperMorphismDMStacks hC hX (C.inclusionOver X))
    (I : IntegralClosedSubstack (C.toStackOver X)) (V : IntegralClosedSubstack X)
    (h : ∀ T x, V.W.objects.prop T x ↔ ∃ hx : C.objects.prop T x, I.W.objects.prop T ⟨x,hx⟩) :
    (I.W ≤ ClosedSubstack.top _ ∧ ∀ J : IntegralClosedSubstack (C.toStackOver X),
      J.W ≤ ClosedSubstack.top _ → I.W ≤ J.W → J.W ≤ I.W) ↔
    (V.W ≤ C ∧ ∀ Z : IntegralClosedSubstack X, Z.W ≤ C → V.W ≤ Z.W → Z.W ≤ V.W) := by
  have top (J : IntegralClosedSubstack (C.toStackOver X)) : J.W ≤ ClosedSubstack.top _ := by
    apply ClosedSubstack.le_iff.mpr
    intro T x _
    rw [ClosedSubstack.top_objects_prop]
    trivial
  have cmp (J : IntegralClosedSubstack (C.toStackOver X)) (Z : IntegralClosedSubstack X)
      (hz : ∀ T x, Z.W.objects.prop T x ↔ ∃ hx : C.objects.prop T x, J.W.objects.prop T ⟨x,hx⟩) :
      (V.W ≤ Z.W ↔ I.W ≤ J.W) ∧ (Z.W ≤ V.W ↔ J.W ≤ I.W) := by
    have aux (A B : IntegralClosedSubstack (C.toStackOver X)) (D E : IntegralClosedSubstack X)
        (ha : ∀ T x, D.W.objects.prop T x ↔ ∃ hx : C.objects.prop T x, A.W.objects.prop T ⟨x,hx⟩)
        (hb : ∀ T x, E.W.objects.prop T x ↔ ∃ hx : C.objects.prop T x, B.W.objects.prop T ⟨x,hx⟩) :
        D.W ≤ E.W ↔ A.W ≤ B.W := by
      rw [ClosedSubstack.le_iff, ClosedSubstack.le_iff]
      constructor
      · intro le T x hx
        exact ((hb T x.obj).mp (le T _ ((ha T _).mpr ⟨x.property,hx⟩))).choose_spec
      · intro le T x hx
        obtain ⟨u,v⟩ := (ha T x).mp hx
        exact (hb T x).mpr ⟨u, le T _ v⟩
    exact ⟨aux I J V Z h hz, aux J I Z V hz h⟩
  constructor
  · intro m
    refine ⟨ClosedSubstack.le_iff.mpr fun T x hx => ((h T x).mp hx).choose, ?_⟩
    intro Z hz le
    obtain ⟨J,hj⟩ := bigJFixed_closed_restrict C hC Z hz
    have c := cmp J Z (by
      intro T x
      rw [hj]
      constructor
      · intro hx
        exact ⟨ClosedSubstack.le_iff.mp hz T x hx, (ClosedSubstack.mem_inverseImage_iff _ _ _ _).mpr hx⟩
      · rintro ⟨u,v⟩
        exact (ClosedSubstack.mem_inverseImage_iff _ _ _ _).mp v)
    exact c.2.mpr (m.2 J (top J) (c.1.mp le))
  · intro m
    refine ⟨top I, ?_⟩
    intro J _ le
    obtain ⟨d,hd⟩ := integralClosedSubstack_dimension_eq_natCast J
    obtain ⟨Z, _, hz, -⟩ := bigJFixed_closed_image hX C hC hi J d
      ⟨by simpa using hd, by omega⟩
    have c := cmp J Z hz
    exact c.2.mp (m.2 Z (ClosedSubstack.le_iff.mpr fun T x hx => ((hz T x).mp hx).choose)
      (c.1.mpr le))

end HodgeAtoms
