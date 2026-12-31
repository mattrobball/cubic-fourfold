module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication

@[expose] public section

open Finset TauCeti

namespace HodgeAtoms.SourceMapInjective


variable {H G K : Type*} [AddCommMonoid H] [AddCommMonoid G] [CommRing K]


variable {eH : H →+ ℝ} {eG : G →+ ℝ}

/-- If two series have finite fibres over `G`, and every element of `G` has finitely many
decompositions as a sum, then finitely many pairs of support classes push forward to a sum `α`. -/
theorem finite_pairs (p : H →+ G) (hanti : ∀ α : G, {q : G × G | q.1 + q.2 = α}.Finite)
    {f g : NovikovSeries K H eH} (hf : ∀ α, {β | p β = α ∧ f.coeff β ≠ 0}.Finite)
    (hg : ∀ α, {β | p β = α ∧ g.coeff β ≠ 0}.Finite) (α : G) :
    {q : H × H | p q.1 + p q.2 = α ∧ f.coeff q.1 ≠ 0 ∧ g.coeff q.2 ≠ 0}.Finite := by
  refine ((hanti α).biUnion fun r _ => (hf r.1).prod (hg r.2)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hx, hy⟩
  exact Set.mem_biUnion (show (p x, p y) ∈ {q : G × G | q.1 + q.2 = α} from hxy)
    ⟨⟨rfl, hx⟩, ⟨rfl, hy⟩⟩





end HodgeAtoms.SourceMapInjective
