module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».countable_union_complement.closed_loci
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Topology.Closure

@[expose] public section

namespace HodgeAtoms

/-- Keep the countability argument independent of the construction of the
universal family. Only closures of the images of nondominant strata enter
the exceptional set. -/
@[blueprint "outside_countable_union_of_strata"]
theorem outsideCountableUnionOfStrata
    {B P : Type*} [TopologicalSpace B] {S : P → Type*} {ι : Type} [Countable ι]
    (underlying : P → B) (stratum : ι → Set (Σ b : P, S b)) (property : ∀ b, S b → Prop)
    (covers : ∀ b D, ∃ i, (⟨b, D⟩ : Σ b : P, S b) ∈ stratum i)
    (dominant : ∀ i,
      closure ((fun x : Σ b : P, S b => underlying x.1) '' stratum i) = Set.univ →
      ∀ b D, (⟨b, D⟩ : Σ b : P, S b) ∈ stratum i → property b D) :
    ∃ U : Set B, «def.countable_union_complement.closed_loci».{_, 0} B U ∧
      ∀ b, underlying b ∈ U → ∀ D, property b D := by
  classical
  let image (i : ι) : Set B :=
    (fun x : Σ b : P, S b => underlying x.1) '' stratum i
  let I := {i : ι // closure (image i) ≠ Set.univ}
  let Z (i : I) : Set B := closure (image i.val)
  let U : Set B := {b | ∀ i : I, b ∉ Z i}
  refine ⟨U, ⟨I, inferInstance, Z, fun i => ⟨isClosed_closure, i.property⟩, rfl⟩, ?_⟩
  intro b hb D
  obtain ⟨i, hi⟩ := covers b D
  by_cases hd : closure (image i) = Set.univ
  · exact dominant i hd b D hi
  · have hmem : underlying b ∈ image i := ⟨⟨b, D⟩, hi, rfl⟩
    exact False.elim (hb ⟨i, hd⟩ (subset_closure hmem))

end HodgeAtoms
