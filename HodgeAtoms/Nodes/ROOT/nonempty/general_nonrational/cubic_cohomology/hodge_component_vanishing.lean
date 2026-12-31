module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.Geometry.Symplectic.Manifold.Kahler

@[expose] public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- On a compact Kähler manifold, if one Hodge component of a cohomology group is the whole group,
then every other Hodge component of that group is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.hodge_component_vanishing"]
theorem hodgeComponent_eq_bot_of_eq_top
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X))
    {p q a b : ℕ} (h : a + b = p + q) (hne : ¬ (a = p ∧ b = q))
    (htop : (h ▸ (HodgeAtoms.deRhamClass (E := E) X).2 a b :
      Submodule ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (p + q)).obj (Opposite.op (TopCat.of X)))) = ⊤) :
    (HodgeAtoms.deRhamClass (E := E) X).2 p q = ⊥ := by
  have hI := kahlerCohomologyHodgeDecomposition (E := E) (X := X) σ hσ (p + q)
  let i : ↥(Finset.antidiagonal (p + q)) := ⟨(a, b), Finset.mem_antidiagonal.2 h⟩
  let j : ↥(Finset.antidiagonal (p + q)) := ⟨(p, q), Finset.mem_antidiagonal.2 rfl⟩
  have hij : i ≠ j := fun e => hne (by
    have := congrArg Subtype.val e
    simpa [i, j] using this)
  have hd := hI.submodule_iSupIndep.pairwiseDisjoint hij
  have hd' : Disjoint (⊤ : Submodule ℂ _) ((HodgeAtoms.deRhamClass (E := E) X).2 p q) := by
    rw [← htop]
    exact hd
  exact top_disjoint.mp hd'

end HodgeAtoms
