module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map

public section

open scoped DirectSum

universe u v

namespace HodgeAtoms

/-- The canonical map sends a homogeneous element to its quotient sequence in that degree. -/
@[blueprint "degreewise_completion_canonical_map_of_mem"]
theorem degreewiseCompletionCanonicalMap_of_mem
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ r : R, algebraMap R P r ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (w : ℤ) (g : G w) :
    degreewiseCompletionCanonicalMap q (g : P) =
      DirectSum.of (fun i => ↥((q.quotientTower i).lim)) w
        (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g) := by
  letI : ∀ i : ℤ, AddCommGroup ↥((q.quotientTower i).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  let eG : (⨁ u : ℤ, ↥(G u)) ≃ₗ[R] P :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal
  have heG : eG.symm (g : P) = DirectSum.lof R ℤ (fun u => ↥(G u)) w g := by
    apply eG.injective
    rw [eG.apply_symm_apply]
    change (g : P) = DirectSum.coeLinearMap G (DirectSum.lof R ℤ (fun u => ↥(G u)) w g)
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  change DirectSum.lmap (fun u => TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u))
    (eG.symm (g : P)) = _
  rw [heG, DirectSum.lof_eq_of, DirectSum.lmap_of] <;> exact Eq.refl _

end HodgeAtoms
