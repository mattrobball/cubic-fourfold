module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_shifted_linear_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_twisted_leibniz_transfer

public section

open scoped Topology

universe u v w

namespace HodgeAtoms

/-- An indexed family of raw twisted derivations, each shifting degree and filtration as in
the shifted linear extension theorem and obeying the raw product rule twisted by `ρ` at the
indices where `p` holds, lifts simultaneously to continuous twisted derivations on the
degreewise completion, twisted by the compatible completed algebra endomorphism `σ` at
those indices and by the identity elsewhere. -/
@[blueprint "degreewise_completion_shifted_twisted_family_lift"]
theorem degreewiseCompletion_shiftedTwistedFamily_exists
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {I : Type w} (p : I → Prop) [DecidablePred p]
    (D : I → P →ₗ[R] P) (c : I → ℤ) (s : I → ℕ)
    (hgrade : ∀ (i : I) (w : ℤ) (x : P), x ∈ G w → D i x ∈ G (w + c i))
    (hfilt : ∀ (i : I) (n : ℕ) (x : P), x ∈ J (n + s i) → D i x ∈ J n)
    (ρ : P → P)
    (σ : degreewiseBulkCoordinateCompletion q →ₐ[R]
      degreewiseBulkCoordinateCompletion q)
    (hσcont : @Continuous _ _ (degreewiseCompletionTopology q)
      (degreewiseCompletionTopology q) σ)
    (hσcompat : ∀ x : P,
      σ (degreewiseCompletionCanonicalMap q x) =
        degreewiseCompletionCanonicalMap q (ρ x))
    (hrawD : ∀ (i : I) (x y : P),
      D i (x * y) = D i x * y + (if p i then ρ x else x) * D i y) :
    ∃ L : I → degreewiseBulkCoordinateCompletion q →ₗ[R]
        degreewiseBulkCoordinateCompletion q,
      ∀ i : I,
        @Continuous _ _ (degreewiseCompletionTopology q)
          (degreewiseCompletionTopology q) (L i) ∧
        (∀ x : P, L i (degreewiseCompletionCanonicalMap q x) =
          degreewiseCompletionCanonicalMap q (D i x)) ∧
        (∀ f g : degreewiseBulkCoordinateCompletion q,
          L i (f * g) =
            L i f * g + (if p i then σ f else f) * L i g) := by
  have hex : ∀ i : I, ∃ Li : degreewiseBulkCoordinateCompletion q →ₗ[R]
        degreewiseBulkCoordinateCompletion q,
      @Continuous _ _ (degreewiseCompletionTopology q)
        (degreewiseCompletionTopology q) Li ∧
      (∀ x : P, Li (degreewiseCompletionCanonicalMap q x) =
        degreewiseCompletionCanonicalMap q (D i x)) ∧
      (∀ f g : degreewiseBulkCoordinateCompletion q,
        Li (f * g) =
          Li f * g + (if p i then σ f else f) * Li g) := by
    intro i
    obtain ⟨L, hLcont, hLext⟩ :=
      degreewiseCompletion_shiftedLinearExtension_exists q (D i) (c i) (s i)
        (hgrade i) (hfilt i)
    have hτcont : @Continuous _ _ (degreewiseCompletionTopology q)
        (degreewiseCompletionTopology q)
        ⇑(if p i then σ else AlgHom.id R (degreewiseBulkCoordinateCompletion q)) := by
      by_cases hpi : p i
      · simpa [hpi] using hσcont
      · simpa [hpi] using
          @continuous_id (degreewiseBulkCoordinateCompletion q)
            (degreewiseCompletionTopology q)
    have hτcompat : ∀ x : P,
        (if p i then σ else AlgHom.id R (degreewiseBulkCoordinateCompletion q))
            (degreewiseCompletionCanonicalMap q x) =
          degreewiseCompletionCanonicalMap q (if p i then ρ x else x) := by
      intro x
      by_cases hpi : p i
      · simpa [hpi] using hσcompat x
      · simp [hpi]
    have hraw : ∀ x y : P,
        L (degreewiseCompletionCanonicalMap q x *
            degreewiseCompletionCanonicalMap q y) =
          L (degreewiseCompletionCanonicalMap q x) *
            degreewiseCompletionCanonicalMap q y +
            (if p i then σ else AlgHom.id R (degreewiseBulkCoordinateCompletion q))
              (degreewiseCompletionCanonicalMap q x) *
              L (degreewiseCompletionCanonicalMap q y) := by
      intro x y
      calc L (degreewiseCompletionCanonicalMap q x *
            degreewiseCompletionCanonicalMap q y)
          = L (degreewiseCompletionCanonicalMap q (x * y)) := by
            rw [map_mul (degreewiseCompletionCanonicalMap q) x y]
        _ = degreewiseCompletionCanonicalMap q (D i (x * y)) := hLext _
        _ = degreewiseCompletionCanonicalMap q
              (D i x * y + (if p i then ρ x else x) * D i y) := by
            rw [hrawD i x y]
        _ = degreewiseCompletionCanonicalMap q (D i x) *
              degreewiseCompletionCanonicalMap q y +
              degreewiseCompletionCanonicalMap q (if p i then ρ x else x) *
                degreewiseCompletionCanonicalMap q (D i y) := by
            rw [map_add, map_mul, map_mul]
        _ = L (degreewiseCompletionCanonicalMap q x) *
              degreewiseCompletionCanonicalMap q y +
              (if p i then σ else AlgHom.id R (degreewiseBulkCoordinateCompletion q))
                (degreewiseCompletionCanonicalMap q x) *
                L (degreewiseCompletionCanonicalMap q y) := by
            rw [hLext x, hLext y, hτcompat x]
    refine ⟨L, hLcont, hLext, ?_⟩
    intro f g
    have htr := degreewiseCompletionTwistedLeibnizTransfer q L
      (if p i then σ else AlgHom.id R (degreewiseBulkCoordinateCompletion q))
      hLcont hτcont hraw f g
    by_cases hpi : p i <;> simpa [hpi] using htr
  choose L hL using hex
  exact ⟨L, hL⟩

end HodgeAtoms
