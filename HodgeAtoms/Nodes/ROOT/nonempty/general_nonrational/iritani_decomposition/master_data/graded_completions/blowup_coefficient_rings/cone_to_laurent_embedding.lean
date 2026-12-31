module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom_injective

public section

open CategoryTheory
open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

-- Retain the dependent lets in the quotient and algebra packages.
set_option cleanup.letToHave false in
/-- Given a commutative ring `R`, positive `degZ`, negative `degA`, a graded Laurent completion
presentation `(S, GS)` for `(degZ, degA)`, bulk coordinate degrees `d`, graded weighted monoids
`(M_src, degSrc, wtSrc)` and `(M_tgt, degTgt, wtTgt)` with cone and bulk completion data and finite
weight sublevel sets on `M_tgt`, and additive homomorphisms `π : M_src →+ M_tgt` and `ν : M_src →+ ℤ`
satisfying injectivity of `c ↦ (π c, ν c)`, degree compatibility, and the degreewise continuity
cutoff, constructs the continuous degree-preserving injective `R`-algebra morphism in `AlgCat R`
from `R[z][[M_src, b]]` to `S[[M_tgt, b]]` induced on monomials by `z ↦ z`, `b_a ↦ b_a`, and
`c ↦ a^{ν(c)} · π(c)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding"]
noncomputable def coneToLaurentEmbedding
    (R : Type) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [instTgt : AddCommMonoid M_tgt]
    (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (hfin_tgt : ∀ B : ℝ, ({q : M_tgt | wtTgt q < B}).Finite)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hinj : Function.Injective (fun c => (π c, ν c)))
    (hdeg : ∀ c : M_src, degTgt (π c) + ν c * degA = degSrc c)
    (hcutoff : ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (j : ℕ) (c : M_src)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
              Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        (j : ℤ) * degZ + degSrc c + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        wtTgt (π c) < ((N + 1 : ℕ) : ℝ) →
        ν c < (M : ℤ) →
        wtSrc c < ((K + 1 : ℕ) : ℝ)) :
    { f : src.algebra ⟶ tgt.algebra // Function.Injective f } := by
  classical
  have assemble :
      ∀ {P₁ : Type} {instR₁ : Ring P₁} {instA₁ : Algebra R P₁}
        {G₁ : ℤ → Submodule R P₁}
        {K₁ : ∀ w : ℤ, ℕ → Submodule R (G₁ w)} {J₁ : ℕ → Ideal P₁}
        {alg_mem₁ : ∀ a : R, algebraMap R P₁ a ∈ G₁ 0}
        {hmul₁ : ∀ a b (x : G₁ a) (y : G₁ b), (x : P₁) * (y : P₁) ∈ G₁ (a + b)}
        (d₁ : QuotientComponentProductData (R := R) (P := P₁) (G := G₁) (K := K₁) (J := J₁) alg_mem₁ hmul₁)
        (A₁ : AlgCat R)
        (hA₁ : A₁ = degreewiseBulkCoordinateCompletion (R := R) d₁)
        {P₂ : Type} {instR₂ : Ring P₂} {instA₂ : Algebra R P₂}
        {G₂ : ℤ → Submodule R P₂}
        {K₂ : ∀ w : ℤ, ℕ → Submodule R (G₂ w)} {J₂ : ℕ → Ideal P₂}
        {alg_mem₂ : ∀ a : R, algebraMap R P₂ a ∈ G₂ 0}
        {hmul₂ : ∀ a b (x : G₂ a) (y : G₂ b), (x : P₂) * (y : P₂) ∈ G₂ (a + b)}
        (d₂ : QuotientComponentProductData (R := R) (P := P₂) (G := G₂) (K := K₂) (J := J₂) alg_mem₂ hmul₂)
        (A₂ : AlgCat R)
        (hA₂ : A₂ = degreewiseBulkCoordinateCompletion (R := R) d₂)
        (f : ∀ w : ℤ, (d₁.quotientTower w).lim →ₗ[R] (d₂.quotientTower w).lim),
        (∀ c : R, f 0 (d₁.scalarSequence c) = d₂.scalarSequence c) →
        (∀ (u v : ℤ) (x : (d₁.quotientTower u).lim) (y : (d₁.quotientTower v).lim),
          f (u + v) (d₁.coordinatewiseProduct u v x y) =
            d₂.coordinatewiseProduct u v (f u x) (f v y)) →
        (∀ w : ℤ, Function.Injective (f w)) →
        { F : A₁ ⟶ A₂ // Function.Injective F } := by
    intro P₁ instR₁ instA₁ G₁ K₁ J₁ alg_mem₁ hmul₁ d₁ A₁ hA₁
      P₂ instR₂ instA₂ G₂ K₂ J₂ alg_mem₂ hmul₂ d₂ A₂ hA₂ f hscalar hmul hf_inj
    subst hA₁
    subst hA₂
    exact ⟨degreewiseCompletionAlgHom d₁ d₂ f hscalar hmul,
      @degreewiseCompletionAlgHom_injective R _ P₁ instR₁ instA₁ G₁ K₁ J₁ alg_mem₁ hmul₁ d₁
        P₂ instR₂ instA₂ G₂ K₂ J₂ alg_mem₂ hmul₂ d₂ f hscalar hmul hf_inj⟩
  have hext := coneToLaurentExtension R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly
    M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hdeg hcutoff
  have hf_spec := Classical.choose_spec hext
  exact assemble src.quotData src.algebra src.algebra_eq
    tgt.quotData tgt.algebra tgt.algebra_eq
    (Classical.choose hext) hf_spec.1 hf_spec.2.1 (fun w =>
      coneToLaurentInjective R S GS laur.1.2.2 d GPoly M_src degSrc wtSrc M_tgt degTgt wtTgt
        src tgt π ν hinj w (Classical.choose hext w) (hf_spec.2.2 w))

end HodgeAtoms.BlowupCoefficientRings
