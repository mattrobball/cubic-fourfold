module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_tuple_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_virtual_degree

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory.Limits Finset
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "S" => Spec (CommRingCat.of ℂ)

open QRR
local notation "Laur" => LaurentPolynomial ℂ

/-- The ordered cover counts each selected component with its stabilizer multiplicity.
Summing its signed evaluations with the free powers fixed gives the raw contraction. -/
theorem bigJFixed_signed_cover_sum (Y F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {ν : Type} [Fintype ν] {N : ℕ}
    (emb : ↥(effectiveNumericalCurveClasses F.over.hom) →+ ↥(effectiveNumericalCurveClasses Y.over.hom)) (δ : Fin N → ℕ)
    (φ : ν → CohomologyRing F) (src dual : Fin N → ν → Laur) (last : ν → Laur)
    (D : ∀ m : ℕ, ↥(effectiveNumericalCurveClasses Y.over.hom) → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (m₀ : ℕ) (d₀ : ↥(effectiveNumericalCurveClasses Y.over.hom)) (j : ℕ) (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ)
    (s : ℕ) (e : effectiveNumericalCurveClasses F.over.hom)
    (σ : Fin m₀ → Fin s) (d : Fin s → ↥(effectiveNumericalCurveClasses Y.over.hom))
    (hd : (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀)
    {n : ℕ} (u : Fin n ↪ Fin s) {A : Fin n → Type} [∀ l, Fintype (A l)]
    (P : ∀ l, A l → ℕ → ν → Laur)
    (ev : (↥(representedStableMapNumericalFiber F e) × (∀ l, A l)) → (Fin n → ℕ) → Laur) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let leg := fun i t r => bigJFixed_leg δ src dual D (L i).card
      (d i) (fun a => k (f i a)) t (fun a => w (f i a)) r
    let inv := ∑ a : Fin m₀, ∑ b : Fin m₀,
      if a < b ∧ σ b < σ a then δ (w a) * δ (w b) else 0
    (∀ l t r, leg (u l) t r = ∑ a, P l a t r) →
    (∀ i ∈ (Finset.univ.map u)ᶜ, d i = 0 ∧ (L i).card = 1) →
    let T := ↥(representedStableMapNumericalFiber F e) × (∀ l, A l)
    let I := ↥(representedStableMapNumericalFiber Y d₀)
    let count := (Finset.univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    ∀ (C : I → Type) [∀ i, Fintype (C i)] (piece : ∀ i, C i → T → Laur)
      (selected : ∀ i, C i → Prop) (fixed : ∀ i, C i → Laur),
    (∑ i, ∑ c, ∑ t, piece i c t) = (∑ x, ∑ᶠ p, ev x p) →
    (∀ i a₀, (¬selected i a₀ ∧ ∀ t, piece i a₀ t = 0) ∨
      (selected i a₀ ∧ ∃ (J : T → Type) (_ : ∀ t, Fintype (J t)),
        Fintype.card (Σ t, J t) = count ∧
        ∀ t, piece i a₀ t = 0 ∧ IsEmpty (J t) ∨
      ∃ (B Z : StackOver S) (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
        (q : StackOver.Hom B Z) (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ R : SpaceRep q.left p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : J t => 𝟙 U)) ≅ Over.mk R.toBase) ∧
      ∃ (A : StackOver S) (a : ℤ) (r₁ r₀ : ℕ) (hA : SmoothAlgebraicStackOfDimension A a)
        (z : StackOver.Hom Z A) (w : StackOver.Hom B A)
        (c : (q.left ≫ z.left : B.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅
          w.left ≫ (𝟙 A.X : StackInGroupoids.Hom A.X A.X))
        (E : RelativePerfectObstructionTheory z.left hZ.1 hA.1)
        (E' : RelativePerfectObstructionTheory w.left hB.1 hA.1),
        E.IsBaseChangeCompatible E' q.left (𝟙 A.X) c ∧
        ∃ (hE : BehrendFantechiConeWitness (E := E) hZ hA z r₁ r₀)
          (hE' : BehrendFantechiConeWitness (E := E') hB hA w r₁ r₀)
          (v : rationalChowGroup Z.X (a + r₀ - r₁) →ₗ[ℚ] Laur),
          fixed i a₀ = v (behrendFantechiVirtualClass hZ hA z E hE) ∧
          ∀ hp : IsProperMorphismDMStacks hB hZ q,
          piece i a₀ t = v (chowProperPushforward ℂ (a + r₀ - r₁) hB hZ q hp
            (behrendFantechiVirtualClass hB hA w E' hE')))) →
    ∃ E : (Fin n → ℕ) ↪ (Fin s → ℕ),
    (∀ p l, E p (u l) = p l) ∧
    (∀ p a, σ a ∈ (Finset.univ.map u)ᶜ → E p (σ a) = k a) ∧
    ((∀ x p, ev x p = ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → ν,
      (∏ l, P l (x.2 l) (p l) (v (u l).castSucc)) *
      (∏ a ∈ Finset.univ.filter (fun a => σ a ∈ (Finset.univ.map u)ᶜ),
        src (w a) (v (σ a).castSucc)) *
      last (v (Fin.last s)) * eulerTwistedCorrelatorFixedClass F hw V (s+1)
        x.1.val.2 (fun i => φ (v i)) (Fin.snoc (α := fun _ => ℕ) (E p) j)) →
    (∑ i, ∑ c, if selected i c then (count : ℚ) • fixed i c else 0) = ∑ᶠ t, bigJFixed_rawContraction emb δ src dual last D
      (fun m e v => eulerNormalizationTwistedCorrelator F hw V m e (fun i => φ (v i)))
      m₀ d₀ j w k s e t σ d) := by
  intro L f leg inv hleg hfree T I count C inst piece selected fixed total hpiece
  obtain ⟨E, hu, hs, finish⟩ := bigJFixed_signed_tuple_contraction F hw V emb δ φ src dual last
    D m₀ d₀ j w k s e σ d hd u P ev hleg hfree
  refine ⟨E, hu, hs, fun he => Eq.trans ?_ (total.trans (finish he))⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  rcases hpiece i c with ⟨hn, hz⟩ | ⟨hy, J, hJ, hc, h⟩
  · rw [ite_eq_right hn]
    exact (Finset.sum_eq_zero fun t _ => hz t).symm
  · rw [ite_eq_left hy, ← hc]
    exact (bigJFixed_tuple_virtual_degree (fixed i c) (piece i c) J h).symm

end HodgeAtoms
