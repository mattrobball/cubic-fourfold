module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import TauCeti.Geometry.Hodge.Graded
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.dolbeault_clause_of_projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Mathlib.LinearAlgebra.Basis.VectorSpace
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_graded_piece_finrank_le_dolbeault.hodge_filtration_graded_piece_dolbeault_subquotient.native_hodge_surjection.projection_dolbeault

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Orthogonality criterion: in an internal direct sum `M = ⊕ W i`, a subspace `F`
containing the summands with `P i` and annihilated by the dual summands `U i` with
`¬P i` (for a pairing `B` vanishing off the diagonal and nondegenerate on each
complementary pair `(W i, U i)`) is exactly the sum of the `W i` with `P i`. -/
private theorem eq_iSup_of_pairing_annihilation
    {K : Type*} [Field K] {M N ι : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [DecidableEq ι] [Fintype ι]
    {W : ι → Submodule K M} {U : ι → Submodule K N} {F : Submodule K M}
    {P : ι → Prop}
    (B : M →ₗ[K] N →ₗ[K] K)
    (hW : DirectSum.IsInternal W)
    (hcontains : ∀ i, P i → W i ≤ F)
    (hoff : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ U j, B x y = 0)
    (hann : ∀ i, ¬P i → ∀ x ∈ F, ∀ y ∈ U i, B x y = 0)
    (hnondeg : ∀ i, ∀ x ∈ W i, (∀ y ∈ U i, B x y = 0) → x = 0) :
    F = ⨆ i, ⨆ _ : P i, W i := by
  apply le_antisymm
  · intro x hxF
    let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW
    let ξ : ∀ i, W i := fun i => e.symm x i
    have hxsum : x = ∑ i, (ξ i : M) := by
      have h1 : e (e.symm x) = x := e.apply_symm_apply x
      rw [← h1]
      classical
      show DirectSum.coeLinearMap W (e.symm x) = ∑ i, (ξ i : M)
      rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum_eq_sum_fintype]
      · simp only [DFinsupp.equivFunOnFintype_apply]
        rfl
      · intro i
        simp
    have hξ0 : ∀ i, ¬P i → (ξ i : M) = 0 := by
      intro i hi
      apply hnondeg i (ξ i : M) (ξ i).2
      intro y hy
      have hBy : B x y = 0 := hann i hi x hxF y hy
      rw [hxsum, map_sum] at hBy
      simp only [LinearMap.sum_apply] at hBy
      rw [Finset.sum_eq_single i] at hBy
      · exact hBy
      · intro j _ hji
        exact hoff j i hji (ξ j : M) (ξ j).2 y hy
      · intro hi'
        simp at hi'
    rw [hxsum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : P i
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (ξ i).2)
    · rw [hξ0 i hi]
      exact Submodule.zero_mem _
  · exact iSup₂_le fun i hi => hcontains i hi

/-- The joint image of two scalar-compatible maps is a subspace. If the first map
surjects onto the quotient and kills the kernel of the second there, it descends to the
image of the second map and extends linearly to its whole codomain. -/
private theorem surjection_of_scalarCompatible
    {K A V D : Type*} [Field K] [AddCommGroup A] [AddCommGroup V] [Module K V]
    [AddCommGroup D] [Module K D]
    (s : K → A → A) (Φ : A →+ V) (Ψ : A →+ D)
    (hΦ : ∀ c x, Φ (s c x) = c • Φ x) (hΨ : ∀ c x, Ψ (s c x) = c • Ψ x)
    (F₀ F₁ : Submodule K V) (hrange : ∀ v ∈ F₀, ∃ x, Φ x = v) (hmem : ∀ x, Φ x ∈ F₀)
    (hker : ∀ x, Ψ x = 0 → Φ x ∈ F₁) :
    ∃ l : D →ₗ[K] (F₀ ⧸ F₁.comap F₀.subtype), Function.Surjective l := by
  let G : Submodule K (V × D) :=
    { carrier := Set.range fun x => (Φ x, Ψ x)
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨x, rfl⟩
        exact ⟨s c x, by simp [hΦ, hΨ]⟩ }
  have hG : ∀ z : G, ∃ x, (z : V × D) = (Φ x, Ψ x) := fun z => by
    obtain ⟨x, hx⟩ := z.2
    exact ⟨x, hx.symm⟩
  let f₁ : G →ₗ[K] F₀ := (LinearMap.fst K V D ∘ₗ G.subtype).codRestrict F₀ (fun z => by
    obtain ⟨x, hx⟩ := hG z
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.fst_apply, hx]
    exact hmem x)
  let f : G →ₗ[K] F₀ ⧸ F₁.comap F₀.subtype := (F₁.comap F₀.subtype).mkQ ∘ₗ f₁
  let g : G →ₗ[K] D := LinearMap.snd K V D ∘ₗ G.subtype
  have hkg : LinearMap.ker g ≤ LinearMap.ker f := by
    intro z hz
    obtain ⟨x, hx⟩ := hG z
    have h0 : Ψ x = 0 := by
      have : g z = 0 := hz
      simpa [g, hx] using this
    rw [LinearMap.mem_ker]
    simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype]
    simp only [f₁, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.fst_apply, hx]
    exact hker x h0
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨x, hx⟩ := hrange v v.2
    refine ⟨⟨(Φ x, Ψ x), x, rfl⟩, ?_⟩
    simp only [f, LinearMap.comp_apply]
    congr 1
    apply Subtype.ext
    simp [f₁, hx]
  let f' := (LinearMap.ker g).liftQ f hkg
  have hf' : Function.Surjective f' := by
    intro w
    obtain ⟨z, rfl⟩ := hf w
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  let e := g.quotKerEquivRange
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (f'.comp e.symm.toLinearMap)
  refine ⟨l, fun w => ?_⟩
  obtain ⟨z, rfl⟩ := hf' w
  refine ⟨(e z).val, ?_⟩
  exact (LinearMap.congr_fun hl (e z)).trans (congrArg f' (e.symm_apply_apply z))

/-- The smooth Hodge component maps surjectively onto the adjacent algebraic Hodge-filtration
graded piece. -/
@[blueprint "hodge_filtration_graded_piece_dolbeault_subquotient_native_hodge_surjection"]
theorem hodgeFiltration_gradedPiece_nativeHodge_surjection
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)] (p q : ℕ) :
    ∃ f : ((HodgeAtoms.deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 p q) →ₗ[ℂ]
        TauCeti.Hodge.weightGradedComplex
          (fun k : ℤ => hodgeFiltrationComplexSubmodule X (-k) ((p + q : ℕ) : ℤ)) (-(p : ℤ)),
      Function.Surjective f := by
  let n := ((p + q : ℕ) : ℤ)
  let : CompactSpace (ComplexPoint X) := inferInstance
  obtain ⟨N, f, hf, hi, -⟩ := complexPoint_projective_embedding X d
  obtain ⟨e, -⟩ := hodgeDecompositionDolbeaultClauseOfProjective (E := Fin d → ℂ)
    (ComplexPoint X) ⟨N, f, hf, hi⟩ p q
  obtain ⟨Ψ, hΨ, hker⟩ := filteredDeRham_projection_dolbeault X d p q n (Nat.cast_add p q)
  have hΦ : ∀ (c : ℂ) (x : FilteredDeRhamHypercohomology X (p : ℤ) n),
      filteredToDeRhamCohomology X (p : ℤ) n
          (hypercohomologyMap X (hodgeFilteredDeRhamComplexScalar X (p : ℤ) c) _ x) =
        c • filteredToDeRhamCohomology X (p : ℤ) n x := by
    intro c x
    rw [deRham_complex_smul_eq]
    show hypercohomologyMap X (hodgeFilteredDeRhamInclusion X (p : ℤ)) _
        (hypercohomologyMap X (hodgeFilteredDeRhamComplexScalar X (p : ℤ) c) _ x) =
      hypercohomologyMap X (scalarHolomorphicDeRhamComplexInt X c) _
        (hypercohomologyMap X (hodgeFilteredDeRhamInclusion X (p : ℤ)) _ x)
    rw [← hypercohomologyMap_comp_apply, ← hypercohomologyMap_comp_apply]
    exact congrArg (fun g => hypercohomologyMap X g n x)
      (HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion _ _)
  let F := fun r : ℤ => hodgeFiltrationComplexSubmodule X r n
  obtain ⟨l, hl⟩ := surjection_of_scalarCompatible
    (fun c x => hypercohomologyMap X (hodgeFilteredDeRhamComplexScalar X (p : ℤ) c) n x)
    (filteredToDeRhamCohomology X (p : ℤ) n) Ψ hΦ hΨ (F p) (F ((p : ℤ) + 1))
    (fun v hv => AddMonoidHom.mem_range.mp hv) (fun x => AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)
    hker
  change ∃ g : _ →ₗ[ℂ] (F (-(-(p : ℤ))) ⧸
    (F (-(-(p : ℤ) - 1))).comap (F (-(-(p : ℤ)))).subtype), Function.Surjective g
  rw [neg_neg, show -(-(p : ℤ) - 1) = (p : ℤ) + 1 by ring]
  exact ⟨l.comp e.toLinearMap, hl.comp e.surjective⟩

end HodgeAtoms
