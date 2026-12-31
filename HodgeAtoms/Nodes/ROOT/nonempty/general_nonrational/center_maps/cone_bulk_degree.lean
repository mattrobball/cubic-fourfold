module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_mem_grade
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear

public section

open scoped DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The integer degree of a bulk monomial with no odd (exterior) part is even. -/
theorem monomialBidegree_fst_even_of_snd_empty
    {ι : Type*} [LinearOrder ι] (d : ι → ℕ)
    (I : {a : ι // Even (d a)} →₀ ℕ) :
    Even ((CountableSuperPolynomialAlgebra.monomialBidegree d (I, ∅)).1) := by
  have h : (CountableSuperPolynomialAlgebra.monomialBidegree d (I, ∅)).1 =
      I.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) := by
    simp [CountableSuperPolynomialAlgebra.monomialBidegree]
  rw [h]
  change Even (∑ a ∈ I.support, (I a : ℤ) * (2 - (d a.1 : ℤ)))
  refine Finset.even_sum _ fun a _ => ?_
  obtain ⟨m, hm⟩ := a.2
  refine ⟨(I a : ℤ) * (1 - m), ?_⟩
  rw [hm]
  push_cast
  ring

private theorem degreewiseCompletionLevelLift_mem_of_component
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
    {N : Type} [AddCommGroup N] [Module R N]
    (f : P →ₗ[R] N) (hf : ∀ z ∈ J n, f z = 0)
    (L : degreewiseBulkCoordinateCompletion q →ₗ[R] N)
    (hL : L = degreewiseCompletionLevelLift q n f hf)
    (w : ℤ) (S_sub : Submodule R N) (hf0 : ∀ y ∈ G w, f y ∈ S_sub)
    (x : degreewiseBulkCoordinateCompletion q)
    (hcomp : ∀ u : ℤ, u ≠ w → degreewiseCompletionComponent q x u = 0) :
    L x ∈ S_sub := by
  subst hL
  have hx : x = DirectSum.lof R ℤ (fun u => (q.quotientTower u).lim) w
      (degreewiseCompletionComponent q x w) := by
    apply DirectSum.ext
    intro u
    by_cases hu : u = w
    · subst hu
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w u _ hu]
      exact hcomp u hu
  rw [hx, degreewiseCompletionLevelLift]
  erw [DirectSum.toModule_lof]
  obtain ⟨y, hy⟩ := TauCeti.ModuleTower.quotientsπ_surjective (K w) (q.kernel_antitone w) n
    ((q.quotientTower w).limπ n (degreewiseCompletionComponent q x w))
  have hlift : TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n
      (f ∘ₗ (G w).subtype) (fun z hz => hf z ((q.kernel_iff w n z).mp hz))
      (TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n y) = f y.1 :=
    TauCeti.ModuleTower.quotientsLift_quotientsπ (K w) (q.kernel_antitone w) n
      (f ∘ₗ (G w).subtype) (fun z hz => hf z ((q.kernel_iff w n z).mp hz)) y
  change TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n
      (f ∘ₗ (G w).subtype) (fun z hz => hf z ((q.kernel_iff w n z).mp hz))
      ((q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ∈ S_sub
  rw [← hy, hlift]
  exact hf0 y.1 y.2

/-- Under an actual cone-bulk structure, an element of the bidegree-`(w, p)` piece maps into the
degree-`w` component only: all its other homogeneous completion components vanish. -/
theorem component_eq_zero_of_mem_grading
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    {data : ConeBulkCompletionData R S GS M degM wt d}
    {A : Type} [Ring A] [Algebra R A]
    {e : A ≃ₐ[R] coneBulkCompletedAlgebra data}
    {grading : ℤ × ZMod 2 → Submodule R A} {𝒜 : ZMod 2 → Submodule R A} {F : ℕ → Ideal A}
    (hstruct : IsActualConeBulkStructure data e grading 𝒜 F) :
    ∀ {w : ℤ} {x : A}, x ∈ (⨆ p : ZMod 2, grading (w, p)) →
      ∀ u : ℤ, u ≠ w → degreewiseCompletionComponent data.quotData (e x) u = 0 := by
  intro w x hx
  let W : Submodule R A :=
    { carrier := {x | ∀ u : ℤ, u ≠ w →
        degreewiseCompletionComponent data.quotData (e x) u = 0}
      zero_mem' := fun u _ => by
        rw [map_zero, degreewiseCompletionComponent_eq_component]
        exact map_zero _
      add_mem' := fun {x y} hx hy u hu => by
        rw [map_add, degreewiseCompletionComponent_add, hx u hu, hy u hu, add_zero]
      smul_mem' := fun s {x} hx u hu => by
        rw [map_smul, degreewiseCompletionComponent_smul, hx u hu, smul_zero] }
  have hle : (⨆ p : ZMod 2, grading (w, p)) ≤ W := by
    refine iSup_le fun p => ?_
    intro x hx
    exact ((hstruct.1 w p x).mp hx).1
  exact hle hx

/-- For cone-bulk completion data over a `ℤ`-graded commutative `R`-algebra `(S, GS)` and an
element `x` of its degreewise completion whose only nonzero component is in degree `w`, the
cone-bulk coefficient at a curve class `c` and bulk monomial `mb` lies in `GS` at degree
`w - degM c - (integer degree of mb)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree"]
theorem coneBulkCoefficient_mem_of_degree
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (w : ℤ) (x : degreewiseBulkCoordinateCompletion data.quotData)
    (hcomp : ∀ u : ℤ, u ≠ w → degreewiseCompletionComponent data.quotData x u = 0)
    (c : M) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) :
    coneBulkCoefficient data c mb x ∈
      GS (w - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) :=
  degreewiseCompletionLevelLift_mem_of_component data.quotData (coneBulkCoefficientLevel wt c mb)
    (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
    (coneTensorCoefficient_eq_zero_of_mem data c mb)
    (coneBulkCoefficient data c mb) rfl
    w (GS (w - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1))
    (fun y hy => coneTensorCoefficient_mem_grade R S GS M degM wt d data w c mb y hy)
    x hcomp

end HodgeAtoms
