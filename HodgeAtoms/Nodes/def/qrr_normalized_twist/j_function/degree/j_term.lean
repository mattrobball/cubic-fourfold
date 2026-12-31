module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.coordinates
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.stage_piece
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.defs.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)

noncomputable local instance jtRing : Ring (CohomologyRing F) :=
  @DirectSum.ring ℕ _ (cohomologyPart F) _ _
    (HodgeAtoms.singularCohomologyGRing (TopCat.of (ComplexPoint F.over)) ℂ)
noncomputable local instance jtAddCommGroup : AddCommGroup (CohomologyRing F) := Ring.toAddCommGroup
noncomputable local instance jtModule :
    @Module ℂ (CohomologyRing F) _ Ring.toAddCommGroup.toAddCommMonoid :=
  Algebra.toModule

/-- A single term of the twisted J-function lies in the degree-`2` part of a stage of the loop
module: when the classes `φ^{i₀}` and `c_j` have complementary degrees `2 dim F - deg i₀` and `2j`,
when the correlator satisfies the degree count `(H)`, and when the input has degree `2`, the term
`jTerm` of arity `m` lies in the degree-`2` part of the stage. -/
theorem jTerm_mem_loopStageDegree
    {Γ : Type} [AddCommMonoid Γ] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
    {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (φdual : I → CohomologyRing F) (c : ℕ → CohomologyRing F)
    (hdual : ∀ i₀, φdual i₀ ∈ DirectSum.summand ℂ (cohomologyPart F)
      (2 * TopologicalSpace.dim F.over.left - deg i₀))
    (hc : ∀ j, c j ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * j))
    (corr : ∀ m : ℕ, Γ → (Fin m → CohomologyRing F) → (Fin m → ℕ) → Polynomial ℂ)
    (hH : ∀ (m' : ℕ) (d : Γ) (k : Fin m' → ℕ) (i' : Fin m' → I) (p : ℕ),
      (corr m' d (fun l => φ (i' l)) k).coeff p ≠ 0 →
        (∑ l, (deg (i' l) : ℤ)) + 2 * (∑ l, (k l : ℤ)) + 2 * (p : ℤ) =
          2 * ((TopologicalSpace.dim F.over.left : ℤ) - 3 + (m' : ℤ)) + degΓ d)
    (N : ℕ) (n : ℕ) (t : LoopStage ω degx pos (CohomologyRing F) n)
    (ht : t ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n 2)
    (a : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) :
    jTerm degΓ ω degx pos corr φ deg φdual N c n t a ∈
      loopStageDegree degΓ ω degx pos (cohomologyPart F) n 2 := by
  classical
  obtain ⟨m, d, k, i₀, k₀⟩ := a
  rw [jTerm_def_degree]
  refine Submodule.sum_mem _ fun j _ => ?_
  set k' : Fin (m + 1) → ℕ := Fin.snoc k k₀ with hk'
  set δ : Fin (m + 1) → ℤ := Fin.snoc (fun l : Fin m => (2 : ℤ) - 2 * (k l : ℤ)) (deg i₀ : ℤ) with hδ
  set tins : Fin (m + 1) → Stage ω degx pos n ⊗[ℂ] CohomologyRing F :=
    Fin.snoc (fun l : Fin m => loopCoeff ω degx pos n (k l : ℤ) t) (1 ⊗ₜ[ℂ] φ i₀) with htins
  set g : Stage ω degx pos n :=
    (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ l, k l)) •
        Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d)) *
      stageCorrelator degΓ ω degx pos corr φ deg n d tins k' with hg
  -- coordinates of the insertions are homogeneous
  have hcoord1 : ∀ (l : Fin m) (b : I),
      (φ.baseChange (Stage ω degx pos n)).repr (loopCoeff ω degx pos n (k l : ℤ) t) b ∈
        TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
          (filtration ω degx pos n) (δ l.castSucc - (deg b : ℤ)) := by
    intro l b
    have h := loopCoeff_repr_mem_quotientPiece (F := F) degΓ ω degx pos φ deg hφ n 2 t ht
      (k l : ℤ) b
    rw [hδ]
    simp only [Fin.snoc_castSucc]
    convert h using 2
    ring
  have hcoord2 : ∀ b : I,
      (φ.baseChange (Stage ω degx pos n)).repr (tins (Fin.last m)) b ∈
        TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
          (filtration ω degx pos n) (δ (Fin.last m) - (deg b : ℤ)) := by
    intro b
    rw [htins]
    simp only [Fin.snoc_last]
    rw [hδ]
    simp only [Fin.snoc_last]
    rw [Module.Basis.baseChange_repr_tmul, φ.repr_self, Finsupp.single_apply]
    by_cases hb : b = i₀
    · subst hb
      simpa using (SetLike.GradedOne.one_mem :
        (1 : Stage ω degx pos n) ∈ TauCeti.GradedAlgebra.quotientPiece
          (polyGrading degΓ degx).piece (filtration ω degx pos n) 0)
    · simp [Ne.symm hb]
  -- the stage correlator is homogeneous
  have hsc : stageCorrelator degΓ ω degx pos corr φ deg n d tins k' ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece (filtration ω degx pos n)
        (∑ l, δ l + 2 * (∑ l, (k' l : ℤ)) -
          2 * ((TopologicalSpace.dim F.over.left : ℤ) - 3 + ((m + 1 : ℕ) : ℤ)) - degΓ d) := by
    refine stageCorrelator_mem_piece (F := F) (degΓ := degΓ) (ω := ω) (degx := degx) (pos := pos)
      (φ := φ) (deg := deg) (n := n) (m := m + 1) (d := d) (δ := δ) (t := tins) (ht := ?_)
      (k := k') (corr := corr) (D := (TopologicalSpace.dim F.over.left : ℤ)) ?_
    · intro l b
      rw [htins]
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · rw [Fin.snoc_last]
        simpa [htins, Fin.snoc_last] using hcoord2 b
      · rw [Fin.snoc_castSucc]
        exact hcoord1 l' b
    · intro i' p hp
      exact hH (m + 1) d k' i' p hp
  -- the class `g` and its degree
  have hmono : Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) (degΓ d) :=
    stagePiece_monomial degΓ ω degx pos n d
  have hg_mem : g ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n)
      (degΓ d + (∑ l, δ l + 2 * (∑ l, (k' l : ℤ)) -
        2 * ((TopologicalSpace.dim F.over.left : ℤ) - 3 + ((m + 1 : ℕ) : ℤ)) - degΓ d)) := by
    rw [hg]
    exact TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _ (Submodule.smul_mem _ _ hmono) hsc
  have hsumδ : (∑ l : Fin (m + 1), δ l) =
      (∑ l : Fin m, ((2 : ℤ) - (k l : ℤ) * 2)) + (deg i₀ : ℤ) := by
    rw [hδ]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  have hsumk : (∑ l : Fin (m + 1), (k' l : ℤ)) = (∑ l : Fin m, (k l : ℤ)) + (k₀ : ℤ) := by
    rw [hk']
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsum2 : (∑ l : Fin m, ((2 : ℤ) - (k l : ℤ) * 2)) =
      2 * (m : ℤ) - 2 * (∑ l : Fin m, (k l : ℤ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hg_deg : degΓ d + (∑ l, δ l + 2 * (∑ l, (k' l : ℤ)) -
        2 * ((TopologicalSpace.dim F.over.left : ℤ) - 3 + ((m + 1 : ℕ) : ℤ)) - degΓ d) =
      (deg i₀ : ℤ) + 2 * (k₀ : ℤ) + 4 - 2 * (TopologicalSpace.dim F.over.left : ℤ) := by
    rw [hsumδ, hsumk, hsum2]
    push_cast
    ring
  have hdeg : deg i₀ ≤ 2 * TopologicalSpace.dim F.over.left := by
    by_contra h
    exact φ.ne_zero i₀ (cohomology_eq_zero F (deg i₀) (by omega) (φ i₀) (hφ i₀))
  have hcast : ((2 * j + (2 * TopologicalSpace.dim F.over.left - deg i₀) : ℕ) : ℤ) =
      2 * (j : ℤ) + (2 * (TopologicalSpace.dim F.over.left : ℤ) - (deg i₀ : ℤ)) := by
    push_cast [hdeg]
    ring
  -- the coefficient class has degree `2j + (2 dim F - deg i₀)`
  have hx : c j * φdual i₀ ∈ DirectSum.summand ℂ (cohomologyPart F)
      (2 * j + (2 * TopologicalSpace.dim F.over.left - deg i₀)) :=
    SetLike.mul_mem_graded (A := DirectSum.summand ℂ (cohomologyPart F)) (hc j) (hdual i₀)
  -- the stage factor of the `j`-th term has the right degree
  have hs : stageLambda ω degx pos n j * stageTwist degΓ ω degx pos (deg i₀ : ℤ) n g ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece (filtration ω degx pos n)
        (2 - ((2 * j + (2 * TopologicalSpace.dim F.over.left - deg i₀) : ℕ) : ℤ) +
          2 * ((k₀ : ℤ) + 1)) := by
    have hlam : stageLambda ω degx pos n j ∈
        TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
          (filtration ω degx pos n) (-2 * (j : ℤ)) :=
      stageLambda_mem (ω := ω) (degx := degx) (pos := pos) (degΓ := degΓ) n j
    have htw : stageTwist degΓ ω degx pos (deg i₀ : ℤ) n g ∈
        TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
          (filtration ω degx pos n)
          ((deg i₀ : ℤ) + 2 * (k₀ : ℤ) + 4 - 2 * (TopologicalSpace.dim F.over.left : ℤ)) :=
      stageTwist_mem_quotientPiece degΓ ω degx pos (deg i₀ : ℤ) n _ g (by
        rw [← hg_deg]; exact hg_mem)
    have hm := TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _ hlam htw
    have heq : -2 * (j : ℤ) +
          ((deg i₀ : ℤ) + 2 * (k₀ : ℤ) + 4 - 2 * (TopologicalSpace.dim F.over.left : ℤ)) =
        2 - ((2 * j + (2 * TopologicalSpace.dim F.over.left - deg i₀) : ℕ) : ℤ) +
          2 * ((k₀ : ℤ) + 1) := by
      rw [hcast]; ring
    rwa [heq] at hm
  -- assemble
  exact loopStageDegree_mem_single_of_stage degΓ ω degx pos (cohomologyPart F) n 2 k₀
    (2 * j + (2 * TopologicalSpace.dim F.over.left - deg i₀)) _ hx _ hs

end HodgeAtoms.QRR
