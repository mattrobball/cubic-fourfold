module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.j_term
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)

/-- The twisted J-function stage at an input of degree `2` lies in the degree-`2` part of the
stage: the dilaton term, the input, and (by `jTerm_mem_loopStageDegree`) every term of the sum. -/
theorem jStage_mem_loopStageDegree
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
    (ht : t ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n 2) :
    jStage degΓ ω degx pos corr φ deg φdual N c n t ∈
      loopStageDegree degΓ ω degx pos (cohomologyPart F) n 2 := by
  rw [jStage_def_degree]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ht) ?_
  · -- the dilaton term `z`
    rw [loopStageDegree_eq_span]
    refine Submodule.subset_span ⟨0, 1, _,
      SetLike.GradedOne.one_mem (A := DirectSum.summand ℂ (cohomologyPart F)), fun k => ?_, rfl⟩
    rw [HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      exact stage_one_mem_quotientPiece degΓ ω degx pos n
    · exact Submodule.zero_mem _
  · -- the sum of the J-function terms
    refine finsum_mem_induction
      (p := fun x => x ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n 2)
      (Submodule.zero_mem _) (fun x y hx hy => Submodule.add_mem _ hx hy) ?_
    intro a _
    exact jTerm_mem_loopStageDegree (F := F) degΓ ω degx pos φ deg hφ φdual c hdual hc corr hH N n t ht a

end HodgeAtoms.QRR
