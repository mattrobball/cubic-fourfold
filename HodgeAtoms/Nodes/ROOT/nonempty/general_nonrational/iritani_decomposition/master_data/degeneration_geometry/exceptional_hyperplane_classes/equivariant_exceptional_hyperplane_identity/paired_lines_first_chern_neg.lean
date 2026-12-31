module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_pairing_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.perfect_pairing_euler_neg

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- Two `ℂˣ`-equivariant complex line bundles on the same base carrying a continuous,
invariant, perfect bilinear pairing have opposite equivariant first Chern classes. -/
@[blueprint "HodgeAtoms.equivariantFirstChernClass_neg_of_perfectPairing"]
theorem equivariantFirstChernClass_neg_of_perfectPairing
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L M : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [∀ y, AddCommGroup (M y)] [∀ y, Module ℂ (M y)]
    [∀ y, TopologicalSpace (M y)] [TopologicalSpace (TotalSpace ℂ M)]
    [FiberBundle ℂ M] [VectorBundle ℂ ℂ M]
    (ρL : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hL₁ : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρL 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hLₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρL (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρL s (t • y) (ρL t y v)⟩)
    (hLcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρL p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (ρM : ∀ (t : ℂˣ) (y : Y), M y →L[ℂ] M (t • y))
    (hM₁ : ∀ (y : Y) (v : M y),
      (⟨(1 : ℂˣ) • y, ρM 1 y v⟩ : TotalSpace ℂ M) = ⟨y, v⟩)
    (hMₘ : ∀ (s t : ℂˣ) (y : Y) (v : M y),
      (⟨(s * t) • y, ρM (s * t) y v⟩ : TotalSpace ℂ M) =
        ⟨s • t • y, ρM s (t • y) (ρM t y v)⟩)
    (hMcont : Continuous (fun p : ℂˣ × TotalSpace ℂ M =>
      (⟨p.1 • p.2.1, ρM p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ M)))
    (pair : ∀ (y : Y), L y →L[ℂ] M y →L[ℂ] ℂ)
    (hpair_cont : Continuous
      (fun q : {p : TotalSpace ℂ L × TotalSpace ℂ M // p.1.1 = p.2.1} =>
        pair q.1.1.1 q.1.1.2 (cast (congrArg M q.2.symm) q.1.2.2)))
    (hpair_inv : ∀ (t : ℂˣ) (y : Y) (v : L y) (w : M y),
      pair (t • y) (ρL t y v) (ρM t y w) = pair y v w)
    (hpair_perf : ∀ (y : Y) (v : L y) (w : M y), v ≠ 0 → w ≠ 0 → pair y v w ≠ 0) :
    equivariantFirstChernClass Y M ρM hM₁ hMₘ hMcont =
      -equivariantFirstChernClass Y L ρL hL₁ hLₘ hLcont := by
  obtain ⟨pairB, hpairB_cont, hpairB_perf⟩ :=
    borelPerfectPairing_exists L M ρL hL₁ hLₘ hLcont ρM hM₁ hMₘ hMcont pair hpair_cont
      hpair_inv hpair_perf
  have hord := eulerClass_neg_of_perfectPairing
    (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2)
    (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2) pairB hpairB_cont hpairB_perf
  have hcastneg : ∀ {α : ℕ → Type} [∀ n, Neg (α n)] {n m : ℕ} (h : n = m) (x : α n),
      (h ▸ (-x) : α m) = -(h ▸ x) := by
    intro α _ n m h x
    subst h
    rfl
  rw [equivariantFirstChernClass_eq_neg_eulerClass_choose Y M ρM hM₁ hMₘ hMcont,
    equivariantFirstChernClass_eq_neg_eulerClass_choose Y L ρL hL₁ hLₘ hLcont, hord]
  refine congrArg Neg.neg ?_
  refine Eq.trans ?_ (hcastneg (α := fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n))
    Complex.finrank_real_complex _)
  congr 1
  exact hcastneg
    (α := fun n => ↥((TopCat.of (borelApproximation Y n)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ))) _ _

end HodgeAtoms
