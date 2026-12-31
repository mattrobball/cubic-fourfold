module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.paired_lines_first_chern_neg

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- Two `ℂˣ`-equivariantly isomorphic complex line bundles on the same base, one of them
carrying a continuous, invariant, perfect pairing against a common third equivariant line
bundle, have equal equivariant first Chern classes. The pairing for the second bundle is
the transport of the given pairing along the isomorphism. -/
@[blueprint "isomorphic_lines_first_chern_eq"]
theorem equivariantFirstChernClass_eq_of_equivariantIso
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L L' M : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [∀ y, AddCommGroup (L' y)] [∀ y, Module ℂ (L' y)]
    [∀ y, TopologicalSpace (L' y)] [TopologicalSpace (TotalSpace ℂ L')]
    [FiberBundle ℂ L'] [VectorBundle ℂ ℂ L']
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
    (ρLp : ∀ (t : ℂˣ) (y : Y), L' y →L[ℂ] L' (t • y))
    (hLp₁ : ∀ (y : Y) (v : L' y),
      (⟨(1 : ℂˣ) • y, ρLp 1 y v⟩ : TotalSpace ℂ L') = ⟨y, v⟩)
    (hLpₘ : ∀ (s t : ℂˣ) (y : Y) (v : L' y),
      (⟨(s * t) • y, ρLp (s * t) y v⟩ : TotalSpace ℂ L') =
        ⟨s • t • y, ρLp s (t • y) (ρLp t y v)⟩)
    (hLpcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L' =>
      (⟨p.1 • p.2.1, ρLp p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L')))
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
    (hpair_perf : ∀ (y : Y) (v : L y) (w : M y), v ≠ 0 → w ≠ 0 → pair y v w ≠ 0)
    (e : ∀ (y : Y), L' y ≃L[ℂ] L y)
    (he_cont : Continuous (fun p : TotalSpace ℂ L' =>
      (⟨p.1, e p.1 p.2⟩ : TotalSpace ℂ L)))
    (he_equiv : ∀ (t : ℂˣ) (y : Y) (v : L' y),
      e (t • y) (ρLp t y v) = ρL t y (e y v)) :
    equivariantFirstChernClass Y L' ρLp hLp₁ hLpₘ hLpcont =
      equivariantFirstChernClass Y L ρL hL₁ hLₘ hLcont := by
  -- The transported pairing for `L'`.
  let pairp : ∀ (y : Y), L' y →L[ℂ] M y →L[ℂ] ℂ :=
    fun y => (pair y).comp (e y : L' y →L[ℂ] L y)
  have hpairp_apply : ∀ (y : Y) (v : L' y) (w : M y),
      pairp y v w = pair y (e y v) w := fun y v w => rfl
  have h1 := equivariantFirstChernClass_neg_of_perfectPairing L M
    ρL hL₁ hLₘ hLcont ρM hM₁ hMₘ hMcont pair hpair_cont hpair_inv hpair_perf
  have hpairp_cont : Continuous
      (fun q : {p : TotalSpace ℂ L' × TotalSpace ℂ M // p.1.1 = p.2.1} =>
        pairp q.1.1.1 q.1.1.2 (cast (congrArg M q.2.symm) q.1.2.2)) := by
    have hFcont : Continuous
        (fun q : {p : TotalSpace ℂ L' × TotalSpace ℂ M // p.1.1 = p.2.1} =>
          (⟨((⟨q.1.1.1, e q.1.1.1 q.1.1.2⟩ : TotalSpace ℂ L), q.1.2),
            q.2⟩ : {p : TotalSpace ℂ L × TotalSpace ℂ M // p.1.1 = p.2.1})) := by
      refine Continuous.subtype_mk ?_ ?_
      refine Continuous.prodMk ?_ ?_
      · exact he_cont.comp (by fun_prop)
      · fun_prop
    have hcomp := hpair_cont.comp hFcont
    refine hcomp.congr fun q => ?_
    simp only [Function.comp_apply, hpairp_apply]
  have hpairp_inv : ∀ (t : ℂˣ) (y : Y) (v : L' y) (w : M y),
      pairp (t • y) (ρLp t y v) (ρM t y w) = pairp y v w := by
    intro t y v w
    rw [hpairp_apply, hpairp_apply, he_equiv]
    exact hpair_inv t y (e y v) w
  have hpairp_perf : ∀ (y : Y) (v : L' y) (w : M y),
      v ≠ 0 → w ≠ 0 → pairp y v w ≠ 0 := by
    intro y v w hv hw
    rw [hpairp_apply]
    apply hpair_perf y (e y v) w _ hw
    intro h0
    apply hv
    have h2 := congrArg (fun u => (e y).symm u) h0
    simp at h2
    exact h2
  have h2 := equivariantFirstChernClass_neg_of_perfectPairing L' M
    ρLp hLp₁ hLpₘ hLpcont ρM hM₁ hMₘ hMcont pairp hpairp_cont hpairp_inv hpairp_perf
  exact neg_inj.mp (h2.symm.trans h1)

end HodgeAtoms
