module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product_step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom

/-- The empty product uses the original base, map, theory and identity summand. -/
theorem bigJFixed_product_base_seed {C : StackOver S₀} {B : Fin 0 → StackOver S₀}
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    (i₀ : StackOver.Hom C A₀)
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {A : Fin 0 → StackOver S₀} {l : Fin 0 → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    {ρ₁ ρ₀ : ℕ} (H₀ : BehrendFantechiConeWitness hC hA₀ i₀ E₀ ρ₁ ρ₀) (s₁ s₀ : Fin 0 → ℕ)
    (X : Σ M : StackOver S₀, StackOver.Hom M C × (∀ j, StackOver.Hom M (B j)))
    (hX : X = ⟨C, @CategoryStruct.id (Over (schemeStack S₀)) inferInstance C.toOver,
      fun j => Fin.elim0 j⟩)
    (hM : IsSeparatedDMFiniteType X.1) :
    ∃ U : Σ d : ℤ, rationalChowGroup X.1.X d,
      HEq U (⟨_, behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩ : Σ d : ℤ, rationalChowGroup C.X d) ∧
      ∃ th : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM X.2.1 X.2.2 U,
        IsIso th.seed.arrow ∧ th.D = A₀ ∧ HEq th.k i₀ ∧ HEq th.G E₀ ∧ HEq th.seed (TheorySummand.refl E₀) := by
  subst hX
  have := TheorySummand.isIso_refl_arrow E₀
  refine ⟨⟨_, behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩, HEq.rfl, ⟨A₀, l₀, hA₀, i₀, E₀, ρ₁, ρ₀,
    H₀, rfl, rationalChowReindex_rfl _, TheorySummand.refl E₀, fun j => j.elim0, ?_, ?_, ?_,
    bigJSplitFamily_of_isIso _ _⟩, TheorySummand.isIso_refl_arrow E₀,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  all_goals simp

set_option cleanup.letToHave false in
/-- Replace the arm theories over a point by theories over smooth bases.
The specified cycles and the very same projections are retained at every stage. -/
theorem bigJFixed_product_rebuild_seed {m : ℕ} {C : StackOver S₀} (B : Fin m → StackOver S₀)
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    (i₀ : Hom C A₀)
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {ρ₁ ρ₀ : ℕ} (H₀ : BehrendFantechiConeWitness hC hA₀ i₀ E₀ ρ₁ ρ₀)
    {A : Fin m → StackOver S₀} {l : Fin m → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    (i : ∀ j, Hom (B j) (A j))
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    {s₁ s₀ : Fin m → ℕ}
    (H : ∀ j, BehrendFantechiConeWitness (hB j) (hA j) (i j) (E j) (s₁ j) (s₀ j)) :
    let model := fun (k : ℕ) (e : Fin k → Fin m) =>
      bigJFixedOrderedMatching (C := C) (F := baseStackL S₀) (fun j => B (e j))
        (fun _ => toBaseHomL C) (fun j => toBaseHomL (B (e j)))

    ∀ (hM : ∀ k e, IsSeparatedDMFiniteType (model k e).1)
      (UQ : ∀ k e, Σ d : ℤ, rationalChowGroup (model k e).1.X d)
      (U₀ : Σ d : ℤ, rationalChowGroup C.X d)
      (V : ∀ j, Σ d : ℤ, rationalChowGroup (B j).X d)
      (p : ∀ k (e : Fin (k+1) → Fin m), Hom (model (k+1) e).1 (model k fun j => e j.succ).1)
      (q : ∀ k (e : Fin (k+1) → Fin m), Hom (model (k+1) e).1 (B (e 0)))
      (sq : ∀ k e, IsTwoCartesian (p k e).left (q k e).left
        (model k fun j => e j.succ).1.toBase (B (e 0)).toBase),
    U₀ = ⟨_,behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩ →
    (∀ j, V j = ⟨_,behrendFantechiVirtualClass (hB j) (hA j) (i j) (E j) (H j)⟩) →
    (∀ e, HEq (UQ 0 e) U₀) →
    (∀ k (e : Fin (k+1) → Fin m),
      let T := model k fun j => e j.succ
      let M := model (k+1) e
      M.2.2 0 = q k e ∧ (∀ j : Fin k, M.2.2 j.succ = cmp (p k e) (T.2.2 j)) ∧
      M.2.1 = cmp (p k e) T.2.1) →
    (∀ k (e : Fin (k+1) → Fin m),
      let u := UQ k fun j => e j.succ
      let v := V (e 0)
      UQ (k+1) e = ⟨u.1 + v.1, (bigJFixed_chow_product (hM k fun j => e j.succ)
        (hB (e 0)) (hM (k+1) e) (p k e) (q k e) (sq k e) u.1 v.1).exists.choose u.2 v.2⟩) →
    ∃ TH : ∀ k e, BigJProductTheory hC (fun j => hB (e j)) hA₀ E₀ (fun j => hA (e j))
        (fun j => E (e j)) ρ₁ ρ₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (hM k e)
        (model k e).2.1 (model k e).2.2 (UQ k e),
      (∀ e, IsIso (TH 0 e).seed.arrow ∧ (TH 0 e).D = A₀ ∧ HEq (TH 0 e).k i₀ ∧
        HEq (TH 0 e).G E₀ ∧ HEq (TH 0 e).seed (TheorySummand.refl E₀)) ∧
      ∀ k (e : Fin (k+1) → Fin m),
        ∃ (L : TheorySummand (TH k fun j => e j.succ).G (TH (k+1) e).G (p k e).left)
          (R : TheorySummand (E (e 0)) (TH (k+1) e).G (q k e).left),
          L.IsSum R ∧ L.IsProduct R := by
  intro model hM UQ U₀ V p q sq hu hv hz hproj hcycle
  let Th := fun (k : ℕ) (e : Fin k → Fin m) (U : Σ d : ℤ, rationalChowGroup (model k e).1.X d) =>
    BigJProductTheory hC (fun j => hB (e j)) hA₀ E₀ (fun j => hA (e j))
        (fun j => E (e j)) ρ₁ ρ₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (hM k e)
        (model k e).2.1 (model k e).2.2 U

  have base (e : Fin 0 → Fin m) :
      ∃ th : Th 0 e (UQ 0 e),
        IsIso th.seed.arrow ∧ th.D = A₀ ∧ HEq th.k i₀ ∧
        HEq th.G E₀ ∧ HEq th.seed (TheorySummand.refl E₀) := by
    obtain ⟨u,h,th,hs⟩ := bigJFixed_product_base_seed hC (fun j => hB (e j)) hA₀ i₀ E₀
      (fun j => hA (e j)) (fun j => E (e j)) H₀ (fun j => s₁ (e j)) (fun j => s₀ (e j))
      (model 0 e) (bigJFixedOrderedMatching_zero _ _ _) (hM 0 e)
    have hh : UQ 0 e = u := eq_of_heq ((hz e).trans ((heq_of_eq hu).trans h.symm))
    rw [hh]
    exact ⟨th,hs⟩
  have make (k : ℕ) (e : Fin (k+1) → Fin m)
      (tail : Th k (fun j => e j.succ) (UQ k fun j => e j.succ)) :
      ∃ (out : Th (k+1) e (UQ (k+1) e))
        (L : TheorySummand tail.G out.G (p k e).left)
        (R : TheorySummand (E (e 0)) out.G (q k e).left), L.IsSum R ∧ L.IsProduct R := by
    obtain ⟨h₂,h₃,h₁⟩ := hproj k e
    have hh := hcycle k e
    dsimp only at hh
    rw [hv] at hh
    rw [hh]
    exact bigJFixed_product_theory_step_sum hC (fun j => hB (e j)) hA₀ E₀
      (fun j => hA (e j)) (fun j => E (e j)) ρ₁ ρ₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (H (e 0))
      (hM k fun j => e j.succ) (hM (k+1) e) _ _ _ tail (p k e) (q k e) (sq k e) _ _ h₁ h₂ h₃
  let TH : ∀ k e, Th k e (UQ k e) :=
    Nat.rec (motive := fun k => ∀ e, Th k e (UQ k e))
      (fun e => (base e).choose)
      (fun k prev e => (make k e (prev fun j => e j.succ)).choose)
  exact ⟨TH,fun e => (base e).choose_spec,fun k e => (make k e (TH k fun j => e j.succ)).choose_spec⟩

end HodgeAtoms.Stack
