module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product_step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms
open Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom

set_option cleanup.letToHave false in
/-- The product of a seed with any ordered family of arms, with its chain of
sums. On every stage of the ordered matching over the base there are a cycle
and a relative obstruction theory over a smooth base whose virtual class it
is. At stage zero the cycle is the virtual class of the seed and the arrow of
the seed into the theory is an isomorphism. At each later stage the cycle is
the exterior product of the cycle of the tail with the virtual class of the
head arm, and the theory is the sum of the theory of the tail and the theory
of the head arm along the two projections. -/
theorem bigJFixed_arm_product_data {m : ℕ} {C : StackOver S₀} (B : Fin m → StackOver S₀)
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
    ∃ (hM : ∀ k e, IsSeparatedDMFiniteType (model k e).1)
      (UQ : ∀ k e, Σ d : ℤ, rationalChowGroup (model k e).1.X d)
      (TH : ∀ k e, BigJProductTheory hC (fun j => hB (e j)) hA₀ E₀ (fun j => hA (e j))
        (fun j => E (e j)) ρ₁ ρ₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (hM k e)
        (model k e).2.1 (model k e).2.2 (UQ k e)),
      (∀ e, HEq (UQ 0 e)
        (⟨_, behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩ : Σ d : ℤ, rationalChowGroup C.X d) ∧
        IsIso (TH 0 e).seed.arrow) ∧
      ∀ (k : ℕ) (e : Fin (k+1) → Fin m),
        let T := model k fun j => e j.succ
        let M := model (k+1) e
        ∃ (v : Hom M.1 T.1) (w : Hom M.1 (B (e 0)))
          (cart : IsTwoCartesian v.left w.left T.1.toBase (B (e 0)).toBase),
          M.2.1 = cmp v T.2.1 ∧ M.2.2 0 = w ∧ (∀ j : Fin k, M.2.2 j.succ = cmp v (T.2.2 j)) ∧
          UQ (k+1) e = ⟨(UQ k fun j => e j.succ).1 + (l (e 0) + (s₀ (e 0) : ℤ) - s₁ (e 0)),
            (bigJFixed_chow_product (hM k fun j => e j.succ) (hB (e 0)) (hM (k+1) e) v w cart
              (UQ k fun j => e j.succ).1 (l (e 0) + (s₀ (e 0) : ℤ) - s₁ (e 0))).exists.choose
              (UQ k fun j => e j.succ).2
              (behrendFantechiVirtualClass (hB (e 0)) (hA (e 0)) (i (e 0)) (E (e 0)) (H (e 0)))⟩ ∧
          ∃ (L : TheorySummand (TH k fun j => e j.succ).G (TH (k+1) e).G v.left)
            (R : TheorySummand (E (e 0)) (TH (k+1) e).G w.left),
            L.IsSum R ∧ L.IsProduct R := by
  intro model
  have hM : ∀ k e, IsSeparatedDMFiniteType (model k e).1 := fun k e =>
    bigJFixedOrderedMatching_dm hC (fun j => B (e j)) (fun j => hB (e j))
  let Th := fun (k : ℕ) (e : Fin k → Fin m) (U : Σ d : ℤ, rationalChowGroup (model k e).1.X d) =>
    BigJProductTheory hC (fun j => hB (e j)) hA₀ E₀ (fun j => hA (e j))
        (fun j => E (e j)) ρ₁ ρ₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (hM k e)
        (model k e).2.1 (model k e).2.2 U
  have base (e : Fin 0 → Fin m) : ∃ U : Σ d : ℤ, rationalChowGroup (model 0 e).1.X d,
      HEq U (⟨_, behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩ : Σ d : ℤ, rationalChowGroup C.X d) ∧
      ∃ th : Th 0 e U, IsIso th.seed.arrow :=
    bigJFixed_product_theory_base_sum hC (fun j => hB (e j)) hA₀ i₀ E₀ (fun j => hA (e j))
      (fun j => E (e j)) H₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (model 0 e)
      (bigJFixedOrderedMatching_zero _ _ _) (hM 0 e)
  have make (k : ℕ) (e : Fin (k+1) → Fin m)
      (tail : Σ U : (Σ d : ℤ, rationalChowGroup (model k fun j => e j.succ).1.X d),
        Th k (fun j => e j.succ) U) :
      ∃ out : (Σ U : (Σ d : ℤ, rationalChowGroup (model (k+1) e).1.X d), Th (k+1) e U),
        ∃ (v : Hom (model (k+1) e).1 (model k fun j => e j.succ).1)
          (w : Hom (model (k+1) e).1 (B (e 0)))
          (cart : IsTwoCartesian v.left w.left (model k fun j => e j.succ).1.toBase
            (B (e 0)).toBase),
          (model (k+1) e).2.1 = cmp v (model k fun j => e j.succ).2.1 ∧
          (model (k+1) e).2.2 0 = w ∧
          (∀ j : Fin k, (model (k+1) e).2.2 j.succ = cmp v ((model k fun j => e j.succ).2.2 j)) ∧
          out.1 = ⟨tail.1.1 + (l (e 0) + (s₀ (e 0) : ℤ) - s₁ (e 0)),
            (bigJFixed_chow_product (hM k fun j => e j.succ) (hB (e 0)) (hM (k+1) e) v w cart
              tail.1.1 (l (e 0) + (s₀ (e 0) : ℤ) - s₁ (e 0))).exists.choose tail.1.2
              (behrendFantechiVirtualClass (hB (e 0)) (hA (e 0)) (i (e 0)) (E (e 0)) (H (e 0)))⟩ ∧
          ∃ (L : TheorySummand tail.2.G out.2.G v.left)
            (R : TheorySummand (E (e 0)) out.2.G w.left), L.IsSum R ∧ L.IsProduct R := by
    obtain ⟨v, w, cart, h₁, h₂, h₃⟩ := bigJFixedOrderedMatching_step (C := C) (fun j => B (e j))
    obtain ⟨th', L, R, hLR⟩ := bigJFixed_product_theory_step_sum hC (fun j => hB (e j)) hA₀ E₀
      (fun j => hA (e j)) (fun j => E (e j)) ρ₁ ρ₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (H (e 0))
      (hM k fun j => e j.succ) (hM (k+1) e) _ _ tail.1 tail.2 v w cart _ _ h₁ h₂ h₃
    exact ⟨⟨_, th'⟩, v, w, cart, h₁, h₂, h₃, rfl, L, R, hLR⟩
  let VQ : ∀ k e, Σ U : (Σ d : ℤ, rationalChowGroup (model k e).1.X d), Th k e U :=
    Nat.rec (motive := fun k => ∀ e,
        Σ U : (Σ d : ℤ, rationalChowGroup (model k e).1.X d), Th k e U)
      (fun e => ⟨(base e).choose, (base e).choose_spec.2.choose⟩)
      (fun k prev e => (make k e (prev fun j => e j.succ)).choose)
  exact ⟨hM, fun k e => (VQ k e).1, fun k e => (VQ k e).2,
    fun e => ⟨(base e).choose_spec.1, (base e).choose_spec.2.choose_spec⟩,
    fun k e => (make k e (VQ k fun j => e j.succ)).choose_spec⟩

set_option cleanup.letToHave false in
/-- The product of a seed with any ordered family of arms, as one virtual
class. On every stage of the ordered matching over the base there is a cycle:
the virtual class of the seed at stage zero, and at each later stage the
exterior product of the cycle of the tail with the virtual class of the head
arm. Each of these cycles is the virtual class of one relative obstruction
theory over a smooth base, containing the theories of the seed and of all
the arms of the stage as summands. -/
theorem bigJFixed_arm_product {m : ℕ} {C : StackOver S₀} (B : Fin m → StackOver S₀)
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
    ∃ (hM : ∀ k e, IsSeparatedDMFiniteType (model k e).1)
      (UQ : ∀ k e, Σ d : ℤ, rationalChowGroup (model k e).1.X d),
      (∀ e, HEq (UQ 0 e)
        (⟨_, behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩ : Σ d : ℤ, rationalChowGroup C.X d)) ∧
      (∀ (k : ℕ) (e : Fin (k+1) → Fin m),
        let T := model k fun j => e j.succ
        let M := model (k+1) e
        ∃ (v : Hom M.1 T.1) (w : Hom M.1 (B (e 0)))
          (cart : IsTwoCartesian v.left w.left T.1.toBase (B (e 0)).toBase),
          M.2.1 = cmp v T.2.1 ∧ M.2.2 0 = w ∧ (∀ j : Fin k, M.2.2 j.succ = cmp v (T.2.2 j)) ∧
          UQ (k+1) e = ⟨(UQ k fun j => e j.succ).1 + (l (e 0) + (s₀ (e 0) : ℤ) - s₁ (e 0)),
            (bigJFixed_chow_product (hM k fun j => e j.succ) (hB (e 0)) (hM (k+1) e) v w cart
              (UQ k fun j => e j.succ).1 (l (e 0) + (s₀ (e 0) : ℤ) - s₁ (e 0))).exists.choose
              (UQ k fun j => e j.succ).2
              (behrendFantechiVirtualClass (hB (e 0)) (hA (e 0)) (i (e 0)) (E (e 0)) (H (e 0)))⟩) ∧
      ∀ k e, Nonempty (BigJProductTheory hC (fun j => hB (e j)) hA₀ E₀ (fun j => hA (e j))
        (fun j => E (e j)) ρ₁ ρ₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (hM k e)
        (model k e).2.1 (model k e).2.2 (UQ k e)) := by
  intro model
  obtain ⟨hM, UQ, TH, h0, hs⟩ := bigJFixed_arm_product_data B hC hB hA₀ i₀ E₀ H₀ hA i E H
  refine ⟨hM, UQ, fun e => (h0 e).1, fun k e => ?_, fun k e => ⟨TH k e⟩⟩
  obtain ⟨v, w, cart, h₁, h₂, h₃, h₄, -⟩ := hs k e
  exact ⟨v, w, cart, h₁, h₂, h₃, h₄⟩

end HodgeAtoms
