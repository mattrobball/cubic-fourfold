module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.GroupTheory.Finiteness

public section

open scoped DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

/-- Abstract degreewise-completion supercommutative grading theorem: if a filtered internally
`ℤ`-graded `R`-algebra `(P, G, J)` equipped with `QuotientComponentProductData` also admits an
`R`-linear parity projection family `π : ZMod 2 → (P →ₗ[R] P)` cutting out a `ZMod 2`-parity
family `parity` that preserves each `G w` and each `J n`, is unital/multiplicative, and obeys the
Koszul sign rule, then any `R`-algebra `A` isomorphic via `e` to the degreewise completion of `P`
carries the induced `ℤ × ZMod 2` supercommutative ring grading, `ZMod 2` algebra grading, and
two-sided filtration ideals matching `degreewiseLimitIn q (parity p)` and the level-`n` kernels,
and sends each `g ∈ G w ∩ parity p` via `degreewiseCompletionCanonicalMap` into bidegree `(w, p)`. -/
@[blueprint "abstract_parity_completion_super_grading"]
theorem abstractDegreewiseCompletionSuperGrading
    {R : Type} [CommRing R]
    {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ u v (x : G u) (y : G v), (x : P) * (y : P) ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (parity : ZMod 2 → Submodule R P)
    (π : ZMod 2 → (P →ₗ[R] P))
    (hπ_add : ∀ x : P, π 0 x + π 1 x = x)
    (hπ_idem : ∀ (p₁ p₂ : ZMod 2) (x : P), π p₁ (π p₂ x) = if p₁ = p₂ then π p₁ x else 0)
    (hπ_parity : ∀ (p : ZMod 2) (x : P), x ∈ parity p ↔ π p x = x)
    (hπ_G : ∀ (p : ZMod 2) (w : ℤ) (x : G w), π p (x : P) ∈ G w)
    (hπ_J : ∀ (p : ZMod 2) (n : ℕ) (x : P), x ∈ J n → π p x ∈ J n)
    (hparity_alg : ∀ r : R, algebraMap R P r ∈ parity 0)
    (hparity_mul : ∀ (p₁ p₂ : ZMod 2) (x y : P),
      x ∈ parity p₁ → y ∈ parity p₂ → x * y ∈ parity (p₁ + p₂))
    (hparity_comm : ∀ (p₁ p₂ : ZMod 2) (x y : P),
      x ∈ parity p₁ → y ∈ parity p₂ →
        x * y = if p₁ = 1 ∧ p₂ = 1 then -(y * x) else y * x)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] degreewiseBulkCoordinateCompletion q) :
    ∃ (st : Σ (grading : ℤ × ZMod 2 → Submodule R A) (_ : GradedRing grading)
        (_ : @SupercommutativeAlgebra R _ A _ _ grading _)
        (𝒜 : ZMod 2 → Submodule R A) (_ : GradedAlgebra 𝒜),
        ℕ → Ideal A),
      (∀ n : ℕ, (st.2.2.2.2.2 n).IsTwoSided) ∧
      (∀ (w : ℤ) (p : ZMod 2) (x : A), x ∈ st.1 (w, p) ↔
        (∀ u, u ≠ w → degreewiseCompletionComponent q (e x) u = 0) ∧
          degreewiseLimitIn q (parity p) (e x)) ∧
      (∀ (p : ZMod 2) (x : A), x ∈ st.2.2.2.1 p ↔ degreewiseLimitIn q (parity p) (e x)) ∧
      (∀ (n : ℕ) (x : A), x ∈ st.2.2.2.2.2 n ↔
        ∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q (e x) w) = 0) ∧
      (∀ (w : ℤ) (p : ZMod 2) (g : P), g ∈ G w → g ∈ parity p → ∀ (bk : A),
        e bk = degreewiseCompletionCanonicalMap q g → bk ∈ st.1 (w, p)) := by
  classical
  -- Part A: Construct all structures directly on `C = degreewiseBulkCoordinateCompletion q`.
  have hC :
      ∃ (stC : Σ (gradingC : ℤ × ZMod 2 → Submodule R (degreewiseBulkCoordinateCompletion q))
          (_ : GradedRing gradingC)
          (_ : @SupercommutativeAlgebra R _ (degreewiseBulkCoordinateCompletion q) _ _ gradingC _)
          (𝒜C : ZMod 2 → Submodule R (degreewiseBulkCoordinateCompletion q))
          (_ : GradedAlgebra 𝒜C),
          ℕ → Ideal (degreewiseBulkCoordinateCompletion q)),
        (∀ n : ℕ, (stC.2.2.2.2.2 n).IsTwoSided) ∧
        (∀ (w : ℤ) (p : ZMod 2) (x : degreewiseBulkCoordinateCompletion q), x ∈ stC.1 (w, p) ↔
          (∀ u, u ≠ w → degreewiseCompletionComponent q x u = 0) ∧
            degreewiseLimitIn q (parity p) x) ∧
        (∀ (p : ZMod 2) (x : degreewiseBulkCoordinateCompletion q),
          x ∈ stC.2.2.2.1 p ↔ degreewiseLimitIn q (parity p) x) ∧
        (∀ (n : ℕ) (x : degreewiseBulkCoordinateCompletion q), x ∈ stC.2.2.2.2.2 n ↔
          ∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) = 0) ∧
        (∀ (w : ℤ) (p : ZMod 2) (g : P), g ∈ G w → g ∈ parity p →
          degreewiseCompletionCanonicalMap q g ∈ stC.1 (w, p)) := by
    letI : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
      fun _ => Module.addCommMonoidToAddCommGroup R
    letI : DirectSum.GRing (fun w => ↥((q.quotientTower w).lim)) := q.sequenceGRing
    letI : DirectSum.GAlgebra R (fun w => ↥((q.quotientTower w).lim)) := q.sequenceGAlgebra
    let C : Type := degreewiseBulkCoordinateCompletion q
    -- Step 1: Restrict `π p` to each `G w` and lift to the inverse limit `(q.quotientTower w).lim`.
    let proj (w : ℤ) (p : ZMod 2) : G w →ₗ[R] G w :=
      { toFun := fun x => ⟨π p (x : P), hπ_G p w x⟩
        map_add' := fun x y => Subtype.ext (map_add (π p) (x : P) (y : P))
        map_smul' := fun r x => Subtype.ext (map_smul (π p) r (x : P)) }
    have hproj_add : ∀ (w : ℤ) (x : G w), proj w 0 x + proj w 1 x = x :=
      fun w x => Subtype.ext (hπ_add (x : P))
    have hproj_idem : ∀ (w : ℤ) (p₁ p₂ : ZMod 2) (x : G w),
        proj w p₁ (proj w p₂ x) = if p₁ = p₂ then proj w p₁ x else 0 := by
      intro w p₁ p₂ x
      apply Subtype.ext
      change π p₁ (π p₂ (x : P)) = _
      rw [hπ_idem p₁ p₂ (x : P)]
      split_ifs <;> rfl
    have hK_pres : ∀ (w : ℤ) (p : ZMod 2) (n : ℕ), K w n ≤ (K w n).comap (proj w p) := by
      intro w p n x hx
      change proj w p x ∈ K w n
      rw [q.kernel_iff]
      exact hπ_J p n (x : P) ((q.kernel_iff w n x).mp hx)
    let limProj (w : ℤ) (p : ZMod 2) : (q.quotientTower w).lim →ₗ[R] (q.quotientTower w).lim :=
      TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone w) (q.kernel_antitone w)
        (proj w p) (fun n => ⟨n, hK_pres w p n⟩)
    have hlimπ_limProj : ∀ (w : ℤ) (p : ZMod 2) (z : (q.quotientTower w).lim) (n : ℕ) (b : G w),
        TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n b = (q.quotientTower w).limπ n z →
        (q.quotientTower w).limπ n (limProj w p z) =
          TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n (proj w p b) := by
      intro w p z n b hb
      exact TauCeti.ModuleTower.limπ_limQuotientsMap (q.kernel_antitone w) (q.kernel_antitone w)
        (proj w p) (fun n => ⟨n, hK_pres w p n⟩) (hK_pres w p n) hb
    have hlimProj_add : ∀ (w : ℤ) (z : (q.quotientTower w).lim),
        limProj w 0 z + limProj w 1 z = z := by
      intro w z
      apply Subtype.ext; funext n
      simp only [← TauCeti.ModuleTower.limπ_apply]
      obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective (K w) (q.kernel_antitone w) n
        ((q.quotientTower w).limπ n z)
      rw [map_add, hlimπ_limProj w 0 z n b hb, hlimπ_limProj w 1 z n b hb]
      have hq_add := (TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n).map_add
        (proj w 0 b) (proj w 1 b)
      exact hq_add.symm.trans (by rw [hproj_add w b, hb])
    have hlimProj_idem : ∀ (w : ℤ) (p₁ p₂ : ZMod 2) (z : (q.quotientTower w).lim),
        limProj w p₁ (limProj w p₂ z) = if p₁ = p₂ then limProj w p₁ z else 0 := by
      intro w p₁ p₂ z
      apply Subtype.ext; funext n
      simp only [← TauCeti.ModuleTower.limπ_apply]
      obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective (K w) (q.kernel_antitone w) n
        ((q.quotientTower w).limπ n z)
      have hb₂ : TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n (proj w p₂ b) =
          (q.quotientTower w).limπ n (limProj w p₂ z) := (hlimπ_limProj w p₂ z n b hb).symm
      rw [hlimπ_limProj w p₁ (limProj w p₂ z) n (proj w p₂ b) hb₂, hproj_idem w p₁ p₂ b]
      split_ifs with h
      · subst h; exact (hlimπ_limProj w p₁ z n b hb).symm
      · exact (map_zero _).trans (map_zero _).symm
    have hlimProj_eq_self_iff : ∀ (w : ℤ) (p : ZMod 2) (z : (q.quotientTower w).lim),
        limProj w p z = z ↔
          ∀ n : ℕ, ∃ y : G w, (y : P) ∈ parity p ∧
            (q.quotientTower w).limπ n z =
              (q.quotientTower w).limπ n
                (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y) := by
      intro w p z
      constructor
      · intro hz n
        obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective (K w) (q.kernel_antitone w) n
          ((q.quotientTower w).limπ n z)
        refine ⟨proj w p b, ?_, ?_⟩
        · rw [hπ_parity]
          change π p (π p (b : P)) = π p (b : P)
          simpa using hπ_idem p p (b : P)
        · have h1 := hlimπ_limProj w p z n b hb
          rw [hz] at h1
          rw [h1]
          have h2 := LinearMap.congr_fun
            (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w) (q.kernel_antitone w) n) (proj w p b)
          exact h2.symm
      · intro h
        apply Subtype.ext; funext n
        simp only [← TauCeti.ModuleTower.limπ_apply]
        obtain ⟨y, hy, hyn⟩ := h n
        have h2 := LinearMap.congr_fun
          (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w) (q.kernel_antitone w) n) y
        have hb : TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n y =
            (q.quotientTower w).limπ n z := h2.symm.trans hyn.symm
        rw [hlimπ_limProj w p z n y hb]
        have hpy : proj w p y = y := Subtype.ext ((hπ_parity p (y : P)).mp hy)
        rw [hpy, hb]
    -- Step 2: Basic helpers for `degreewiseCompletionComponent` on `C`.
    have hcomp_add : ∀ (x y : C) (w : ℤ),
        degreewiseCompletionComponent q (x + y) w =
          degreewiseCompletionComponent q x w + degreewiseCompletionComponent q y w :=
      fun x y w => by
        simp only [degreewiseCompletionComponent_eq_apply]
        exact DFinsupp.add_apply x y w
    have hcomp_smul : ∀ (r : R) (x : C) (w : ℤ),
        degreewiseCompletionComponent q (r • x) w = r • degreewiseCompletionComponent q x w :=
      fun r x w => by
        simp only [degreewiseCompletionComponent_eq_apply]
        exact DFinsupp.smul_apply r x w
    have hcomp_zero : ∀ (w : ℤ), degreewiseCompletionComponent q (0 : C) w = 0 :=
      fun w => by
        simp only [degreewiseCompletionComponent_eq_apply]
        exact DFinsupp.zero_apply (β := fun i => ↥((q.quotientTower i).lim)) w
    have hcomp_neg : ∀ (x : C) (w : ℤ),
        degreewiseCompletionComponent q (-x) w = -(degreewiseCompletionComponent q x w) := by
      intro x w
      have h0 : degreewiseCompletionComponent q (-x) w + degreewiseCompletionComponent q x w = 0 := by
        rw [← hcomp_add, neg_add_cancel, hcomp_zero]
      exact @eq_neg_of_add_eq_zero_left _ (Submodule.addCommGroup _).toSubtractionMonoid _ _ h0
    have hlimπ_neg : ∀ (w : ℤ) (n : ℕ) (z : (q.quotientTower w).lim),
        (q.quotientTower w).limπ n (-z) = -((q.quotientTower w).limπ n z) := by
      intro w n z
      apply eq_neg_of_add_eq_zero_left
      rw [← map_add, @neg_add_cancel _ (Submodule.addCommGroup _).toAddGroup, map_zero]
    have hC_ext : ∀ {x y : C},
        (∀ w, degreewiseCompletionComponent q x w = degreewiseCompletionComponent q y w) → x = y := by
      intro x y h
      exact DFinsupp.ext (fun w => by simpa only [degreewiseCompletionComponent_eq_apply] using h w)
    have hcomp_of_same : ∀ (w : ℤ) (z : (q.quotientTower w).lim),
        degreewiseCompletionComponent q
          (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w z) w = z := by
      intro w z
      exact (degreewiseCompletionComponent_eq_apply q
        (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w z) w).trans
        (DirectSum.of_eq_same (β := fun u => ↥((q.quotientTower u).lim)) w z)
    have hcomp_of_ne : ∀ (w u : ℤ) (z : (q.quotientTower w).lim), u ≠ w →
        degreewiseCompletionComponent q
          (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) w z) u = 0 := by
      intro w u z h
      exact (degreewiseCompletionComponent_eq_apply q
        (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) w z) u).trans
        (DirectSum.of_eq_of_ne (β := fun i => ↥((q.quotientTower i).lim)) w u z h)
    have hC_eq_of_single : ∀ (x : C) (w : ℤ),
        (∀ u, u ≠ w → degreewiseCompletionComponent q x u = 0) →
        x = DirectSum.of (fun i => ↥((q.quotientTower i).lim)) w
          (degreewiseCompletionComponent q x w) := by
      intro x w h
      apply hC_ext
      intro u
      by_cases hu : u = w
      · subst hu; exact (hcomp_of_same u _).symm
      · rw [h u hu, hcomp_of_ne w u _ hu]
    have hlimIn_iff : ∀ (p : ZMod 2) (x : C),
        degreewiseLimitIn q (parity p) x ↔
          ∀ w : ℤ, limProj w p (degreewiseCompletionComponent q x w) =
            degreewiseCompletionComponent q x w := by
      intro p x
      rw [degreewiseLimitIn.eq_def]
      constructor
      · intro h w
        exact (hlimProj_eq_self_iff w p _).mpr (h w)
      · intro h w
        exact (hlimProj_eq_self_iff w p _).mp (h w)
    -- Step 3: Define `gradingC`, `𝒜C`, and `FC` on `C`.
    let gradingC (i : ℤ × ZMod 2) : Submodule R C :=
      { carrier := {x : C |
          (∀ u, u ≠ i.1 → degreewiseCompletionComponent q x u = 0) ∧
            limProj i.1 i.2 (degreewiseCompletionComponent q x i.1) =
              degreewiseCompletionComponent q x i.1}
        add_mem' := fun {x y} hx hy =>
          ⟨fun u hu => by rw [hcomp_add, hx.1 u hu, hy.1 u hu, add_zero],
           by rw [hcomp_add, map_add, hx.2, hy.2]⟩
        zero_mem' := ⟨fun _ _ => hcomp_zero _, by rw [hcomp_zero, map_zero]⟩
        smul_mem' := fun r {x} hx =>
          ⟨fun u hu => by rw [hcomp_smul, hx.1 u hu, smul_zero],
           by rw [hcomp_smul, map_smul, hx.2]⟩ }
    let 𝒜C (p : ZMod 2) : Submodule R C :=
      { carrier := {x : C |
          ∀ w : ℤ, limProj w p (degreewiseCompletionComponent q x w) =
            degreewiseCompletionComponent q x w}
        add_mem' := fun {x y} hx hy w => by rw [hcomp_add, map_add, hx w, hy w]
        zero_mem' := fun w => by rw [hcomp_zero, map_zero]
        smul_mem' := fun r {x} hx w => by rw [hcomp_smul, map_smul, hx w] }
    have hgradingC_iff : ∀ (w : ℤ) (p : ZMod 2) (x : C),
        x ∈ gradingC (w, p) ↔
          (∀ u, u ≠ w → degreewiseCompletionComponent q x u = 0) ∧
            degreewiseLimitIn q (parity p) x := by
      intro w p x
      rw [hlimIn_iff]
      constructor
      · rintro ⟨hsupp, hpar⟩
        refine ⟨hsupp, fun u => ?_⟩
        by_cases hu : u = w
        · subst hu; exact hpar
        · rw [hsupp u hu, map_zero]
      · rintro ⟨hsupp, hpar⟩
        exact ⟨hsupp, hpar w⟩
    have h𝒜C_iff : ∀ (p : ZMod 2) (x : C), x ∈ 𝒜C p ↔ degreewiseLimitIn q (parity p) x :=
      fun p x => (hlimIn_iff p x).symm
    -- Step 4: Two-sided filtration ideals `FC n` on `C`.
    have hlimπ_eq_val : ∀ (w : ℤ) (n : ℕ) (z : (q.quotientTower w).lim),
        (q.quotientTower w).limπ n z = z.val n :=
      fun w n z => TauCeti.ModuleTower.limπ_apply (F := q.quotientTower w) n z
    have hlimπ_toLim : ∀ (w : ℤ) (n : ℕ) (a : G w),
        TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n
          ((q.quotientTower w).limπ n
            (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) a)) =
          Submodule.Quotient.mk a := by
      intro w n a
      change TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n
        ((TauCeti.ModuleTower.quotients (K w) (q.kernel_antitone w)).limπ n
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) a)) = _
      rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.coe_toLimQuotients_apply,
        TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hobjEquiv_zero : ∀ (w : ℤ) (n : ℕ),
        TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n
          (0 : (q.quotientTower w).obj (Opposite.op n)) = 0 :=
      fun w n => (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n).map_zero
    have hlimπ_toLim_zero : ∀ (w : ℤ) (n : ℕ),
        (q.quotientTower w).limπ n
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (0 : G w)) = 0 := by
      intro w n
      change (TauCeti.ModuleTower.quotients (K w) (q.kernel_antitone w)).limπ n
        (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) 0) = 0
      rw [map_zero, map_zero]
    have hmul_limπ_zero_right : ∀ (n : ℕ) (a b : ℤ)
        (x : (q.quotientTower a).lim) (y : (q.quotientTower b).lim),
        (q.quotientTower b).limπ n y = 0 →
        (q.quotientTower (a + b)).limπ n (q.coordinatewiseProduct a b x y) = 0 := by
      intro n a b x y hy
      rw [hlimπ_eq_val] at hy ⊢
      apply (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (q.kernel_antitone (a + b)) n).injective
      rw [(q.degreewise_inverse_limits).2.1 a b x y n, hy, hobjEquiv_zero b n, map_zero,
        hobjEquiv_zero (a + b) n]
    have hmul_limπ_zero_left : ∀ (n : ℕ) (a b : ℤ)
        (x : (q.quotientTower a).lim) (y : (q.quotientTower b).lim),
        (q.quotientTower a).limπ n x = 0 →
        (q.quotientTower (a + b)).limπ n (q.coordinatewiseProduct a b x y) = 0 := by
      intro n a b x y hx
      rw [hlimπ_eq_val] at hx ⊢
      apply (TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (q.kernel_antitone (a + b)) n).injective
      rw [(q.degreewise_inverse_limits).2.1 a b x y n, hx, hobjEquiv_zero a n, map_zero,
        LinearMap.zero_apply, hobjEquiv_zero (a + b) n]
    let ofC (u : ℤ) (z : (q.quotientTower u).lim) : C :=
      DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u z
    have hsum_support_C : ∀ x : C,
        x = ∑ u ∈ (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from x).support,
          ofC u (degreewiseCompletionComponent q x u) := by
      intro x
      exact (DFinsupp.sum_single (f := (x : ⨁ i : ℤ, ↥((q.quotientTower i).lim)))).symm
    have hC_sum_mul : ∀ (s : Finset ℤ) (f : ℤ → C) (y : C),
        (∑ u ∈ s, f u) * y = ∑ u ∈ s, f u * y := fun s f y => Finset.sum_mul s f y
    have hC_mul_sum : ∀ (x : C) (s : Finset ℤ) (f : ℤ → C),
        x * (∑ u ∈ s, f u) = ∑ u ∈ s, x * f u := fun x s f => Finset.mul_sum s f x
    have hC_mul_expand : ∀ x y : C,
        x * y =
          ∑ u ∈ (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from x).support,
            ∑ v ∈ (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from y).support,
              ofC u (degreewiseCompletionComponent q x u) *
              ofC v (degreewiseCompletionComponent q y v) := by
      intro x y
      conv_lhs => rw [hsum_support_C x, hsum_support_C y]
      rw [hC_sum_mul]
      refine Finset.sum_congr rfl fun u _ => hC_mul_sum _ _ _
    have hFC_mul_left : ∀ (n : ℕ) (r x : C),
        (∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) = 0) →
        ∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q (r * x) w) = 0 := by
      intro n r x hx w
      rw [hC_mul_expand r x]
      change (q.quotientTower w).limπ n
        ((∑ u ∈ (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from r).support,
          ∑ v ∈ (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from x).support,
            (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u (degreewiseCompletionComponent q r u) : C) *
            (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) v (degreewiseCompletionComponent q x v) : C)) w) = 0
      rw [DFinsupp.finsetSum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro u _
      rw [DFinsupp.finsetSum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro v _
      have hof :
          ((DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u (degreewiseCompletionComponent q r u) : C) *
           (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) v (degreewiseCompletionComponent q x v) : C)) =
          DirectSum.of (fun i => ↥((q.quotientTower i).lim)) (u + v)
            (q.coordinatewiseProduct u v
              (degreewiseCompletionComponent q r u) (degreewiseCompletionComponent q x v)) :=
        DirectSum.of_mul_of _ _
      rw [hof]
      by_cases hw : w = u + v
      · subst hw
        rw [DirectSum.of_eq_same (β := fun i => ↥((q.quotientTower i).lim))]
        exact hmul_limπ_zero_right n u v _ _ (hx v)
      · rw [DirectSum.of_eq_of_ne (β := fun i => ↥((q.quotientTower i).lim)) (u + v) w _ hw, map_zero]
    have hFC_mul_right : ∀ (n : ℕ) (x r : C),
        (∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) = 0) →
        ∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q (x * r) w) = 0 := by
      intro n x r hx w
      rw [hC_mul_expand x r]
      change (q.quotientTower w).limπ n
        ((∑ u ∈ (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from x).support,
          ∑ v ∈ (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from r).support,
            (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u (degreewiseCompletionComponent q x u) : C) *
            (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) v (degreewiseCompletionComponent q r v) : C)) w) = 0
      rw [DFinsupp.finsetSum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro u _
      rw [DFinsupp.finsetSum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro v _
      have hof :
          ((DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u (degreewiseCompletionComponent q x u) : C) *
           (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) v (degreewiseCompletionComponent q r v) : C)) =
          DirectSum.of (fun i => ↥((q.quotientTower i).lim)) (u + v)
            (q.coordinatewiseProduct u v
              (degreewiseCompletionComponent q x u) (degreewiseCompletionComponent q r v)) :=
        DirectSum.of_mul_of _ _
      rw [hof]
      by_cases hw : w = u + v
      · subst hw
        rw [DirectSum.of_eq_same (β := fun i => ↥((q.quotientTower i).lim))]
        exact hmul_limπ_zero_left n u v _ _ (hx u)
      · rw [DirectSum.of_eq_of_ne (β := fun i => ↥((q.quotientTower i).lim)) (u + v) w _ hw, map_zero]
    let FC (n : ℕ) : Ideal C :=
      { carrier := {x : C |
          ∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) = 0}
        add_mem' := fun {x y} hx hy w => by rw [hcomp_add, map_add, hx w, hy w, add_zero]
        zero_mem' := fun w => by rw [hcomp_zero, map_zero]
        smul_mem' := fun r {x} hx => hFC_mul_left n r x hx }
    have hFC_twoSided : ∀ n : ℕ, (FC n).IsTwoSided := fun n =>
      ⟨fun {x} r hx => hFC_mul_right n x r hx⟩
    -- Step 5: `GradedRing gradingC`, `SupercommutativeAlgebra C gradingC`, `GradedAlgebra 𝒜C`.
    have hgradingC_alg : ∀ r : R, algebraMap R C r ∈ gradingC (0, 0) := by
      intro r
      rw [hgradingC_iff, degreewiseLimitIn.eq_def]
      have halg_eq : algebraMap R C r =
          DirectSum.of (fun u => ↥((q.quotientTower u).lim)) 0 (q.scalarSequence r) :=
        degreewiseBulkCoordinateCompletion_algebraMap q r
      refine ⟨fun u hu => ?_, fun w n => ?_⟩
      · rw [halg_eq, hcomp_of_ne 0 u _ hu]
      · by_cases hw : w = 0
        · subst hw
          refine ⟨⟨algebraMap R P r, alg_mem r⟩, hparity_alg r, ?_⟩
          rw [halg_eq, hcomp_of_same]
          apply (TauCeti.ModuleTower.quotientsObjEquiv (K 0) (q.kernel_antitone 0) n).injective
          rw [hlimπ_toLim, hlimπ_eq_val, q.scalarSequence_apply, q.scalar_mk]
        · refine ⟨0, (parity 0).zero_mem, ?_⟩
          rw [halg_eq, hcomp_of_ne 0 w _ hw, map_zero, hlimπ_toLim_zero]
    have hgradingC_one : (1 : C) ∈ gradingC (0, 0) := by
      have h1 := hgradingC_alg 1
      rwa [map_one] at h1
    have hcomp_canonical_same : ∀ (w : ℤ) (g : G w),
        degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q (g : P)) w =
          TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g := by
      intro w g
      rw [degreewiseCompletionCanonicalMap_of_mem q w g]
      exact hcomp_of_same w _
    have hcomp_canonical_ne : ∀ (w u : ℤ) (g : G w), u ≠ w →
        degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q (g : P)) u = 0 := by
      intro w u g hu
      rw [degreewiseCompletionCanonicalMap_of_mem q w g]
      exact hcomp_of_ne w u _ hu
    have hgradingC_mul_and_comm :
        ∀ {i j : ℤ × ZMod 2} {x y : C}, x ∈ gradingC i → y ∈ gradingC j →
          x * y ∈ gradingC (i + j) ∧
          x * y = if i.2 = 1 ∧ j.2 = 1 then -(y * x) else y * x := by
      intro ⟨w₁, p₁⟩ ⟨w₂, p₂⟩ x y hx hy
      have hx_eq : x = DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w₁
          (degreewiseCompletionComponent q x w₁) := hC_eq_of_single x w₁ hx.1
      have hy_eq : y = DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w₂
          (degreewiseCompletionComponent q y w₂) := hC_eq_of_single y w₂ hy.1
      have hxy_eq : x * y = DirectSum.of (fun u => ↥((q.quotientTower u).lim)) (w₁ + w₂)
          (q.coordinatewiseProduct w₁ w₂
            (degreewiseCompletionComponent q x w₁) (degreewiseCompletionComponent q y w₂)) := by
        conv_lhs => rw [hx_eq, hy_eq]
        exact DirectSum.of_mul_of _ _
      have hyx_eq : y * x = DirectSum.of (fun u => ↥((q.quotientTower u).lim)) (w₂ + w₁)
          (q.coordinatewiseProduct w₂ w₁
            (degreewiseCompletionComponent q y w₂) (degreewiseCompletionComponent q x w₁)) := by
        conv_lhs => rw [hx_eq, hy_eq]
        exact DirectSum.of_mul_of _ _
      have hx_lim := (hlimProj_eq_self_iff w₁ p₁ _).mp hx.2
      have hy_lim := (hlimProj_eq_self_iff w₂ p₂ _).mp hy.2
      have hprod_limπ : ∀ (n : ℕ) (a : G w₁) (b : G w₂),
          (q.quotientTower w₁).limπ n (degreewiseCompletionComponent q x w₁) =
            (q.quotientTower w₁).limπ n
              (TauCeti.ModuleTower.toLimQuotients (K w₁) (q.kernel_antitone w₁) a) →
          (q.quotientTower w₂).limπ n (degreewiseCompletionComponent q y w₂) =
            (q.quotientTower w₂).limπ n
              (TauCeti.ModuleTower.toLimQuotients (K w₂) (q.kernel_antitone w₂) b) →
          (q.quotientTower (w₁ + w₂)).limπ n
              (q.coordinatewiseProduct w₁ w₂
                (degreewiseCompletionComponent q x w₁) (degreewiseCompletionComponent q y w₂)) =
            (q.quotientTower (w₁ + w₂)).limπ n
              (TauCeti.ModuleTower.toLimQuotients (K (w₁ + w₂)) (q.kernel_antitone (w₁ + w₂))
                ⟨(a : P) * (b : P), hmul w₁ w₂ a b⟩) := by
        intro n a b ha hb
        apply (TauCeti.ModuleTower.quotientsObjEquiv (K (w₁ + w₂))
          (q.kernel_antitone (w₁ + w₂)) n).injective
        rw [hlimπ_toLim, hlimπ_eq_val, (q.degreewise_inverse_limits).2.1 w₁ w₂ _ _ n]
        have ha' : TauCeti.ModuleTower.quotientsObjEquiv (K w₁) (q.kernel_antitone w₁) n
            ((degreewiseCompletionComponent q x w₁).val n) = Submodule.Quotient.mk a := by
          rw [← hlimπ_eq_val, ha, hlimπ_toLim]
        have hb' : TauCeti.ModuleTower.quotientsObjEquiv (K w₂) (q.kernel_antitone w₂) n
            ((degreewiseCompletionComponent q y w₂).val n) = Submodule.Quotient.mk b := by
          rw [← hlimπ_eq_val, hb, hlimπ_toLim]
        rw [ha', hb', q.product_mk]
      have hprod_limπ_rev : ∀ (n : ℕ) (a : G w₁) (b : G w₂),
          (q.quotientTower w₁).limπ n (degreewiseCompletionComponent q x w₁) =
            (q.quotientTower w₁).limπ n
              (TauCeti.ModuleTower.toLimQuotients (K w₁) (q.kernel_antitone w₁) a) →
          (q.quotientTower w₂).limπ n (degreewiseCompletionComponent q y w₂) =
            (q.quotientTower w₂).limπ n
              (TauCeti.ModuleTower.toLimQuotients (K w₂) (q.kernel_antitone w₂) b) →
          (q.quotientTower (w₂ + w₁)).limπ n
              (q.coordinatewiseProduct w₂ w₁
                (degreewiseCompletionComponent q y w₂) (degreewiseCompletionComponent q x w₁)) =
            (q.quotientTower (w₂ + w₁)).limπ n
              (TauCeti.ModuleTower.toLimQuotients (K (w₂ + w₁)) (q.kernel_antitone (w₂ + w₁))
                ⟨(b : P) * (a : P), hmul w₂ w₁ b a⟩) := by
        intro n a b ha hb
        apply (TauCeti.ModuleTower.quotientsObjEquiv (K (w₂ + w₁))
          (q.kernel_antitone (w₂ + w₁)) n).injective
        rw [hlimπ_toLim, hlimπ_eq_val, (q.degreewise_inverse_limits).2.1 w₂ w₁ _ _ n]
        have ha' : TauCeti.ModuleTower.quotientsObjEquiv (K w₁) (q.kernel_antitone w₁) n
            ((degreewiseCompletionComponent q x w₁).val n) = Submodule.Quotient.mk a := by
          rw [← hlimπ_eq_val, ha, hlimπ_toLim]
        have hb' : TauCeti.ModuleTower.quotientsObjEquiv (K w₂) (q.kernel_antitone w₂) n
            ((degreewiseCompletionComponent q y w₂).val n) = Submodule.Quotient.mk b := by
          rw [← hlimπ_eq_val, hb, hlimπ_toLim]
        rw [ha', hb', q.product_mk]
      constructor
      · refine ⟨fun u hu => ?_, ?_⟩
        · rw [hxy_eq, hcomp_of_ne (w₁ + w₂) u _ hu]
        · dsimp only [Prod.fst_add, Prod.snd_add]
          rw [hlimProj_eq_self_iff]
          intro n
          obtain ⟨a, ha_par, ha_lim⟩ := hx_lim n
          obtain ⟨b, hb_par, hb_lim⟩ := hy_lim n
          refine ⟨⟨(a : P) * (b : P), hmul w₁ w₂ a b⟩, hparity_mul p₁ p₂ a b ha_par hb_par, ?_⟩
          rw [hxy_eq, hcomp_of_same]
          exact hprod_limπ n a b ha_lim hb_lim
      · apply hC_ext; intro w
        apply Subtype.ext; funext n
        simp only [← TauCeti.ModuleTower.limπ_apply]
        obtain ⟨a, ha_par, ha_lim⟩ := hx_lim n
        obtain ⟨b, hb_par, hb_lim⟩ := hy_lim n
        have hab_eq : (q.quotientTower w).limπ n (degreewiseCompletionComponent q (x * y) w) =
            (q.quotientTower w).limπ n
              (degreewiseCompletionComponent q
                (degreewiseCompletionCanonicalMap q ((a : P) * (b : P))) w) := by
          let ab : G (w₁ + w₂) := ⟨(a : P) * (b : P), hmul w₁ w₂ a b⟩
          change _ = (q.quotientTower w).limπ n
            (degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q (ab : P)) w)
          rw [hxy_eq]
          by_cases hw : w = w₁ + w₂
          · subst hw
            rw [hcomp_of_same, hcomp_canonical_same]
            exact hprod_limπ n a b ha_lim hb_lim
          · rw [hcomp_of_ne (w₁ + w₂) w _ hw, hcomp_canonical_ne (w₁ + w₂) w ab hw]
        have hba_eq : (q.quotientTower w).limπ n (degreewiseCompletionComponent q (y * x) w) =
            (q.quotientTower w).limπ n
              (degreewiseCompletionComponent q
                (degreewiseCompletionCanonicalMap q ((b : P) * (a : P))) w) := by
          let ba : G (w₂ + w₁) := ⟨(b : P) * (a : P), hmul w₂ w₁ b a⟩
          change _ = (q.quotientTower w).limπ n
            (degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q (ba : P)) w)
          rw [hyx_eq]
          by_cases hw : w = w₂ + w₁
          · subst hw
            rw [hcomp_of_same, hcomp_canonical_same]
            exact hprod_limπ_rev n a b ha_lim hb_lim
          · rw [hcomp_of_ne (w₂ + w₁) w _ hw, hcomp_canonical_ne (w₂ + w₁) w ba hw]
        have hcommP := hparity_comm p₁ p₂ (a : P) (b : P) ha_par hb_par
        rw [hab_eq]
        split_ifs with hodd
        · rw [if_pos hodd] at hcommP
          rw [hcommP, map_neg, hcomp_neg, hlimπ_neg, hcomp_neg, hlimπ_neg, hba_eq]
        · rw [if_neg hodd] at hcommP
          rw [hcommP, hba_eq]
    -- Decomposition for `gradingC`
    let pieceG (x : C) (w : ℤ) (p : ZMod 2) : gradingC (w, p) :=
      ⟨DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
          (limProj w p (degreewiseCompletionComponent q x w)),
       ⟨fun u hu => hcomp_of_ne w u _ hu,
        by rw [hcomp_of_same, hlimProj_idem, if_pos rfl]⟩⟩
    let decompG : C → ⨁ i : ℤ × ZMod 2, gradingC i := fun x =>
      ∑ w ∈ (show ⨁ u : ℤ, ↥((q.quotientTower u).lim) from x).support,
        (DirectSum.of (fun i => ↥(gradingC i)) (w, 0) (pieceG x w 0) +
         DirectSum.of (fun i => ↥(gradingC i)) (w, 1) (pieceG x w 1))
    have hdecompG_coeff : ∀ (z : C) (w : ℤ) (p : ZMod 2),
        ((decompG z (w, p) : gradingC (w, p)) : C) = (pieceG z w p : C) := by
      intro z w p
      dsimp only [decompG]
      rw [DFinsupp.finsetSum_apply]
      by_cases hw : w ∈ (show ⨁ u : ℤ, ↥((q.quotientTower u).lim) from z).support
      · rw [Finset.sum_eq_single w]
        · rw [DFinsupp.add_apply]
          fin_cases p
          · change ((DirectSum.of (fun i => ↥(gradingC i)) (w, 0) (pieceG z w 0) (w, 0) +
                DirectSum.of (fun i => ↥(gradingC i)) (w, 1) (pieceG z w 1) (w, 0) :
                gradingC (w, 0)) : C) = (pieceG z w 0 : C)
            have hne : (w, (0 : ZMod 2)) ≠ (w, (1 : ZMod 2)) := by
              intro h; exact zero_ne_one (congrArg Prod.snd h)
            rw [DirectSum.of_eq_same (β := fun i => ↥(gradingC i)),
              DirectSum.of_eq_of_ne (β := fun i => ↥(gradingC i)) (w, 1) (w, 0) _ hne, add_zero]
          · change ((DirectSum.of (fun i => ↥(gradingC i)) (w, 0) (pieceG z w 0) (w, 1) +
                DirectSum.of (fun i => ↥(gradingC i)) (w, 1) (pieceG z w 1) (w, 1) :
                gradingC (w, 1)) : C) = (pieceG z w 1 : C)
            have hne : (w, (1 : ZMod 2)) ≠ (w, (0 : ZMod 2)) := by
              intro h; exact one_ne_zero (congrArg Prod.snd h)
            rw [DirectSum.of_eq_of_ne (β := fun i => ↥(gradingC i)) (w, 0) (w, 1) _ hne,
              DirectSum.of_eq_same (β := fun i => ↥(gradingC i)), zero_add]
        · intro u _ huw
          rw [DFinsupp.add_apply,
            DirectSum.of_eq_of_ne (β := fun i => ↥(gradingC i)) (u, 0) (w, p) _
              (fun h => huw (congrArg Prod.fst h).symm),
            DirectSum.of_eq_of_ne (β := fun i => ↥(gradingC i)) (u, 1) (w, p) _
              (fun h => huw (congrArg Prod.fst h).symm),
            add_zero]
        · intro hw'; exact (hw' hw).elim
      · have hz0 : degreewiseCompletionComponent q z w = 0 := by
          by_contra hne
          exact hw (DFinsupp.mem_support_iff.mpr hne)
        have hsum0 : ∑ u ∈ (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from z).support,
            (DirectSum.of (fun i => ↥(gradingC i)) (u, 0) (pieceG z u 0) +
             DirectSum.of (fun i => ↥(gradingC i)) (u, 1) (pieceG z u 1)) (w, p) = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          have huw : u ≠ w := fun h => hw (h ▸ hu)
          rw [DFinsupp.add_apply,
            DirectSum.of_eq_of_ne (β := fun i => ↥(gradingC i)) (u, 0) (w, p) _
              (fun h => huw (congrArg Prod.fst h).symm),
            DirectSum.of_eq_of_ne (β := fun i => ↥(gradingC i)) (u, 1) (w, p) _
              (fun h => huw (congrArg Prod.fst h).symm),
            add_zero]
        rw [hsum0]
        change (0 : C) = DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
          (limProj w p (degreewiseCompletionComponent q z w))
        rw [hz0, map_zero, map_zero]
        rfl
    have hdecompG_left : Function.LeftInverse (DirectSum.coeAddMonoidHom gradingC) decompG := by
      intro x
      change DirectSum.coeAddMonoidHom gradingC
        (∑ w ∈ (show ⨁ u : ℤ, ↥((q.quotientTower u).lim) from x).support,
          (DirectSum.of (fun i => ↥(gradingC i)) (w, 0) (pieceG x w 0) +
           DirectSum.of (fun i => ↥(gradingC i)) (w, 1) (pieceG x w 1))) = x
      rw [map_sum]
      conv_rhs => rw [hsum_support_C x]
      apply Finset.sum_congr rfl
      intro w _
      rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      change DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
            (limProj w 0 (degreewiseCompletionComponent q x w)) +
          DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
            (limProj w 1 (degreewiseCompletionComponent q x w)) =
        DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
          (degreewiseCompletionComponent q x w)
      rw [← map_add, hlimProj_add]
    have hdecompG_add : ∀ x y : C, decompG (x + y) = decompG x + decompG y := by
      intro x y
      ext ⟨w, p⟩
      change ((decompG (x + y) (w, p) : gradingC (w, p)) : C) =
        (((decompG x + decompG y) (w, p) : gradingC (w, p)) : C)
      rw [DFinsupp.add_apply, Submodule.coe_add, hdecompG_coeff, hdecompG_coeff, hdecompG_coeff]
      change DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
          (limProj w p (degreewiseCompletionComponent q (x + y) w)) =
        DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
          (limProj w p (degreewiseCompletionComponent q x w)) +
        DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
          (limProj w p (degreewiseCompletionComponent q y w))
      rw [hcomp_add, map_add, map_add]
    have hdecompG_right : Function.RightInverse (DirectSum.coeAddMonoidHom gradingC) decompG := by
      intro s
      induction s using DirectSum.induction_on with
      | zero =>
        rw [map_zero]
        dsimp only [decompG]
        have hsupp0 : (show ⨁ u : ℤ, ↥((q.quotientTower u).lim) from (0 : C)).support = ∅ :=
          DFinsupp.support_zero
        rw [hsupp0, Finset.sum_empty]
      | of i y =>
        rcases i with ⟨w, p⟩
        rw [DirectSum.coeAddMonoidHom_of]
        ext ⟨u, r⟩
        change ((decompG (y : C) (u, r) : gradingC (u, r)) : C) =
          ((DirectSum.of (fun i => ↥(gradingC i)) (w, p) y (u, r) : gradingC (u, r)) : C)
        rw [hdecompG_coeff]
        by_cases huw : u = w
        · subst huw
          by_cases hrp : r = p
          · subst hrp
            rw [DirectSum.of_eq_same (β := fun i => ↥(gradingC i))]
            change DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u
                (limProj u r (degreewiseCompletionComponent q (y : C) u)) = (y : C)
            rw [y.2.2]
            exact (hC_eq_of_single (y : C) u y.2.1).symm
          · rw [DirectSum.of_eq_of_ne (β := fun i => ↥(gradingC i)) (u, p) (u, r) y
              (fun h => hrp (congrArg Prod.snd h))]
            change DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u
                (limProj u r (degreewiseCompletionComponent q (y : C) u)) = 0
            rw [← y.2.2, hlimProj_idem u r p, if_neg hrp, map_zero]
        · rw [DirectSum.of_eq_of_ne (β := fun i => ↥(gradingC i)) (w, p) (u, r) y
            (fun h => huw (congrArg Prod.fst h))]
          change DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u
              (limProj u r (degreewiseCompletionComponent q (y : C) u)) = 0
          rw [y.2.1 u huw, map_zero, map_zero]
      | add s₁ s₂ ih₁ ih₂ =>
        rw [map_add, hdecompG_add, ih₁, ih₂]
    let grGradingC : GradedRing gradingC :=
      { decompose' := decompG
        left_inv := hdecompG_left
        right_inv := hdecompG_right
        one_mem := hgradingC_one
        mul_mem := fun {_ _} {_ _} hx hy => (hgradingC_mul_and_comm hx hy).1 }
    let scC : @SupercommutativeAlgebra R _ C _ _ gradingC grGradingC :=
      { toSupercommutativeRing :=
        { grading := fun i => (gradingC i).toAddSubgroup
          graded :=
            { toGradedMonoid :=
              { one_mem := grGradingC.one_mem
                mul_mem := fun {_ _} {_ _} hx hy => grGradingC.mul_mem hx hy }
              toDecomposition :=
              { decompose' := decompG
                left_inv := hdecompG_left
                right_inv := hdecompG_right } }
          supercomm := fun {_ _} {_ _} hx hy => (hgradingC_mul_and_comm hx hy).2 }
        grading_eq_ringGrading := fun _ => rfl
        algebraMap_mem_zero := hgradingC_alg }
    -- Decomposition and `GradedAlgebra` for `𝒜C`
    let projC (p : ZMod 2) : C →ₗ[R] C := DirectSum.lmap (fun w => limProj w p)
    have hcomp_projC : ∀ (p : ZMod 2) (x : C) (w : ℤ),
        degreewiseCompletionComponent q (projC p x) w =
          limProj w p (degreewiseCompletionComponent q x w) := by
      intro p x w
      induction x using DirectSum.induction_on with
      | zero =>
        change degreewiseCompletionComponent q (projC p (0 : C)) w =
          limProj w p (degreewiseCompletionComponent q (0 : C) w)
        rw [(projC p).map_zero, hcomp_zero, map_zero]
      | of u z =>
        have hlmap : projC p (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u z) =
            DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u (limProj u p z) :=
          DirectSum.lmap_of (fun i => limProj i p) u z
        rw [hlmap]
        by_cases hwu : w = u
        · subst hwu; rw [hcomp_of_same, hcomp_of_same]
        · rw [hcomp_of_ne u w _ hwu, hcomp_of_ne u w _ hwu, map_zero]
      | add x₁ x₂ ih₁ ih₂ =>
        have h1 : projC p (x₁ + x₂) = projC p x₁ + projC p x₂ :=
          (projC p).map_add x₁ x₂
        have h2 : degreewiseCompletionComponent q (x₁ + x₂) w =
            degreewiseCompletionComponent q x₁ w + degreewiseCompletionComponent q x₂ w :=
          hcomp_add x₁ x₂ w
        rw [h1, hcomp_add, h2, (limProj w p).map_add, ih₁, ih₂]
    have hprojC_mem : ∀ (p : ZMod 2) (x : C), projC p x ∈ 𝒜C p := by
      intro p x w
      rw [hcomp_projC, hlimProj_idem, if_pos rfl]
    have hprojC_add : ∀ x : C, projC 0 x + projC 1 x = x := by
      intro x
      apply hC_ext; intro w
      rw [hcomp_add, hcomp_projC, hcomp_projC, hlimProj_add]
    let decomp𝒜 : C → ⨁ p : ZMod 2, 𝒜C p := fun x =>
      DirectSum.of (fun p => ↥(𝒜C p)) 0 ⟨projC 0 x, hprojC_mem 0 x⟩ +
      DirectSum.of (fun p => ↥(𝒜C p)) 1 ⟨projC 1 x, hprojC_mem 1 x⟩
    have hdecomp𝒜_left : Function.LeftInverse (DirectSum.coeAddMonoidHom 𝒜C) decomp𝒜 := by
      intro x
      change DirectSum.coeAddMonoidHom 𝒜C
        (DirectSum.of (fun p => ↥(𝒜C p)) 0 ⟨projC 0 x, hprojC_mem 0 x⟩ +
         DirectSum.of (fun p => ↥(𝒜C p)) 1 ⟨projC 1 x, hprojC_mem 1 x⟩) = x
      rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      exact hprojC_add x
    have hdecomp𝒜_add : ∀ x y : C, decomp𝒜 (x + y) = decomp𝒜 x + decomp𝒜 y := by
      intro x y
      dsimp only [decomp𝒜]
      have h0 : (⟨projC 0 (x + y), hprojC_mem 0 (x + y)⟩ : 𝒜C 0) =
          ⟨projC 0 x, hprojC_mem 0 x⟩ + ⟨projC 0 y, hprojC_mem 0 y⟩ :=
        Subtype.ext (map_add (projC 0) x y)
      have h1 : (⟨projC 1 (x + y), hprojC_mem 1 (x + y)⟩ : 𝒜C 1) =
          ⟨projC 1 x, hprojC_mem 1 x⟩ + ⟨projC 1 y, hprojC_mem 1 y⟩ :=
        Subtype.ext (map_add (projC 1) x y)
      rw [h0, h1, map_add, map_add]
      abel
    have hdecomp𝒜_right : Function.RightInverse (DirectSum.coeAddMonoidHom 𝒜C) decomp𝒜 := by
      intro s
      induction s using DirectSum.induction_on with
      | zero =>
        rw [map_zero]
        dsimp only [decomp𝒜]
        have h0 : (⟨projC 0 0, hprojC_mem 0 0⟩ : 𝒜C 0) = 0 := Subtype.ext (map_zero _)
        have h1 : (⟨projC 1 0, hprojC_mem 1 0⟩ : 𝒜C 1) = 0 := Subtype.ext (map_zero _)
        rw [h0, h1, map_zero, map_zero, add_zero]
      | of p y =>
        rw [DirectSum.coeAddMonoidHom_of]
        have hpy : ∀ r : ZMod 2, projC r (y : C) = if r = p then (y : C) else 0 := by
          intro r
          apply hC_ext; intro w
          rw [hcomp_projC, ← y.2 w, hlimProj_idem w r p]
          split_ifs with h
          · subst h; exact y.2 w
          · rfl
        dsimp only [decomp𝒜]
        fin_cases p
        · have h0 : (⟨projC 0 (y : C), hprojC_mem 0 (y : C)⟩ : 𝒜C 0) = y :=
            Subtype.ext ((hpy 0).trans (if_pos rfl))
          have h1 : (⟨projC 1 (y : C), hprojC_mem 1 (y : C)⟩ : 𝒜C 1) = 0 :=
            Subtype.ext ((hpy 1).trans (if_neg one_ne_zero))
          rw [h0, h1, map_zero, add_zero]; rfl
        · have h0 : (⟨projC 0 (y : C), hprojC_mem 0 (y : C)⟩ : 𝒜C 0) = 0 :=
            Subtype.ext ((hpy 0).trans (if_neg zero_ne_one))
          have h1 : (⟨projC 1 (y : C), hprojC_mem 1 (y : C)⟩ : 𝒜C 1) = y :=
            Subtype.ext ((hpy 1).trans (if_pos rfl))
          rw [h0, h1, map_zero, zero_add]; rfl
      | add s₁ s₂ ih₁ ih₂ =>
        rw [map_add, hdecomp𝒜_add, ih₁, ih₂]
    have h𝒜C_one : (1 : C) ∈ 𝒜C 0 := by
      rw [h𝒜C_iff]
      exact ((hgradingC_iff 0 0 1).mp hgradingC_one).2
    have h𝒜C_mul : ∀ {p₁ p₂ : ZMod 2} {x y : C}, x ∈ 𝒜C p₁ → y ∈ 𝒜C p₂ → x * y ∈ 𝒜C (p₁ + p₂) := by
      intro p₁ p₂ x y hx hy
      rw [hC_mul_expand x y]
      refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ => ?_
      have hxu : (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u
          (degreewiseCompletionComponent q x u) : C) ∈ gradingC (u, p₁) :=
        ⟨fun w hw => hcomp_of_ne u w _ hw, by rw [hcomp_of_same, hx u]⟩
      have hyv : (DirectSum.of (fun i => ↥((q.quotientTower i).lim)) v
          (degreewiseCompletionComponent q y v) : C) ∈ gradingC (v, p₂) :=
        ⟨fun w hw => hcomp_of_ne v w _ hw, by rw [hcomp_of_same, hy v]⟩
      have hmul_uv := (hgradingC_mul_and_comm hxu hyv).1
      exact (h𝒜C_iff (p₁ + p₂) _).mpr ((hgradingC_iff (u + v) (p₁ + p₂) _).mp hmul_uv).2
    let gr𝒜C : GradedAlgebra 𝒜C :=
      { decompose' := decomp𝒜
        left_inv := hdecomp𝒜_left
        right_inv := hdecomp𝒜_right
        one_mem := h𝒜C_one
        mul_mem := fun {_ _} {_ _} hx hy => h𝒜C_mul hx hy }
    refine ⟨⟨gradingC, grGradingC, scC, 𝒜C, gr𝒜C, FC⟩, hFC_twoSided, hgradingC_iff, h𝒜C_iff,
      fun _ _ => Iff.rfl, ?_⟩
    intro w p g hgG hgP
    rw [hgradingC_iff, degreewiseLimitIn.eq_def]
    refine ⟨fun u hu => hcomp_canonical_ne w u ⟨g, hgG⟩ hu, fun u n => ?_⟩
    by_cases hu : u = w
    · subst hu
      refine ⟨⟨g, hgG⟩, hgP, ?_⟩
      exact congrArg ((q.quotientTower u).limπ n) (hcomp_canonical_same u ⟨g, hgG⟩)
    · refine ⟨0, (parity p).zero_mem, ?_⟩
      rw [hcomp_canonical_ne w u ⟨g, hgG⟩ hu, map_zero, hlimπ_toLim_zero]
  -- Part B: Transport the abstract structures from `degreewiseBulkCoordinateCompletion q` to `A` via `e`.
  obtain ⟨⟨gradingC, grGradingC, scC, 𝒜C, gr𝒜C, FC⟩, hFC_twoSided, hgradingC_iff, h𝒜C_iff,
    hFC_iff, hcanC⟩ := hC
  let grading (i : ℤ × ZMod 2) : Submodule R A := (gradingC i).comap e.toLinearMap
  let 𝒜 (p : ZMod 2) : Submodule R A := (𝒜C p).comap e.toLinearMap
  let F (n : ℕ) : Ideal A := (FC n).comap e.toRingHom
  let eGr (i : ℤ × ZMod 2) : gradingC i ≃+ grading i :=
    { toFun := fun x => ⟨e.symm x.1, by change e (e.symm x.1) ∈ gradingC i; simpa using x.2⟩
      invFun := fun x => ⟨e x.1, x.2⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      map_add' := fun x y => Subtype.ext (map_add e.symm x.1 y.1) }
  let decompGA : A → ⨁ i : ℤ × ZMod 2, grading i := fun x =>
    DirectSum.map (fun i => (eGr i).toAddMonoidHom) (grGradingC.decompose' (e x))
  have hdecompGA_left : Function.LeftInverse (DirectSum.coeAddMonoidHom grading) decompGA := by
    intro x
    apply e.injective
    have hcomm : ∀ s : ⨁ i : ℤ × ZMod 2, gradingC i,
        e (DirectSum.coeAddMonoidHom grading
          (DirectSum.map (fun i => (eGr i).toAddMonoidHom) s)) =
        DirectSum.coeAddMonoidHom gradingC s := by
      intro s
      induction s using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | of i y =>
        rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        exact e.apply_symm_apply y.1
      | add s₁ s₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    exact (hcomm (grGradingC.decompose' (e x))).trans (grGradingC.left_inv (e x))
  have hdecompGA_right : Function.RightInverse (DirectSum.coeAddMonoidHom grading) decompGA := by
    intro s
    have hcomm : ∀ t : ⨁ i : ℤ × ZMod 2, grading i,
        e (DirectSum.coeAddMonoidHom grading t) =
          DirectSum.coeAddMonoidHom gradingC
            (DirectSum.map (fun i => (eGr i).symm.toAddMonoidHom) t) := by
      intro t
      induction t using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | of i y =>
        rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        rfl
      | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    change DirectSum.map (fun i => (eGr i).toAddMonoidHom)
      (grGradingC.decompose' (e (DirectSum.coeAddMonoidHom grading s))) = s
    rw [hcomm s, grGradingC.right_inv]
    induction s using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i y =>
      rw [DirectSum.map_of, DirectSum.map_of]
      congr 1; exact (eGr i).apply_symm_apply y
    | add s₁ s₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]
  let grGrading : GradedRing grading :=
    { decompose' := decompGA
      left_inv := hdecompGA_left
      right_inv := hdecompGA_right
      one_mem := by change e 1 ∈ gradingC (0, 0); rw [map_one]; exact grGradingC.one_mem
      mul_mem := fun {i j} {a b} ha hb => by
        change e (a * b) ∈ gradingC (i + j)
        rw [map_mul]
        exact grGradingC.mul_mem ha hb }
  let scA : @SupercommutativeAlgebra R _ A _ _ grading grGrading :=
    { toSupercommutativeRing :=
      { grading := fun i => (grading i).toAddSubgroup
        graded :=
          { toGradedMonoid :=
            { one_mem := grGrading.one_mem
              mul_mem := fun {_ _} {_ _} ha hb => grGrading.mul_mem ha hb }
            toDecomposition :=
            { decompose' := decompGA
              left_inv := hdecompGA_left
              right_inv := hdecompGA_right } }
        supercomm := fun {i j} {a b} ha hb => by
          apply e.injective
          have ha' : e a ∈ scC.grading i := by
            rw [← scC.grading_eq_ringGrading i]; exact ha
          have hb' : e b ∈ scC.grading j := by
            rw [← scC.grading_eq_ringGrading j]; exact hb
          have h := scC.supercomm ha' hb'
          rw [map_mul]
          split_ifs at h ⊢ with hodd
          · rw [map_neg, map_mul]; exact h
          · rw [map_mul]; exact h }
      grading_eq_ringGrading := fun _ => rfl
      algebraMap_mem_zero := fun r => by
        change e (algebraMap R A r) ∈ gradingC (0, 0)
        rw [AlgEquiv.commutes]
        exact scC.algebraMap_mem_zero r }
  let e𝒜 (p : ZMod 2) : 𝒜C p ≃+ 𝒜 p :=
    { toFun := fun x => ⟨e.symm x.1, by change e (e.symm x.1) ∈ 𝒜C p; simpa using x.2⟩
      invFun := fun x => ⟨e x.1, x.2⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      map_add' := fun x y => Subtype.ext (map_add e.symm x.1 y.1) }
  let decomp𝒜A : A → ⨁ p : ZMod 2, 𝒜 p := fun x =>
    DirectSum.map (fun p => (e𝒜 p).toAddMonoidHom) (gr𝒜C.decompose' (e x))
  have hdecomp𝒜A_left : Function.LeftInverse (DirectSum.coeAddMonoidHom 𝒜) decomp𝒜A := by
    intro x
    apply e.injective
    have hcomm : ∀ s : ⨁ p : ZMod 2, 𝒜C p,
        e (DirectSum.coeAddMonoidHom 𝒜
          (DirectSum.map (fun p => (e𝒜 p).toAddMonoidHom) s)) =
        DirectSum.coeAddMonoidHom 𝒜C s := by
      intro s
      induction s using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | of p y =>
        rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        exact e.apply_symm_apply y.1
      | add s₁ s₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    exact (hcomm (gr𝒜C.decompose' (e x))).trans (gr𝒜C.left_inv (e x))
  have hdecomp𝒜A_right : Function.RightInverse (DirectSum.coeAddMonoidHom 𝒜) decomp𝒜A := by
    intro s
    have hcomm : ∀ t : ⨁ p : ZMod 2, 𝒜 p,
        e (DirectSum.coeAddMonoidHom 𝒜 t) =
          DirectSum.coeAddMonoidHom 𝒜C
            (DirectSum.map (fun p => (e𝒜 p).symm.toAddMonoidHom) t) := by
      intro t
      induction t using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | of p y =>
        rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        rfl
      | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    change DirectSum.map (fun p => (e𝒜 p).toAddMonoidHom)
      (gr𝒜C.decompose' (e (DirectSum.coeAddMonoidHom 𝒜 s))) = s
    rw [hcomm s, gr𝒜C.right_inv]
    induction s using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of p y =>
      rw [DirectSum.map_of, DirectSum.map_of]
      congr 1; exact (e𝒜 p).apply_symm_apply y
    | add s₁ s₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]
  let gr𝒜 : GradedAlgebra 𝒜 :=
    { decompose' := decomp𝒜A
      left_inv := hdecomp𝒜A_left
      right_inv := hdecomp𝒜A_right
      one_mem := by change e 1 ∈ 𝒜C 0; rw [map_one]; exact gr𝒜C.one_mem
      mul_mem := fun {p₁ p₂} {a b} ha hb => by
        change e (a * b) ∈ 𝒜C (p₁ + p₂)
        rw [map_mul]
        exact gr𝒜C.mul_mem ha hb }
  refine ⟨⟨grading, grGrading, scA, 𝒜, gr𝒜, F⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨fun {a} b ha => ?_⟩
    change e (a * b) ∈ FC n
    rw [map_mul]
    exact (hFC_twoSided n).mul_mem_of_left (e b) ha
  · intro w p x
    exact hgradingC_iff w p (e x)
  · intro p x
    exact h𝒜C_iff p (e x)
  · intro n x
    exact hFC_iff n (e x)
  · intro w p g hgG hgP bk hbk
    change e bk ∈ gradingC (w, p)
    rw [hbk]
    exact hcanC w p g hgG hgP

end HodgeAtoms.BlowupCoefficientRings
