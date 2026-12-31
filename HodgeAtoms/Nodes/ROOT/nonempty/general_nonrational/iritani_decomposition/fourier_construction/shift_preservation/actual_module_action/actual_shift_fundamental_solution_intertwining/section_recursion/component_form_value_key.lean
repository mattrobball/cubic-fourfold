module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_one
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over

theorem seidelComponentForm_value_hqgen : ∀ (F : SmoothProjectiveComplexVariety) (Wt : Finset ℤ)
      (V : Wt → FiniteLocallyFreeSheaf F.scheme) (k c₁ c₂ : ℤ),
      (k = -1 ∨ k = 1) → c₁ ≠ 0 → c₂ ≠ 0 → c₁ - k * c₂ ≠ 0 →
      c₁ - 2 * k * c₂ ≠ 0 → c₁ + k * c₂ ≠ 0 →
      ∀ q : Polynomial (QRR.CohomologyRing F),
        q.toLaurent = gradedBundleEquivariantEulerClass F (seidelSectionWeightSet k c₁ c₂)
          (seidelSectionBundle V k c₁ c₂) →
        q.eval 1 = ((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1) *
          (seidelEulerVal F (seidelSectionBundle V k c₁ c₂
              ⟨k * c₁, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inr (Or.inl rfl))⟩)
            ((k * c₁ : ℤ) : ℂ) *
           seidelEulerVal F (seidelSectionBundle V k c₁ c₂
              ⟨k * c₁ - c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inr (Or.inr rfl))⟩) (((k * c₁ - c₂ : ℤ)) : ℂ)) := by
    have heulerCentral : ∀ (F : SmoothProjectiveComplexVariety)
        (U : FiniteLocallyFreeSheaf F.scheme) (t : ℂ)
        (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
        seidelEulerVal F U t * x = x * seidelEulerVal F U t := by
      intro F U t x
      rw [seidelEulerVal_eq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_assoc, mul_smul_comm, seidelOrdinary_even_commute F i _ x]
    intro F Wt V k c₁ c₂ hk1 hc1 hc2 hc1k hc2k hmk q hqeq
    have hkk : k * k = 1 := by rcases hk1 with rfl | rfl <;> rfl
    have hne1 : k * c₁ ≠ 0 := by rcases hk1 with rfl | rfl <;> simpa using hc1
    have hne2 : k * c₁ - c₂ ≠ 0 := by
      have heq : k * c₁ - c₂ = k * (c₁ - k * c₂) := by linear_combination c₂ * hkk
      rw [heq]
      exact mul_ne_zero (by rcases hk1 with rfl | rfl <;> norm_num) hc1k
    have hd1 : k * c₁ ≠ c₂ := by
      intro h
      apply hc1k
      rcases hk1 with rfl | rfl <;> omega
    have hd2 : k * c₁ ≠ -c₂ := by
      intro h
      apply hmk
      rcases hk1 with rfl | rfl <;> omega
    have hd3 : k * c₁ - c₂ ≠ c₂ := by
      intro h
      apply hc2k
      rcases hk1 with rfl | rfl <;> omega
    have hd4 : k * c₁ - c₂ ≠ -c₂ := by
      intro h
      apply hc1
      rcases hk1 with rfl | rfl <;> omega
    have hd5 : k * c₁ - c₂ ≠ k * c₁ := by
      intro h
      apply hc2
      omega
    have hd6 : c₂ ≠ -c₂ := by
      intro h
      apply hc2
      omega
    classical
    set Ws := seidelSectionWeightSet k c₁ c₂ with hWs
    set Vs := seidelSectionBundle V k c₁ c₂ with hVs
    set factorVal : Ws → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ := fun α =>
      seidelEulerVal F (Vs α) ((α.1 : ℤ) : ℂ) with hfactorVal
    have hfactorComm : ∀ a b : Ws, Commute (factorVal a) (factorVal b) :=
      fun a b => heulerCentral F (Vs a) _ (factorVal b)
    have hpermprod : ∀ {α : Type}
        (l₁ l₂ : List α) (f : α → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
        (∀ a b, Commute (f a) (f b)) → List.Perm l₁ l₂ → (l₁.map f).prod = (l₂.map f).prod := by
      intro α l₁ l₂ f hf h
      induction h with
      | nil => rfl
      | cons a h ih => simp only [List.map_cons, List.prod_cons, ih]
      | swap x y l =>
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, (hf y x).eq, mul_assoc]
      | trans h₁ h₂ ih₁ ih₂ => rw [ih₁, ih₂]
    obtain ⟨e, he⟩ := bigJFixed_euler_polynomial F Ws Vs
    have hqe : q = e := Polynomial.toLaurent_injective (hqeq.trans he.symm)
    rw [hqe]
    set factorPoly : Ws → Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :=
      fun α =>
        ∑ i ∈ Finset.range ((Vs α).rank (genericPoint F.scheme) + 1),
          Polynomial.C ((((α.1 : ℤ) : ℂ) ^ ((Vs α).rank (genericPoint F.scheme) - i)) •
            (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i)
              ((algebraicBundleSingularChernCharacter F.over
                ((Vs α).rank (genericPoint F.scheme))
                ⟨Vs α, isConstantRank_rank_genericPoint (Vs α)⟩ ℂ).1 i))) *
            Polynomial.X ^ ((Vs α).rank (genericPoint F.scheme) - i)
    with hfactorPoly
    have heprod : e = (((Finset.univ : Finset Ws).sort (· ≤ ·)).map factorPoly).prod := by
      apply Polynomial.toLaurent_injective
      rw [he, gradedBundleEquivariantEulerClass_list_prod, map_list_prod, List.map_map]
      congr 1
      congr 1
      funext α
      simp only [hfactorPoly, Function.comp_apply, map_sum, Polynomial.toLaurent_C_mul_X_pow]
    rw [heprod]
    have heval_list : ∀ (l : List (Polynomial (OrdinaryCohomologyRing
        (ComplexPoint F.over) ℂ))),
        (l.prod).eval 1 = (l.map (fun p => p.eval 1)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih => simp only [List.prod_cons, List.map_cons, polynomial_eval_one_mul, ih]
    have hXpow : ∀ n : ℕ, (Polynomial.X ^ n).eval
        (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) = 1 := by
      intro n
      rw [← one_mul (Polynomial.X ^ n), Polynomial.eval_mul_X_pow, Polynomial.eval_one]
      simp
    have hfactor_eval : ∀ α : Ws, (factorPoly α).eval 1 = factorVal α := by
      intro α
      show (factorPoly α).eval 1 = seidelEulerVal F (Vs α) ((α.1 : ℤ) : ℂ)
      rw [seidelEulerVal_eq]
      simp only [hfactorPoly, Polynomial.eval_finsetSum, Polynomial.eval_C_mul, hXpow,
        mul_one]
    rw [heval_list, List.map_map]
    have hmapeq : (((Finset.univ : Finset Ws).sort (· ≤ ·)).map
        ((fun p => p.eval 1) ∘ factorPoly)) =
        ((Finset.univ : Finset Ws).sort (· ≤ ·)).map factorVal := by
      congr 1
      funext α
      exact hfactor_eval α
    rw [hmapeq]
    have hperm : List.Perm ((Finset.univ : Finset Ws).sort (· ≤ ·))
        [⟨c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inl rfl⟩,
         ⟨-c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inl rfl)⟩,
         ⟨k * c₁, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inr (Or.inl rfl))⟩,
         ⟨k * c₁ - c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inr (Or.inr rfl))⟩] := by
      have hnodup : List.Nodup ([⟨c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inl rfl⟩,
          ⟨-c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inl rfl)⟩,
          ⟨k * c₁, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inr (Or.inl rfl))⟩,
          ⟨k * c₁ - c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inr (Or.inr rfl))⟩] : List Ws) := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
          List.nodup_nil, and_true, not_false_eq_true, Subtype.mk.injEq, not_or, or_false]
        exact ⟨⟨hd6, (Ne.symm hd1), (Ne.symm hd3)⟩, ⟨Ne.symm hd2, Ne.symm hd4⟩,
          Ne.symm hd5⟩
      apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr
      intro α
      rw [Finset.mem_sort]
      simp only [Finset.mem_univ, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        Subtype.mk.injEq, true_iff, or_false]
      rcases mem_seidelSectionWeightSet.mp α.2 with h | h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
    rw [hpermprod _ _ factorVal hfactorComm hperm]
    simp only [List.map_cons, List.prod_cons, List.prod_nil, mul_one]
    have hf1 : factorVal ⟨c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inl rfl⟩ = ((c₂ : ℤ) : ℂ) • 1 := by
      have hbundle : Vs ⟨c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inl rfl⟩ = FiniteLocallyFreeSheaf.free F.scheme PUnit :=
        seidelSectionBundle_tangent V k c₁ c₂ _ (Or.inl rfl)
      rw [hfactorVal]
      exact (congrArg (fun U => seidelEulerVal F U ((c₂ : ℤ) : ℂ)) hbundle).trans
        (seidelEulerVal_free_punit F _)
    have hf2 : factorVal ⟨-c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inl rfl)⟩ = (((-c₂ : ℤ)) : ℂ) • 1 := by
      have hbundle : Vs ⟨-c₂, by rw [mem_seidelSectionWeightSet]; exact Or.inr (Or.inl rfl)⟩ = FiniteLocallyFreeSheaf.free F.scheme PUnit :=
        seidelSectionBundle_tangent V k c₁ c₂ _ (Or.inr rfl)
      rw [hfactorVal]
      exact (congrArg (fun U => seidelEulerVal F U (((-c₂ : ℤ)) : ℂ)) hbundle).trans
        (seidelEulerVal_free_punit F _)
    rw [hf1, hf2]
    simp only [hfactorVal, List.map_nil, List.prod_nil, mul_one, mul_assoc]

variable (k : ℤ)

theorem seidelComponentForm_value_key :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (F : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint F.over)]
      [ContinuousSMul ℂˣ (ComplexPoint F.over)] (Wt : Finset ℤ)
      (V : Wt → FiniteLocallyFreeSheaf F.scheme)
      (htriv : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • x = x)
      (INT : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ →ₗ[A] A)
      (ordInt : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ →ₗ[ℂ] ℂ)
      (hINT : ∀ (s : A) (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
        INT (trivialActionLocalizedHom (ComplexPoint F.over) htriv (s ⊗ₜ[ℂ] x)) =
          s * algebraMap ℂ A (ordInt x))
      (hcoh : ∀ x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ,
        QRR.cohomologyForm F x = ordInt x)
      (inclF : F.over ⟶ (W[X, I]).over)
      (hwF : ∀ (t : ℂˣ) (x : ComplexPoint F.over),
        Point.continuousMap inclF (t • x) = t • Point.continuousMap inclF x)
      (Tk : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ →+*
        BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)
      (hTkOrd : ∀ x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ,
        Tk (Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv x)) =
          Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv x))
      (hTkLam : Tk (Polynomial.C (borelLambda (ComplexPoint F.over) ℂ)) =
        Polynomial.C (borelLambda (ComplexPoint F.over) ℂ) -
          (k : ℂ) • (Polynomial.X : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ))
      (α β : BorelCohomologyRing F[X, I] ℂ →
        LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
      (hα : ∀ a, α a = borelLoopToRational _ (Polynomial.C
        (borelCohomologyRingPullback (Point.continuousMap inclF) hwF a)))
      (hβ : ∀ b, β b = borelLoopToRational _ (Tk (Polynomial.C
        (borelCohomologyRingPullback (Point.continuousMap inclF) hwF b))))
      (ν₀ ν₁ : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
      (hνinv_eq : Ring.inverse (ν₀ * ν₁) = Ring.inverse ν₀ * Ring.inverse ν₁)
      (j : Fin 3)
      (hνinv : ∀ (a b : BorelCohomologyRing F[X, I] ℂ),
        seidelComponentForm X I r hr hcodim g k
            ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
            ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) j =
          INT (α a * Ring.inverse (ν₀ * ν₁) * β b))
      (nu₀ nu₁ : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)
      (d₀ d₁ : P) (N₀ N₁ : ℕ)
      (tau₀ tau₁ : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)
      (hν₀ : ν₀ = borelLoopToRational _ nu₀) (hν₁ : ν₁ = borelLoopToRational _ nu₁)
      (hnu₀ : nu₀ = algebraMap P _ d₀ + tau₀) (hnu₁ : nu₁ = algebraMap P _ d₁ + tau₁)
      (htau₀ : tau₀ ^ N₀ = 0) (htau₁ : tau₁ ^ N₁ = 0)
      (hd₀ne : d₀ ≠ 0) (hd₁ne : d₁ ≠ 0)
      (hd₀hom : ∃ m : ℕ, d₀.IsHomogeneous m) (hd₁hom : ∃ m : ℕ, d₁.IsHomogeneous m)
      (E₁ E₂ : ℤ → ℤ → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
      (hE₀ : ∀ c₁ c₂, seidelSpecHom _ htriv c₁ c₂ nu₀ = E₁ c₁ c₂)
      (hE₁ : ∀ c₁ c₂, seidelSpecHom _ htriv c₁ c₂ nu₁ = E₂ c₁ c₂)
      (hEcent₀ : ∀ c₁ c₂ (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
        E₁ c₁ c₂ * x = x * E₁ c₁ c₂)
      (hEcent₁ : ∀ c₁ c₂ (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
        E₂ c₁ c₂ * x = x * E₂ c₁ c₂)
      (hEunit : ∀ c₁ c₂, c₁ ≠ 0 → c₁ - k * c₂ ≠ 0 → IsUnit (E₁ c₁ c₂ * E₂ c₁ c₂))
      (hq : ∀ (c₁ c₂ : ℤ), c₁ ≠ 0 → c₂ ≠ 0 → c₁ - k * c₂ ≠ 0 → c₁ - 2 * k * c₂ ≠ 0 →
        c₁ + k * c₂ ≠ 0 → ∀ q : Polynomial (QRR.CohomologyRing F),
          q.toLaurent = gradedBundleEquivariantEulerClass F (seidelSectionWeightSet k c₁ c₂)
            (seidelSectionBundle V k c₁ c₂) →
          q.eval 1 = ((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1) * (E₁ c₁ c₂ * E₂ c₁ c₂)),
      ∀ (a b : BorelCohomologyRing F[X, I] ℂ),
      ∃ den num exc : P, exc ≠ 0 ∧ IsUnit (algebraMap P A den) ∧
        algebraMap P A den * seidelComponentForm X I r hr hcodim g k
            ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
            ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) j =
          algebraMap P A num ∧
        ∀ c₁ c₂ : ℤ,
        let ev := MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))
        ev exc ≠ 0 →
        ∀ q : Polynomial (QRR.CohomologyRing F),
          q.toLaurent = gradedBundleEquivariantEulerClass F (seidelSectionWeightSet k c₁ c₂)
            (seidelSectionBundle V k c₁ c₂) →
        ∃ u : QRR.CohomologyRing F,
          u * q.eval 1 =
            ((c₂ : ℂ) • ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
                htriv).symm
              (borelCohomologyRingPullback (Point.continuousMap inclF) hwF a)).eval
                (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (c₁ : ℂ))) *
            ((-c₂ : ℂ) • ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
                htriv).symm
              (borelCohomologyRingPullback (Point.continuousMap inclF) hwF b)).eval
                (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
                  (((c₁ - k * c₂ : ℤ)) : ℂ))) ∧
          ev den * QRR.cohomologyForm F u = ev num := by
    intro F _ _ Wt V htriv INT ordInt hINT hcoh inclF hwF Tk hTkOrd hTkLam α β hα hβ ν₀ ν₁
      hνinv_eq j hνinv nu₀ nu₁ d₀ d₁ N₀ N₁ tau₀ tau₁ hν₀ hν₁ hnu₀ hnu₁ htau₀ htau₁
      hd₀ne hd₁ne hd₀hom hd₁hom E₁ E₂ hE₀ hE₁ hEcent₀ hEcent₁ hEunit hq a b
    letI : MulAction ℂˣ (Point ℂ (W[X, I]).over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (Point ℂ (W[X, I]).over) := masterTarget_continuousSMul g
    classical
    set aY := borelCohomologyRingPullback (Point.continuousMap inclF) hwF a with haY
    set bY := borelCohomologyRingPullback (Point.continuousMap inclF) hwF b with hbY
    set geo₀ : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ :=
      ∑ kk ∈ Finset.range N₀, (-tau₀) ^ kk * (algebraMap P _ d₀) ^ (N₀ - 1 - kk) with hgeo₀def
    set geo₁ : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ :=
      ∑ kk ∈ Finset.range N₁, (-tau₁) ^ kk * (algebraMap P _ d₁) ^ (N₁ - 1 - kk) with hgeo₁def
    set π' : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ :=
      Polynomial.C aY * geo₀ * geo₁ * Tk (Polynomial.C bY) with hπ'def
    have hgeo₀ : geo₀ * nu₀ = algebraMap P _ (d₀ ^ N₀) := by
      have hcomm : Commute (-tau₀)
          (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₀) :=
        (show Commute (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₀)
          tau₀ from Algebra.commutes d₀ tau₀).symm.neg_left
      have h := hcomm.geom_sum₂_mul N₀
      rw [neg_pow tau₀ N₀, htau₀, mul_zero, zero_sub] at h
      rw [← hgeo₀def] at h
      rw [hnu₀, map_pow]
      have hneg : geo₀ *
            (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₀ + tau₀) =
          -(geo₀ * (-tau₀ -
            algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₀)) := by
        rw [show (-tau₀ - (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)) d₀) =
            -((algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)) d₀ + tau₀) from by abel]
        exact ((congrArg Neg.neg (mul_neg geo₀ _)).trans (neg_neg _)).symm
      rw [hneg, h]
      simp
    have hgeo₁ : geo₁ * nu₁ = algebraMap P _ (d₁ ^ N₁) := by
      have hcomm : Commute (-tau₁)
          (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₁) :=
        (show Commute (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₁)
          tau₁ from Algebra.commutes d₁ tau₁).symm.neg_left
      have h := hcomm.geom_sum₂_mul N₁
      rw [neg_pow tau₁ N₁, htau₁, mul_zero, zero_sub] at h
      rw [← hgeo₁def] at h
      rw [hnu₁, map_pow]
      have hneg : geo₁ *
            (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₁ + tau₁) =
          -(geo₁ * (-tau₁ -
            algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₁)) := by
        rw [show (-tau₁ - (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)) d₁) =
            -((algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)) d₁ + tau₁) from by abel]
        exact ((congrArg Neg.neg (mul_neg geo₁ _)).trans (neg_neg _)).symm
      rw [hneg, h]
      simp
    have htoAlg : ∀ p : P, borelLoopToRational (ComplexPoint F.over)
        (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) p) =
        algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
          (algebraMap P A p) := by
      intro p
      rw [borelLoopToRational_apply]
      have hsmul : ∀ (Z : Type) [Semiring Z] [Algebra P Z] (q : P),
          algebraMap P Z q = q • (1 : Z) := by
        intro Z _ _ q
        rw [Algebra.smul_def, mul_one]
      change (1 : A) ⊗ₜ[P] (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) p) =
        algebraMap P A p ⊗ₜ[P] (1 : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)
      rw [hsmul A p, hsmul (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) p,
        TensorProduct.smul_tmul]
    have hd₀unitA : IsUnit (algebraMap P A d₀) := by
      obtain ⟨m, hm⟩ := hd₀hom
      have hmem : d₀ ∈ Submonoid.closure {p : P | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
        Submonoid.subset_closure ⟨hd₀ne, m, hm⟩
      exact (IsLocalization.algebraMap_isUnit_iff _).mpr ⟨d₀, hmem, dvd_refl d₀⟩
    have hd₁unitA : IsUnit (algebraMap P A d₁) := by
      obtain ⟨m, hm⟩ := hd₁hom
      have hmem : d₁ ∈ Submonoid.closure {p : P | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
        Submonoid.subset_closure ⟨hd₁ne, m, hm⟩
      exact (IsLocalization.algebraMap_isUnit_iff _).mpr ⟨d₁, hmem, dvd_refl d₁⟩
    have hν₀unit : IsUnit ν₀ := by
      rw [hν₀, hnu₀, map_add, htoAlg]
      refine IsNilpotent.isUnit_add_left_of_commute ?_ (hd₀unitA.map _) ?_
      · exact ⟨N₀, by rw [← borelLoopToRational_pow, htau₀]; simp⟩
      · exact (Algebra.commutes _ _).symm
    have hν₁unit : IsUnit ν₁ := by
      rw [hν₁, hnu₁, map_add, htoAlg]
      refine IsNilpotent.isUnit_add_left_of_commute ?_ (hd₁unitA.map _) ?_
      · exact ⟨N₁, by rw [← borelLoopToRational_pow, htau₁]; simp⟩
      · exact (Algebra.commutes _ _).symm
    set γ₀ : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ :=
      borelLoopToRational _ geo₀ with hγ₀def
    set γ₁ : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ :=
      borelLoopToRational _ geo₁ with hγ₁def
    have hνγ₀ : γ₀ * ν₀ = algebraMap A _ (algebraMap P A (d₀ ^ N₀)) := by
      have h := congrArg (borelLoopToRational (ComplexPoint F.over)) hgeo₀
      rw [borelLoopToRational_mul, ← hν₀, htoAlg] at h
      exact h
    have hνγ₁ : γ₁ * ν₁ = algebraMap A _ (algebraMap P A (d₁ ^ N₁)) := by
      have h := congrArg (borelLoopToRational (ComplexPoint F.over)) hgeo₁
      rw [borelLoopToRational_mul, ← hν₁, htoAlg] at h
      exact h
    have hD₀unit : IsUnit (algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
        (algebraMap P A (d₀ ^ N₀))) := by
      rw [map_pow]
      exact (hd₀unitA.pow N₀).map _
    have hD₁unit : IsUnit (algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
        (algebraMap P A (d₁ ^ N₁))) := by
      rw [map_pow]
      exact (hd₁unitA.pow N₁).map _
    have hinv₀ : Ring.inverse ν₀ = γ₀ * Ring.inverse
        (algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
          (algebraMap P A (d₀ ^ N₀))) := by
      have hγeq : γ₀ = algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
          (algebraMap P A (d₀ ^ N₀)) * Ring.inverse ν₀ := by
        have h := congrArg (· * Ring.inverse ν₀) hνγ₀
        simpa [mul_assoc, Ring.mul_inverse_cancel ν₀ hν₀unit] using h
      rw [hγeq, Algebra.commutes (algebraMap P A (d₀ ^ N₀)) (Ring.inverse ν₀),
        mul_assoc, Ring.mul_inverse_cancel _ hD₀unit, mul_one]
    have hinv₁ : Ring.inverse ν₁ = γ₁ * Ring.inverse
        (algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
          (algebraMap P A (d₁ ^ N₁))) := by
      have hγeq : γ₁ = algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
          (algebraMap P A (d₁ ^ N₁)) * Ring.inverse ν₁ := by
        have h := congrArg (· * Ring.inverse ν₁) hνγ₁
        simpa [mul_assoc, Ring.mul_inverse_cancel ν₁ hν₁unit] using h
      rw [hγeq, Algebra.commutes (algebraMap P A (d₁ ^ N₁)) (Ring.inverse ν₁),
        mul_assoc, Ring.mul_inverse_cancel _ hD₁unit, mul_one]
    have hπ'rat : borelLoopToRational (ComplexPoint F.over) π' =
        α a * γ₀ * γ₁ * β b := by
      rw [hπ'def, borelLoopToRational_mul, borelLoopToRational_mul,
        borelLoopToRational_mul, ← hα a, ← hβ b]
    have hzz : algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
        (algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁)) *
        (α a * Ring.inverse (ν₀ * ν₁) * β b) =
        borelLoopToRational (ComplexPoint F.over) π' := by
      rw [hπ'rat, hνinv_eq, hinv₀, hinv₁]
      set D₀ : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ :=
        algebraMap A _ (algebraMap P A (d₀ ^ N₀)) with hD₀def
      set D₁ : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ :=
        algebraMap A _ (algebraMap P A (d₁ ^ N₁)) with hD₁def
      have hDprod : algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
          (algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁)) = D₀ * D₁ := by
        simp [hD₀def, hD₁def, map_mul]
      rw [hDprod]
      have hcent : ∀ s : A, ∀ x :
          LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ,
          algebraMap A _ s * x = x * algebraMap A _ s := fun s x => Algebra.commutes s x
      have hinner : (D₀ * D₁) * ((γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁)) =
          γ₀ * γ₁ := by
        have e0 : D₀ * (γ₀ * Ring.inverse D₀) = γ₀ := by
          rw [← mul_assoc, hcent _ γ₀, mul_assoc,
            Ring.mul_inverse_cancel _ hD₀unit, mul_one]
        have e1 : D₁ * (γ₁ * Ring.inverse D₁) = γ₁ := by
          rw [← mul_assoc, hcent _ γ₁, mul_assoc,
            Ring.mul_inverse_cancel _ hD₁unit, mul_one]
        calc (D₀ * D₁) * ((γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁))
            = D₀ * (D₁ * (γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁)) := by
              simp only [mul_assoc]
          _ = D₀ * ((γ₀ * Ring.inverse D₀) * (D₁ * (γ₁ * Ring.inverse D₁))) := by
              congr 1
              rw [← mul_assoc (γ₀ * Ring.inverse D₀) D₁ (γ₁ * Ring.inverse D₁),
                hcent _ (γ₀ * Ring.inverse D₀)]
          _ = (D₀ * (γ₀ * Ring.inverse D₀)) * (D₁ * (γ₁ * Ring.inverse D₁)) := by
              rw [← mul_assoc]
          _ = γ₀ * γ₁ := by rw [e0, e1]
      calc (D₀ * D₁) * (α a * ((γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁)) * β b)
          = α a * ((D₀ * D₁) * ((γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁))) * β b := by
            have hDc : (D₀ * D₁) * α a = α a * (D₀ * D₁) := by
              rw [← hDprod]
              exact Algebra.commutes _ _
            calc (D₀ * D₁) * (α a * ((γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁)) * β b)
                = ((D₀ * D₁) * α a) * ((γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁)) * β b := by
                  simp only [mul_assoc]
              _ = (α a * (D₀ * D₁)) * ((γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁)) * β b := by
                  rw [hDc]
              _ = α a * ((D₀ * D₁) * ((γ₀ * Ring.inverse D₀) * (γ₁ * Ring.inverse D₁))) * β b := by
                  simp only [mul_assoc]
        _ = α a * γ₀ * γ₁ * β b := by rw [hinner]; simp only [mul_assoc]
    have hmainEq : algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁) *
        INT (α a * Ring.inverse (ν₀ * ν₁) * β b) =
        INT (borelLoopToRational (ComplexPoint F.over) π') := by
      have hsmul : algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁) *
          INT (α a * Ring.inverse (ν₀ * ν₁) * β b) =
          INT (algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
            (algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁)) *
            (α a * Ring.inverse (ν₀ * ν₁) * β b)) := by
        calc algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁) *
              INT (α a * Ring.inverse (ν₀ * ν₁) * β b)
            = (algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁)) • INT (α a * Ring.inverse (ν₀ * ν₁) * β b) := by
              simp [Algebra.smul_def]
          _ = INT ((algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁)) •
              (α a * Ring.inverse (ν₀ * ν₁) * β b)) := (map_smul INT _ _).symm
          _ = INT (algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
              (algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁)) *
              (α a * Ring.inverse (ν₀ * ν₁) * β b)) :=
              congrArg INT (Algebra.smul_def (algebraMap P A (d₀ ^ N₀ * d₁ ^ N₁)) (α a * Ring.inverse (ν₀ * ν₁) * β b))
      rw [hsmul, hzz]
    obtain ⟨s, hsrat, hsspec⟩ := seidelBorelLoop_expand (ComplexPoint F.over) htriv π'
    set exc : P := (MvPolynomial.X true) * (MvPolynomial.X false) *
      ((MvPolynomial.X true) - (MvPolynomial.C (k : ℂ)) * (MvPolynomial.X false)) *
      ((MvPolynomial.X true) - (MvPolynomial.C ((2 * k : ℤ) : ℂ)) * (MvPolynomial.X false)) *
      ((MvPolynomial.X true) + (MvPolynomial.C (k : ℂ)) * (MvPolynomial.X false)) with hexcdef
    have hexcne : exc ≠ 0 := by
      have h3 : (MvPolynomial.X true) - (MvPolynomial.C (k : ℂ)) *
          (MvPolynomial.X false) ≠ 0 := by
        apply ne_of_apply_ne (MvPolynomial.eval
          (fun i : Bool => if i then (1 : ℂ) else 0))
        simp
      have h4 : (MvPolynomial.X true) - (MvPolynomial.C ((2 * k : ℤ) : ℂ)) *
          (MvPolynomial.X false) ≠ 0 := by
        apply ne_of_apply_ne (MvPolynomial.eval
          (fun i : Bool => if i then (1 : ℂ) else 0))
        simp
      have h5 : (MvPolynomial.X true) + (MvPolynomial.C (k : ℂ)) *
          (MvPolynomial.X false) ≠ 0 := by
        apply ne_of_apply_ne (MvPolynomial.eval
          (fun i : Bool => if i then (1 : ℂ) else 0))
        simp
      rw [hexcdef]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero true) (MvPolynomial.X_ne_zero false)) h3) h4) h5
    refine ⟨d₀ ^ N₀ * d₁ ^ N₁,
      (s.map (fun t => t.1 * MvPolynomial.C (ordInt t.2))).sum, exc, hexcne,
      (by rw [map_mul, map_pow, map_pow]; exact (hd₀unitA.pow N₀).mul (hd₁unitA.pow N₁)), ?_, ?_⟩
    · rw [hνinv a b, hmainEq, hsrat, map_multiset_sum, map_multiset_sum,
        Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      rintro ⟨p, x⟩ _
      simp only [Function.comp_apply]
      rw [hINT (algebraMap P A p) x]
      congr 1
      rw [IsScalarTower.algebraMap_apply ℂ P A (ordInt x),
        MvPolynomial.algebraMap_eq, ← map_mul]
    · intro c₁ c₂
      show (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))) exc ≠ 0 → _
      intro hev q hqeq
      have hev_eq : (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))) exc =
          (c₁ : ℂ) * (c₂ : ℂ) * ((c₁ : ℂ) - (k : ℂ) * (c₂ : ℂ)) *
            ((c₁ : ℂ) - ((2 * k : ℤ) : ℂ) * (c₂ : ℂ)) * ((c₁ : ℂ) + (k : ℂ) * (c₂ : ℂ)) := by
        rw [hexcdef]
        simp [map_mul, map_sub, map_add]
      have hc1C : (c₁ : ℂ) ≠ 0 := by
        intro h; apply hev; rw [hev_eq, h]; simp
      have hc2C : (c₂ : ℂ) ≠ 0 := by
        intro h; apply hev; rw [hev_eq, h]; simp
      have hc1kC : ((c₁ : ℂ) - (k : ℂ) * (c₂ : ℂ)) ≠ 0 := by
        intro h; apply hev; rw [hev_eq, h]; simp
      have hc2kC : ((c₁ : ℂ) - ((2 * k : ℤ) : ℂ) * (c₂ : ℂ)) ≠ 0 := by
        intro h; apply hev; rw [hev_eq, h]; simp
      have hmkC : ((c₁ : ℂ) + (k : ℂ) * (c₂ : ℂ)) ≠ 0 := by
        intro h; apply hev; rw [hev_eq, h]; simp
      have hc₁ : c₁ ≠ 0 := by exact_mod_cast hc1C
      have hc₂ : c₂ ≠ 0 := by exact_mod_cast hc2C
      have hc₁k : c₁ - k * c₂ ≠ 0 := by
        have h : ((c₁ - k * c₂ : ℤ) : ℂ) ≠ 0 := by
          push_cast
          exact hc1kC
        exact_mod_cast h
      have hc₂k : c₁ - 2 * k * c₂ ≠ 0 := by
        have h2 : ((c₁ - 2 * k * c₂ : ℤ) : ℂ) =
            (c₁ : ℂ) - ((2 * k : ℤ) : ℂ) * (c₂ : ℂ) := by
          push_cast
          ring
        have h : ((c₁ - 2 * k * c₂ : ℤ) : ℂ) ≠ 0 := by
          rw [h2]
          exact hc2kC
        exact_mod_cast h
      have hmk : c₁ + k * c₂ ≠ 0 := by
        have h : ((c₁ + k * c₂ : ℤ) : ℂ) ≠ 0 := by
          push_cast
          exact hmkC
        exact_mod_cast h
      set Ares : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ :=
        ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv).symm
          (borelCohomologyRingPullback (Point.continuousMap inclF) hwF a)).eval
            (algebraMap ℂ _ (c₁ : ℂ)) with hAresdef
      set Bres : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ :=
        ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv).symm
          (borelCohomologyRingPullback (Point.continuousMap inclF) hwF b)).eval
            (algebraMap ℂ _ ((c₁ - k * c₂ : ℤ) : ℂ)) with hBresdef
      have hspecA : seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂
          (Polynomial.C aY) = Ares :=
        seidelSpecHom_C _ htriv c₁ c₂ aY
      have hspecB : seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂
          (Tk (Polynomial.C bY)) = Bres := by
        have h := seidelSpecHom_translate_C _ htriv k c₁ c₂ Tk hTkOrd hTkLam
          ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv).symm bY)
        rw [RingEquiv.apply_symm_apply] at h
        have hcast : algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
            ((c₁ : ℂ) - (k : ℂ) * (c₂ : ℂ)) =
            algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
              ((c₁ - k * c₂ : ℤ) : ℂ) := by
          congr 2
          push_cast
          ring
        rw [hcast] at h
        exact h
      set G₀ : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ :=
        seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ geo₀ with hG₀def
      set G₁ : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ :=
        seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ geo₁ with hG₁def
      have hG₀E : G₀ * (E₁ c₁ c₂) =
          ((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀) • 1 := by
        rw [hG₀def, ← hE₀ c₁ c₂, ← map_mul, hgeo₀, seidelSpecHom_algebraMap, map_pow]
      have hG₁E : G₁ * (E₂ c₁ c₂) =
          ((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) • 1 := by
        rw [hG₁def, ← hE₁ c₁ c₂, ← map_mul, hgeo₁, seidelSpecHom_algebraMap, map_pow]
      have hτcent : ∀ (τ : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)
          (E : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (d : P)
          (hE : seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂
            (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d + τ) = E)
          (hEc : ∀ x, E * x = x * E)
          (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
          (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ τ) * x =
            x * (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ τ) := by
        intro τ E d hE hEc x
        have hτeq : seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ τ =
            E - (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d) • 1 := by
          rw [← hE, map_add, seidelSpecHom_algebraMap]
          simp [add_sub_cancel_left]
        rw [hτeq, sub_mul, mul_sub, hEc x]
        congr 1
        rw [← Algebra.algebraMap_eq_smul_one, Algebra.commutes]
      have hτcent₀ : ∀ x, (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ tau₀) * x =
          x * (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ tau₀) := by
        apply hτcent tau₀ (E₁ c₁ c₂) d₀ _ (hEcent₀ c₁ c₂)
        have h := hE₀ c₁ c₂
        rw [hnu₀] at h
        exact h
      have hτcent₁ : ∀ x, (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ tau₁) * x =
          x * (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ tau₁) := by
        apply hτcent tau₁ (E₂ c₁ c₂) d₁ _ (hEcent₁ c₁ c₂)
        have h := hE₁ c₁ c₂
        rw [hnu₁] at h
        exact h
      have hGeoCent : ∀ (τ : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) (N : ℕ) (d : P)
          (hτc : ∀ x, (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ τ) * x =
            x * (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ τ))
          (g : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ)
          (hg : g = ∑ kk ∈ Finset.range N, (-τ) ^ kk *
            (algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d) ^ (N - 1 - kk))
          (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
          (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ g) * x =
            x * (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ g) := by
        intro τ N d hτc g hg x
        have hgspec : seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ g =
            ∑ kk ∈ Finset.range N, (-(seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ τ)) ^ kk *
              (((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d) •
                (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) ^ (N - 1 - kk)) := by
          rw [hg]
          simp only [map_sum, map_mul, map_pow, map_neg, seidelSpecHom_algebraMap]
        rw [hgspec, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro kk _
        have hc1 : Commute (-(seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ τ)) x :=
          (show Commute (seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ τ) x from
            hτc x).neg_left
        have hc2 : Commute (((MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d) •
            (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) ^ (N - 1 - kk)) x :=
          (show Commute ((MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d) •
            (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) x from by
            rw [← Algebra.algebraMap_eq_smul_one]
            exact Algebra.commutes _ x).pow_left _
        exact ((hc1.pow_left kk).mul_left hc2).eq
      have hGcent₀ : ∀ x, G₀ * x = x * G₀ := by
        intro x
        rw [hG₀def]
        exact hGeoCent tau₀ N₀ d₀ hτcent₀ geo₀ hgeo₀def x
      have hGcent₁ : ∀ x, G₁ * x = x * G₁ := by
        intro x
        rw [hG₁def]
        exact hGeoCent tau₁ N₁ d₁ hτcent₁ geo₁ hgeo₁def x
      have hGprodE : (G₀ * G₁) * (E₁ c₁ c₂ * E₂ c₁ c₂) =
          (((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀ *
            (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) • 1) := by
        calc (G₀ * G₁) * (E₁ c₁ c₂ * E₂ c₁ c₂)
            = ((G₀ * G₁) * E₁ c₁ c₂) * E₂ c₁ c₂ := (mul_assoc _ _ _).symm
          _ = (G₀ * (G₁ * E₁ c₁ c₂)) * E₂ c₁ c₂ := by rw [mul_assoc G₀ G₁ (E₁ c₁ c₂)]
          _ = (G₀ * (E₁ c₁ c₂ * G₁)) * E₂ c₁ c₂ := by rw [← hEcent₀ c₁ c₂ G₁]
          _ = (G₀ * E₁ c₁ c₂) * (G₁ * E₂ c₁ c₂) := by simp only [mul_assoc]
          _ = (((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀) • 1) *
              (((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) • 1) := by
              rw [hG₀E, hG₁E]
          _ = (((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀ *
              (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) • 1) := by
              rw [smul_mul_smul, mul_one]
      obtain ⟨U, hU⟩ := hEunit c₁ c₂ hc₁ hc₁k
      have hinv_mul : ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
          OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) * (E₁ c₁ c₂ * E₂ c₁ c₂) = 1 := by
        rw [← hU]
        exact Units.inv_mul U
      have hmul_inv : (E₁ c₁ c₂ * E₂ c₁ c₂) *
          ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
            OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) = 1 := by
        rw [← hU]
        exact Units.mul_inv U
      have hEcent : ∀ x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ,
          (E₁ c₁ c₂ * E₂ c₁ c₂) * x = x * (E₁ c₁ c₂ * E₂ c₁ c₂) := by
        intro x
        rw [mul_assoc, hEcent₁ c₁ c₂ x, ← mul_assoc, hEcent₀ c₁ c₂ x, mul_assoc]
      have hInvCent : ∀ x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ,
          ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
            OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) * x =
            x * ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
              OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
        intro x
        calc ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
              OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) * x
            = (((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) * x) *
                ((E₁ c₁ c₂ * E₂ c₁ c₂) *
                  ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                    OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) := by
              rw [hmul_inv, mul_one]
          _ = ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) *
                (x * (E₁ c₁ c₂ * E₂ c₁ c₂)) *
                ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
              simp only [mul_assoc]
          _ = ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) *
                ((E₁ c₁ c₂ * E₂ c₁ c₂) * x) *
                ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
              rw [hEcent x]
          _ = (((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) *
                (E₁ c₁ c₂ * E₂ c₁ c₂)) * (x *
                ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) := by
              simp only [mul_assoc]
          _ = x * ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
              rw [hinv_mul, one_mul]
      have hqeval := hq c₁ c₂ hc₁ hc₂ hc₁k hc₂k hmk q hqeq
      refine ⟨Ares * Bres *
        ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
          OrdinaryCohomologyRing (ComplexPoint F.over) ℂ), ?_, ?_⟩
      · calc (Ares * Bres *
              ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) * q.eval 1
            = (Ares * Bres *
                ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) *
                (((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1) * (E₁ c₁ c₂ * E₂ c₁ c₂)) := by
              rw [hqeval]
          _ = (Ares * Bres) * (((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1)) := by
              have h1 : ∀ y : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ,
                  y * (((c₂ : ℂ) • (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) *
                    (((-c₂ : ℤ) : ℂ) • 1)) =
                    (((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1)) * y := by
                intro y
                rw [smul_mul_smul, mul_one, ← Algebra.algebraMap_eq_smul_one,
                  ← Algebra.commutes]
              calc (Ares * Bres *
                    ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                      OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) *
                    (((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1) * (E₁ c₁ c₂ * E₂ c₁ c₂))
                  = (Ares * Bres) * (((U⁻¹ :
                      (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                      OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) *
                      (((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1) * (E₁ c₁ c₂ * E₂ c₁ c₂))) := by
                    simp only [mul_assoc]
                _ = (Ares * Bres) * ((((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1)) *
                      (((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                        OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) *
                        (E₁ c₁ c₂ * E₂ c₁ c₂))) := by
                    congr 1
                    rw [← mul_assoc ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                        OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
                        (((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1)) (E₁ c₁ c₂ * E₂ c₁ c₂),
                      h1, mul_assoc]
                _ = (Ares * Bres) * (((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1)) := by
                    rw [hinv_mul, mul_one]
          _ = ((c₂ : ℂ) • Ares) * ((-c₂ : ℂ) • Bres) := by
              have hcast : (((-c₂ : ℤ) : ℂ)) = -(c₂ : ℂ) := by push_cast; ring
              have hAB : ∀ (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (t : ℂ),
                  x * (t • (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) = t • x := by
                intro x t
                rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.commutes, Algebra.smul_def]
              rw [hcast, smul_mul_smul, mul_one, hAB]
              exact (smul_mul_smul (c₂ : ℂ) Ares (-(c₂ : ℂ)) Bres).symm
      · have hspecπ : seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ π' =
            Ares * G₀ * G₁ * Bres := by
          rw [hπ'def]
          simp only [map_mul]
          rw [hspecA, hspecB]
        have hG0G1 : G₀ * G₁ =
            (((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀ *
              (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) •
              ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) := by
          calc G₀ * G₁ = ((G₀ * G₁) * (E₁ c₁ c₂ * E₂ c₁ c₂)) *
                ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
                rw [mul_assoc, hmul_inv, mul_one]
            _ = ((((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀ *
                  (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) • 1)) *
                ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
                rw [hGprodE]
            _ = (((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀ *
                  (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) •
                ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) := by
                rw [← Algebra.algebraMap_eq_smul_one, Algebra.smul_def]
        have hspecπu : seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ π' =
            (((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀ *
              (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) •
              (Ares * Bres *
                ((U⁻¹ : (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)ˣ) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ))) := by
          have hswap : Ares * G₀ * G₁ * Bres = Ares * Bres * (G₀ * G₁) := by
            calc Ares * G₀ * G₁ * Bres = (Ares * G₀) * (G₁ * Bres) := mul_assoc _ _ _
              _ = (Ares * G₀) * (Bres * G₁) := by rw [hGcent₁ Bres]
              _ = ((Ares * G₀) * Bres) * G₁ := (mul_assoc _ _ _).symm
              _ = (Ares * (G₀ * Bres)) * G₁ := by rw [mul_assoc Ares G₀ Bres]
              _ = (Ares * (Bres * G₀)) * G₁ := by rw [hGcent₀ Bres]
              _ = ((Ares * Bres) * G₀) * G₁ := by rw [← mul_assoc Ares Bres G₀]
              _ = Ares * Bres * (G₀ * G₁) := mul_assoc _ _ _
          rw [hspecπ, hswap, hG0G1, mul_smul_comm]
        have hevsum : ∀ ss : Multiset (P × OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
            (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)))
                ((ss.map (fun t => t.1 * MvPolynomial.C (ordInt t.2))).sum) =
              ordInt ((ss.map (fun t =>
                ((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2))).sum) := by
          intro ss
          induction ss using Multiset.induction with
          | empty => simp
          | cons t ss ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, map_add, ih,
              MvPolynomial.eval_mul, MvPolynomial.eval_C, map_smul, smul_eq_mul]
        have hevden : (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)))
            (d₀ ^ N₀ * d₁ ^ N₁) =
            ((MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₀) ^ N₀ *
              (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) d₁) ^ N₁) := by
          simp [map_mul, map_pow]
        rw [hevden, hcoh, hevsum s, ← hsspec c₁ c₂, hspecπu, map_smul, smul_eq_mul]

end HodgeAtoms
