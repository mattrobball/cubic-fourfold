module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_dual_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_form_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_form_separating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_pairing_line_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.singular_cup_transport_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.singular_cup_transport_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.projective_line_cohomology_rank
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.Category.ModuleCat.Algebra

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The Poincaré pairing on the native total singular cohomology of the complex
points of a smooth connected projective variety. The product in the displayed
formula is the Alexander--Whitney product transported by the canonical comparison
from singular cochains to the native cohomology groups; integration is evaluation
on the complex-oriented fundamental class. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing"]
theorem poincare_pairing (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left] :
    let X := AlgebraicGeometry.ComplexPoint Y
    let T := TopCat.of X
    let P1 : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      Over.mk (ProjectiveSpace.toBase (Fin 2) (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    let e : ∀ j : ℕ, (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).obj (Opposite.op T) ≃ₗ[ℂ]
        Cohomology ℂ T j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
    let cup : ∀ {a b : ℕ},
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a).obj
            (Opposite.op T) →
          (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b).obj
            (Opposite.op T) →
          (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (a + b)).obj
            (Opposite.op T) :=
      fun {a b} α β => T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
        (MonoidalCategory.leftUnitor _).hom a b (a + b) rfl α β
    let one : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0).obj
        (Opposite.op T) :=
      (T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        (T.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))
    let V := DirectSum ℕ (fun k => Cohomology ℂ T k)
    let pairHomogeneous : ∀ (p q : ℕ), Cohomology ℂ T p → Cohomology ℂ T q → ℂ :=
      fun p q α β =>
        let γ := cup ((e p).symm α) ((e q).symm β)
        integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) (p + q)
          (e (p + q) γ))
    ∃ B : LinearMap.BilinForm ℂ V,
      (∀ (p q : ℕ) (α : Cohomology ℂ T p) (β : Cohomology ℂ T q),
        B (DirectSum.of (fun k => Cohomology ℂ T k) p α)
          (DirectSum.of (fun k => Cohomology ℂ T k) q β) =
          pairHomogeneous p q α β) ∧
      (∀ B' : LinearMap.BilinForm ℂ V,
        (∀ (p q : ℕ) (α : Cohomology ℂ T p) (β : Cohomology ℂ T q),
          B' (DirectSum.of (fun k => Cohomology ℂ T k) p α)
            (DirectSum.of (fun k => Cohomology ℂ T k) q β) =
            pairHomogeneous p q α β) → B' = B) ∧
      (∀ (p q : ℕ) (α : Cohomology ℂ T p) (β : Cohomology ℂ T q),
        p + q ≠ 2 * N →
          B (DirectSum.of (fun k => Cohomology ℂ T k) p α)
            (DirectSum.of (fun k => Cohomology ℂ T k) q β) = 0) ∧
      (∀ (p q : ℕ) (α : Cohomology ℂ T p) (β : Cohomology ℂ T q),
        B (DirectSum.of (fun k => Cohomology ℂ T k) p α)
          (DirectSum.of (fun k => Cohomology ℂ T k) q β) =
        (-1 : ℂ) ^ (p * q) *
          B (DirectSum.of (fun k => Cohomology ℂ T k) q β)
            (DirectSum.of (fun k => Cohomology ℂ T k) p α)) ∧
      (∀ x : V, (∀ y : V, B x y = 0) → x = 0) ∧
      (∀ y : V, (∀ x : V, B x y = 0) → y = 0) ∧
      (∀ {ι : Type} [DecidableEq ι] [Finite ι]
          (b : Module.Basis ι ℂ V) (degree : ι → ℕ),
        (∀ i, ∃ x : Cohomology ℂ T (degree i),
          b i = DirectSum.of (fun k => Cohomology ℂ T k) (degree i) x) →
        ∃! bdual : Module.Basis ι ℂ V,
          (∀ i j, B (bdual i) (b j) = if j = i then (1 : ℂ) else 0) ∧
          (∀ i, ∃ x : Cohomology ℂ T (2 * N - degree i),
            bdual i = DirectSum.of (fun k => Cohomology ℂ T k)
              (2 * N - degree i) x) ∧
          (∀ i j, B (b j) (bdual i) =
            (-1 : ℂ) ^ degree i * (if j = i then (1 : ℂ) else 0))) ∧
      (N = 1 → Y = P1 →
        ∃ φ₀ : Cohomology ℂ T 0, ∃ φ₁ : Cohomology ℂ T 2,
          ∃ b : Module.Basis (Fin 2) ℂ V,
            b 0 = DirectSum.of (fun k => Cohomology ℂ T k) 0 φ₀ ∧
            b 1 = DirectSum.of (fun k => Cohomology ℂ T k) 2 φ₁ ∧
            (e 0).symm φ₀ = one ∧
            integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) 2 φ₁) = 1 ∧
            B (DirectSum.of (fun k => Cohomology ℂ T k) 0 φ₀)
              (DirectSum.of (fun k => Cohomology ℂ T k) 0 φ₀) = 0 ∧
            B (DirectSum.of (fun k => Cohomology ℂ T k) 2 φ₁)
              (DirectSum.of (fun k => Cohomology ℂ T k) 2 φ₁) = 0 ∧
            B (DirectSum.of (fun k => Cohomology ℂ T k) 0 φ₀)
              (DirectSum.of (fun k => Cohomology ℂ T k) 2 φ₁) = 1 ∧
            B (DirectSum.of (fun k => Cohomology ℂ T k) 2 φ₁)
              (DirectSum.of (fun k => Cohomology ℂ T k) 0 φ₀) = 1 ∧
            ∃ bdual : Module.Basis (Fin 2) ℂ V,
              bdual 0 = DirectSum.of (fun k => Cohomology ℂ T k) 2 φ₁ ∧
              bdual 1 = DirectSum.of (fun k => Cohomology ℂ T k) 0 φ₀) := by
  classical
  intro X T P1 e cup one V pairHomogeneous
  obtain ⟨-, hfin, hvanS, -, hnd⟩ := topological_duality N Y
  let H : ℕ → Type := fun k => Cohomology ℂ T k
  let cupL : ∀ p q : ℕ,
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p).obj
          (Opposite.op T) →ₗ[ℂ]
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).obj
          (Opposite.op T) →ₗ[ℂ]
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)).obj
          (Opposite.op T) := fun p q =>
    T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
      (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
      (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
      (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
  let pair : ∀ p q : ℕ, H p →ₗ[ℂ] H q →ₗ[ℂ] ℂ := fun p q =>
    ((cupL p q).compl₁₂ (e p).symm.toLinearMap (e q).symm.toLinearMap).compr₂
      ((integration N Y).comp
        ((DirectSum.lof ℂ ℕ (fun k => Cohomology ℂ T k) (p + q)).comp (e (p + q)).toLinearMap))
  have hpair : ∀ p q (α : H p) (β : H q), pair p q α β = pairHomogeneous p q α β :=
    fun _ _ _ _ => rfl
  let cZ0 : Homology ℤ T (2 * N) :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
  let cC0 : Homology ℂ T (2 * N) :=
    integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) (2 * N) cZ0
  have hint : ∀ v : V, integration N Y v =
      cohomologyEquivDualHomology ℂ T (2 * N) (v (2 * N)) cC0 := fun _ => rfl
  have hint_ne : ∀ (n : ℕ) (z : Cohomology ℂ T n), n ≠ 2 * N →
      integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) n z) = 0 := by
    intro n z hn
    rw [hint, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)]
    simp
  have hint_eq : ∀ (n : ℕ) (hn : n = 2 * N) (z : Cohomology ℂ T n),
      integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) n z) =
        cohomologyEquivDualHomology ℂ T n z (hn.symm ▸ cC0) := by
    intro n hn z
    subst hn
    rw [hint]
    simp
  obtain ⟨B, hB, hBuniq⟩ := graded_form_extension H pair
  have hBval : ∀ (p q : ℕ) (α : Cohomology ℂ T p) (β : Cohomology ℂ T q),
      B (DirectSum.of (fun k => Cohomology ℂ T k) p α)
        (DirectSum.of (fun k => Cohomology ℂ T k) q β) = pairHomogeneous p q α β :=
    fun p q α β => (hB p q α β).trans (hpair p q α β)
  have hdeg : ∀ (p q : ℕ) (α : Cohomology ℂ T p) (β : Cohomology ℂ T q), p + q ≠ 2 * N →
      B (DirectSum.of (fun k => Cohomology ℂ T k) p α)
        (DirectSum.of (fun k => Cohomology ℂ T k) q β) = 0 :=
    fun p q α β h => (hBval p q α β).trans (hint_ne _ _ h)
  have hsymm : ∀ (p q : ℕ) (α : Cohomology ℂ T p) (β : Cohomology ℂ T q),
      B (DirectSum.of (fun k => Cohomology ℂ T k) p α)
        (DirectSum.of (fun k => Cohomology ℂ T k) q β) =
      (-1 : ℂ) ^ (p * q) *
        B (DirectSum.of (fun k => Cohomology ℂ T k) q β)
          (DirectSum.of (fun k => Cohomology ℂ T k) p α) := by
    intro p q α β
    rw [hBval, hBval]
    exact singular_cup_transport_sign T (fun k => Cohomology ℂ T k) e (integration N Y) p q _ _
  have hvan : ∀ k, 2 * N < k → Subsingleton (Cohomology ℂ T k) := fun k hk => by
    have := hvanS k hk
    exact (e k).symm.injective.subsingleton
  have hnd' : ∀ p q : ℕ, p + q = 2 * N →
      (∀ a : Cohomology ℂ T p, a ≠ 0 → ∃ b : Cohomology ℂ T q,
        B (DirectSum.of (fun k => Cohomology ℂ T k) p a)
          (DirectSum.of (fun k => Cohomology ℂ T k) q b) ≠ 0) ∧
      (∀ b : Cohomology ℂ T q, b ≠ 0 → ∃ a : Cohomology ℂ T p,
        B (DirectSum.of (fun k => Cohomology ℂ T k) p a)
          (DirectSum.of (fun k => Cohomology ℂ T k) q b) ≠ 0) := by
    intro p q hpq
    constructor
    · intro a ha
      obtain ⟨hT2, hCompact, hRealCharts, o, cY, hcY, hZ, hL, -⟩ := hnd p q hpq
      have hcY0 : cY = cZ0 := (integral_complex_fundamental_class N Y).unique hcY
        (Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class N Y)))
      rw [hcY0] at hZ
      obtain ⟨β, hβ⟩ := hL ((e p).symm a) (by simpa using ha)
      refine ⟨e q β, ?_⟩
      rw [hBval]
      change integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) (p + q)
        (e (p + q) (cup ((e p).symm a) ((e q).symm (e q β))))) ≠ 0
      rw [LinearEquiv.symm_apply_apply, hint_eq _ hpq]
      rw [hZ] at hβ
      exact hβ
    · intro b hb
      obtain ⟨hT2, hCompact, hRealCharts, o, cY, hcY, hZ, -, hR⟩ := hnd p q hpq
      have hcY0 : cY = cZ0 := (integral_complex_fundamental_class N Y).unique hcY
        (Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class N Y)))
      rw [hcY0] at hZ
      obtain ⟨α, hα⟩ := hR ((e q).symm b) (by simpa using hb)
      refine ⟨e p α, ?_⟩
      rw [hBval]
      change integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) (p + q)
        (e (p + q) (cup ((e p).symm (e p α)) ((e q).symm b)))) ≠ 0
      rw [LinearEquiv.symm_apply_apply, hint_eq _ hpq]
      rw [hZ] at hα
      exact hα
  have hsep : (∀ x : V, (∀ y : V, B x y = 0) → x = 0) ∧
      (∀ y : V, (∀ x : V, B x y = 0) → y = 0) :=
    graded_form_separating H (2 * N) B hdeg hvan (fun p q h => (hnd' p q h).1)
      (fun p q h => (hnd' p q h).2)
  refine ⟨B, hBval, fun B' hB' => hBuniq B' fun p q x y => (hB' p q x y).trans (hpair p q x y).symm,
    hdeg, hsymm, hsep.1, hsep.2, ?_, ?_⟩
  · intro ι _ _ b degree hb
    exact graded_dual_basis H N B hdeg hsymm hsep.1 hsep.2 hvan b degree hb
  · intro hN hY
    have hfinC : ∀ m, FiniteDimensional ℂ (Cohomology ℂ T m) := fun m => by
      have := hfin m
      exact (e m).finiteDimensional
    have hP1 : ∀ Y' : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)), Y' = P1 →
        Nonempty (AlgebraicGeometry.ComplexPoint Y') ∧
        ∀ m : ℕ, Module.rank ℂ
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m).obj
            (Opposite.op (TopCat.of (AlgebraicGeometry.ComplexPoint Y')))) =
          if Even m ∧ m ≤ 2 then 1 else 0 := by
      rintro _ rfl
      exact projective_line_cohomology_rank
    obtain ⟨⟨x₀⟩, hrankS⟩ := hP1 Y hY
    have hrank : ∀ m, Module.finrank ℂ (Cohomology ℂ T m) =
        if Even m ∧ m ≤ 2 then 1 else 0 := by
      intro m
      have hRankC : Module.rank ℂ (Cohomology ℂ T m) =
          if Even m ∧ m ≤ 2 then (1 : Cardinal) else (0 : Cardinal) := by
        have h1 : Module.rank ℂ
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m).obj
              (Opposite.op T)) = Module.rank ℂ (Cohomology ℂ T m) :=
          (e m).rank_eq
        have h2 : Module.rank ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m).obj
          (Opposite.op T)) = if Even m ∧ m ≤ 2 then (1 : Cardinal) else (0 : Cardinal) :=
          hrankS m
        rw [h1] at h2
        exact h2
      have hFin : Module.Finite ℂ (Cohomology ℂ T m) := hfinC m
      have hEq : (Module.finrank ℂ (Cohomology ℂ T m) : Cardinal) =
          Module.rank ℂ (Cohomology ℂ T m) :=
        Module.finrank_eq_rank ℂ _
      rw [hRankC] at hEq
      by_cases hcond : Even m ∧ m ≤ 2
      · have h1 : (Module.finrank ℂ (Cohomology ℂ T m) : Cardinal) = 1 := by
          rw [if_pos hcond] at hEq
          exact hEq
        have h2 : Module.finrank ℂ (Cohomology ℂ T m) = 1 := by
          have hR : Module.rank ℂ (Cohomology ℂ T m) = ((1 : ℕ) : Cardinal) := by
            rw [hRankC, if_pos hcond]
            simp
          exact Module.finrank_eq_of_rank_eq hR
        rw [if_pos hcond]
        exact h2
      · have h1 : (Module.finrank ℂ (Cohomology ℂ T m) : Cardinal) = 0 := by
          rw [if_neg hcond] at hEq
          exact hEq
        have h2 : Module.finrank ℂ (Cohomology ℂ T m) = 0 := by
          have hR : Module.rank ℂ (Cohomology ℂ T m) = ((0 : ℕ) : Cardinal) := by
            rw [hRankC, if_neg hcond]
            simp
          exact Module.finrank_eq_of_rank_eq hR
        rw [if_neg hcond]
        exact h2
    have hone : one ≠ 0 := by
      intro h
      have h1 := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne
        (k := ℂ) (X := T) x₀
      have h2 : T.singularCohomologyZeroOne (k := ℂ) = 0 :=
        (T.singularCohomologyZeroOne_def (k := ℂ)).trans h
      rw [h2, map_zero] at h1
      exact zero_ne_one h1
    have hφ₀ : e 0 one ≠ 0 := fun h => hone ((e 0).injective (h.trans (e 0).map_zero.symm))
    have hunit : ∀ y : Cohomology ℂ T 2,
        B (DirectSum.of (fun k => Cohomology ℂ T k) 0 (e 0 one))
          (DirectSum.of (fun k => Cohomology ℂ T k) 2 y) =
        integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) 2 y) := by
      intro y
      rw [hBval]
      have h := singular_cup_transport_unit T (fun k => Cohomology ℂ T k) e (integration N Y) 2
        ((e 2).symm y)
      rw [LinearEquiv.apply_symm_apply, T.singularCohomologyZeroOne_def] at h
      change integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) (0 + 2) (e (0 + 2)
        (cup ((e 0).symm (e 0 one)) ((e 2).symm y)))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact h
    obtain ⟨φ₁, b, hb0, hb1, hI, h00, h11, h01, h10, bdual, hd0, hd1⟩ :=
      graded_pairing_line_basis H B (integration N Y)
        (fun p q x y h => hdeg p q x y (by omega)) hsymm (e 0 one) hφ₀
        ((hnd' 0 2 (by omega)).1 _ hφ₀) hunit hfinC hrank
    exact ⟨e 0 one, φ₁, b, hb0, hb1, (e 0).symm_apply_apply one, hI, h00, h11, h01, h10,
      bdual, hd0, hd1⟩

end HodgeAtoms
