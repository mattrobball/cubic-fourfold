module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Analysis.Normed.Operator.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.complex_points_kahler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.hodge_vanish_above
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.line_bundle_type_11
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power_cup_compatibility
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form.api

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On the complex points of a smooth connected projective variety of dimension `N ≥ 2`, degree-two
complex cohomology is the sum of the de Rham type-`(1,1)` classes and the type-`(2,0)` plus
type-`(0,2)` classes. The two parts pair to zero in both orders for the Lefschetz form of the
rational first Chern class of an ample invertible sheaf, extended to complex coefficients. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.hodge_splitting"]
theorem liebermanHodgeSplitting
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (hN : 2 ≤ N) (A : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left) (hA : IsAmple X.left A) :
    let T := TopCat.of (ComplexPoint X)
    let C := T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let omega := (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X N A))
    let omegaComplex := rationalToComplexCohomology T 2 omega
    let B := liebermanLefschetzForm ℂ T N hN omegaComplex (rationalFundamentalClass N X)
    letI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint X) :=
      (underlyingRealTangent (Module.finrank ℂ (Fin N → ℂ)) rfl (ComplexPoint X)).2.1
    let V11 : Submodule ℂ C := (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 1 1
    let P : Submodule ℂ C := (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 2 0 ⊔
      (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 0 2
    V11 ⊔ P = ⊤ ∧ (∀ u ∈ V11, ∀ p ∈ P, B u p = 0) ∧ (∀ p ∈ P, ∀ u ∈ V11, B p u = 0) := by
  intro T C omega omegaComplex B V11 P
  haveI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint X) :=
    (underlyingRealTangent (Module.finrank ℂ (Fin N → ℂ)) rfl (ComplexPoint X)).2.1
  haveI : CompactSpace (ComplexPoint X) :=
    (analytic_manifold_orientation_fundamental_class N X).1.1
  haveI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
  have hY : «def.projective_variety» X.left X.hom := ⟨inferInstance, inferInstance⟩
  obtain ⟨σ, hσ⟩ := complexPoint_nonempty_kahlerMetric X N hN hY
  have hspan : V11 ⊔ P = ⊤ := by
    have hdecomp := kahlerCohomologyHodgeDecomposition σ hσ 2
    have htop := hdecomp.submodule_iSup_eq_top
    dsimp only at htop
    rw [eq_top_iff]
    refine htop.ge.trans ?_
    apply iSup_le
    intro i
    obtain ⟨⟨p, q⟩, hpmem⟩ := i
    have hpq : p + q = 2 := Finset.mem_antidiagonal.mp hpmem
    dsimp only
    rcases (show (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_sup_left
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_right.trans le_sup_right
  have homega11 : omegaComplex ∈ V11 := by
    have hcomp := (complexCoefficientCupMultiplicative T).1 2
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X N A))
    have heq : omegaComplex =
        ((integerToComplexCohomology T 2).hom
          ((cochainModelComparison ℤ T 2).hom
            (algebraicLineBundleFirstChernClass X N A)) : C) := by
      rw [integerToComplexCohomology_apply]
      show rationalToComplexCohomology T 2
          ((integralCoefficientMap T 2).hom
            ((cochainModelComparison ℤ T 2).hom
              (algebraicLineBundleFirstChernClass X N A))) = _
      refine (rationalToComplexCohomology_apply T 2 _).trans hcomp
    rw [heq]
    have heqAlg := algebraicLineBundleFirstChernClass_eq_integralFirstChernClass X N A
    dsimp only at heqAlg
    rw [heqAlg]
    exact lineBundle_chernClass_mem_hodge11 (ComplexPoint X) (generalAnalyticLineBundle X A)
      ((algebraicLineBundleCore_isHolomorphic X A).1 N)
  have hCup : ∀ (p q n : ℕ) (h : p + q = n)
      (u : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (v : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      rationalToComplexCohomology T n
        (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          p q n h u v) =
        T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p q n h (rationalToComplexCohomology T p u) (rationalToComplexCohomology T q v) := by
    rintro p q _ rfl u v
    exact singularCoefficientChange_cup T (algebraMap ℚ ℂ) p q u v
  have hpow : ∀ k : ℕ, rationalToComplexCohomology T (2 * k)
      ((singularCohomologyCupPower T omega).1 k) =
      (singularCohomologyCupPower T omegaComplex).1 k := by
    obtain ⟨-, honeC, -, -, -⟩ := complexCoefficientCupMultiplicative T
    intro k
    induction k with
    | zero =>
      rw [(singularCohomologyCupPower T omega).2.1,
        (singularCohomologyCupPower T omegaComplex).2.1]
      exact honeC
    | succ k ih =>
      rw [(singularCohomologyCupPower T omega).2.2.1 k,
        (singularCohomologyCupPower T omegaComplex).2.2.1 k]
      refine (hCup (2 * k) 2 (2 * (k + 1)) (by ring) _ _).trans ?_
      exact congrArg₂ (fun a b => T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * k) 2 (2 * (k + 1)) (by ring) a b) ih rfl
  have hpowCast : ∀ a : ℕ, (show 2 * a = a + a by omega) ▸
      (singularCohomologyCupPower T omegaComplex).1 a ∈
      (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 a a := by
    intro a
    rw [← hpow a]
    exact cupByHodgeClassPowerCupCompatibility X hY N omega homega11 a
  have cast_cup : ∀ {p q n p' q' n' : ℕ} (hp : p = p') (hq : q = q') (hn : n = n')
      (h : p + q = n) (h' : p' + q' = n')
      (x : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p)
      (y : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      (hn ▸ T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p q n h x y :
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n') =
        T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p' q' n' h' (hp ▸ x) (hq ▸ y) := by
    intro p q n p' q' n' hp hq hn h h' x y
    cases hp
    cases hq
    cases hn
    rfl
  have cast_eq_zero : ∀ {i j : ℕ} (e : i = j)
      (v : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i),
      e ▸ v = 0 → v = 0 := by
    intro i j e v hv
    cases e
    exact hv
  have total_zero : ∀ (r s : ℕ) (hrs : r + s = 4)
      (z : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s))
      (hz : z ∈ (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 r s)
      (hex : N < (N - 2) + r ∨ N < (N - 2) + s),
      T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * (N - 2)) (r + s) (2 * N) (by omega)
          ((singularCohomologyCupPower T omegaComplex).1 (N - 2)) z = 0 := by
    intro r s hrs z hz hex
    have hmem := cup_mem_deRhamHodge (ComplexPoint X) (N - 2) (N - 2) r s
      (((show 2 * (N - 2) = (N - 2) + (N - 2) by omega) ▸
        (singularCohomologyCupPower T omegaComplex).1 (N - 2) :
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          ((N - 2) + (N - 2))).obj (Opposite.op T))) (hpowCast (N - 2)) z hz
    have hbot : (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2
        ((N - 2) + r) ((N - 2) + s) = ⊥ :=
      hodgeVanishAbove (ComplexPoint X) N ((N - 2) + r) ((N - 2) + s)
        (Module.finrank_fin_fun (R := ℂ) (n := N)) hex
    rw [hbot] at hmem
    have hzero := (Submodule.mem_bot ℂ).mp hmem
    apply cast_eq_zero (e := show 2 * N = ((N - 2) + (N - 2)) + (r + s) by omega)
    exact (cast_cup (show 2 * (N - 2) = (N - 2) + (N - 2) by omega) rfl
      (show 2 * N = ((N - 2) + (N - 2)) + (r + s) by omega) (by omega) rfl
      ((singularCohomologyCupPower T omegaComplex).1 (N - 2)) z).trans
      (cast_eq_zero (Nat.add_add_add_comm (N - 2) (N - 2) r s) _ hzero)
  have hcup20 : ∀ x ∈ V11, ∀ y ∈ (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 2 0,
      T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
          (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 2 4 rfl x y) = 0 := by
    intro x hx y hy
    have hz := cup_mem_deRhamHodge (ComplexPoint X) 1 1 2 0 x hx y hy
    exact total_zero 3 1 rfl _ hz (Or.inl (by omega))
  have hcup02 : ∀ x ∈ V11, ∀ y ∈ (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 0 2,
      T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
          (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 2 4 rfl x y) = 0 := by
    intro x hx y hy
    have hz := cup_mem_deRhamHodge (ComplexPoint X) 1 1 0 2 x hx y hy
    exact total_zero 1 3 rfl _ hz (Or.inr (by omega))
  have hcup20' : ∀ y ∈ (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 2 0, ∀ x ∈ V11,
      T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
          (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 2 4 rfl y x) = 0 := by
    intro y hy x hx
    have hz := cup_mem_deRhamHodge (ComplexPoint X) 2 0 1 1 y hy x hx
    exact total_zero 3 1 rfl _ hz (Or.inl (by omega))
  have hcup02' : ∀ y ∈ (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 0 2, ∀ x ∈ V11,
      T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
          (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 2 4 rfl y x) = 0 := by
    intro y hy x hx
    have hz := cup_mem_deRhamHodge (ComplexPoint X) 0 2 1 1 y hy x hx
    exact total_zero 1 3 rfl _ hz (Or.inr (by omega))
  have hortho1 : ∀ u ∈ V11, ∀ p ∈ P, B u p = 0 := by
    intro u hu p hp
    have hp' : p ∈ (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 2 0 ⊔
        (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 0 2 := hp
    obtain ⟨a, ha, b, hb, rfl⟩ := (@Submodule.mem_sup ℂ _ _ _
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op T)).isModule) p _ _).mp hp'
    have h0 : T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
          (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 2 4 rfl u (a + b)) = 0 := by
      have e1 : T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 2 4 rfl u (a + b) =
          T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              2 2 4 rfl u a +
            T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              2 2 4 rfl u b := map_add _ _ _
      have e2 : T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            (2 * (N - 2)) 4 (2 * N) (by omega)
            ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
            (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                2 2 4 rfl u a +
              T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                2 2 4 rfl u b) =
          T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * (N - 2)) 4 (2 * N) (by omega)
              ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
              (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                2 2 4 rfl u a) +
            T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * (N - 2)) 4 (2 * N) (by omega)
              ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
              (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                2 2 4 rfl u b) := map_add _ _ _
      rw [e1, e2, hcup20 u hu a ha, hcup02 u hu b hb, add_zero]
    exact (liebermanLefschetzForm_apply ℂ T N hN omegaComplex
      (rationalFundamentalClass N X) u (a + b)).trans
      ((congrArg (fun z => mixedKroneckerPairing ℂ T (2 * N) z
        (rationalFundamentalClass N X)) h0).trans (by simp))
  have hortho2 : ∀ p ∈ P, ∀ u ∈ V11, B p u = 0 := by
    intro p hp u hu
    have hp' : p ∈ (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 2 0 ⊔
        (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 0 2 := hp
    obtain ⟨a, ha, b, hb, rfl⟩ := (@Submodule.mem_sup ℂ _ _ _
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op T)).isModule) p _ _).mp hp'
    have h0 : T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
          (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 2 4 rfl (a + b) u) = 0 := by
      have e1 : T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 2 4 rfl (a + b) u =
          T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              2 2 4 rfl a u +
            T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              2 2 4 rfl b u := by
        have step1 := map_add (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom 2 2 4 rfl) a b
        have step2 := LinearMap.congr_fun step1 u
        exact step2.trans (LinearMap.add_apply _ _ _)
      have e2 : T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            (2 * (N - 2)) 4 (2 * N) (by omega)
            ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
            (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                2 2 4 rfl a u +
              T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                2 2 4 rfl b u) =
          T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * (N - 2)) 4 (2 * N) (by omega)
              ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
              (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                2 2 4 rfl a u) +
            T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * (N - 2)) 4 (2 * N) (by omega)
              ((singularCohomologyCupPower T omegaComplex).1 (N - 2))
              (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                2 2 4 rfl b u) := map_add _ _ _
      rw [e1, e2, hcup20' a ha u hu, hcup02' b hb u hu, add_zero]
    exact (liebermanLefschetzForm_apply ℂ T N hN omegaComplex
      (rationalFundamentalClass N X) (a + b) u).trans
      ((congrArg (fun z => mixedKroneckerPairing ℂ T (2 * N) z
        (rationalFundamentalClass N X)) h0).trans (by simp))
  exact ⟨hspan, hortho1, hortho2⟩

end HodgeAtoms
