module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span
import TauCeti.Analysis.Complex.CoordinateRealification
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow
open Topology TopologicalSpace MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct Classical ChartedSpace

namespace HodgeAtoms.Stack

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

/-- On a smooth projective complex variety, pairing the cup of an arbitrary complex degree-two
class with the complexified `d`-fold first Chern class of an invertible sheaf is the pairing of
the degree-two class with the cycle class of the `d`-fold Chern cap. -/
theorem smooth_complex_cup_chernCapPow
    (R : Over (Spec (.of ℂ))) (m : ℕ)
    [AlgebraicGeometry.IsIntegral R.left] [IsLocallyNoetherian R.left] [IsProjective R.hom]
    [Smooth R.hom] [SmoothOfRelativeDimension m R.hom]
    [LocallyOfFiniteType (R.left ↘ Spec (.of ℂ))]
    [T2Space (ComplexPoint R)] [SecondCountableTopology (ComplexPoint R)]
    (hSep : R.left.IsSeparated)
    (L : InvertibleSheaf R.left) (d : ℕ)
    (γ : ChowGroup R.left (((1 + d : ℕ)) : ℤ))
    (D : (TopCat.of (ComplexPoint R)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2) :
    let T := TopCat.of (ComplexPoint R)
    let hQ : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      show T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
        rationalAlgebraicLineBundleFirstChernClass R hSep L
    let hC := rationalToComplexCohomology T 2 hQ
    let A : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d) :=
      (singularCohomologyCupPower T hC).1 d
    let hdeg : 2 + 2 * d = 2 * (1 + d) := by omega
    letI : SheafOfModules.isInvertible R.left L.obj := L.property
    mixedKroneckerPairing ℂ T (2 * (1 + d))
        (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 (2 * d) (2 * (1 + d)) hdeg D A)
        (projectiveCycleClass R (((1 + d : ℕ)) : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] γ)) =
      mixedKroneckerPairing ℂ T 2 D
        (projectiveCycleClass R 1
          ((1 : ℚ) ⊗ₜ[ℤ]
            (HodgeAtoms.ChernOperators.chernCapPow ℂ L.obj d 1
              (Eq.mp (congrArg (ChowGroup R.left)
                (by push_cast; omega : (((1 + d : ℕ)) : ℤ) = (1 : ℤ) + (d : ℤ))) γ)))) := by
  intro T hQ hC A hdeg
  letI : SheafOfModules.isInvertible R.left L.obj := L.property
  let n : ℕ := 2 * (1 + d)
  let zR : Homology ℚ T n :=
    projectiveCycleClass R (((1 + d : ℕ)) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ)
  let γ' : ChowGroup R.left ((1 : ℤ) + (d : ℤ)) :=
    Eq.mp (congrArg (ChowGroup R.left)
      (by push_cast; omega : (((1 + d : ℕ)) : ℤ) = (1 : ℤ) + (d : ℤ))) γ
  let z1 : Homology ℚ T 2 :=
    projectiveCycleClass R 1
      ((1 : ℚ) ⊗ₜ[ℤ] (HodgeAtoms.ChernOperators.chernCapPow ℂ L.obj d 1 γ'))
  -- basic cast lemmas
  have cast_cup_C : ∀ {p q k : ℕ} (h : p + q = k)
      (x : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p)
      (y : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      cast (congrArg (fun t => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) t)) h)
        (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p q (p + q) rfl x y) =
        T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p q k h x y := by
    intro p q k h x y
    subst h
    rfl
  have cast_cup_Q : ∀ {p q k : ℕ} (h : p + q = k)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (y : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      cast (congrArg (fun t => ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) t)) h)
        (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          p q (p + q) rfl x y) =
        T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          p q k h x y := by
    intro p q k h x y
    subst h
    rfl
  have ratComplex_cast : ∀ {a b : ℕ} (h : a = b)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) a),
      rationalToComplexCohomology T b
          (cast (congrArg (fun t => ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) t)) h) x) =
        cast (congrArg (fun t => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) t)) h)
          (rationalToComplexCohomology T a x) := by
    intro a b h x
    subst h
    rfl
  have hcup_j : ∀ {p q k : ℕ} (h : p + q = k)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (y : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p q k h (rationalToComplexCohomology T p x)
            (rationalToComplexCohomology T q y) =
        rationalToComplexCohomology T k
          (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            p q k h x y) := by
    intro p q k h x y
    have hcup0 := (HodgeAtoms.rationalToComplex_pullback_cup_unit (𝟙 T)).2.1 p q x y
    have hcup0' : T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        p q (p + q) rfl (rationalToComplexCohomology T p x)
          (rationalToComplexCohomology T q y) =
        rationalToComplexCohomology T (p + q)
          (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            p q (p + q) rfl x y) := by
      have h := hcup0.symm
      rw [← HodgeAtoms.rationalToComplexCohomology_apply T p x,
        ← HodgeAtoms.rationalToComplexCohomology_apply T q y,
        ← HodgeAtoms.rationalToComplexCohomology_apply T (p + q)
          (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            p q (p + q) rfl x y)] at h
      exact h
    rw [← cast_cup_C h]
    rw [hcup0']
    rw [← ratComplex_cast h]
    rw [cast_cup_Q h]
  -- linear functionals in D
  let evalAt : ∀ (t : ℕ) (z : Homology ℚ T t),
      (Homology ℚ T t →ₗ[ℚ] ℂ) →ₗ[ℂ] ℂ := fun t z => LinearMap.applyₗ' ℂ z
  let cupA : (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) →ₗ[ℂ]
      (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) :=
    { toFun := fun X =>
        T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 (2 * d) n hdeg X A
      map_add' := by
        intro x y
        simp only [LinearMap.map_add]
        rfl
      map_smul' := by
        intro c x
        simp only [LinearMap.map_smul]
        rfl }
  let F : (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) →ₗ[ℂ] ℂ :=
    (evalAt n zR).comp ((mixedKroneckerPairing ℂ T n).comp cupA)
  let G : (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) →ₗ[ℂ] ℂ :=
    (evalAt 2 z1).comp (mixedKroneckerPairing ℂ T 2)
  -- span of rational cohomology in degree 2
  have hspan : Submodule.span ℂ
      (Set.range (rationalToComplexCohomology T 2)) = ⊤ := by
    haveI : CompactSpace (ComplexPoint R) := by infer_instance
    letI hCmap : ChartedSpace (Fin (m + m) → ℝ) (Fin m → ℂ) :=
      (TauCeti.realCoords m).toHomeomorph.symm.chartedSpace
    letI hCR : ChartedSpace (Fin (m + m) → ℝ) (ComplexPoint R) :=
      ChartedSpace.comp (Fin (m + m) → ℝ) (Fin m → ℂ) (ComplexPoint R)
    exact HodgeAtoms.compactManifold_rationalToComplex_span_eq_top (m + m) (ComplexPoint R) 2
  have hFGeq : F = G := by
    apply LinearMap.ext_on_range hspan
    intro x
    -- rational equality for one rational class x
    let A_Q : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * d) :=
      (singularCohomologyCupPower T hQ).1 d
    have hA : rationalToComplexCohomology T (2 * d) A_Q = A := by
      dsimp only [A, hC, A_Q]
      rw [HodgeAtoms.rationalToComplexCohomology_apply T (2 * d),
        HodgeAtoms.rationalToComplexCohomology_apply T 2]
      exact HodgeAtoms.coefficient_cup_power T hQ d
    -- graded commutativity: swap D and A
    have hμ : (β_ (𝟙_ (ModuleCat ℂ)) (𝟙_ (ModuleCat ℂ))).hom ≫
        (λ_ (𝟙_ (ModuleCat ℂ))).hom = (λ_ (𝟙_ (ModuleCat ℂ))).hom := by
      rw [braiding_tensorUnit_left, ← unitors_inv_equal, Iso.hom_inv_id, Category.id_comp]
    have hcomm : T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        2 (2 * d) n hdeg (rationalToComplexCohomology T 2 x)
          (rationalToComplexCohomology T (2 * d) A_Q) =
        T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * d) 2 n (by omega)
          (rationalToComplexCohomology T (2 * d) A_Q)
          (rationalToComplexCohomology T 2 x) := by
      have hg := TopCat.singularCup_gradedComm_tensorUnit T ℂ hμ
        (p := 2 * d) (q := 2) (n := n) (by omega)
        (rationalToComplexCohomology T (2 * d) A_Q)
        (rationalToComplexCohomology T 2 x)
      have hsign : ((-1 : ℤ) ^ ((2 * d) * 2)) = 1 := by
        rw [show (2 * d) * 2 = 2 * (d * 2) by ring, pow_mul, neg_one_sq, one_pow]
      rw [hsign, one_zsmul] at hg
      exact hg
    -- complex pairing of the complexified rational cup
    have hL : mixedKroneckerPairing ℂ T n
        (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 (2 * d) n hdeg (rationalToComplexCohomology T 2 x)
            (rationalToComplexCohomology T (2 * d) A_Q)) zR =
        mixedKroneckerPairing ℂ T n
          (rationalToComplexCohomology T n
            (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
              (2 * d) 2 n (by omega) A_Q x)) zR := by
      rw [hcomm]
      exact (hcup_j (by omega : (2 * d) + 2 = n) A_Q x).symm ▸ rfl
    have hQC := HodgeAtoms.ChernPairing.changeQC_mixedKronecker T n
      (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
        (2 * d) 2 n (by omega) A_Q x) zR
    have hK := HodgeAtoms.ChernPairing.kronecker_cup_chernCapPow R m hSep L
      (k := 1) (d := d) (β := x) (γ := γ)
    -- now compare with G
    simp only [F, G, LinearMap.comp_apply, evalAt, cupA, zR, z1, n]
    -- replace hC/A rationalization in F
    change mixedKroneckerPairing ℂ T n
        (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 (2 * d) n hdeg
            (rationalToComplexCohomology T 2 x) A) zR = _
    rw [← hA]
    -- LHS is hL
    rw [hL]
    -- use changeQC and kronecker equality
    rw [hQC]
    have hK2 : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n
        (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          (2 * d) 2 n (by omega) A_Q x)).hom zR =
        (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 x).hom z1 := by
      exact hK
    rw [hK2]
    -- RHS via changeQC
    rw [← HodgeAtoms.ChernPairing.changeQC_mixedKronecker T 2 x z1]
    rfl
  -- apply equality of linear maps to D
  have hD := LinearMap.congr_fun hFGeq D
  exact hD

end HodgeAtoms.Stack
