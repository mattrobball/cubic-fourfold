module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution_public.novikovBulkSubstitution_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.reading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

section

variable (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt : ∀ c, 0 ≤ wt c)
    (κ : effectiveNumericalCurveClasses Y.over.hom →+ C) (hκ : Function.Injective κ)
    (hfinite : ∀ B : ℝ, {m | wt (κ m) ≤ B}.Finite)
    (hdeg : ∀ m, degC (κ m) = novikov_ring.actualNovikovGrading Y.over
      (TopologicalSpace.dim Y.over.left) m)
    (T : AlgCat ℂ)

local notation "MY" => effectiveNumericalCurveClasses Y.over.hom

local notation "PolyTgt" => coneBulkGradedCompletion ℂ (Polynomial ℂ)
  (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2))
  (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
  (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
  (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
  C degC wt hwt d

attribute [local irreducible] zBulkSeriesRing in
set_option cleanup.letToHave false in
/-- The completed Novikov bulk substitution reads a Novikov series coefficientwise: one
coefficient of the image of a series is the sum of the original coefficients over all curve
classes with the given image. -/
theorem novikovBulkSubstitution_central_coefficient
    (hT : (PolyTgt).algebra = T)
    (f : novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA)
    (y : degreewiseBulkCoordinateCompletion (PolyTgt).quotData)
    (hy : HEq ((novikovBulkSubstitution_exists Y A hA L φ e hφ hunit d j hj hdegree C degC wt
      hwt κ hκ hfinite hdeg T hT).exists.choose
        ((actualNovikovToBulk Y A hA L φ e hφ hunit).hom f)) y)
    (c : C) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (z : ℕ) :
    (Function.support fun δ : MY =>
        if κ δ = c ∧ mb = (0, ∅) ∧ z = 0 then f.1.coeff δ else 0).Finite ∧
      (coneBulkCoefficient (PolyTgt) c mb y).coeff z =
        ∑ᶠ δ : MY, if κ δ = c ∧ mb = (0, ∅) ∧ z = 0 then f.1.coeff δ else 0 := by
  have hspec := (novikovBulkSubstitution_exists Y A hA L φ e hφ hunit d j hj hdegree C degC wt
    hwt κ hκ hfinite hdeg T hT).exists.choose_spec
  let n := TopologicalSpace.dim Y.over.left
  let g := novikov_ring.actualNovikovGrading Y.over n
  let R := novikovRing ℂ Y.over n A hA
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) :=
    actualNovikovSeries_exists Y A hA L φ e hφ hunit
  let : GradedAlgebra pieces := series.choose
  let src := zBulkSeriesRing (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2
  let signedCoeff := zBulkSeriesCoefficient (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2
  let Eτ := {i : Fin (L + 1) // Even (e i)}
  let Oτ := {i : Fin (L + 1) // Odd (e i)}
  let Eb := {a : {n : ℕ // 0 < n} // Even (d a)}
  let Ob := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let je : Eτ ↪ Eb :=
    ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
      Subtype.ext (hj (congrArg Subtype.val h))⟩
  let jo : Oτ ↪ Ob :=
    ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
      Subtype.ext (hj (congrArg Subtype.val h))⟩
  let addZ : Eτ ↪ WithBot (Fin (L + 1)) :=
    ⟨fun i => i.1, fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
  let Index := (ℕ × MY) × ((Eτ →₀ ℕ) × Finset Oτ)
  let exponent (i : Index) : WithBot (Fin (L + 1)) →₀ ℕ :=
    Finsupp.single ⊥ i.1.1 + i.2.1.embDomain addZ +
      ∑ o ∈ i.2.2, Finsupp.single (↑o.1 : WithBot (Fin (L + 1))) 1
  let coeff (i : Index) (x : actualZBulkSeriesRing Y A hA L φ e hφ hunit) : ℂ :=
    let w := 2 * (i.1.1 : ℤ) + g i.1.2 +
      (CountableSuperPolynomialAlgebra.monomialBidegree e i.2).1
    if h : ∀ o : WithBot (Fin (L + 1)), Option.elim o 0 τParity = 1 →
        exponent i o ≤ 1 then
      let a : R := signedCoeff w (exponent i) h x
      a.1.coeff i.1.2
    else 0
  let basis := ((Polynomial.basisMonomials ℂ).tensorProduct
      (AddMonoidAlgebra.basis C ℂ)).tensorProduct
    ((MvPolynomial.basisMonomials Eb ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := Ob)).ExteriorAlgebra)
  let σ (i : Index) : Equiv.Perm (Fin i.2.2.card) :=
    (i.2.2.orderIsoOfFin rfl).toEquiv.trans
      ((i.2.2.equivMap jo).trans
        ((i.2.2.map jo).orderIsoOfFin (Finset.card_map (f := jo))).toEquiv.symm)
  let monomial (i : Index) := (σ i).sign •
    basis ((i.1.1, κ i.1.2), (i.2.1.embDomain je, i.2.2.map jo))
  let x : actualZBulkSeriesRing Y A hA L φ e hφ hunit :=
    (actualNovikovToBulk Y A hA L φ e hφ hunit).hom f
  have hx : x = src.1.2.1.1 f := by
    exact actualNovikovToBulk_hom_central Y A hA L φ e hφ hunit f series
  have hg : ∀ (w : ℤ) (z : R), z ∈ pieces w → ∀ c : MY, g c ≠ w → z.1.coeff c = 0 := by
    intro w z hz c hc
    by_contra h
    exact hc (TauCeti.NovikovSeries.mem_gradeBy_iff.mp hz
      (TauCeti.NovikovSeries.mem_support.mpr h))
  have hcoeff (i : Index) :
      coeff i x = if i.1.1 = 0 ∧ i.2 = (0, ∅) then f.1.coeff i.1.2 else 0 := by
    rw [hx]
    refine zBulkSeries_central_coeff R pieces g hg e series.choose_spec.1 series.choose_spec.2
      i _ (fun h1 h2 => ?_) _ (zBulkSignedExponent_def e i).symm f
    rw [h1, h2, CountableSuperPolynomialAlgebra.monomialBidegree_def]
    simp
  have hl : ∀ (w : ℤ) (N : ℕ), ∃ s : Finset Index, ∀ t : Finset Index, s ⊆ t →
      ((PolyTgt).quotData.quotientTower w).limπ N
          (degreewiseCompletionComponent (PolyTgt).quotData y w) =
        ((PolyTgt).quotData.quotientTower w).limπ N
          (degreewiseCompletionComponent (PolyTgt).quotData
            (degreewiseCompletionCanonicalMap (PolyTgt).quotData
              (∑ i ∈ t, coeff i x • monomial i)) w) := by
    intro w N
    refine (hspec x w N).imp fun s hs t ht => ?_
    refine Eq.trans (congrArg (fun z => ((PolyTgt).quotData.quotientTower w).limπ N
      (degreewiseCompletionComponent (PolyTgt).quotData z w)) ?_) (hs t ht)
    exact eq_of_heq (hy.symm.trans (eqRec_heq _ _).symm)
  let e0 : MY → Index := fun δ => ((0, δ), (0, ∅))
  have he0 : Function.Injective e0 := fun a b h => congrArg (fun i => i.1.2) h
  have hread := coneBulkCoefficient_eq_finsum_of_eventual (PolyTgt) y
    (fun i => coeff i x) monomial hl e0 he0
    (fun i hi => by
      show coeff i x = 0
      rw [hcoeff i]
      refine ite_eq_right fun h => hi ⟨i.1.2, ?_⟩
      exact Prod.ext (Prod.ext h.1.symm rfl) h.2.symm)
    (fun _ => (1 : Polynomial ℂ)) (fun δ => κ δ)
    (fun δ => by
      dsimp only [monomial, e0]
      have hs : Equiv.Perm.sign (σ ((0, δ), (0, ∅))) = 1 :=
        perm_sign_eq_one_of_card_eq_zero rfl _
      rw [hs]
      refine (MulAction.one_smul _).trans ?_
      dsimp only [basis]
      simp only [Module.Basis.tensorProduct_apply, Polynomial.coe_basisMonomials,
        AddMonoidAlgebra.basis_apply, Polynomial.monomial_zero_one, Finsupp.embDomain_zero,
        Finset.map_empty]
      rfl)
    (fun _ => 0)
    (fun _ => SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
    c mb (Polynomial.lcoeff ℂ z) (degC c)
    (fun _ _ _ => zero_add _)
  have hsummand : (fun δ : MY => if κ δ = c ∧ mb = (0, ∅) then
        coeff (e0 δ) x * Polynomial.lcoeff ℂ z 1 else 0) =
      fun δ : MY => if κ δ = c ∧ mb = (0, ∅) ∧ z = 0 then f.1.coeff δ else 0 := by
    funext δ
    have h1 : coeff (e0 δ) x = f.1.coeff δ := by
      rw [hcoeff]
      exact ite_eq_left ⟨rfl, rfl⟩
    rw [h1, Polynomial.lcoeff_apply, Polynomial.coeff_one]
    by_cases hp : κ δ = c ∧ mb = (0, ∅)
    · by_cases hz : z = 0
      · rw [ite_eq_left hp, ite_eq_left hz, mul_one,
          ite_eq_left (show κ δ = c ∧ mb = (0, ∅) ∧ z = 0 from ⟨hp.1, hp.2, hz⟩)]
      · rw [ite_eq_left hp, ite_eq_right hz, mul_zero,
          ite_eq_right (fun h : κ δ = c ∧ mb = (0, ∅) ∧ z = 0 => hz h.2.2)]
    · rw [ite_eq_right hp,
        ite_eq_right (fun h : κ δ = c ∧ mb = (0, ∅) ∧ z = 0 => hp ⟨h.1, h.2.1⟩)]
  rw [hsummand] at hread
  rw [Polynomial.lcoeff_apply] at hread
  exact hread

end

end HodgeAtoms
