module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.integral_to_complex
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

public section

open CategoryTheory MonoidalCategory

/-- For every space `T`, on Tau Ceti singular cohomology (`TopCat.singularCohomology` with chains
and values in `ℤ`, `ℚ`, `ℂ`, i.e. `ModuleCat.of K K`), the integral-to-complex coefficient map
`ι_k` (change of coefficients along `ℤ → ℂ`, `singularCoefficientChange`) factors as `j_k ∘ ρ_k`,
where `ρ_k` is the integral-to-rational map `integralCoefficientMap` and `j_k` the
rational-to-complex change of coefficients along `ℚ → ℂ`; and `j` is a graded ring homomorphism
for the Tau Ceti cup products `TopCat.singularCup` (it preserves the unit, the class of the
constant cocycle `1`, cup products in every pair of degrees, and the cup square in degree `2`).
The coefficient changes are read through `singularCochainULiftIso`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup"]
theorem complexCoefficientCupMultiplicative (T : TopCat.{0}) :
    let BZ := ModuleCat.of ℤ ℤ
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let RZ := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
    let ρ : ∀ n : ℕ, T.singularCohomology BZ ℤ BZ n ⟶
        (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).obj (T.singularCohomology BQ ℚ BQ n) :=
      HodgeAtoms.integralCoefficientMap T
    let j : ∀ n : ℕ, T.singularCohomology BQ ℚ BQ n ⟶ RQ.obj (T.singularCohomology BC ℂ BC n) :=
      fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℚ T).1).inv ≫
          (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
            RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
              n).mapIso (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
    let ι : ∀ n : ℕ, T.singularCohomology BZ ℤ BZ n ⟶ RZ.obj (T.singularCohomology BC ℂ BC n) :=
      fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv ≫
          (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n ≫
            RZ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
              n).mapIso (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
    let cupQ : ∀ (p q : ℕ), T.singularCohomology BQ ℚ BQ p → T.singularCohomology BQ ℚ BQ q →
        T.singularCohomology BQ ℚ BQ (p + q) :=
      fun p q x y => T.singularCup ℚ (R := BQ) (S := BQ) (T := BQ) (M := BQ) (N := BQ) (P := BQ)
        (λ_ _).inv (λ_ _).hom p q (p + q) rfl x y
    let cupC : ∀ (p q : ℕ), T.singularCohomology BC ℂ BC p → T.singularCohomology BC ℂ BC q →
        T.singularCohomology BC ℂ BC (p + q) :=
      fun p q x y => T.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
        (λ_ _).inv (λ_ _).hom p q (p + q) rfl x y
    let oneQ : T.singularCohomology BQ ℚ BQ 0 :=
      (T.singularCochainComplex BQ ℚ BQ).homologyπ 0 (T.constSingularCocycle ℚ (𝟙 BQ))
    let oneC : T.singularCohomology BC ℂ BC 0 :=
      (T.singularCochainComplex BC ℂ BC).homologyπ 0 (T.constSingularCocycle ℂ (𝟙 BC))
    (∀ (n : ℕ) (z : T.singularCohomology BZ ℤ BZ n),
      ((j n).hom ((ρ n).hom z) : T.singularCohomology BC ℂ BC n) = (ι n).hom z) ∧
    ((j 0).hom oneQ : T.singularCohomology BC ℂ BC 0) = oneC ∧
    (∀ (p q : ℕ) (x : T.singularCohomology BQ ℚ BQ p) (y : T.singularCohomology BQ ℚ BQ q),
      ((j (p + q)).hom (cupQ p q x y) : T.singularCohomology BC ℂ BC (p + q)) =
        cupC p q ((j p).hom x) ((j q).hom y)) ∧
    (∀ x : T.singularCohomology BQ ℚ BQ 2,
      ((j 4).hom (cupQ 2 2 x x) : T.singularCohomology BC ℂ BC 4) =
        cupC 2 2 ((j 2).hom x) ((j 2).hom x)) ∧
    (∀ x : T.singularCohomology BQ ℚ BQ 2,
      ((j 4).hom (cupQ 2 2 (cupQ 0 2 oneQ x) x) : T.singularCohomology BC ℂ BC 4) =
        cupC 2 2 (cupC 0 2 oneC ((j 2).hom x)) ((j 2).hom x)) := by
  intro BZ BQ BC RQ RZ ρ j ι cupQ cupC oneQ oneC
  obtain ⟨-, hcup, hone⟩ := HodgeAtoms.rationalToComplex_pullback_cup_unit (𝟙 T)
  refine ⟨?_, hone, fun p q x y => hcup p q x y, fun x => hcup 2 2 x x, fun x => ?_⟩
  · intro n z
    let R := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let HZ := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
      (HodgeAtoms.singularCochainULiftIso ℤ T).1
    let HQ := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
      (HodgeAtoms.singularCochainULiftIso ℚ T).1
    let cQ := HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℚ) T
    -- `ρ` is the `ULift`-convention change of coefficients, read through the comparison
    have hρ : ρ n = HZ.inv ≫ cQ.1.2 n ≫ R.map HQ.hom := by
      have nat := CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).map
          (HodgeAtoms.singularCochainULiftIso ℚ T).1.hom) R
      change HomologicalComplex.homologyMap _ n ≫ _ = _
      rw [cQ.2.2 n]
      simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
      exact congrArg (fun g => HomologicalComplex.homologyMap
        (HodgeAtoms.singularCochainULiftIso ℤ T).1.inv n ≫
          HomologicalComplex.homologyMap cQ.1.1 n ≫ g) nat
    have hρz : (ρ n).hom z = HQ.hom.hom (cQ.1.2 n |>.hom (HZ.inv.hom z)) :=
      congrArg (fun g => g.hom z) hρ
    have hinv : ∀ w, HQ.inv.hom (HQ.hom.hom w) = w := fun w =>
      congrArg (fun g => g.hom w) HQ.hom_inv_id
    have key := HodgeAtoms.rationalToComplex_comp_integralToRational T n (HZ.inv.hom z)
    let HC := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ T).1
    let cJ := (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n
    have hw : HQ.inv.hom ((ρ n).hom z) = (cQ.1.2 n).hom (HZ.inv.hom z) :=
      (congrArg HQ.inv.hom hρz).trans (hinv _)
    change (RQ.map HC.hom).hom (cJ.hom (HQ.inv.hom ((ρ n).hom z))) = _
    exact (congrArg (fun w => (RQ.map HC.hom).hom (cJ.hom w)) hw).trans
      (congrArg (RQ.map HC.hom).hom key)
  · have h1 := hcup 2 2 (cupQ 0 2 oneQ x) x
    have h2 := hcup 0 2 oneQ x
    exact h1.trans (congrArg (fun w => cupC 2 2 w ((j 2).hom x))
      (h2.trans (congrArg (fun w => cupC 0 2 w ((j 2).hom x)) hone)))
