module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.finsum
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_form_apply
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_sum
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The zero master family has the zero Fourier images on `X`, on the blowup
and at the center points. -/
theorem masterFourierImages_zero_family
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M : Type) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let F := ComplexPoint W[X.over,I]
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    MasterFourierImages X I r hr codimension g M (fun _ _ => 0) (fun _ _ _ => 0)
      (fun _ _ _ => 0) (fun _ _ _ _ => 0) := by
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let coord : D → Λ := fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  let F := ComplexPoint W[X.over,I]
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Z := (masterCenterNormalData X I r hr codimension).1
  classical
  have hfixX0 : FixedDivisorFourierImage (ComplexPoint X.over) coord (0, ![-1, 0, 1])
      true 0 (masterNormalFactorX X.over)
      (fun (d : D) (m : M) => (masterBorelRestrictionHom X.over I g ((fun _ _ => 0) d m)).1)
      (fun _ _ _ => 0) := by
    rw [fixedDivisorFourierImage_def]
    refine ⟨fun c => ((masterNormalFactors_central_and_isUnit X.over I r hr
      codimension g c).1.choose_spec).unit, fun _ _ _ => 0, ?_, ?_, ?_⟩
    · intro c
      exact congrArg Subtype.val
        (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1
          |>.choose_spec).unit_spec)
    · intro d m k
      simp only [map_zero, mul_zero]
      refine ⟨1, 0, by simp, by simp, by simp, by simp⟩
    · intro l m n
      constructor
      · refine Set.finite_empty.subset fun u hu => ?_
        by_cases hu2 : coord u.1 + u.2 • (0, ![-1, 0, 1]) = l <;> simp [hu2] at hu
      · refine (finsum_eq_zero_of_forall_eq_zero fun u => ?_).symm
        by_cases hu2 : coord u.1 + u.2 • (0, ![-1, 0, 1]) = l <;> simp [hu2]
  have hfixT0 : FixedDivisorFourierImage (ComplexPoint Bl[X.over,I]) coord (0, ![0, 0, 1])
      false ⟨LaurentPolynomial.C
        (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)), by
        rw [Subalgebra.mem_center_iff]
        intro y
        ext n : 1
        have hcoeff : (y * LaurentPolynomial.C
            (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g))).coeff n =
            y.coeff n * DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g) := by
          rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_apply]
          simp only [sub_eq_add_neg, neg_zero, add_zero]
        rw [LaurentPolynomial.coeff_C_mul, hcoeff]
        exact (ordinaryCohomologyRing_commute_of_even _ even_two _ _).eq⟩ (masterNormalFactorXt X.over I g)
      (fun (d : D) (m : M) => (masterBorelRestrictionHom X.over I g ((fun _ _ => 0) d m)).2.2)
      (fun _ _ _ => 0) := by
    rw [fixedDivisorFourierImage_def]
    refine ⟨fun c => ((masterNormalFactors_central_and_isUnit X.over I r hr
      codimension g c).2.2.2.choose_spec).unit, fun _ _ _ => 0, ?_, ?_, ?_⟩
    · intro c
      exact congrArg Subtype.val
        (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2
          |>.choose_spec).unit_spec)
    · intro d m k
      simp only [map_zero, mul_zero]
      refine ⟨1, 0, by simp, by simp, by simp, by simp⟩
    · intro l m n
      constructor
      · refine Set.finite_empty.subset fun u hu => ?_
        by_cases hu2 : coord u.1 + u.2 • (0, ![0, 0, 1]) = l <;> simp [hu2] at hu
      · refine (finsum_eq_zero_of_forall_eq_zero fun u => ?_).symm
        by_cases hu2 : coord u.1 + u.2 • (0, ![0, 0, 1]) = l <;> simp [hu2]
  rw [masterFourierImages_def]
  dsimp only
  refine ⟨⟨LaurentPolynomial.C
      (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)), by
      rw [Subalgebra.mem_center_iff]
      intro y
      ext n : 1
      have hcoeff : (y * LaurentPolynomial.C
          (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g))).coeff n =
          y.coeff n * DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g) := by
        rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_apply]
        simp only [sub_eq_add_neg, neg_zero, add_zero]
      rw [LaurentPolynomial.coeff_C_mul, hcoeff]
      exact (ordinaryCohomologyRing_commute_of_even _ even_two _ _).eq⟩, rfl, hfixX0, hfixT0, fun _ _ => 0, ?_, ?_⟩
  · intro d m
    simp only [map_zero]
    exact centerInverseLambdaExpansion_zero _
  · intro j l m z
    have hGzero : masterCenterChernGaussian X I r hr codimension j 0 = 0 := by
      rw [masterCenterChernGaussian_def]
      show cohomologicalCenterChernGaussian
          (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) r hr j
          (fun i => ⟨LaurentPolynomial.C (algebraicBundleChernClass
            (masterCenterNormalData X I r hr codimension).1.over r
            (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
            (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
            algebraicBundleChernLaurentCentral _ r _ i⟩) 0 = 0
      rw [show (0 : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
            (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))) =
            (0 : ℂ) • 0 from by simp,
          (cohomologicalCenterChernGaussian_linear _ r hr j _).2]
      simp
    constructor
    · refine Set.finite_empty.subset fun d hd => ?_
      have hterm0 : (if (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 (masterBlowupCurveEquiv X.over I d.val) = l.1 then
            ((masterCenterChernGaussian X I r hr codimension j 0).coeff l.2).coeff z
          else 0) = 0 := by
        by_cases hd2 : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 (masterBlowupCurveEquiv X.over I d.val) = l.1
        · rw [ite_eq_left hd2, hGzero]; simp
        · rw [ite_eq_right hd2]
      exact absurd hterm0 (Function.mem_support.mp hd)
    · refine (finsum_eq_zero_of_forall_eq_zero fun d => ?_).symm
      have hterm0 : (if (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 (masterBlowupCurveEquiv X.over I d.val) = l.1 then
            ((masterCenterChernGaussian X I r hr codimension j 0).coeff l.2).coeff z
          else 0) = 0 := by
        by_cases hd2 : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 (masterBlowupCurveEquiv X.over I d.val) = l.1
        · rw [ite_eq_left hd2, hGzero]; simp
        · rw [ite_eq_right hd2]
      exact hterm0

open scoped Classical in
/-- If every family `f a` has Fourier images, then their convolution `fp`
with a homogeneous positive input `p` has Fourier images given by the
convolutions of `p` with the images of the families. -/
theorem fourierInputConvolution_images
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [LinearOrder J] (θ : J → ℤ) {B : Type} :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let F := ComplexPoint W[X.over,I]
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    ∀ (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
      (f : B × ℕ → D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (bx : B × ℕ → Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : B × ℕ → Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : B × ℕ → Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (fp : D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (bx' : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt' : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz' : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      (∀ {a b c : D}, a + b = a + c → b = c) →
      (∀ (d : D) (m : J →₀ ℕ), fp d m = if ∃ j, Odd (θ j) ∧ 1 < m j then 0 else
        ∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
          (bulkKoszulSign θ (s.1.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1.1.1 s.1.2.1 q.1).coeff q.2) •
              (localizedZ F ^ q.1.2 * f (q.1.1, q.2) s.1.1.2 s.1.2.2 :
                LocalizedBorelLoopCohomology F ℂ))) →
      (bx' = fun l m z => if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
        ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              bx (q.1.1, q.2) (l - coord s.1) s.2.1.2 (z - q.1.2))) →
      (bt' = fun l m z => if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
        ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              bt (q.1.1, q.2) (l - coord s.1) s.2.1.2 (z - q.1.2))) →
      (cz' = fun (j : Fin (r - 1)) (l : Λ × ℤ) m z => if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
        ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              cz (q.1.1, q.2) j (l.1 - coord s.1, l.2) s.2.1.2 (z - q.1.2))) →
      (∀ (d : D) (m : J →₀ ℕ), {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
        ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧ ∃ d', d = t.1 + d'}.Finite) →
      (∀ l, {d0 : D | l - coord d0 ∈ lat.2.1.2.1}.Finite) →
      (∀ l, {d0 : D | l - coord d0 ∈ lat.2.1.2.2}.Finite) →
      (∀ (l1 : Λ) (m : J →₀ ℕ), {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
        ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
          l1 - coord t.1 ∈ lat.2.1.1}.Finite) →
      (∀ a x n z, bx a x n z ≠ 0 → x ∈ lat.2.1.2.1) →
      (∀ a x n z, bt a x n z ≠ 0 → x ∈ lat.2.1.2.2) →
      (∀ a (j : Fin (r - 1)) x n z, cz a j x n z ≠ 0 → x.1 ∈ lat.2.1.1) →
      (∀ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        MasterFourierImages X I r hr codimension g (J →₀ ℕ)
          (fun d m => if h : ∃ d', d = t.1 + d' then
            (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
                bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
                else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
              (localizedZ F ^ t.2.2.1.2 * f (t.2.2.1.1, t.2.2.2) h.choose (m - t.2.1))
            else 0)
          (fun l m z => (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
              bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
              else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
            bx (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2))
          (fun l m z => (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
              bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
              else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
            bt (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2))
          (fun j l m z => (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
              bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
              else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
            cz (t.2.2.1.1, t.2.2.2) j (l.1 - coord t.1, l.2) (m - t.2.1)
              (z - t.2.2.1.2))) →
      MasterFourierImages X I r hr codimension g (J →₀ ℕ) fp bx' bt' cz' := by
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let coord : D → Λ := fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  let F := ComplexPoint W[X.over,I]
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Z := (masterCenterNormalData X I r hr codimension).1
  refine fun p f bx bt cz fp bx' bt' cz' hcancelD hfp hbx'eq hbt'eq hcz'eq hbdd hfinX
    hfinT hbddZ hbx hbt hcz htermM => ?_
  classical
  have hfinMaster : ∀ (d : D) (m : J →₀ ℕ), {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        ∃ d', d = t.1 + d' ∧ localizedZ F ^ t.2.2.1.2 *
          f (t.2.2.1.1, t.2.2.2) d' (m - t.2.1) ≠ 0}.Finite := by
    intro d m
    refine (hbdd d m).subset fun t ht => ⟨ht.1, ht.2.1, ?_⟩
    obtain ⟨d', hd', -⟩ := ht.2.2
    exact ⟨d', hd'⟩
  have hfp_eq : fp = fun d m => ∑ᶠ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
      (if h : ∃ d', d = t.1 + d' then
        (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          (localizedZ F ^ t.2.2.1.2 * f (t.2.2.1.1, t.2.2.2) h.choose (m - t.2.1))
        else 0) := by
    funext d m
    rw [hfp d m]
    exact convolution_form_master θ hcancelD p f hfinMaster d m
  have hbx_eq : bx' = fun l m z => ∑ᶠ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
      (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
          bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
          else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
        bx (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2) := by
    rw [hbx'eq]
    exact convolution_form_bx θ coord p bx hfinX hbx
  have hbt_eq : bt' = fun l m z => ∑ᶠ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
      (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
          bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
          else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
        bt (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2) := by
    rw [hbt'eq]
    exact convolution_form_bt θ coord p bt hfinT hbt
  have hcz_eq : cz' = fun (j : Fin (r - 1)) (l : Λ × ℤ) m z =>
      ∑ᶠ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          cz (t.2.2.1.1, t.2.2.2) j (l.1 - coord t.1, l.2) (m - t.2.1) (z - t.2.2.1.2) := by
    rw [hcz'eq]
    exact convolution_form_cz θ coord r p cz hbddZ hcz
  have hfinM : ∀ (d : D) (m : J →₀ ℕ), {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      (if h : ∃ d', d = t.1 + d' then
        (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          (localizedZ F ^ t.2.2.1.2 * f (t.2.2.1.1, t.2.2.2) h.choose (m - t.2.1))
        else 0) ≠ 0}.Finite := by
    intro d m
    refine (hbdd d m).subset fun t ht => ?_
    have hc : ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 := by
      intro h0
      apply ht
      by_cases hd : ∃ d', d = t.1 + d'
      · rw [dite_eq_left hd]; simp only [h0, mul_zero, zero_smul]
      · rw [dite_eq_right hd]
    have hsgn : (if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
        bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
        else 0) ≠ 0 := by
      intro h0
      apply ht
      by_cases hd : ∃ d', d = t.1 + d'
      · rw [dite_eq_left hd]; simp only [h0, Int.cast_zero, zero_mul, zero_smul]
      · rw [dite_eq_right hd]
    have hd' : ∃ d'', d = t.1 + d'' := by
      by_contra hcon
      exact ht (dite_eq_right hcon)
    exact ⟨hc, (convolutionSign_ne_zero θ t.2.1 m hsgn).1, hd'⟩
  by_cases hB : Nonempty B
  · have := hB
    have : Nonempty D := ⟨0⟩
    have : Nonempty (J →₀ ℕ) := ⟨0⟩
    rw [hfp_eq, hbx_eq, hbt_eq, hcz_eq]
    exact masterFourierImages_finsum X I r hr codimension g (J →₀ ℕ) _ _ _ _ _ htermM hfinM
  · have : IsEmpty B := ⟨fun b => hB ⟨b⟩⟩
    have hfp0 : fp = fun _ _ => 0 := by
      funext d m
      rw [hfp_eq]
      exact finsum_eq_zero_of_forall_eq_zero fun t => (IsEmpty.false t.2.2.1.1).elim
    have hbx0 : bx' = fun _ _ _ => 0 := by
      funext l m z
      rw [hbx_eq]
      exact finsum_eq_zero_of_forall_eq_zero fun t => (IsEmpty.false t.2.2.1.1).elim
    have hbt0 : bt' = fun _ _ _ => 0 := by
      funext l m z
      rw [hbt_eq]
      exact finsum_eq_zero_of_forall_eq_zero fun t => (IsEmpty.false t.2.2.1.1).elim
    have hcz0 : cz' = fun _ _ _ _ => 0 := by
      funext j l m z
      rw [hcz_eq]
      exact finsum_eq_zero_of_forall_eq_zero fun t => (IsEmpty.false t.2.2.1.1).elim
    rw [hfp0, hbx0, hbt0, hcz0]
    exact masterFourierImages_zero_family X I r hr codimension g (J →₀ ℕ)

end HodgeAtoms
