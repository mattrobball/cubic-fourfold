module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.center_unit_origin
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.trunc_exp_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_hodge_ring_action
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.map
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Every center primary origin coefficient `(P.center j).primary (0, k) 0` of a
geometric Fourier unit factorization embeds into the complex fixed subspace of
the blowup Hodge group in every center summand `l`. -/
theorem centerPrimaryOriginFixed
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N
      frame.basis one frame.degree P) :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    ∀ (j : Fin (r - 1)) (k : ℤ) (l : Fin (r - 1)),
      embedZ l ((P.center j).primary (0, k) 0) ∈ fixed := by
  intro cn YB
  let : IsProjective X.over.hom := X.projective
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  intro HB VB
  let : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  intro fixed dec YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ j k l
  have hnonpos := GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos
    X I r hr codimension g frame one P hP j
  by_cases hkpos : k ≤ 0
  · rw [hnonpos k hkpos]
    dsimp only [embedZ]
    simp only [map_zero]
    exact fixed.zero_mem
  · push Not at hkpos
    rw [Offline.mem_hodgeGroupComplexFixedSubspace_iff]
    intro pt
    obtain ⟨σ, hσZ, hσCh⟩ := centerHodgeActionAlgEquiv X I n r hr hrn codimension pt
    rw [hσZ l ((P.center j).primary (0, k) 0)]
    congr 1
    let : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
    let : ModObj (Torus).X (masterBlowup X.over I) := g.action
    let : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (Torus).X)
        (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    let : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      complexPoint_continuousSMul (masterBlowup X.over I)
    let : MulAction ℂˣ (ComplexPoint YZ) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint YZ))
    let : ContinuousSMul ℂˣ (ComplexPoint YZ) :=
      trivialTorusAction_continuousSMul (ComplexPoint YZ)
    obtain ⟨f, bx, bt, cz, hf, hImg, -, -, hOFSV⟩ :=
      geometricFourierUnitFactorization_images X I r hr codimension g N
        frame.basis one frame.degree P hP
    obtain ⟨bound, hbound0, -, hpole, horigin⟩ :=
      geometricFourierUnitFactorization_center X I r hr codimension g N
        frame.basis one frame.degree P hP j
    obtain ⟨amp, -, -, -, -⟩ :=
      masterFourierDressedSeries_exists X I g N frame.basis frame.degree _ f hf
    have hf00 : f 0 0 = 1 :=
      masterFourierDressedSeries_unit_zero_zero X I g N frame.basis one frame.degree hOne f hf
    have hrestr : (masterBorelRestrictionHom X.over I g (f 0 0)).2.1 =
        embedOrdinaryToLocalized (ComplexPoint YZ)
            (1 : OrdinaryCohomologyRing (ComplexPoint YZ) ℂ) *
          localizedLambda (ComplexPoint YZ) ^ 0 := by
      rw [hf00, map_one, pow_zero, mul_one, map_one]
      rfl
    have hcz_eq : ∀ (K z : ℤ),
        cz j (0, K) 0 z =
          ((masterCenterChernGaussian X I r hr codimension j
            (HahnSeries.single 0 (LaurentPolynomial.C (1 : HC)))).coeff K).coeff z := by
      intro K z
      exact masterFourierImages_center_zero_all X I r hr codimension g
        f bx bt cz hImg 0 (1 : HC) 0 hrestr j K z
    let lat :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
        ℂ X.over I r hr codimension
        ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    have hQW_pointed : ∀ x ∈ lat.2.1.1, ∀ y ∈ lat.2.1.1, x + y = 0 → x = 0 ∧ y = 0 := by
      intro x hx y hy hxy
      have hmap :=
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice_coordinates
          ℂ X.over I r hr codimension
          ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2
      rw [hmap] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a + b = 0 := by
        refine HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr
          codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ?_
        rw [map_add, map_zero]
        exact hxy
      let a' : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap :=
        ⟨(masterBlowupCurveEquiv X.over I).symm a,
          masterBlowupCurveEquiv_symm_mem_effective X.over I ha⟩
      let b' : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap :=
        ⟨(masterBlowupCurveEquiv X.over I).symm b,
          masterBlowupCurveEquiv_symm_mem_effective X.over I hb⟩
      have hab' : a' + b' = 0 := by
        apply Subtype.ext
        change (masterBlowupCurveEquiv X.over I).symm a +
            (masterBlowupCurveEquiv X.over I).symm b = 0
        rw [← map_add, hab, map_zero]
      obtain ⟨ha0, hb0⟩ :=
        effectiveNumericalCurveClasses_eq_zero_of_add_eq_zero (masterEquivariantTarget X I) amp hab'
      have ha0' : a = 0 := by
        have h1 : (masterBlowupCurveEquiv X.over I).symm a = 0 := congrArg Subtype.val ha0
        have h2 := congrArg (masterBlowupCurveEquiv X.over I) h1
        rw [AddEquiv.apply_symm_apply, map_zero] at h2
        exact h2
      have hb0' : b = 0 := by
        have h1 : (masterBlowupCurveEquiv X.over I).symm b = 0 := congrArg Subtype.val hb0
        have h2 := congrArg (masterBlowupCurveEquiv X.over I) h1
        rw [AddEquiv.apply_symm_apply, map_zero] at h2
        exact h2
      simp [ha0', hb0']
    have hmem_cones := (masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.2
    have hcenter_zero := masterFourierNovikovExponents_center_eq_zero X I r hr codimension g
    have hτ_supp : ∀ l m, l.1 ∉ lat.2.1.1 → (P.center j).primary l m = 0 := fun l m hl =>
      ((P.center j).support l m (Or.inl fun h => hl h.1)).1
    have hv_supp : ∀ l m, l.1 ∉ lat.2.1.1 → (P.center j).regular l m = 0 := fun l m hl =>
      ((P.center j).support l m (Or.inl fun h => hl h.1)).2
    have hτ_even : ∀ m : ℤ, ∃ q : ℕ, Even q ∧
        ∃ x : ↥(TC.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
          (P.center j).primary (0, m) 0 = DirectSum.of
            (fun d : ℕ => ↥(TC.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) q x := by
      intro m
      by_cases hm : m ≤ 0
      · refine ⟨0, ⟨0, rfl⟩, 0, ?_⟩
        rw [hnonpos m hm, map_zero]
      · refine ⟨2 + 2 * m.toNat, ⟨1 + m.toNat, by omega⟩,
          ((P.center j).primary (0, m) 0) (2 + 2 * m.toNat), ?_⟩
        apply DFinsupp.ext
        intro d
        by_cases hd : d = 2 + 2 * m.toNat
        · subst hd
          simp
        · rw [DirectSum.of_eq_of_ne
            (β := fun d : ℕ => ↥(TC.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
            (2 + 2 * m.toNat) d _ hd]
          by_contra hne
          have hdeg := (P.center j).primary_degree (0, m) 0 d hne
          simp only [map_zero, Finsupp.sum_zero_index, add_zero] at hdeg
          omega
    have hv_neg : ∀ m : ℤ, m < 0 → (P.center j).regular (0, m) 0 = 0 := fun m hm =>
      (hpole 0 0 m (by omega)).2
    let O : LaurentSeries (LaurentPolynomial HC) :=
      masterCenterChernGaussian X I r hr codimension j
        (HahnSeries.single 0 (LaurentPolynomial.C (1 : HC)))
    let V_ps : PowerSeries (LaurentPolynomial HC) :=
      PowerSeries.mk fun m : ℕ => Polynomial.toLaurent ((P.center j).regular (0, (m : ℤ)) 0)
    let V : LaurentSeries (LaurentPolynomial HC) :=
      HahnSeries.ofPowerSeries ℤ (LaurentPolynomial HC) V_ps
    have hV : ∀ K : ℤ, V.coeff K = Polynomial.toLaurent ((P.center j).regular (0, K) 0) := by
      intro K
      cases K with
      | ofNat m =>
        change (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial HC) V_ps).coeff (m : ℤ) =
          Polynomial.toLaurent ((P.center j).regular (0, (m : ℤ)) 0)
        rw [HahnSeries.ofPowerSeries_apply_coeff]
        exact PowerSeries.coeff_mk m _
      | negSucc m =>
        have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
        have h0 : (P.center j).regular (0, Int.negSucc m) 0 = 0 := hv_neg _ hneg
        rw [h0, map_zero]
        dsimp only [V]
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
        rintro ⟨n, -, hn⟩
        change (n : ℤ) = Int.negSucc m at hn
        omega
    have hExpEq := ordinaryFourierSolutionValue_zero_exponent_exp cn.1
      (fun a : Fin N ×ₗ ℕ => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))
      lat.2.1.1 hQW_pointed ex.2.2 hmem_cones hcenter_zero.1 hcenter_zero.2
      (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
      (by rw [hcenter_zero.1]; simp)
      (P.center j).primary hτ_supp hnonpos
      (P.center j).regular hv_supp (cz j) (hOFSV j) hτ_even 0 hv_neg V O hV
      (fun K z => (hcz_eq K z).symm)
    let s : LaurentPolynomial HC →+* LaurentPolynomial HC :=
      AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom
    have hσO : ∀ m : ℤ, s (O.coeff m) = O.coeff m := by
      intro m
      dsimp only [O]
      rw [masterCenterChernGaussian_def]
      let c := algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
      let ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial HC) := fun i =>
        ⟨LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
          algebraicBundleChernLaurentCentral cn.1.over r cn.2.2.2.2.2.2.1 i⟩
      have hch : ∀ i : Fin r, s (ch i).1 = (ch i).1 := by
        intro i
        change AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom
          (LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)))) =
          LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)))
        rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single]
        exact congrArg (AddMonoidAlgebra.single 0) (hσCh i)
      have hfin : (HahnSeries.single (0 : ℤ) (LaurentPolynomial.C (1 : HC))).map s =
          HahnSeries.single 0 (LaurentPolynomial.C (1 : HC)) := by
        refine HahnSeries.ext (funext fun d => ?_)
        change s ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.C (1 : HC))).coeff d) =
          (HahnSeries.single (0 : ℤ) (LaurentPolynomial.C (1 : HC))).coeff d
        by_cases hd : d = 0
        · subst hd
          simp [map_one]
        · simp [hd, map_zero]
      have hmap := cohomologicalCenterChernGaussian_map (ComplexPoint cn.1.over) σ r hr j ch hch
        (HahnSeries.single 0 (LaurentPolynomial.C (1 : HC))) m
      rw [hfin] at hmap
      exact hmap
    have hfix_nat := (truncExp_mul_fixed_of_map σ.toAlgHom
      (fun m : ℕ => (P.center j).primary (0, (m : ℤ)) 0) (hnonpos 0 le_rfl)
      (fun m : ℕ => (P.center j).regular (0, (m : ℤ)) 0) (by simpa using (horigin 0 le_rfl).2)
      (fun m => by
        have hO_mul : O = HahnSeries.ofPowerSeries ℤ (LaurentPolynomial HC)
            ((PowerSeries.mk fun k : ℕ => ∑ a ∈ Finset.range (k + 1),
              (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k
                ((PowerSeries.mk fun k : ℕ =>
                  LaurentPolynomial.C ((P.center j).primary (0, (k : ℤ)) 0) *
                    LaurentPolynomial.T (-1)) ^ a)) * V_ps) := by
          rw [map_mul]
          exact hExpEq
        have hcoeff : O.coeff (m : ℤ) = PowerSeries.coeff m
            ((PowerSeries.mk fun k : ℕ => ∑ a ∈ Finset.range (k + 1),
              (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k
                ((PowerSeries.mk fun k : ℕ =>
                  LaurentPolynomial.C ((P.center j).primary (0, (k : ℤ)) 0) *
                    LaurentPolynomial.T (-1)) ^ a)) * V_ps) := by
          rw [hO_mul, HahnSeries.ofPowerSeries_apply_coeff]
        rw [← hcoeff]
        exact hσO (m : ℤ))
      k.toNat).1
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rwa [hk_eq] at hfix_nat

end HodgeAtoms
