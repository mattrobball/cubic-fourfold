module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns

public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.base_columns_exist
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.euler_betti_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_hodge_ring_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_primary_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_mirror_origins_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant.columns_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant.input_blocks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant.series_equivariance

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open scoped Classical

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The normalized center columns on the lifted slice intertwine the geometric Hodge action at every exponent and on every branch. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant"]
theorem initialCenterColumnsEquivariant
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ampleW : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (unitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (unitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomologyZeroOne (k := ℂ))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1) :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom :=
      cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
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
    let hj (j : Fin (r - 1)) : HC :=
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (masterCenterBranchShift X I r hr codimension j)
    let unitShift (j : Fin (r - 1)) : HC := (((r : ℂ) - 1) * lambdaPhase r j.val) • (1 : HC)
    let factors := MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))
    let normalized (P : factors) :=
      GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P
    let K := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let decCoord (v : K →₀ ℂ) := v.sum fun i a => a • basisClass i
    let exactCols (P : factors) := IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ
      (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P
    let action := hodgeGroupComplexPointActionHom VB HB
    ∀ (P : factors), normalized P →
      (∃ B C, exactCols P B C) ∧
      ∀ B C, exactCols P B C →
        let stride : ℤ := if Even r then 1 else 2
        let amp := centerAmplitudePower r hr
        let toCenter := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        let inclusion : YZ ⟶ X.over := Over.homMk I.subschemeι rfl
        let resX := ordinaryCohomologyPullback ℂ (Point.continuousMap inclusion)
        let pole : K → ℕ := Sum.elim (fun _ => 0) (fun i => i.2.1.val + 1)
        let input : K → LaurentSeries (LaurentPolynomial HC) := Sum.elim
          (fun i => HahnSeries.C (LaurentPolynomial.C
            (toCenter (resX (DirectSum.of _ i.1 (bX i.1 i.2))))))
          (fun i => HahnSeries.single (-((i.2.1.val : ℤ) + 1)) (LaurentPolynomial.C
            (((-1 : ℂ) ^ i.2.1.val) • toCenter (DirectSum.of _ i.1 (bZ i.1 i.2.2)))))
        let tailSeries (j : Fin (r-1)) : PowerSeries (LaurentPolynomial HC) :=
          PowerSeries.mk fun k => LaurentPolynomial.C ((P.center j).primary (0,k) 0) *
            LaurentPolynomial.T (-1)
        let translated (j : Fin (r-1)) (k : ℤ) :=
          (if k = 0 then hj j else 0) + (P.center j).primary (0,k) 0 -
            (if k = -1 then unitShift j else 0)
        (∀ j k l, embedZ l (translated j k) ∈ fixed) ∧
        (∀ j i, let raw := masterCenterChernGaussian X I r hr codimension j (input i)
          let scaled : PowerSeries (LaurentPolynomial HC) := PowerSeries.mk fun k : ℕ =>
            ((qAmplitude r : ℂ) * qPhase r j.val) • raw.coeff ((k : ℤ) - pole i)
          let normalized : PowerSeries (LaurentPolynomial HC) := PowerSeries.mk fun k : ℕ =>
            ∑ a ∈ Finset.range (k + 1), (a.factorial : ℂ)⁻¹ •
              PowerSeries.coeff k ((-(tailSeries j)) ^ a * scaled)
          ∀ k, let offset := k - amp + stride * pole i
            Polynomial.toLaurent (C j i k) = if 0 ≤ offset ∧ stride ∣ offset then
              PowerSeries.coeff (offset / stride).toNat normalized else 0) ∧
        ∀ p (v v' : K →₀ ℂ), action p (decCoord v) = decCoord v' → ∀ (k : ℤ) (m : ℕ),
          let center (j : Fin (r - 1)) (v : K →₀ ℂ) := v.sum fun i a => a • (C j i k).coeff m
          ∀ j l, action p (embedZ l (center j v)) = embedZ l (center j v') := by
  intro cn YB
  letI : IsProjective X.over.hom := X.projective
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  intro HB VB
  letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  intro fixed dec HX decX embedX YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ hj unitShift
    factors normalized K basisClass decCoord exactCols action P hP
  refine ⟨iritaniInitialSliceColumns_exists X I r hr codimension g h ampleW bX bZ unitX unitZ
    frame one hOne P hP, ?_⟩
  intro B C hBC stride amp toCenter inclusion resX pole input tailSeries translated
  have formula := initialCenterColumns_formula X I r hr codimension g h ampleW bX bZ unitX unitZ
    frame one hOne P hP B C hBC
  refine ⟨(centerMirrorOriginsFixed X I n r hr hrn codimension g frame one hOne P hP).1,
    formula.2, ?_⟩
  intro p v v' hv k m center j l
  obtain ⟨σ, hσ, hchern⟩ := centerHodgeActionAlgEquiv X I n r hr hrn codimension p
  let e : (ℂ ⊗[ℚ] VZ) ≃ₗ[ℂ] HC := (eulerBettiComparison cn.1).trans (complexBettiToTauCeti TC)
  let TX := TopCat.of (ComplexPoint X.over)
  let VX := ⨁ d : ℕ, (Cohomology ℚ TX d : Type)
  let ex : (ℂ ⊗[ℚ] VX) ≃ₗ[ℂ] HX := (eulerBettiComparison X).trans (complexBettiToTauCeti TX)
  let f : TZ ⟶ TX := TopCat.ofHom (Point.continuousMap inclusion)
  let pull : VX →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d f
  have hres (x : HX) : e (pull.baseChange ℂ (ex.symm x)) = toCenter (resX x) := by
    have he : e (pull.baseChange ℂ (ex.symm x)) =
        (ordinaryCohomologyPullback ℂ f.hom).toLinearMap (ex (ex.symm x)) := by
      rw [ordinaryCohomologyPullback_toLinearMap]
      exact complexBettiToTauCeti_eulerBettiComparison_baseChange_naturality X cn.1 f (ex.symm x)
    rw [he, ex.apply_symm_apply]
    exact (masterCenterNormalData_pullback_apply X I r hr codimension (resX x)).symm
  have hfrom : pullZ = LinearMap.id := by
    have hid : isoZ = 𝟙 TZ := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
    have hc : ∀ d, cohomologyMap ℚ d isoZ = LinearMap.id := fun d => by
      rw [hid]
      exact cohomologyMap_id ℚ _ d
    simp only [pullZ, hc]
    exact DirectSum.lmap_id
  have hdec := blowupHodgeAction X.over.hom n r I hr hrn
  let D := LinearEquiv.ofBijective dec hdec.1
  let iz (a : Fin (r - 1)) :=
    (D.toLinearMap ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ a).baseChange ℂ
  have hez (a : Fin (r - 1)) (x : HC) : embedZ a x = iz a (e.symm x) := by
    unfold embedZ decZ
    rw [hfrom]
    rfl
  have hs (a : Fin (r - 1)) (x : HC) :
      action p (iz a (e.symm x)) = iz a (e.symm (σ x)) := by
    rw [← hez, ← hez]
    exact hσ a x
  obtain ⟨χX, χZ, -, -, hpt⟩ := hdec.2.2
  obtain ⟨hx, hz, -, -, -, hp, -⟩ := hpt p
  let l₀ : Fin (r - 1) := ⟨0, by omega⟩
  have blocks := centerInput_of_blocks (K := K) D e (pull.baseChange ℂ) (action p) σ l₀
    _ _ hx hz hp hs
  have htail (t : ℕ) : σ ((P.center j).primary (0, t) 0) = (P.center j).primary (0, t) 0 := by
    have hf := centerPrimaryOriginFixed X I n r hr hrn codimension g frame one hOne P hP j t l₀
    have ha := (Offline.mem_hodgeGroupComplexFixedSubspace_iff VB HB _).mp hf p
    apply blocks.1
    exact (hs _ _).symm.trans ((congrArg (action p) (hez _ _)).symm.trans (ha.trans (hez _ _)))
  have hinput : (v.sum fun i a => a • input i).map
      (AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom) = v'.sum fun i a => a • input i := by
    refine blocks.2 basisClass input ?_ v v' hv
    rintro (i | i)
    · let x : HX := DirectSum.of _ i.1 (bX i.1 i.2)
      exact Or.inl ⟨ex.symm x, rfl, congrArg (fun a => HahnSeries.C (LaurentPolynomial.C a))
        (hres x).symm⟩
    · let z : HC := toCenter (DirectSum.of _ i.1 (bZ i.1 i.2.2))
      refine Or.inr ⟨i.2.1, e.symm z, hez _ _, ?_⟩
      rw [e.apply_symm_apply]
      rfl
  let c := algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
  let ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial HC) := fun i =>
    ⟨LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral cn.1.over r cn.2.2.2.2.2.2.1 i⟩
  have hch : ∀ i, AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom (ch i).1 = (ch i).1 := by
    intro i
    dsimp only [ch]
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single]
    exact congrArg (AddMonoidAlgebra.single 0) (hchern i)
  refine (hσ l (center j v)).trans (congrArg (embedZ l) ?_)
  refine centerSeries_equivariant_of_ringEquiv (ComplexPoint cn.1.over) r hr j ch σ hch
    (fun t => (P.center j).primary (0,t) 0) htail (C j) input stride amp
    ((qAmplitude r : ℂ) * qPhase r j.val) ?_ v v' hinput k m
  intro i t
  have hc := formula.1 j i t
  rw [masterCenterChernGaussian_def] at hc
  exact hc

end HodgeAtoms
