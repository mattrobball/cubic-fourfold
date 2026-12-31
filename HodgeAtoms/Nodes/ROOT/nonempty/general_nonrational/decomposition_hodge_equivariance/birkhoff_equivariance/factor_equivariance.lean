module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import TauCeti.LinearAlgebra.Finsupp.VectorSpace
public import TauCeti.LinearAlgebra.Basis.Pi
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.linear_loop_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.linear_loop_substitution_support

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For the actual blowup Hodge group the normalized factors and both inverses transform by conjugation, in their respective source and target bases identified by the blowup decomposition. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.factor_equivariance"]
theorem birkhoffFactorEquivariance
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n-r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let neg (A : Matrix K K R) := ∀ i j d m k (z : ℤ), 0 < z → coef (A i j) d m k z = 0
    let pos (A : Matrix K K R) := ∀ i j d m k (z : ℤ), z < 0 → coef (A i j) d m k z = 0
    let norm (A : Matrix K K R) := ∀ i j d m k, coef (A i j) d m k 0 =
      coef ((1 : Matrix K K R) i j) d m k 0
    let unit (i : K) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (bXt.repr 1 i))))
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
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
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let action := hodgeGroupComplexPointActionHom VB HB
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    let lin (U : Matrix K K ℂ) (v : K → S₀) (i : K) :=
      ∑ j, scalar (HahnSeries.C (U i j)) * v j
    let overRing (U : Matrix K K ℂ) : Matrix K K R := U.map (fun a =>
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _
        (HahnSeries.C (LaurentPolynomial.C a))))
    let subst (v : K → S₀) (A B : Matrix K K R) :=
      ∀ i j, IsLoopBulkSubstitution p e v (A i j) (B i j)
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    (∃ coords Ψ M, actual coords Ψ M) ∧
    ∀ coords Ψ M, actual coords Ψ M →
    let f (i : K) := coords i - scalar (((coords i).coeff 0).coeff 0)
    let init := Ψ.map origin
    let G := Ring.inverse init * M
    ∃ hInv : ∃! F, IsAdmissibleCoordinateInverse p e f F,
    let F := iritaniCoordinateInverse p e f hInv
    ∃ ΨF : Matrix K K R,
    (∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) ∧
    let N := G * ΨF
    let Ppos := Ring.inverse ΨF
    IsUnit init ∧ IsUnit M ∧ neg M ∧ M.map origin = 1 ∧
    IsUnit ΨF ∧ pos ΨF ∧ pos Ppos ∧ ΨF.map origin = init ∧ Ppos.map origin = Ring.inverse init ∧
    IsUnit N ∧ neg N ∧ neg (Ring.inverse N) ∧ norm N ∧ N.map origin = 1 ∧ G = N * Ppos ∧
    ∀ pt, ∃ U : Matrix K K ℂ,
      (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
      IsUnit U ∧
      let T := overRing U
      let Ti := overRing (Ring.inverse U)
      let gv := lin U gen
      T * init = init * T → subst gv M (T * M * Ti) →
      subst gv N (T * N * Ti) ∧ subst gv Ppos (T * Ppos * Ti) ∧
      subst gv (Ring.inverse N) (T * Ring.inverse N * Ti) ∧ subst gv ΨF (T * ΨF * Ti) := by
  intros
  rename_i instI1 instI2 instSDR1 instSDR2 instFIdx instFOrd instFSX instFSZ
    K IX IZ DX e p S₀ R ux uz origin scalar coef neg pos norm unit Xt
    deg stride s ex blowSol actual cn YB HB VB fixed dec HX decX embedX
    YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ basisClass action gen lin overRing subst hbXt
  obtain ⟨hex, hall⟩ :=
    iritaniReconstructionUniqueness X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hbXt
  refine ⟨hex, ?_⟩
  intro coords Ψ M hActual
  intros
  rename_i f init G
  obtain ⟨hIsUnitf, hex⟩ := hall coords Ψ M hActual
  obtain ⟨hInv0, hF⟩ := hex
  refine ⟨hInv0, ?_⟩
  intros
  rename_i F
  obtain ⟨ΨF, hΨF, hRest⟩ := hF
  refine ⟨ΨF, hΨF, ?_⟩
  intros
  rename_i N Ppos
  obtain ⟨hHomM, hHomN, hHomNinv, hHomPpos, hHomΨF, hWt,
    hIu, hIm, hnegM, hM0, hIΨF, hposΨF, hposPpos, hΨF0, hPpos0,
    hIN, hnegN, hnegNinv, hnormN, hN0, hGNP, huniq, hdesc⟩ := hRest
  refine ⟨hIu, hIm, hnegM, hM0, hIΨF, hposΨF, hposPpos, hΨF0, hPpos0,
    hIN, hnegN, hnegNinv, hnormN, hN0, hGNP, ?_⟩
  intro pt
  obtain ⟨_, _, hpt⟩ := HodgeAtoms.birkhoffBasis X I n r hr hrn codimension bX bZ
  obtain ⟨U, hvec, hunit, hUpar⟩ := hpt pt
  refine ⟨U, hvec, hunit, ?_⟩
  dsimp only
  intro hTAU hMTi
  let T := overRing U
  let Ti := overRing (Ring.inverse U)
  let gv := lin U gen
  have hTAU' : T * init = init * T := by
    show overRing U * init = init * overRing U
    exact hTAU
  have hGNP' : G = N * Ppos := by
    rw [show G = Ring.inverse init * M from rfl]
    exact hGNP
  let Vlin : K → S₀ := fun i => ∑ j, loopConstS p e (U i j) *
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)
  have hgv : gv = Vlin := by
    funext i
    dsimp only [gv, lin, gen, scalar, Vlin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [loopConstS_apply]
  have hMTi' : ∀ i j, IsLoopBulkSubstitution p e Vlin (M i j) ((T * M * Ti) i j) := by
    intro i j
    have h := hMTi i j
    change IsLoopBulkSubstitution p e gv (M i j) ((T * M * Ti) i j) at h
    rwa [hgv] at h
  have hlin : lin U gen = Vlin := hgv
  have hE := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hp : ∀ d : DX, d ≠ 0 → 0 < e d := by
    intro d hd
    exact hE.1 d hd
  have hfin : ∀ C : ℝ, {d : DX | e d < C}.Finite := by
    intro C
    exact hE.2 C
  have hUpar' : ∀ i j : K, U i j ≠ 0 → p i = p j := by
    intro i j hij
    exact hUpar i j hij
  obtain ⟨σR, σS, hσS_sub, hsub_all, hslice, hfix⟩ :=
    HodgeAtoms.linearLoopBulkSubstitution (K := K) (D := DX) p e hp hfin U hUpar'
  have hsub_all' : ∀ f : R, IsLoopBulkSubstitution p e Vlin f (σR f) := hsub_all
  obtain ⟨hnegσ, hposσ, hnormσ, hnegconj, hposconj, hnormconj⟩ :=
    HodgeAtoms.linearLoopBulkSubstitution_support (K := K) (D := DX) p e U hunit σR σS hslice
  let matσ : Matrix K K R →+* Matrix K K R := σR.mapMatrix
  have hmatσ_apply : ∀ A : Matrix K K R, matσ A = A.map σR := by
    intro A
    rw [RingHom.mapMatrix_apply]
  have hmatσ_neg : ∀ A : Matrix K K R,
      (∀ i j d m k (z : ℤ), 0 < z →
        ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) →
      ∀ i j d m k (z : ℤ), 0 < z →
        ((((matσ A i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro A hA i j d m k z hz
    rw [hmatσ_apply, Matrix.map_apply]
    exact hnegσ (A i j) (fun d' m' k' z' hz' => hA i j d' m' k' z' hz') d m k z hz
  have hmatσ_pos : ∀ A : Matrix K K R,
      (∀ i j d m k (z : ℤ), z < 0 →
        ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) →
      ∀ i j d m k (z : ℤ), z < 0 →
        ((((matσ A i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro A hA i j d m k z hz
    rw [hmatσ_apply, Matrix.map_apply]
    exact hposσ (A i j) (fun d' m' k' z' hz' => hA i j d' m' k' z' hz') d m k z hz
  have hslice0_zero : ∀ a : R, loopCoeffHom p e 0 a = 0 →
      ∀ d m k, ((((σR a).coeff d).coeff m).coeff k).coeff 0 = 0 := by
    intro a ha d m k
    have h := hslice 0 a
    rw [ha, map_zero] at h
    have hc := congrArg (fun s : S₀ => ((s.coeff d).coeff m).coeff k) h.symm
    rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_zero,
      TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero] at hc
    exact hc
  have hmatσ_norm : ∀ A : Matrix K K R,
      (∀ i j d m k,
        ((((A i j).coeff d).coeff m).coeff k).coeff 0 =
          (((((1 : Matrix K K R) i j).coeff d).coeff m).coeff k).coeff 0) →
      ∀ i j d m k,
        ((((matσ A i j).coeff d).coeff m).coeff k).coeff 0 =
          (((((1 : Matrix K K R) i j).coeff d).coeff m).coeff k).coeff 0 := by
    intro A hA i j d m k
    rw [hmatσ_apply, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      have hA1 : ∀ d' m' k',
          ((((A i i).coeff d').coeff m').coeff k').coeff 0 =
            ((((1 : R).coeff d').coeff m').coeff k').coeff 0 := by
        intro d' m' k'
        have h := hA i i d' m' k'
        simpa [Matrix.one_apply_eq] using h
      have h1 := hnormσ (A i i) hA1 d m k
      simpa [Matrix.one_apply_eq] using h1
    · have hA0 : loopCoeffHom p e 0 (A i j) = 0 := by
        apply TauCeti.NovikovSeries.ext
        intro d'
        apply TauCeti.SuperMvPowerSeries.ext
        funext m'
        apply HahnSeries.ext
        funext k'
        rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_zero,
          TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
        have h := hA i j d' m' k'
        rw [Matrix.one_apply_ne hij] at h
        simpa [Matrix.one_apply_ne hij] using h
      have hz := hslice0_zero (A i j) hA0 d m k
      simpa [Matrix.one_apply_ne hij] using hz
  have hσM_map : M.map σR = T * M * Ti := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply]
    exact HodgeAtoms.IsLoopBulkSubstitution_unique_output p e Vlin (M i j)
      (σR (M i j)) ((T * M * Ti) i j) (hsub_all' (M i j)) (hMTi' i j)
  have hσM_mat : matσ M = T * M * Ti := by
    rw [hmatσ_apply]
    exact hσM_map
  have hsingle_support : ∀ (q : LaurentSeries (LaurentPolynomial ℂ)),
      ∀ d m k (z : ℤ), (d ≠ 0 ∨ m ≠ 0) →
        ((((TauCeti.NovikovSeries.single (0 : DX)
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ))) q) : R).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro q d m k z hdm
    by_cases hd : d = 0
    · subst hd
      have hm : m ≠ 0 := by
        rcases hdm with h | h
        · exact absurd rfl h
        · exact h
      rw [TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm]
      simp
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
      simp
  have hinit_entry : ∀ i j d m k (z : ℤ), (d ≠ 0 ∨ m ≠ 0) →
      ((((init i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z hdm
    change (((((origin (Ψ i j)).coeff d).coeff m).coeff k).coeff z) = 0
    rw [show origin (Ψ i j) = TauCeti.NovikovSeries.single (0 : DX)
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ))) (((Ψ i j).coeff 0).coeff 0)) from rfl]
    exact hsingle_support _ d m k z hdm
  have hσinit : matσ init = init := by
    apply Matrix.ext
    intro i j
    rw [hmatσ_apply, Matrix.map_apply]
    exact hfix (init i j) (hinit_entry i j)
  have hT_eq : T = U.map (loopConstR p e) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply]
    exact (loopConstR_apply p e (U i j)).symm
  have hTi_eq : Ti = (Ring.inverse U).map (loopConstR p e) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply]
    exact (loopConstR_apply p e ((Ring.inverse U) i j)).symm
  have hT_mat : matσ T = T := by
    rw [hmatσ_apply, hT_eq]
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.map_apply]
    exact hfix (loopConstR p e (U i j)) (fun d m k z hdm => by
      rw [loopConstR_apply]
      exact hsingle_support _ d m k z hdm)
  have hTi_mat : matσ Ti = Ti := by
    rw [hmatσ_apply, hTi_eq]
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.map_apply]
    exact hfix (loopConstR p e ((Ring.inverse U) i j)) (fun d m k z hdm => by
      rw [loopConstR_apply]
      exact hsingle_support _ d m k z hdm)
  have hmat_inv : ∀ A : Matrix K K R, IsUnit A →
      matσ (Ring.inverse A) = Ring.inverse (matσ A) := by
    intro A hA
    have hUA : IsUnit (matσ A) := hA.map matσ
    calc
      matσ (Ring.inverse A)
          = matσ (Ring.inverse A) * 1 := (mul_one _).symm
      _ = matσ (Ring.inverse A) * (matσ A * Ring.inverse (matσ A)) := by
            rw [Ring.mul_inverse_cancel (matσ A) hUA]
      _ = (matσ (Ring.inverse A) * matσ A) * Ring.inverse (matσ A) := by
            rw [mul_assoc]
      _ = matσ (Ring.inverse A * A) * Ring.inverse (matσ A) := by
            rw [← map_mul]
      _ = matσ 1 * Ring.inverse (matσ A) := by
            rw [Ring.inverse_mul_cancel A hA]
      _ = 1 * Ring.inverse (matσ A) := by rw [map_one]
      _ = Ring.inverse (matσ A) := one_mul _
  have hTTi : T * Ti = 1 := by
    rw [hT_eq, hTi_eq]
    rw [← RingHom.mapMatrix_apply (loopConstR p e) U,
      ← RingHom.mapMatrix_apply (loopConstR p e) (Ring.inverse U),
      ← map_mul, Ring.mul_inverse_cancel U hunit, map_one]
  have hTiT : Ti * T = 1 := by
    rw [hT_eq, hTi_eq]
    rw [← RingHom.mapMatrix_apply (loopConstR p e) U,
      ← RingHom.mapMatrix_apply (loopConstR p e) (Ring.inverse U),
      ← map_mul, Ring.inverse_mul_cancel U hunit, map_one]
  have hT_unit : IsUnit T := ⟨⟨T, Ti, hTTi, hTiT⟩, rfl⟩
  have hTi_unit : IsUnit Ti := ⟨⟨Ti, T, hTiT, hTTi⟩, rfl⟩
  have hcomm : Ring.inverse init * T = T * Ring.inverse init := by
    have hmul : init * Ring.inverse init = 1 := Ring.mul_inverse_cancel init hIu
    have hinv : Ring.inverse init * init = 1 := Ring.inverse_mul_cancel init hIu
    calc
      Ring.inverse init * T
          = (Ring.inverse init * T) * 1 := (mul_one _).symm
      _ = (Ring.inverse init * T) * (init * Ring.inverse init) := by rw [hmul]
      _ = ((Ring.inverse init * T) * init) * Ring.inverse init := by rw [← mul_assoc]
      _ = (Ring.inverse init * (T * init)) * Ring.inverse init := by simp only [mul_assoc]
      _ = (Ring.inverse init * (init * T)) * Ring.inverse init := by rw [hTAU']
      _ = ((Ring.inverse init * init) * T) * Ring.inverse init := by
            rw [← mul_assoc (Ring.inverse init) init T]
      _ = (1 * T) * Ring.inverse init := by rw [hinv]
      _ = T * Ring.inverse init := by rw [one_mul]
  have hσG : matσ G = T * G * Ti := by
    have hGdef : G = Ring.inverse init * M := rfl
    rw [hGdef, map_mul, hmat_inv init hIu, hσinit, hσM_mat]
    calc
      Ring.inverse init * (T * M * Ti)
          = (Ring.inverse init * T) * (M * Ti) := by simp only [mul_assoc]
      _ = (T * Ring.inverse init) * (M * Ti) := by rw [hcomm]
      _ = T * (Ring.inverse init * M) * Ti := by simp only [mul_assoc]
  have hconj_unit_inv : ∀ A : Matrix K K R, IsUnit A →
      IsUnit (T * A * Ti) ∧ Ring.inverse (T * A * Ti) = T * Ring.inverse A * Ti := by
    intro A hA
    have hmul1 : (T * A * Ti) * (T * Ring.inverse A * Ti) = 1 := by
      calc
        (T * A * Ti) * (T * Ring.inverse A * Ti)
            = T * A * (Ti * T) * Ring.inverse A * Ti := by simp only [mul_assoc]
        _ = T * A * 1 * Ring.inverse A * Ti := by rw [hTiT]
        _ = T * (A * Ring.inverse A) * Ti := by simp only [mul_assoc, one_mul]
        _ = T * 1 * Ti := by rw [Ring.mul_inverse_cancel A hA]
        _ = T * Ti := by simp only [mul_one]
        _ = 1 := hTTi
    have hmul2 : (T * Ring.inverse A * Ti) * (T * A * Ti) = 1 := by
      calc
        (T * Ring.inverse A * Ti) * (T * A * Ti)
            = T * Ring.inverse A * (Ti * T) * A * Ti := by simp only [mul_assoc]
        _ = T * Ring.inverse A * 1 * A * Ti := by rw [hTiT]
        _ = T * (Ring.inverse A * A) * Ti := by simp only [mul_assoc, one_mul]
        _ = T * 1 * Ti := by rw [Ring.inverse_mul_cancel A hA]
        _ = T * Ti := by simp only [mul_one]
        _ = 1 := hTTi
    have hUnit : IsUnit (T * A * Ti) := ⟨⟨T * A * Ti, T * Ring.inverse A * Ti, hmul1, hmul2⟩, rfl⟩
    refine ⟨hUnit, ?_⟩
    calc
      Ring.inverse (T * A * Ti)
          = Ring.inverse (T * A * Ti) * 1 := (mul_one _).symm
      _ = Ring.inverse (T * A * Ti) * ((T * A * Ti) * (T * Ring.inverse A * Ti)) := by
            rw [hmul1]
      _ = (Ring.inverse (T * A * Ti) * (T * A * Ti)) * (T * Ring.inverse A * Ti) := by
            rw [← mul_assoc]
      _ = 1 * (T * Ring.inverse A * Ti) := by
            rw [Ring.inverse_mul_cancel _ hUnit]
      _ = T * Ring.inverse A * Ti := one_mul _
  have hIPpos : IsUnit Ppos := by
    exact hIΨF.ringInverse
  have hPposInv : Ring.inverse Ppos = ΨF := by
    exact Ring.inverse_inverse hIΨF
  have hGAB : matσ G = matσ N * matσ Ppos := by
    rw [hGNP', map_mul]
  have hGN : matσ G = (T * N * Ti) * (T * Ppos * Ti) := by
    rw [hσG, hGNP']
    calc
      T * (N * Ppos) * Ti
          = (T * N) * Ppos * Ti := by rw [← mul_assoc T N Ppos]
      _ = (T * N) * ((Ti * T) * Ppos) * Ti := by rw [hTiT, one_mul]
      _ = (T * N) * (Ti * (T * Ppos)) * Ti := by rw [← mul_assoc Ti T Ppos]
      _ = ((T * N) * Ti) * ((T * Ppos) * Ti) := by simp only [mul_assoc]
  have hUnitA : IsUnit (matσ N) := hIN.map matσ
  have hUnitP : IsUnit (T * Ppos * Ti) := (hconj_unit_inv Ppos hIPpos).1
  have hNormA : ∀ i j d m k,
      ((((matσ N i j).coeff d).coeff m).coeff k).coeff 0 =
        (((((1 : Matrix K K R) i j).coeff d).coeff m).coeff k).coeff 0 :=
    hmatσ_norm N hnormN
  have hNormN' : ∀ i j d m k,
      (((((T * N * Ti) i j).coeff d).coeff m).coeff k).coeff 0 =
        (((((1 : Matrix K K R) i j).coeff d).coeff m).coeff k).coeff 0 := by
    intro i j d m k
    rw [show T * N * Ti =
      U.map (loopConstR p e) * N * (Ring.inverse U).map (loopConstR p e) by
        rw [hT_eq, hTi_eq]]
    exact hnormconj N hnormN i j d m k
  have hPosPinv : ∀ i j d m k (z : ℤ), z < 0 →
      ((((Ring.inverse (T * Ppos * Ti) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z hz
    rw [(hconj_unit_inv Ppos hIPpos).2, hPposInv]
    rw [show T * ΨF * Ti =
      U.map (loopConstR p e) * ΨF * (Ring.inverse U).map (loopConstR p e) by
        rw [hT_eq, hTi_eq]]
    exact hposconj ΨF hposΨF i j d m k z hz
  have hNegN' : ∀ i j d m k (z : ℤ), 0 < z →
      (((((T * N * Ti) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z hz
    rw [show T * N * Ti =
      U.map (loopConstR p e) * N * (Ring.inverse U).map (loopConstR p e) by
        rw [hT_eq, hTi_eq]]
    exact hnegconj N hnegN i j d m k z hz
  have hPosB : ∀ i j d m k (z : ℤ), z < 0 →
      ((((matσ Ppos i j).coeff d).coeff m).coeff k).coeff z = 0 :=
    hmatσ_pos Ppos hposPpos
  have hNegA : ∀ i j d m k (z : ℤ), 0 < z →
      ((((matσ N i j).coeff d).coeff m).coeff k).coeff z = 0 :=
    hmatσ_neg N hnegN
  have hNegAinv : ∀ i j d m k (z : ℤ), 0 < z →
      ((((Ring.inverse (matσ N) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    rw [← hmat_inv N hIN]
    exact hmatσ_neg (Ring.inverse N) hnegNinv
  have hcmp := HodgeAtoms.iritaniNormalizedFactorization_comparison
    (p := p) (e := e) (G := matσ G) (N := T * N * Ti) (Ppos := T * Ppos * Ti)
    (A := matσ N) (B := matσ Ppos)
    hGN hGAB hUnitA hUnitP hNegA hNegAinv hNegN' hPosB hPosPinv hNormA hNormN'
  have hσN_mat : matσ N = T * N * Ti := by
    have h := congrArg (fun X => matσ N * X) hcmp
    calc
      matσ N = matσ N * 1 := (mul_one _).symm
      _ = matσ N * (Ring.inverse (matσ N) * (T * N * Ti)) := h.symm
      _ = (matσ N * Ring.inverse (matσ N)) * (T * N * Ti) := by rw [← mul_assoc]
      _ = 1 * (T * N * Ti) := by rw [Ring.mul_inverse_cancel (matσ N) hUnitA]
      _ = T * N * Ti := one_mul _
  have hσP_mat : matσ Ppos = T * Ppos * Ti := by
    have h1 : matσ N * matσ Ppos = matσ N * (T * Ppos * Ti) := by
      calc
        matσ N * matσ Ppos = matσ G := hGAB.symm
        _ = (T * N * Ti) * (T * Ppos * Ti) := hGN
        _ = matσ N * (T * Ppos * Ti) := by rw [hσN_mat]
    have hinvN : Ring.inverse (matσ N) * matσ N = 1 := Ring.inverse_mul_cancel (matσ N) hUnitA
    calc
      matσ Ppos
          = Ring.inverse (matσ N) * (matσ N * matσ Ppos) := by
              rw [← mul_assoc, hinvN, one_mul]
      _ = Ring.inverse (matσ N) * (matσ N * (T * Ppos * Ti)) := by rw [h1]
      _ = (Ring.inverse (matσ N) * matσ N) * (T * Ppos * Ti) := by rw [← mul_assoc]
      _ = T * Ppos * Ti := by rw [hinvN, one_mul]
  have hσN_map : N.map σR = T * N * Ti := by
    rw [← hmatσ_apply N, hσN_mat]
  have hσP_map : Ppos.map σR = T * Ppos * Ti := by
    rw [← hmatσ_apply Ppos, hσP_mat]
  have hσNinv_map : (Ring.inverse N).map σR = T * Ring.inverse N * Ti := by
    rw [← hmatσ_apply (Ring.inverse N), hmat_inv N hIN, hσN_mat, (hconj_unit_inv N hIN).2]
  have hσΨF_map : ΨF.map σR = T * ΨF * Ti := by
    rw [← hmatσ_apply ΨF, ← hPposInv, hmat_inv Ppos hIPpos, hσP_mat,
      (hconj_unit_inv Ppos hIPpos).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hlin, ← hσN_map, Matrix.map_apply]
    exact hsub_all' (N i j)
  · intro i j
    rw [hlin, ← hσP_map, Matrix.map_apply]
    exact hsub_all' (Ppos i j)
  · intro i j
    rw [hlin, ← hσNinv_map, Matrix.map_apply]
    exact hsub_all' ((Ring.inverse N) i j)
  · intro i j
    rw [hlin, ← hσΨF_map, Matrix.map_apply]
    exact hsub_all' (ΨF i j)

end HodgeAtoms
