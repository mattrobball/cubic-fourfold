module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.is_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.normal_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.def.proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- The coefficient maps of the standard center and of `Z` agree on curve monomials: the monomial
of an effective class on the standard center has the same image as the monomial of its image class
on `Z`. -/
theorem centerCoefficientExtensionHom_curveMonomial_centerTransport
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (hAZ' : IsAmple cn.1.scheme ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ))
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφZ' : ∀ i, ∃ a, φZ' i = DirectSum.of _ (eC i) a)
    (hunitZ' : φZ' 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (hφrel : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i))
    (eCurve : effectiveNumericalCurveClasses cn.1.over.hom ≃+
      effectiveNumericalCurveClasses Z.over.hom)
    (hCurve : ∀ (L : InvertibleSheaf Z.over.left) c,
      energyOnEffectiveNumericalClasses Z.over.hom L (eCurve c) =
        energyOnEffectiveNumericalClasses cn.1.over.hom
          ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj L) c)
    (c : effectiveNumericalCurveClasses cn.1.over.hom) :
    (centerCoefficientExtensionHom X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
      ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ'
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt)
      (actualZBulkCurveMonomial cn.1
        ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ' c) =
    (centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt)
      (actualZBulkCurveMonomial Z AZ hAZ LZ φZ eC hφZ hunitZ (eCurve c)) := by
  classical
  have _ := hφrel
  let β : cn.1.over ≅ Z.over := cn.2.1 ≪≫ eZ.symm
  let b : cn.1.scheme ⟶ Z.scheme := β.hom.left
  let Ncn : FiniteLocallyFreeSheaf.FixedRank cn.1.scheme r := cn.2.2.2.2.2.2.1
  let hNcn : Ncn.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (cn.2.1.hom.left ≫ I.subschemeι)).obj :=
    cn.2.2.2.2.2.2.2.1
  let iCn : cn.1.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
  let iZ : Z.scheme ⟶ X.scheme := eZ.hom.left ≫ I.subschemeι
  let _ : IsClosedImmersion iCn := by dsimp only [iCn]; infer_instance
  let _ : IsClosedImmersion iZ := by dsimp only [iZ]; infer_instance
  have hiCn : iCn ≫ X.over.hom = cn.1.over.hom := by
    dsimp only [iCn]
    rw [Category.assoc]
    exact Over.w cn.2.1.hom
  have hiZ : iZ ≫ X.over.hom = Z.over.hom := by
    dsimp only [iZ]
    rw [Category.assoc]
    exact Over.w eZ.hom
  have hinv : eZ.inv.left ≫ eZ.hom.left = 𝟙 I.subscheme := by
    change (eZ.inv ≫ eZ.hom).left = 𝟙 (Over.mk (I.subschemeι ≫ X.over.hom)).left
    rw [Iso.inv_hom_id]
    rfl
  have hbi : b ≫ iZ = iCn := by
    change (cn.2.1.hom.left ≫ eZ.inv.left) ≫ (eZ.hom.left ≫ I.subschemeι) =
      cn.2.1.hom.left ≫ I.subschemeι
    let a := cn.2.1.hom.left
    let c := eZ.hom.left
    let d := I.subschemeι
    calc
      (a ≫ eZ.inv.left) ≫ (c ≫ d)
          = ((a ≫ eZ.inv.left) ≫ c) ≫ d :=
            (Category.assoc (a ≫ eZ.inv.left) c d).symm
      _ = (a ≫ (eZ.inv.left ≫ c)) ≫ d :=
            congrArg (fun g => g ≫ d) (Category.assoc a eZ.inv.left c)
      _ = (a ≫ 𝟙 I.subscheme) ≫ d :=
            congrArg (fun g => (a ≫ g) ≫ d) hinv
      _ = a ≫ d := congrArg (fun g => g ≫ d) (Category.comp_id a)
  -- Pairing compatibility between the two centers along `eCurve`.
  have hdeg (L : InvertibleSheaf Z.over.left) :
      degreeOnNumericalQuotient Z.over.hom L (eCurve c).1 =
        degreeOnNumericalQuotient cn.1.over.hom
          ((InvertibleSheaf.pullback b).obj L) c.1 := by
    have h := hCurve L c
    rw [energyOnEffectiveNumericalClasses_apply,
      energyOnEffectiveNumericalClasses_apply] at h
    exact_mod_cast h
  -- The numerical quotient is separated by the line-bundle degree pairings.
  have hsep : ∀ {q1 q2 : oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left,
        (oneCyclePairing X.over.hom L).ker)},
      (∀ L : InvertibleSheaf X.over.left,
        degreeOnNumericalQuotient X.over.hom L q1 =
          degreeOnNumericalQuotient X.over.hom L q2) → q1 = q2 := by
    intro q1 q2 h
    obtain ⟨z1, rfl⟩ := QuotientAddGroup.mk'_surjective
      (⨅ L : InvertibleSheaf X.over.left,
        (oneCyclePairing X.over.hom L).ker) q1
    obtain ⟨z2, rfl⟩ := QuotientAddGroup.mk'_surjective
      (⨅ L : InvertibleSheaf X.over.left,
        (oneCyclePairing X.over.hom L).ker) q2
    rw [QuotientAddGroup.mk'_eq_mk']
    refine ⟨z2 - z1, ?_, by abel⟩
    refine AddSubgroup.mem_iInf.mpr fun L => ?_
    rw [AddMonoidHom.mem_ker]
    have hL := h L
    rw [degreeOnNumericalQuotient_mk, degreeOnNumericalQuotient_mk] at hL
    rw [map_sub, hL, sub_self]
  -- Pushforward compatibility for line bundles on `X`.
  have hpush : ∀ M : InvertibleSheaf X.over.left,
      degreeOnNumericalQuotient X.over.hom M
          (properNumericalCurvePushforward iCn hiCn c.1) =
        degreeOnNumericalQuotient X.over.hom M
          (properNumericalCurvePushforward iZ hiZ (eCurve c).1) := by
    intro M
    -- Compare degrees of pullbacks along the two centers.
    have h1 : degreeOnNumericalQuotient X.over.hom M
          (properNumericalCurvePushforward iCn hiCn c.1) =
        degreeOnNumericalQuotient cn.1.over.hom
          ((InvertibleSheaf.pullback iCn).obj M) c.1 :=
      (quotientProjectionFormula iCn hiCn M c.1).symm
    have h2 : degreeOnNumericalQuotient X.over.hom M
          (properNumericalCurvePushforward iZ hiZ (eCurve c).1) =
        degreeOnNumericalQuotient Z.over.hom
          ((InvertibleSheaf.pullback iZ).obj M) (eCurve c).1 :=
      (quotientProjectionFormula iZ hiZ M (eCurve c).1).symm
    have hisoT :
        (InvertibleSheaf.pullback iCn).obj M ≅
          (InvertibleSheaf.pullback b).obj
            ((InvertibleSheaf.pullback iZ).obj M) :=
      ((InvertibleSheaf.pullbackCompIsoOfEq hbi).app M).symm
    have hdegIso : degreeOnNumericalQuotient cn.1.over.hom
          ((InvertibleSheaf.pullback iCn).obj M) c.1 =
        degreeOnNumericalQuotient cn.1.over.hom
          ((InvertibleSheaf.pullback b).obj
            ((InvertibleSheaf.pullback iZ).obj M)) c.1 := by
      obtain ⟨hTensor, hIso, -⟩ := numericalDegreeTensorAdditive cn.1.over.hom
      exact hIso _ _ ⟨hisoT⟩ c.1
    have h3 := hdeg ((InvertibleSheaf.pullback iZ).obj M)
    exact h1.trans (hdegIso.trans (h3.symm.trans h2.symm))
  -- Obtain the two center coefficient data packets.
  obtain ⟨πCn, laurCn, wtCn, hwtCn, hlaurCn, hweightCn, hπCn, hshiftCn, hspecCn⟩ :=
    centerCoefficientExtensionHom_spec X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1
      ⟨cn.2.2.2.2.2.2.2.1⟩
      ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ'
      LZ φZ' eC hφZ' hunitZ' db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt
  obtain ⟨πZ, laurZ, wtZ, hwtZ, hlaurZ, hweightZ, hπZ, hshiftZ, hspecZ⟩ :=
    centerCoefficientExtensionHom_spec X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ
      LZ φZ eC hφZ hunitZ db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt
  -- The two curve pushforwards agree.
  have hπ_eq : πCn c = πZ (eCurve c) := by
    apply Subtype.ext
    apply Prod.ext
    · have h1 := congrArg Prod.fst (hπCn c)
      have h2 := congrArg Prod.fst (hπZ (eCurve c))
      change (πCn c).1.1 = (πZ (eCurve c)).1.1
      rw [h1, h2]
      rw [numericalInclusionPushforward_coe,
        numericalInclusionPushforward_coe]
      apply hsep
      intro M
      exact hpush M
    · exact (congrArg Prod.snd (hπCn c)).trans
        (congrArg Prod.snd (hπZ (eCurve c))).symm
  -- Determinant normal-bundle comparison and the exponent equality.
  let detCn := (FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj Ncn
  let detZ := (FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N
  let ρCn : effectiveNumericalCurveClasses cn.1.over.hom →+ ℤ :=
    (degreeOnNumericalQuotient cn.1.over.hom detCn).comp
      (effectiveNumericalCurveClasses cn.1.over.hom).subtype
  let ρZ : effectiveNumericalCurveClasses Z.over.hom →+ ℤ :=
    (degreeOnNumericalQuotient Z.over.hom detZ).comp
      (effectiveNumericalCurveClasses Z.over.hom).subtype
  let νCn : effectiveNumericalCurveClasses cn.1.over.hom →+ ℤ :=
    (if Even (r : ℤ) then (1 : ℤ) else 2) • ρCn
  let νZ : effectiveNumericalCurveClasses Z.over.hom →+ ℤ :=
    (if Even (r : ℤ) then (1 : ℤ) else 2) • ρZ
  -- The determinant line bundle is carried by the center isomorphism.
  have hNcn' : Nonempty (Ncn.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (b ≫ iZ)).obj) := by
    have h : Nonempty (Ncn.1.obj ≅ SheafOfModules.dual
        (Scheme.Hom.conormal iCn).obj) := ⟨hNcn⟩
    simpa only [hbi] using h
  have hcon : (Scheme.Hom.conormal (b ≫ iZ)).obj ≅
      (Scheme.Modules.pullback b).obj (Scheme.Hom.conormal iZ).obj :=
    (Scheme.Hom.conormalObjIsoPullbackKer (b ≫ iZ)) ≪≫
      eqToIso (congrArg (fun J : X.scheme.IdealSheafData ↦
        (Scheme.Modules.pullback (b ≫ iZ)).obj J.sheaf)
        (Scheme.Hom.ker_comp_of_isIso b iZ)) ≪≫
      ((Scheme.Modules.pullbackComp b iZ).app (iZ.ker.sheaf)).symm ≪≫
      (Scheme.Modules.pullback b).mapIso
        (Scheme.Hom.conormalObjIsoPullbackKer iZ).symm
  have hdual : (Scheme.Modules.pullback b).obj (Scheme.Hom.conormal iZ).obj.dual ≅
      ((Scheme.Modules.pullback b).obj (Scheme.Hom.conormal iZ).obj).dual := by
    let A : Z.scheme.Modules := (Scheme.Hom.conormal iZ).obj
    letI hτ : IsIso ((Scheme.Modules.pullback b).ihomComparison A) :=
      CategoryTheory.Functor.ihomComparison_isIso_of_equivalence
        (Scheme.Modules.pullback b) A
    let τ := (Scheme.Modules.pullback b).ihomComparison A
    let fwd := τ.app (𝟙_ Z.scheme.Modules)
    let bwd := (inv τ).app (𝟙_ Z.scheme.Modules)
    have hfwd : fwd ≫ bwd = 𝟙 _ := by
      dsimp [bwd, fwd, τ, A]
      rw [← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app]
      rfl
    have hbwd : bwd ≫ fwd = 𝟙 _ := by
      dsimp [bwd, fwd, τ, A]
      rw [← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app]
      rfl
    exact (⟨fwd, bwd, hfwd, hbwd⟩ : _ ≅ _) ≪≫
      (ihom ((Scheme.Modules.pullback b).obj A)).mapIso
        (Scheme.Modules.pullbackObjUnitIso b)
  have hφ : (Scheme.Modules.pullback b).obj N.1.obj ≅ Ncn.1.obj :=
    (Scheme.Modules.pullback b).mapIso hN.some ≪≫
      hdual ≪≫
      _root_.SheafOfModules.dualIso hcon.symm ≪≫
      hNcn'.some.symm
  have hψ₁ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback b).obj N.1 ≅
      Ncn.1 :=
    ObjectProperty.isoMk _
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
        b N.1) ≪≫ hφ)
  have hψ₂ : (FiniteLocallyFreeSheaf.FixedRank.pullback b).obj N ≅ Ncn :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj b N) ≪≫ hψ₁)
  have hdet : (InvertibleSheaf.pullback b).obj
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) ≅
      (FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj Ncn :=
    (FiniteLocallyFreeSheaf.pullbackDeterminantIso b r).app N ≪≫
      (FiniteLocallyFreeSheaf.determinant cn.1.scheme r).mapIso hψ₂
  have hρ_eq : ρCn c = ρZ (eCurve c) := by
    have hdZ := hdeg ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)
    have hdIso : degreeOnNumericalQuotient cn.1.over.hom
          ((InvertibleSheaf.pullback b).obj
            ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)) c.1 =
        degreeOnNumericalQuotient cn.1.over.hom
          ((FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj Ncn) c.1 := by
      obtain ⟨hTensor, hIso, -⟩ := numericalDegreeTensorAdditive cn.1.over.hom
      exact hIso _ _ ⟨hdet⟩ c.1
    change degreeOnNumericalQuotient cn.1.over.hom
        ((FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj Ncn) c.1 =
      degreeOnNumericalQuotient Z.over.hom
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) (eCurve c).1
    exact hdIso.symm.trans hdZ.symm
  have hν_eq : νCn c = νZ (eCurve c) := by
    have h1 : ((r : ℤ) - 1) * νCn c =
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) * ρCn c :=
      hshiftCn c
    have h2 : ((r : ℤ) - 1) * νZ (eCurve c) =
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) * ρZ (eCurve c) :=
      hshiftZ (eCurve c)
    have hmul : ((r : ℤ) - 1) * νCn c =
        ((r : ℤ) - 1) * νZ (eCurve c) := by
      rw [h1, h2, hρ_eq]
    have hr1 : (r : ℤ) - 1 ≠ 0 := by
      have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      omega
    exact mul_left_cancel₀ hr1 hmul
  -- Put both Laurent completions and both target weights in canonical form.
  have hlaurCn' : laurCn = blowupLaurent ℂ (r : ℤ) := hlaurCn
  have hlaurZ' : laurZ = blowupLaurent ℂ (r : ℤ) := hlaurZ
  have hwtCn' : wtCn =
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.1 := by
    have h := blowupTargetCompletion_eq_of_isBlowupAmpleCurveWeight (K := ℂ) (R := ℂ)
      X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω db
      wtCn hwtCn hweightCn
    cases h
    rfl
  have hwtZ' : wtZ =
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.1 := by
    have h := blowupTargetCompletion_eq_of_isBlowupAmpleCurveWeight (K := ℂ) (R := ℂ)
      X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω db
      wtZ hwtZ hweightZ
    cases h
    rfl
  subst hlaurCn'
  subst hwtCn'
  subst hlaurZ'
  subst hwtZ'
  obtain ⟨hTcn, hvalCn⟩ := centerSubstitution_curveMonomial
    (Z := cn.1)
    (AZ := (InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ)
    (hAZ := hAZ') (L := LZ) (φ := φZ') (e := eC) (hφ := hφZ')
    (hunit := hunitZ') (d := db) (j := jZ) (hj := hjZ.injective) (hd := hdZ)
    (π := πCn) (ν := νCn) (T := 𝔸)
    (F := centerCoefficientExtensionHom X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1
      ⟨cn.2.2.2.2.2.2.2.1⟩
      ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ'
      LZ φZ' eC hφZ' hunitZ' db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt)
    (hF := hspecCn) (m₀ := c)
  obtain ⟨hTZ, hvalZ⟩ := centerSubstitution_curveMonomial
    (Z := Z) (AZ := AZ) (hAZ := hAZ) (L := LZ) (φ := φZ) (e := eC)
    (hφ := hφZ) (hunit := hunitZ) (d := db) (j := jZ) (hj := hjZ.injective)
    (hd := hdZ) (π := πZ) (ν := νZ) (T := 𝔸)
    (F := centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ
      LZ φZ eC hφZ hunitZ db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt)
    (hF := hspecZ) (m₀ := eCurve c)
  refine hvalCn.trans ?_
  refine Eq.trans ?_ hvalZ.symm
  rw [hν_eq, hπ_eq]

end

end HodgeAtoms

