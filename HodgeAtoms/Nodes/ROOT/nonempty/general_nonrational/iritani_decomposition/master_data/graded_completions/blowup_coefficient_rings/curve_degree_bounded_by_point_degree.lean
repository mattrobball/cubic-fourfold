module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.coherent_rank_twist.generic_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.pullback_dual_euler_degree_eq_finrank_comap
import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "ptZero" => (scalingActionEndpoint (B := S) (0 : Fin 2)).left
local notation "ptInf" => (scalingActionEndpoint (B := S) (1 : Fin 2)).left

/-- Over a field, the rank of a finite closed subscheme is at most the rank of a finite closed
subscheme containing it. -/
private theorem finrank_subscheme_mono {k : Type} [Field k] {C : Scheme.{0}}
    (p : C ⟶ Spec (.of k)) {A B : C.IdealSheafData} (h : A ≤ B)
    [IsFinite (A.subschemeι ≫ p)] [IsFinite (B.subschemeι ≫ p)] (s : Spec (.of k)) :
    (B.subschemeι ≫ p).finrank s ≤ (A.subschemeι ≫ p).finrank s := by
  let j := Scheme.IdealSheafData.inclusion h
  have hj : j ≫ A.subschemeι ≫ p = B.subschemeι ≫ p := by
    rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ A.subschemeι) := by
      rw [Scheme.IdealSheafData.inclusion_subschemeι]; infer_instance
    exact IsClosedImmersion.of_comp j A.subschemeι
  have : IsAffine A.subscheme := isAffine_of_isAffineHom (A.subschemeι ≫ p)
  have : IsAffine B.subscheme := isAffine_of_isAffineHom (B.subschemeι ≫ p)
  have hsurj : Function.Surjective j.appTop.hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  let : Algebra k Γ(A.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (A.subschemeι ≫ p).appTop).hom.toAlgebra
  let : Algebra k Γ(B.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (B.subschemeι ≫ p).appTop).hom.toAlgebra
  have hA : algebraMap k Γ(A.subscheme, ⊤) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (A.subschemeι ≫ p).appTop).hom := rfl
  have hB : algebraMap k Γ(B.subscheme, ⊤) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (B.subschemeι ≫ p).appTop).hom := rfl
  have : Module.Finite k Γ(A.subscheme, ⊤) := (A.subschemeι ≫ p).moduleFinite_appTop hA
  rw [Scheme.Hom.finrank_eq_finrank_of_field _ hA, Scheme.Hom.finrank_eq_finrank_of_field _ hB]
  let φ : Γ(A.subscheme, ⊤) →ₐ[k] Γ(B.subscheme, ⊤) :=
    { j.appTop.hom with
      commutes' := fun c => by
        change j.appTop.hom (algebraMap k Γ(A.subscheme, ⊤) c) = _
        rw [hA, hB, ← hj, Scheme.Hom.comp_appTop j]
        rfl }
  exact φ.toLinearMap.finrank_le_finrank_of_surjective hsurj

/-- The two endpoints of the projective line have disjoint supports. -/
private theorem endpoint_support_disjoint :
    Disjoint (((ptZero).ker.support : Set (Pline).left)) ((ptInf).ker.support : Set (Pline).left) := by
  let pr := Limits.pullback.snd (Limits.terminal.from S)
    (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))
  let U := pr ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
    (MvPolynomial.X 1)
  have h0 : ptZero ⁻¹ᵁ U = ⊥ := by
    refine (scalingActionEndpoint_preimage_basicOpen 0 1).trans ?_
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Scheme.basicOpen_zero]
  have h1 : ptInf ⁻¹ᵁ U = ⊤ := by
    refine (scalingActionEndpoint_preimage_basicOpen 1 1).trans ?_
    rw [ite_eq_left rfl, Scheme.basicOpen_one]
  have hsec : ∀ i : Fin 2, (scalingActionEndpoint (B := S) i).left ≫
      ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := fun i => Over.w (scalingActionEndpoint (B := S) i)
  have : IsProper (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
  have hcl : ∀ i : Fin 2, IsClosedImmersion (scalingActionEndpoint (B := S) i).left := fun i =>
    _root_.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (hsec i)
  have hsupp : ∀ i : Fin 2, ((scalingActionEndpoint (B := S) i).left.ker.support :
      Set (Pline).left) = Set.range (scalingActionEndpoint (B := S) i).left := fun i => by
    have := hcl i
    rw [Scheme.Hom.support_ker, (scalingActionEndpoint (B := S) i).left.isClosedEmbedding
      |>.isClosed_range.closure_eq]
  rw [hsupp 0, hsupp 1, Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have hs : s ∉ ptZero ⁻¹ᵁ U := by rw [h0]; exact fun h => h
  have ht' : t ∈ ptInf ⁻¹ᵁ U := by rw [h1]; trivial
  exact hs (show ptZero s ∈ U from ht ▸ ht')

/-- The ideal of an endpoint of the projective line is an effective Cartier divisor, of degree one. -/
private theorem endpoint_cartier_degree (i : Fin 2) :
    letI : (Pline).left.Over S := ⟨(Pline).hom⟩
    ∃ h : (scalingActionEndpoint (B := S) i).left.ker.IsEffectiveCartier,
      LineBundleClass.eulerDegree ℂ (LineBundleClass.mk h.toInvertibleSheaf.dual) = 1 := by
  let : (Pline).left.Over S := ⟨(Pline).hom⟩
  have hsm1 : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
    projective_space_smooth_relative_dimension 1
  have hprP : IsProper (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
  have hsepP' : IsSeparated (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom := hprP.toIsSeparated
  have hSec : (scalingActionEndpoint (B := S) i).left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    Over.w (scalingActionEndpoint (B := S) i)
  have : IsClosedImmersion (scalingActionEndpoint (B := S) i).left :=
    _root_.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hSec
  have htop : SmoothOfRelativeDimension 1 ((⊤ : (Pline).left.Opens).ι ≫
      ProjectiveSpace.toBase (Fin 2) S) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      ((⊤ : (Pline).left.Opens).ι ≫ ProjectiveSpace.toBase (Fin 2) S))
  have hKer : ((scalingActionEndpoint (B := S) i).left.ker).IsEffectiveCartier :=
    _root_.AlgebraicGeometry.Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ hSec ⊤
      (Set.subset_univ _)
  have : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  have : ConnectedSpace (Pline).left := IrreducibleSpace.connectedSpace _
  have : SmoothOfRelativeDimension 1 (((Pline).left) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S))
  have : IsProper (((Pline).left) ↘ Spec (.of ℂ)) := hprP
  refine ⟨hKer, ?_⟩
  calc LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hKer.toInvertibleSheaf.dual)
      = LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hKer.toInvertibleSheaf)⁻¹ := by
        rw [LineBundleClass.inv_mk]
    _ = (((scalingActionEndpoint (B := S) i).left.ker).subschemeι ≫
          ProjectiveSpace.toBase (Fin 2) S).finrank (default : Spec (.of ℂ)) :=
        _root_.AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth
          ℂ _ hKer default
    _ = 1 := by
        exact_mod_cast congrFun
          (_root_.AlgebraicGeometry.Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id _ hSec)
          (default : Spec (.of ℂ))

/-- On the projective line, two line bundles of the same degree have the same pairing with every
one-cycle. -/
private theorem oneCyclePairing_line_congr (L L' : InvertibleSheaf (Pline).left)
    [IsProper (Pline).hom]
    (h : letI : (Pline).left.Over S := ⟨(Pline).hom⟩
      LineBundleClass.eulerDegree ℂ (LineBundleClass.mk L) =
        LineBundleClass.eulerDegree ℂ (LineBundleClass.mk L')) :
    oneCyclePairing (Pline).hom L = oneCyclePairing (Pline).hom L' := by
  classical
  let : (Pline).left.Over S := ⟨(Pline).hom⟩
  have hcurve : (Pline).left.IsCurveOver ℂ := blowupStrictFiberProjectiveLineIsCurve
  let : CompactSpace (Pline).left := QuasiCompact.compactSpace_of_compactSpace (Pline).hom
  have hdim : topologicalKrullDim (Pline).left ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ).le
  have hsingle : ∀ (x : (Pline).left) (hx : Order.height x = 1),
      oneCyclePairing (Pline).hom L ((curveEquivalence _).symm (Finsupp.single ⟨x, hx⟩ 1)) =
        oneCyclePairing (Pline).hom L' ((curveEquivalence _).symm (Finsupp.single ⟨x, hx⟩ 1)) := by
    intro x hx
    obtain ⟨C, hO, hC, i, hi, hif, hgen⟩ := exists_integral_curve_representative (Pline).hom x hx
    have hdeg : ∀ M : InvertibleSheaf (Pline).left,
        ((InvertibleSheaf.pullback i).obj M).eulerDegree ℂ =
          LineBundleClass.eulerDegree ℂ (LineBundleClass.mk M) := fun M => by
      rw [← LineBundleClass.intersectionNumber_mk]
      exact LineBundleClass.intersectionNumber_eq_eulerDegree_of_isClosedImmersion ℂ i hdim
        hif.symm (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ) _
    rw [oneCyclePairing_single_eq_eulerDegree _ L x hx C i hif hgen,
      oneCyclePairing_single_eq_eulerDegree _ L' x hx C i hif hgen, hdeg, hdeg, h]
  refine AddMonoidHom.ext fun α => ?_
  obtain ⟨v, rfl⟩ := (curveEquivalence (Pline).left).symm.surjective α
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single y n =>
    have hy : Finsupp.single y n = n • Finsupp.single y (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hy, map_zsmul, map_zsmul, map_zsmul, hsingle y.1 y.2]

/-- A numerical class of one-cycles on the projective line of degree zero against the point at
infinity is zero. -/
@[blueprint "projective_line_class_zero_of_point_degree_zero"]
theorem projectiveLine_numericalClass_eq_zero [IsProper (Pline).hom]
    (hInf : (ptInf).ker.IsEffectiveCartier)
    (β : oneCycleGroup (Pline).left ⧸
      ⨅ L : InvertibleSheaf (Pline).left, (oneCyclePairing (Pline).hom L).ker)
    (h : degreeOnNumericalQuotient (Pline).hom hInf.toInvertibleSheaf.dual β = 0) : β = 0 := by
  let : (Pline).left.Over S := ⟨(Pline).hom⟩
  have : IsProper ((Pline).left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (Pline).hom)
  have : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  have : ConnectedSpace (Pline).left := IrreducibleSpace.connectedSpace _
  have : SmoothOfRelativeDimension 1 ((Pline).left ↘ Spec (.of ℂ)) :=
    projective_space_smooth_relative_dimension 1
  have hcurve : (Pline).left.IsCurveOver ℂ := blowupStrictFiberProjectiveLineIsCurve
  have : RelativeDimensionLE 1 ((Pline).left ↘ Spec (.of ℂ)) :=
    relativeDimensionLE_one_of_isCurveOver _
  obtain ⟨h1', hdeg1⟩ := endpoint_cartier_degree 1
  obtain ⟨φ, hφ⟩ := oneCyclePairing_picardHom (Pline).hom
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ β
  rw [degreeOnNumericalQuotient_mk] at h
  refine (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_iInf.mpr fun L => ?_)
  rw [AddMonoidHom.mem_ker]
  obtain ⟨L', hL'⟩ := LineBundleClass.mk_surjective
    (LineBundleClass.mk hInf.toInvertibleSheaf.dual ^
      LineBundleClass.eulerDegree ℂ (LineBundleClass.mk L))
  have hLL' := oneCyclePairing_line_congr L L' (by
    rw [hL', LineBundleClass.eulerDegree_zpow_of_isIntegral, hdeg1, mul_one])
  rw [hLL', ← hφ, hL', ofMul_zpow, map_zsmul, hφ, AddMonoidHom.smul_apply, h, smul_zero]

/-- Let `V` be proper over `ℂ` with a proper map `f` to the projective line, and `E` an effective
Cartier divisor on `V` contained in the fibre of `f` over the point `0`. If an integral curve in
`V` has positive degree against `f^* O(∞)`, then its degree against `O(E)` is nonnegative and at
most its degree against `f^* O(∞)`. -/
@[blueprint "curve_degree_bounded_by_point_degree"]
theorem curveDegree_nonneg_and_le_pointDegree {V : Scheme.{0}} (w : V ⟶ S) [IsProper w]
    [IsProper (Pline).hom] (f : V ⟶ (Pline).left) [IsProper f] (hf : f ≫ (Pline).hom = w)
    (hInf : (ptInf).ker.IsEffectiveCartier)
    {E : V.IdealSheafData} (hE : E.IsEffectiveCartier) (hle : (ptZero).ker.comap f ≤ E)
    (x : V) (hx : Order.height x = 1) :
    letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace w
    let z := (curveEquivalence V).symm (Finsupp.single ⟨x, hx⟩ 1)
    let a := oneCyclePairing w ((InvertibleSheaf.pullback f).obj hInf.toInvertibleSheaf.dual) z
    let m := oneCyclePairing w hE.toInvertibleSheaf.dual z
    0 < a → 0 ≤ m ∧ m ≤ a := by
  classical
  let : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace w
  intro z a m ha
  let : (Pline).left.Over S := ⟨(Pline).hom⟩
  obtain ⟨C, hO, hC, i, hi, hif, hgen⟩ := exists_integral_curve_representative w x hx
  let q := i ≫ f
  have hq : q ≫ (Pline).hom = C ↘ S := by rw [Category.assoc, hf, hif]
  have : IsProper (C ↘ S) := hC.toIsProper
  have : IsIntegral C := inferInstance
  have : RelativeDimensionLE 1 (C ↘ Spec (.of ℂ)) := relativeDimensionLE_one_of_isCurveOver C
  have : FiniteDimensional ℂ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    inferInstance
  have : FiniteDimensional ℂ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    inferInstance
  obtain ⟨s⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  obtain ⟨h0, hdeg0⟩ := endpoint_cartier_degree 0
  obtain ⟨h1', hdeg1⟩ := endpoint_cartier_degree 1
  -- the degree `a` computed on the curve, against either endpoint
  have ha1 : a = LineBundleClass.intersectionNumber ℂ q (LineBundleClass.mk hInf.toInvertibleSheaf)⁻¹ := by
    change oneCyclePairing w _ z = _
    rw [oneCyclePairing_single_eq_eulerDegree w _ x hx C i hif hgen,
      ← LineBundleClass.intersectionNumber_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.intersectionNumber_pullback, LineBundleClass.inv_mk]
  have ha0 : a = LineBundleClass.intersectionNumber ℂ q (LineBundleClass.mk h0.toInvertibleSheaf)⁻¹ := by
    have hM := oneCyclePairing_line_congr hInf.toInvertibleSheaf.dual h0.toInvertibleSheaf.dual
      (hdeg1.trans hdeg0.symm)
    have h2 : a = oneCyclePairing w
        ((InvertibleSheaf.pullback f).obj h0.toInvertibleSheaf.dual) z := by
      change oneCyclePairing w _ z = _
      rw [← properCyclePairing_projection_formula f hf, ← properCyclePairing_projection_formula f hf,
        hM]
    rw [h2, oneCyclePairing_single_eq_eulerDegree w _ x hx C i hif hgen,
      ← LineBundleClass.intersectionNumber_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.intersectionNumber_pullback, LineBundleClass.inv_mk]
  -- the generic point is not over `0`
  have hgen0 : q (genericPoint C) ∉ (ptZero).ker.support := by
    intro hmem
    have hall : ∀ y : C, q y ∈ (ptZero).ker.support := fun y =>
      ((genericPoint_specializes y).map q.continuous).mem_closed (ptZero).ker.support.isClosed hmem
    have hdis := Set.disjoint_left.mp endpoint_support_disjoint
    have hC1 := hInf.comap_of_isIntegral q (hdis hmem)
    have hpos := (LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff ℂ q hInf
      hC1).mp (ha1 ▸ ha)
    obtain ⟨y, hy⟩ := hpos
    exact hdis (hall y) hy
  have hA := h0.comap_of_isIntegral q hgen0
  have hAB : (ptZero).ker.comap q ≤ E.comap i := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact (Scheme.IdealSheafData.map_gc i).monotone_l hle
  have hgenE : i (genericPoint C) ∉ E.support := by
    intro hmem
    refine hgen0 ?_
    have h3 := Scheme.IdealSheafData.support_antitone hle hmem
    rwa [Scheme.IdealSheafData.support_comap] at h3
  have hB := hE.comap_of_isIntegral i hgenE
  have hm : m = LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk hE.toInvertibleSheaf)⁻¹ := by
    change oneCyclePairing w _ z = _
    rw [oneCyclePairing_single_eq_eulerDegree w _ x hx C i hif hgen,
      ← LineBundleClass.intersectionNumber_mk, LineBundleClass.inv_mk]
  rw [LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf ℂ q h0 hA s] at ha0
  rw [LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf ℂ i hE hB s] at hm
  have : IsFinite (((ptZero).ker.comap q).subschemeι ≫ C ↘ Spec (.of ℂ)) := hA.isFinite_subschemeι_comp
  have : IsFinite ((E.comap i).subschemeι ≫ C ↘ Spec (.of ℂ)) := hB.isFinite_subschemeι_comp
  rw [ha0, hm]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (finrank_subscheme_mono _ hAB s)⟩

end HodgeAtoms.BlowupCoefficientRings
