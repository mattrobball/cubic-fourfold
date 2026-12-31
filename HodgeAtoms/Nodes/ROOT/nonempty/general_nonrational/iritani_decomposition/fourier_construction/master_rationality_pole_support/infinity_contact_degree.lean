module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_cartier
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.numerical_degree
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normalized_contact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

set_option quotPrecheck false

universe u

/-- On a connected smooth proper curve over a field, a smaller effective Cartier ideal sheaf
(a larger effective divisor) has at least as large an Euler degree for its dual line bundle. -/
theorem effectiveCartier_eulerDegree_le_of_le {k : Type u} [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    {A B : C.IdealSheafData} (hA : A.IsEffectiveCartier) (hB : B.IsEffectiveCartier)
    (h : A ≤ B) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hB.toInvertibleSheaf)⁻¹ ≤
      LineBundleClass.eulerDegree k (LineBundleClass.mk hA.toInvertibleSheaf)⁻¹ := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have hdim : topologicalKrullDim C = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim.le)
  have : IsFinite (A.subschemeι ≫ C ↘ Spec (.of k)) := hA.isFinite_subschemeι_comp
  have : IsFinite (B.subschemeι ≫ C ↘ Spec (.of k)) := hB.isFinite_subschemeι_comp
  rw [hA.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth k A default,
    hB.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth k B default]
  apply Int.ofNat_le.mpr
  let p := C ↘ Spec (.of k)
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
  have hAalg : algebraMap k Γ(A.subscheme, ⊤) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (A.subschemeι ≫ p).appTop).hom := rfl
  have hBalg : algebraMap k Γ(B.subscheme, ⊤) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (B.subschemeι ≫ p).appTop).hom := rfl
  have : Module.Finite k Γ(A.subscheme, ⊤) := (A.subschemeι ≫ p).moduleFinite_appTop hAalg
  rw [Scheme.Hom.finrank_eq_finrank_of_field _ hAalg,
    Scheme.Hom.finrank_eq_finrank_of_field _ hBalg]
  let φ : Γ(A.subscheme, ⊤) →ₐ[k] Γ(B.subscheme, ⊤) :=
    { j.appTop.hom with
      commutes' := fun c => by
        change j.appTop.hom (algebraMap k Γ(A.subscheme, ⊤) c) = _
        rw [hAalg, hBalg, ← hj, Scheme.Hom.comp_appTop j]
        rfl }
  exact φ.toLinearMap.finrank_le_finrank_of_surjective hsurj

/-- On a connected smooth proper curve over a field, an effective Cartier divisor vanishing to
order at least `m` at a `k`-rational point has Euler degree at least `m`. -/
theorem effectiveCartier_eulerDegree_ge_of_le_point_pow {k : Type u} [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (x : Spec (.of k) ⟶ C) (hx : x ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    {D : C.IdealSheafData} (hD : D.IsEffectiveCartier) (m : ℕ) (hle : D ≤ x.ker ^ m) :
    (m : ℤ) ≤ LineBundleClass.eulerDegree k (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have : ∀ y : C, IsRegularLocalRing (C.presheaf.stalk y) :=
    isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of k))
  have : IsIntegral C := isIntegral_of_connected_of_isRegularLocalRing_stalk C
  have hdim : topologicalKrullDim C = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim.le)
  have : IsSeparated (C ↘ Spec (.of k)) := (inferInstance : IsProper (C ↘ Spec (.of k))).1
  have : IsClosedImmersion x := Scheme.Hom.isClosedImmersion_of_comp_eq_id x hx
  have htop : SmoothOfRelativeDimension 1 ((⊤ : C.Opens).ι ≫ (C ↘ Spec (.of k))) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) ((⊤ : C.Opens).ι ≫ (C ↘ Spec (.of k))))
  have hxC : x.ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id x hx ⊤ (fun _ _ => Set.mem_univ _)
  have hxm : (x.ker ^ m).IsEffectiveCartier := TauCeti.isEffectiveCartier_pow hxC m
  have hdeg1 : LineBundleClass.eulerDegree k (LineBundleClass.mk hxC.toInvertibleSheaf)⁻¹ = 1 := by
    rw [hxC.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth k x.ker default]
    exact_mod_cast congrFun (Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id x hx) default
  have hdegm : LineBundleClass.eulerDegree k (LineBundleClass.mk hxm.toInvertibleSheaf)⁻¹ = m := by
    rw [LineBundleClass.mk_toInvertibleSheaf_pow hxC m, ← inv_pow,
      LineBundleClass.eulerDegree_pow_of_isIntegral k _ m, hdeg1, mul_one]
  exact hdegm ▸ effectiveCartier_eulerDegree_le_of_le hD hxm hle

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- A rational curve component mapping into the master blowup with finite contact order at least
`k > 0` against the infinity divisor at a complex point has infinity degree at least `k` and
nonnegative sum of infinity and negative-exceptional degrees. -/
theorem masterInfinity_component_degree_bounds
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : Pline ⟶ (masterEquivariantTarget X I).over) :
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Pline).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) S)
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) S) }
    letI : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ g
    let hbl : (Pline).left ⟶ C[X.over, I].blowUp :=
      h.left ≫ eqToHom (masterBlowup_left X.over I)
    let Dinf : C[X.over, I].blowUp.IdealSheafData :=
      (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)).ker
    let q := lat.1.2.1 (masterBlowupCurveEquiv X.over I
      (numericalCurveClassOfMap (masterEquivariantTarget X I).structureMap h.left))
    hbl (genericPoint (Pline).left) ∉ Dinf.support →
    ∀ (x : S ⟶ (Pline).left), x ≫ (Pline).hom = 𝟙 S →
    ∀ (k : ℕ), 0 < k → Dinf.comap hbl ≤ x.ker ^ k →
      (k : ℤ) ≤ q.2 0 ∧ (0 : ℤ) ≤ q.2 0 + q.2 1 := by
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  let : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  let : IsNoetherian (Pline).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) S)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) S) }
  let : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  intro lat hbl Dinf q hgen x hx k hk hle
  let : (Pline).left.Over S := ⟨(Pline).hom⟩
  have : IsProper (Pline).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  have : IsProper ((Pline).left ↘ S) := inferInstanceAs (IsProper (Pline).hom)
  have : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
  have : SmoothOfRelativeDimension 1 ((Pline).left ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Pline).hom)
  have : ConnectedSpace (Pline).left := IrreducibleSpace.connectedSpace _
  have : (Pline).left.IsCurveOver ℂ :=
    BlowupCoefficientRings.blowupStrictFiberProjectiveLineIsCurve (K := ℂ)
  have hXproper : IsProper X.over.hom := IsProjective.isProper
  have hfst : IsProper (fst X.over Pline).left := by
    change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have hXP1 : IsProper (X.over ⊗ Pline).hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  have hπ : IsProper C[X.over, I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian (X.over ⊗ Pline).hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C[X.over, I].blowUpπ ≫ (X.over ⊗ Pline).hom
  have hw : IsProper w := inferInstance
  let : C[X.over, I].blowUp.Over S := ⟨w⟩
  have : IsProper (C[X.over, I].blowUp ↘ S) := inferInstanceAs (IsProper w)
  have hw' : eqToHom (masterBlowup_left X.over I) ≫ w = (masterBlowup X.over I).hom := by
    dsimp only [w]
    rw [← Category.assoc, ← masterBlowupBlowdown_left, ← masterBlowup_hom]
  have hblw : hbl ≫ w = (Pline).hom :=
    (Category.assoc _ _ _).trans ((congrArg (h.left ≫ ·) hw').trans (Over.w h))
  let hDinf : Dinf.IsEffectiveCartier :=
    degenerationInfinityDivisorEffectiveCartier X.over I _ g
  let hE : C[X.over, I].exceptionalDivisor.IsEffectiveCartier := g.deformationCartier
  have hcoord : q = lat.1.2.1 (numericalCurveClassOfMap w hbl) :=
    congrArg lat.1.2.1 (masterBlowupCurveEquiv_numericalCurveClassOfMap X.over I (Pline).left h.left)
  have hpair_eval : ∀ (L : InvertibleSheaf C[X.over, I].blowUp),
      degreeOnNumericalQuotient w L (numericalCurveClassOfMap w hbl) =
        ((InvertibleSheaf.pullback hbl).obj L).eulerDegree ℂ := fun L => by
    rw [numericalCurveClassOfMap_mk, degreeOnNumericalQuotient_mk]
    exact BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing (k := ℂ) hbl hblw L
  have hq0 : q.2 0 =
      ((InvertibleSheaf.pullback hbl).obj hDinf.toInvertibleSheaf.dual).eulerDegree ℂ := by
    rw [hcoord, (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).1]
    have hc := coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply ℂ X.over I r hr
      hcodim _ g (numericalCurveClassOfMap w hbl)
    have h0 : ((coordinates_and_curve_monomials.coordinatesAndCurveMonomials (K := ℂ) ℂ X.over I
        r hr hcodim _ g).2.1 (numericalCurveClassOfMap w hbl)).2 0 =
        degreeOnNumericalQuotient w hDinf.toInvertibleSheaf.dual
          (numericalCurveClassOfMap w hbl) := by
      rw [hc]; rfl
    exact h0.trans (hpair_eval hDinf.toInvertibleSheaf.dual)
  have hq1 : q.2 1 =
      -((InvertibleSheaf.pullback hbl).obj hE.toInvertibleSheaf.dual).eulerDegree ℂ := by
    rw [hcoord, (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).1]
    have hc := coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply ℂ X.over I r hr
      hcodim _ g (numericalCurveClassOfMap w hbl)
    have h1 : ((coordinates_and_curve_monomials.coordinatesAndCurveMonomials (K := ℂ) ℂ X.over I
        r hr hcodim _ g).2.1 (numericalCurveClassOfMap w hbl)).2 1 =
        -degreeOnNumericalQuotient w hE.toInvertibleSheaf.dual
          (numericalCurveClassOfMap w hbl) := by
      rw [hc]; rfl
    exact h1.trans (congrArg Neg.neg (hpair_eval hE.toInvertibleSheaf.dual))
  -- Step 1: `(k : ℤ) ≤ q.2 0`
  have hD' : (Dinf.comap hbl).IsEffectiveCartier := hDinf.comap_of_isIntegral hbl hgen
  have hq0_eq : q.2 0 =
      LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hD'.toInvertibleSheaf)⁻¹ := by
    rw [hq0, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      hDinf.pullback_mk_toInvertibleSheaf hD']
  have hk_le : (k : ℤ) ≤ q.2 0 := by
    rw [hq0_eq]
    exact effectiveCartier_eulerDegree_ge_of_le_point_pow x hx hD' k hle
  refine ⟨hk_le, ?_⟩
  -- Step 2: `0 ≤ q.2 0 + q.2 1`
  let f : C[X.over, I].blowUp ⟶ (Pline).left := C[X.over, I].blowUpπ ≫ (snd X.over Pline).left
  let qline : (Pline).left ⟶ (Pline).left := hbl ≫ f
  let ptZero := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  let ptInf := (scalingActionEndpoint (B := S) (1 : Fin 2)).left
  have hDinf_eq : Dinf = ptInf.ker.comap f :=
    blowupInfinityDivisor_eq_comap_snd X.over I _ g
  have hDinf_qline : Dinf.comap hbl = ptInf.ker.comap qline := by
    rw [hDinf_eq]
    exact (Scheme.IdealSheafData.comap_comp ptInf.ker hbl f).symm
  have : IsSeparated (Pline).hom := (inferInstance : IsProper (Pline).hom).1
  have : IsClosedImmersion x := Scheme.Hom.isClosedImmersion_of_comp_eq_id x hx
  have hx_supp : x default ∈ (x.ker ^ k).support := by
    rw [Scheme.IdealSheafData.support_pow x.ker k hk.ne']
    change x default ∈ (x.ker.support : Set (Pline).left)
    rw [Scheme.Hom.support_ker]
    exact subset_closure ⟨default, rfl⟩
  have hqx_inf : qline (x default) ∈ ptInf.ker.support := by
    have hmem : x default ∈ (Dinf.comap hbl).support :=
      Scheme.IdealSheafData.support_antitone hle hx_supp
    rw [hDinf_qline, Scheme.IdealSheafData.support_comap] at hmem
    exact hmem
  have hdisj : Disjoint (ptZero.ker.support : Set (Pline).left)
      (ptInf.ker.support : Set (Pline).left) := by
    let pr := Limits.pullback.snd (Limits.terminal.from S)
      (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))
    let U := pr ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.X 1)
    have h0U : ptZero ⁻¹ᵁ U = ⊥ := by
      refine (scalingActionEndpoint_preimage_basicOpen 0 1).trans ?_
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Scheme.basicOpen_zero]
    have h1U : ptInf ⁻¹ᵁ U = ⊤ := by
      refine (scalingActionEndpoint_preimage_basicOpen 1 1).trans ?_
      rw [ite_eq_left rfl, Scheme.basicOpen_one]
    have hcl : ∀ i : Fin 2, IsClosedImmersion (scalingActionEndpoint (B := S) i).left := fun i =>
      Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (Over.w (scalingActionEndpoint (B := S) i))
    have hsupp : ∀ i : Fin 2, ((scalingActionEndpoint (B := S) i).left.ker.support :
        Set (Pline).left) = Set.range (scalingActionEndpoint (B := S) i).left := fun i => by
      have := hcl i
      rw [Scheme.Hom.support_ker,
        (scalingActionEndpoint (B := S) i).left.isClosedEmbedding.isClosed_range.closure_eq]
    rw [hsupp 0, hsupp 1, Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have hs : s ∉ ptZero ⁻¹ᵁ U := by rw [h0U]; exact fun h => h
    have ht' : t ∈ ptInf ⁻¹ᵁ U := by rw [h1U]; trivial
    exact hs (show ptZero s ∈ U from ht ▸ ht')
  have hgen0 : qline (genericPoint (Pline).left) ∉ ptZero.ker.support := by
    intro hmem
    have hqx_zero : qline (x default) ∈ ptZero.ker.support :=
      ((genericPoint_specializes (x default)).map qline.continuous).mem_closed
        ptZero.ker.support.isClosed hmem
    exact Set.disjoint_left.mp hdisj hqx_zero hqx_inf
  have hle_exc : ptZero.ker.comap f ≤ C[X.over, I].exceptionalDivisor := by
    change _ ≤ C[X.over, I].comap C[X.over, I].blowUpπ
    rw [Scheme.IdealSheafData.comap_comp]
    refine (Scheme.IdealSheafData.map_gc C[X.over, I].blowUpπ).monotone_l ?_
    refine (Scheme.IdealSheafData.map_gc (snd X.over Pline).left).l_le ?_
    have h1 : C[X.over, I].subschemeι ≫ (snd X.over Pline).left =
        (g.centerIso.hom ≫ I.subschemeι ≫ (toUnit X.over).left) ≫ ptZero := by
      rw [← g.centerIso_over]
      simp only [Category.assoc, ← Over.comp_left, lift_snd]
      rfl
    change _ ≤ (C[X.over, I].subschemeι ≫ (snd X.over Pline).left).ker
    rw [h1]
    exact Scheme.Hom.le_ker_comp _ _
  have hAB : ptZero.ker.comap qline ≤ C[X.over, I].exceptionalDivisor.comap hbl := by
    change ptZero.ker.comap (hbl ≫ f) ≤ C[X.over, I].exceptionalDivisor.comap hbl
    rw [Scheme.IdealSheafData.comap_comp]
    exact (Scheme.IdealSheafData.map_gc hbl).monotone_l hle_exc
  have hgenE : hbl (genericPoint (Pline).left) ∉ C[X.over, I].exceptionalDivisor.support := by
    intro hmem
    refine hgen0 ?_
    have hmem' : genericPoint (Pline).left ∈ (C[X.over, I].exceptionalDivisor.comap hbl).support := by
      rwa [Scheme.IdealSheafData.support_comap]
    have hmem0 := Scheme.IdealSheafData.support_antitone hAB hmem'
    rwa [Scheme.IdealSheafData.support_comap] at hmem0
  have h0C : ptZero.ker.IsEffectiveCartier := scalingActionEndpoint_ker_isEffectiveCartier 0
  have h1C : ptInf.ker.IsEffectiveCartier := scalingActionEndpoint_ker_isEffectiveCartier 1
  have h0' : (ptZero.ker.comap qline).IsEffectiveCartier := h0C.comap_of_isIntegral qline hgen0
  have hE' : (C[X.over, I].exceptionalDivisor.comap hbl).IsEffectiveCartier :=
    hE.comap_of_isIntegral hbl hgenE
  have hle_deg := effectiveCartier_eulerDegree_le_of_le (k := ℂ) h0' hE' hAB
  have hq1_eq : -q.2 1 =
      LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hE'.toInvertibleSheaf)⁻¹ := by
    rw [hq1, neg_neg, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      hE.pullback_mk_toInvertibleSheaf hE']
  have hqline_w : qline ≫ (Pline).hom = (Pline).hom := by
    have hf_w : f ≫ (Pline).hom = w :=
      (Category.assoc _ _ _).trans (congrArg (C[X.over, I].blowUpπ ≫ ·) (Over.w (snd X.over Pline)))
    rw [Category.assoc, hf_w, hblw]
  have hq0_eq0 : LineBundleClass.eulerDegree ℂ (LineBundleClass.mk h0'.toInvertibleSheaf)⁻¹ =
      q.2 0 := by
    have hdeg_end : ∀ (i : Fin 2) (hi : (scalingActionEndpoint (B := S) i).left.ker.IsEffectiveCartier),
        hi.toInvertibleSheaf.dual.eulerDegree ℂ = 1 := fun i hi => by
      rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.inv_mk,
        hi.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth ℂ _ (default : S)]
      have : IsClosedImmersion (scalingActionEndpoint (B := S) i).left :=
        Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (Over.w (scalingActionEndpoint (B := S) i))
      have hsec : (scalingActionEndpoint (B := S) i).left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
        Over.w (scalingActionEndpoint (B := S) i)
      exact_mod_cast congrFun (Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id _ hsec) (default : S)
    have hpair_qline : ∀ (L : InvertibleSheaf (Pline).left),
        degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) L
          (numericalCurveClassOfMap (ProjectiveSpace.toBase (Fin 2) S) qline) =
          ((InvertibleSheaf.pullback qline).obj L).eulerDegree ℂ := fun L => by
      rw [numericalCurveClassOfMap_mk, degreeOnNumericalQuotient_mk]
      exact BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing (k := ℂ) qline hqline_w L
    obtain ⟨m, hm⟩ := masterProjectiveLine_degree_eq_mul_eulerDegree
      (numericalCurveClassOfMap (ProjectiveSpace.toBase (Fin 2) S) qline)
    have h0val : LineBundleClass.eulerDegree ℂ (LineBundleClass.mk h0'.toInvertibleSheaf)⁻¹ =
        degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) h0C.toInvertibleSheaf.dual
          (numericalCurveClassOfMap (ProjectiveSpace.toBase (Fin 2) S) qline) := by
      rw [hpair_qline, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
        h0C.pullback_mk_toInvertibleSheaf h0']
    have h1' : (ptInf.ker.comap qline).IsEffectiveCartier := hDinf_qline ▸ hD'
    have h1val : LineBundleClass.eulerDegree ℂ (LineBundleClass.mk h1'.toInvertibleSheaf)⁻¹ =
        degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) h1C.toInvertibleSheaf.dual
          (numericalCurveClassOfMap (ProjectiveSpace.toBase (Fin 2) S) qline) := by
      rw [hpair_qline, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
        h1C.pullback_mk_toInvertibleSheaf h1']
    have hD1 : LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hD'.toInvertibleSheaf)⁻¹ =
        LineBundleClass.eulerDegree ℂ (LineBundleClass.mk h1'.toInvertibleSheaf)⁻¹ := by
      have key : ∀ (J₁ J₂ : (Pline).left.IdealSheafData) (h₁ : J₁.IsEffectiveCartier)
          (h₂ : J₂.IsEffectiveCartier), J₁ = J₂ →
          LineBundleClass.mk h₁.toInvertibleSheaf = LineBundleClass.mk h₂.toInvertibleSheaf := by
        rintro J₁ _ _ _ rfl; rfl
      rw [key _ _ hD' h1' hDinf_qline]
    rw [h0val, hm h0C.toInvertibleSheaf.dual, hdeg_end 0 h0C, ← hdeg_end 1 h1C,
      ← hm h1C.toInvertibleSheaf.dual, ← h1val, ← hD1, ← hq0_eq]
  rw [hq0_eq0, ← hq1_eq] at hle_deg
  omega

/-- If a genus-zero stable map to the master blowup has a normalized projective-line component
whose pullback of the infinity divisor is nonvanishing generically and has contact order at least
`k > 0` at some complex point, then subtracting `(0, ![k, -k, 0])` from the curve coordinates
remains in the effective monoid. -/
theorem master_infinity_contact_effective_of_normalization
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (masterEquivariantTarget X I).over)} :
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    letI : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ g
    ∀ (F : Stack.GenusZeroStableMap (masterEquivariantTarget X I).over n β (Over.mk (𝟙 S))),
      β ∈ representedStableMapHomologyClasses (masterEquivariantTarget X I).over d →
      ∀ {V : Type} [Fintype V]
        (f : V → (Pline ⟶ (masterEquivariantTarget X I).over)),
      stableMapPointNormalizedFactorization ℂ (masterEquivariantTarget X I).over n
        F.toStableMap.obj V f →
      ∀ (v : V) (x : S ⟶ (Pline).left), x ≫ (Pline).hom = 𝟙 S →
      ∀ (k : ℕ), 0 < k →
        let hbl : (Pline).left ⟶ C[X.over, I].blowUp :=
          (f v).left ≫ eqToHom (masterBlowup_left X.over I)
        let Dinf : C[X.over, I].blowUp.IdealSheafData :=
          (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)).ker
        hbl (genericPoint (Pline).left) ∉ Dinf.support →
        Dinf.comap hbl ≤ x.ker ^ k →
        ∃ e : lat.2.1.1, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
          (0, ![(k : ℤ), -(k : ℤ), 0]) + e.val := by
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  intro lat F hβ V inst f hfac v x hx k hk hbl Dinf hgen hle
  obtain ⟨ha, hb⟩ := masterInfinity_component_degree_bounds X I r hr hcodim g (f v)
    hgen x hx k hk hle
  have hres := master_contact_effective_of_normalization X I r hr hcodim g d F hβ f hfac v k 0 ha hb
  simpa using hres

end HodgeAtoms
