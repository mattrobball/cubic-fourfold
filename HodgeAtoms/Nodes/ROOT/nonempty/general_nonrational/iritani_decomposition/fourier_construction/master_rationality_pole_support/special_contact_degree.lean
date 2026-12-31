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
import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_divisor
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
import Hironaka.Resolution.Algebraic.MaximalContact.Transform
import Hironaka.Resolution.Algebraic.MaximalContact.AgreeOnBlowUp
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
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

private theorem effectiveCartier_eulerDegree_le_of_le_aux {k : Type u} [Field k] {C : Scheme.{u}}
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

private theorem effectiveCartier_eulerDegree_ge_of_le_point_pow_aux {k : Type u} [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [C.IsCurveOver k]
    (x : Spec (.of k) ⟶ C) (hx : x ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    {D : C.IdealSheafData} (hD : D.IsEffectiveCartier) (m : ℕ) (hle : D ≤ x.ker ^ m) :
    (m : ℤ) ≤ LineBundleClass.eulerDegree k (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ := by
  have : IsProper (C ↘ Spec (.of k)) := ⟨⟩
  have : ConnectedSpace C := IrreducibleSpace.connectedSpace C
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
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
  exact hdegm ▸ effectiveCartier_eulerDegree_le_of_le_aux hD hxm hle

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Wbl[" X "," I "]" => Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- A rational curve component mapping into the master blowup with finite contact order at least
`k > 0` against the special divisor `X̃` at a complex point has nonnegative infinity degree
`0 ≤ q.2 0` and sum of infinity and negative-exceptional degrees at least `k`: `k ≤ q.2 0 + q.2 1`.
This holds even if the component lies inside the exceptional divisor `D̂`. -/
theorem masterSpecial_component_degree_bounds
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
    let Dsp : C[X.over, I].blowUp.IdealSheafData :=
      (g.special.left ≫ eqToHom (masterBlowup_left X.over I)).ker
    let q := lat.1.2.1 (masterBlowupCurveEquiv X.over I
      (numericalCurveClassOfMap (masterEquivariantTarget X I).structureMap h.left))
    hbl (genericPoint (Pline).left) ∉ Dsp.support →
    ∀ (x : S ⟶ (Pline).left), x ≫ (Pline).hom = 𝟙 S →
    ∀ (k : ℕ), 0 < k → Dsp.comap hbl ≤ x.ker ^ k →
      (0 : ℤ) ≤ q.2 0 ∧ (k : ℤ) ≤ q.2 0 + q.2 1 := by
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  let : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  let : IsNoetherian (Pline).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) S)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) S) }
  let : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  intro lat hbl Dsp q hgen x hx k hk hle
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
  -- Smoothness dimensions from support charts.
  let Hch := masterBorelSupportCharts X.over I r hr hcodim g
  let d := Hch.choose
  let smooth := Hch.choose_spec.choose_spec.choose_spec.2.2
  have hsmX : SmoothOfRelativeDimension (d + r) X.over.hom := smooth.choose
  have hsmXt : SmoothOfRelativeDimension (d + r) (I.blowUpπ ≫ X.over.hom) :=
    smooth.choose_spec.choose
  have hsmW : SmoothOfRelativeDimension (d + r + 1) (masterBlowup X.over I).hom :=
    smooth.choose_spec.choose_spec.choose_spec.choose
  have hwbl : SmoothOfRelativeDimension (d + r + 1) Wbl[X.over, I].hom := by
    have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r + 1)) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    let : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r + 1)) :=
      hloc.toRespects
    have h1 : (masterBlowupIso X.over I).inv.left ≫ (masterBlowup X.over I).hom =
        Wbl[X.over, I].hom := Over.w (masterBlowupIso X.over I).inv
    rw [← h1]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension (d + r + 1)) (masterBlowupIso X.over I).inv.left
      (masterBlowup X.over I).hom).2 hsmW
  -- Divisor factorization `E * Dsp = ptZero.ker.comap f` on `Wbl`.
  let f : C[X.over, I].blowUp ⟶ (Pline).left := C[X.over, I].blowUpπ ≫ (snd X.over Pline).left
  let qline : (Pline).left ⟶ (Pline).left := hbl ≫ f
  let ptZero := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  let ptInf := (scalingActionEndpoint (B := S) (1 : Fin 2)).left
  let ε : 𝟙_ (Over S) ⟶ Pline := scalingActionEndpoint (B := S) (0 : Fin 2)
  let sl : X.over ⟶ X.over ⊗ Pline := lift (𝟙 X.over) (toUnit X.over ≫ ε)
  let H : (X.over ⊗ Pline).left.IdealSheafData := sl.left.ker
  let Dst : C[X.over, I].blowUp.IdealSheafData := H.strictTransform C[X.over, I]
  have hDsp_eq : Dsp = Dst := by
    dsimp only [Dsp, Dst]
    rw [g.special_eq, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  have hDsp : Dsp.IsEffectiveCartier := by
    obtain ⟨hD, _⟩ := masterSpecial_lineBundleClass_pullback X.over I g (d + r)
    have hj : (g.special ≫ (masterBlowupIso X.over I).hom).left =
        g.special.left ≫ eqToHom (masterBlowup_left X.over I) := by
      rw [Over.comp_left, masterBlowupIso_hom_left]
    rw [hj] at hD
    exact hD
  have hH_mul : C[X.over, I].exceptionalDivisor * Dsp = ptZero.ker.comap f := by
    have : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
      projective_space_smooth_relative_dimension 1
    have : SmoothOfRelativeDimension 1 (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S)) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
        (IsPullback.of_hasPullback X.over.hom (ProjectiveSpace.toBase (Fin 2) S)).flip inferInstance
    have : SmoothOfRelativeDimension (d + r + 1) (X.over ⊗ Pline).hom := by
      change SmoothOfRelativeDimension (d + r + 1)
        (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S) ≫ X.over.hom)
      rw [Nat.add_comm]
      exact smoothOfRelativeDimension_comp (n := 1) (m := d + r) _ _
    have hslfst : sl.left ≫ (fst X.over Pline).left = 𝟙 X.over.left := by
      rw [← Over.comp_left, lift_fst]; rfl
    have hslsnd : sl.left ≫ (snd X.over Pline).left = X.over.hom ≫ ε.left := by
      rw [← Over.comp_left, lift_snd, Over.comp_left]; rfl
    have : IsClosedImmersion sl.left := by
      have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
      have : IsSeparated (fst X.over Pline).left :=
        inferInstanceAs (IsSeparated (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S)))
      have : IsClosedImmersion (sl.left ≫ (fst X.over Pline).left) := by
        rw [hslfst]; infer_instance
      exact IsClosedImmersion.of_comp sl.left (fst X.over Pline).left
    have : SmoothOfRelativeDimension (d + r) (sl.left ≫ (X.over ⊗ Pline).hom) := by
      have h' : sl.left ≫ (X.over ⊗ Pline).hom = X.over.hom := Over.w sl
      rw [h']; infer_instance
    have hHsm := isSmoothDivisor_ker_of_smoothOfRelativeDimension (X.over ⊗ Pline).hom (d + r) sl.left
    have hHC : H ≤ C[X.over, I] := by
      let i : Over.mk (I.subschemeι ≫ X.over.hom) ⟶ X.over := Over.homMk I.subschemeι rfl
      have h' : i ⊗ₘ ε = (ρ_ _).hom ≫ i ≫ sl := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [tensorHom_fst, Category.assoc, Category.assoc, lift_fst, Category.comp_id,
            rightUnitor_hom]
        · rw [tensorHom_snd, Category.assoc, Category.assoc, lift_snd, ← Category.assoc i,
            ← Category.assoc, toUnit_unique ((ρ_ _).hom ≫ i ≫ toUnit X.over) (snd _ _)]
      have h'' : (i ⊗ₘ ε).left = (((ρ_ _).hom ≫ i).left) ≫ sl.left := by
        rw [h', ← Over.comp_left, Category.assoc]
      rw [masterBlowupCentre_def]
      change H ≤ (i ⊗ₘ ε).left.ker
      rw [h'']
      exact Scheme.Hom.le_ker_comp _ _
    have hCsm : Smooth ((C[X.over, I]).subschemeι ≫ (X.over ⊗ Pline).hom) := by
      have h' : (C[X.over, I]).subschemeι ≫ (X.over ⊗ Pline).hom =
          g.centerIso.hom ≫ (I.subschemeι ≫ X.over.hom) := by
        rw [← g.centerIso_over, Category.assoc, Category.assoc]
        exact congrArg (fun φ => g.centerIso.hom ≫ I.subschemeι ≫ φ) (Over.w sl)
      rw [h']; infer_instance
    have hmul : C[X.over, I].exceptionalDivisor * Dst = H.comap C[X.over, I].blowUpπ := by
      have h1 : Dst = H.markedTransform C[X.over, I] 1 :=
        Scheme.IdealSheafData.strictTransform_eq_markedTransform_one (k := ℂ) (X.over ⊗ Pline).hom
          (d + r + 1) C[X.over, I] hCsm H hHsm.1 hHC
      rw [h1]
      exact Scheme.IdealSheafData.exceptionalDivisor_mul_markedTransform_one hHC
    have : IsClosedImmersion ε.left :=
      Scheme.Hom.isClosedImmersion_of_comp_eq_id ε.left (Over.w ε)
    have hsq : IsPullback sl.left X.over.hom (snd X.over Pline).left ε.left := by
      have hr' : IsPullback (fst X.over Pline).left (snd X.over Pline).left X.over.hom
          (ProjectiveSpace.toBase (Fin 2) S) :=
        IsPullback.of_hasPullback X.over.hom (ProjectiveSpace.toBase (Fin 2) S)
      have hε : ε.left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := Over.w ε
      have ho : IsPullback (sl.left ≫ (fst X.over Pline).left) X.over.hom X.over.hom
          (ε.left ≫ ProjectiveSpace.toBase (Fin 2) S) := by
        rw [hslfst, hε]
        exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
      exact IsPullback.of_right ho hslsnd hr'
    have hHI0 : H = ptZero.ker.comap (snd X.over Pline).left :=
      Scheme.IdealSheafData.ker_eq_comap_of_isPullback ε.left hsq
    rw [hDsp_eq, hmul, hHI0, Scheme.IdealSheafData.comap_comp]
  -- Evaluate `q.2 0` and `q.2 1` via Euler degrees on `ℙ¹`.
  let Dinf : C[X.over, I].blowUp.IdealSheafData :=
    (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)).ker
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
  -- Step 1: `0 ≤ q.2 0` because `hbl (x default) ∈ Dsp ⊆ X × 0`, disjoint from `X_∞`.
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
  have hqx_zero : qline (x default) ∈ ptZero.ker.support := by
    have hmem : x default ∈ (Dsp.comap hbl).support :=
      Scheme.IdealSheafData.support_antitone hle hx_supp
    rw [Scheme.IdealSheafData.support_comap] at hmem
    have hle0 : ptZero.ker.comap f ≤ Dsp := by
      rw [← hH_mul]
      intro U
      change C[X.over, I].exceptionalDivisor.ideal U * Dsp.ideal U ≤ Dsp.ideal U
      exact Ideal.mul_le.mpr fun a _ _ hb => Ideal.mul_mem_left _ a hb
    have hmem0 := Scheme.IdealSheafData.support_antitone hle0 hmem
    rw [Scheme.IdealSheafData.support_comap] at hmem0
    exact hmem0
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
    rintro _ ⟨s, rfl⟩ ⟨t', ht'⟩
    have hs : s ∉ ptZero ⁻¹ᵁ U := by rw [h0U]; exact fun h => h
    have ht'' : t' ∈ ptInf ⁻¹ᵁ U := by rw [h1U]; exact trivial
    exact hs (show ptZero s ∈ U from ht' ▸ ht'')
  have hgen_inf : hbl (genericPoint (Pline).left) ∉ Dinf.support := by
    intro hmem
    have hmem_q : qline (genericPoint (Pline).left) ∈ ptInf.ker.support := by
      rw [hDinf_eq, Scheme.IdealSheafData.support_comap] at hmem
      exact hmem
    have hclosed : IsClosed ((qline ⁻¹' (ptInf.ker.support : Set (Pline).left))) :=
      ptInf.ker.support.isClosed.preimage qline.continuous
    have hspec : x default ∈ qline ⁻¹' (ptInf.ker.support : Set (Pline).left) :=
      (genericPoint_specializes (x default)).mem_closed hclosed hmem_q
    exact Set.disjoint_left.mp hdisj hqx_zero hspec
  have hDinf' : (Dinf.comap hbl).IsEffectiveCartier := hDinf.comap_of_isIntegral hbl hgen_inf
  have hq0_nonneg : (0 : ℤ) ≤ q.2 0 := by
    have hq0_eq : q.2 0 =
        LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hDinf'.toInvertibleSheaf)⁻¹ := by
      rw [hq0, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
        hDinf.pullback_mk_toInvertibleSheaf hDinf']
    rw [hq0_eq]
    have := SmoothOfRelativeDimension.smooth 1 ((Pline).left ↘ S)
    have : IsLocallyNoetherian (Pline).left :=
      LocallyOfFiniteType.isLocallyNoetherian ((Pline).left ↘ S)
    have hdim : topologicalKrullDim (Pline).left = 1 :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension ((Pline).left ↘ S)
    have : RelativeDimensionLE 1 ((Pline).left ↘ S) :=
      (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim.le)
    have : IsFinite ((Dinf.comap hbl).subschemeι ≫ (Pline).left ↘ S) :=
      hDinf'.isFinite_subschemeι_comp
    rw [hDinf'.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth ℂ (Dinf.comap hbl) default]
    exact Int.natCast_nonneg _
  refine ⟨hq0_nonneg, ?_⟩
  -- Step 2: `k ≤ q.2 0 + q.2 1` via the global Picard identity `O_W(H) = O_W(E) ⊗ O_W(Dsp)`.
  have hDsp' : (Dsp.comap hbl).IsEffectiveCartier := hDsp.comap_of_isIntegral hbl hgen
  have hk_le : (k : ℤ) ≤
      LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hDsp'.toInvertibleSheaf)⁻¹ :=
    effectiveCartier_eulerDegree_ge_of_le_point_pow_aux x hx hDsp' k hle
  have hHπ : (ptZero.ker.comap f).IsEffectiveCartier :=
    hH_mul ▸ TauCeti.isEffectiveCartier_mul hE hDsp
  have hpic_split : LineBundleClass.mk hHπ.toInvertibleSheaf =
      LineBundleClass.mk hE.toInvertibleSheaf * LineBundleClass.mk hDsp.toInvertibleSheaf := by
    have hprod := TauCeti.isEffectiveCartier_mul hE hDsp
    have hcongr : ∀ {A B : C[X.over, I].blowUp.IdealSheafData} (hA : A.IsEffectiveCartier)
        (hB : B.IsEffectiveCartier), A = B →
        LineBundleClass.mk hA.toInvertibleSheaf = LineBundleClass.mk hB.toInvertibleSheaf := by
      rintro A _ hA hB rfl; rfl
    exact (hcongr hHπ hprod hH_mul.symm).trans (LineBundleClass.mk_toInvertibleSheaf_mul hE hDsp)
  have h0C : ptZero.ker.IsEffectiveCartier := scalingActionEndpoint_ker_isEffectiveCartier 0
  have h1C : ptInf.ker.IsEffectiveCartier := scalingActionEndpoint_ker_isEffectiveCartier 1
  have hHπ_pull : LineBundleClass.mk hHπ.toInvertibleSheaf =
      LineBundleClass.pullback f (LineBundleClass.mk h0C.toInvertibleSheaf) :=
    (h0C.pullback_mk_toInvertibleSheaf hHπ).symm
  have hDinf_pull : LineBundleClass.mk hDinf.toInvertibleSheaf =
      LineBundleClass.pullback f (LineBundleClass.mk h1C.toInvertibleSheaf) := by
    have h1f : (ptInf.ker.comap f).IsEffectiveCartier := hDinf_eq ▸ hDinf
    have hcongr : ∀ {A B : C[X.over, I].blowUp.IdealSheafData} (hA : A.IsEffectiveCartier)
        (hB : B.IsEffectiveCartier), A = B →
        LineBundleClass.mk hA.toInvertibleSheaf = LineBundleClass.mk hB.toInvertibleSheaf := by
      rintro A _ hA hB rfl; rfl
    exact (hcongr hDinf h1f hDinf_eq).trans (h1C.pullback_mk_toInvertibleSheaf h1f).symm
  have hqline_w : qline ≫ (Pline).hom = (Pline).hom := by
    have hf_w : f ≫ (Pline).hom = w :=
      (Category.assoc _ _ _).trans (congrArg (C[X.over, I].blowUpπ ≫ ·) (Over.w (snd X.over Pline)))
    rw [Category.assoc, hf_w, hblw]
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
  have hH_eq_q0 :
      LineBundleClass.eulerDegree ℂ (LineBundleClass.pullback hbl
        (LineBundleClass.mk hHπ.toInvertibleSheaf)⁻¹) = q.2 0 := by
    have h0val : LineBundleClass.eulerDegree ℂ (LineBundleClass.pullback hbl
        (LineBundleClass.mk hHπ.toInvertibleSheaf)⁻¹) =
        degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) h0C.toInvertibleSheaf.dual
          (numericalCurveClassOfMap (ProjectiveSpace.toBase (Fin 2) S) qline) := by
      rw [hpair_qline, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.inv_mk, hHπ_pull, LineBundleClass.pullback_inv,
        LineBundleClass.pullback_inv, LineBundleClass.pullback_comp]
    have h1val : q.2 0 =
        degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) h1C.toInvertibleSheaf.dual
          (numericalCurveClassOfMap (ProjectiveSpace.toBase (Fin 2) S) qline) := by
      rw [hpair_qline, hq0, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
        ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
        ← LineBundleClass.inv_mk, hDinf_pull, LineBundleClass.pullback_inv,
        LineBundleClass.pullback_inv, LineBundleClass.pullback_comp]
    rw [h0val, h1val, hm h0C.toInvertibleSheaf.dual, hm h1C.toInvertibleSheaf.dual,
      hdeg_end 0 h0C, hdeg_end 1 h1C]
  have hE_eq_q1 :
      LineBundleClass.eulerDegree ℂ (LineBundleClass.pullback hbl
        (LineBundleClass.mk hE.toInvertibleSheaf)⁻¹) = -q.2 1 := by
    rw [hq1, neg_neg, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk]
  have hDsp_eq_deg :
      LineBundleClass.eulerDegree ℂ (LineBundleClass.pullback hbl
        (LineBundleClass.mk hDsp.toInvertibleSheaf)⁻¹) =
      LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hDsp'.toInvertibleSheaf)⁻¹ := by
    rw [LineBundleClass.pullback_inv, hDsp.pullback_mk_toInvertibleSheaf hDsp']
  have hsum_eq : q.2 0 = -q.2 1 +
      LineBundleClass.eulerDegree ℂ (LineBundleClass.mk hDsp'.toInvertibleSheaf)⁻¹ := by
    rw [← hH_eq_q0, ← hE_eq_q1, ← hDsp_eq_deg, hpic_split, mul_inv, mul_comm,
      LineBundleClass.pullback_mul, LineBundleClass.eulerDegree_mul_of_smooth]
    exact add_comm _ _
  omega

/-- If a genus-zero stable map to the master blowup has a normalized projective-line component
whose pullback of the special divisor `X̃` is nonvanishing generically and has contact order at
least `k > 0` at some complex point, then subtracting `(0, ![0, k, 0])` from the curve coordinates
remains in the effective monoid. -/
theorem master_special_contact_effective_of_normalization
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
        let Dsp : C[X.over, I].blowUp.IdealSheafData :=
          (g.special.left ≫ eqToHom (masterBlowup_left X.over I)).ker
        hbl (genericPoint (Pline).left) ∉ Dsp.support →
        Dsp.comap hbl ≤ x.ker ^ k →
        ∃ e : lat.2.1.1, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
          (0, ![0, (k : ℤ), 0]) + e.val := by
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  intro lat F hβ V inst f hfac v x hx k hk hbl Dsp hgen hle
  obtain ⟨ha, hb⟩ := masterSpecial_component_degree_bounds X I r hr hcodim g (f v)
    hgen x hx k hk hle
  have hres := master_contact_effective_of_normalization X I r hr hcodim g d F hβ f hfac v 0 k ha hb
  simpa using hres

end HodgeAtoms
