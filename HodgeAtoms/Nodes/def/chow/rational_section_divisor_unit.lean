module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import HodgeAtoms.Nodes.«def».chow.unit_rationalFunction_eq_germ
import HodgeAtoms.Nodes.«def».chow.unit_trivializationGeneratorRationalUnit_self
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor

/-!
# The divisor of a rational function as a rational section of `𝒪_W`

On an integral locally Noetherian scheme `W`, a nonzero rational function `r` is a nonzero rational
section of the structure sheaf: on a dense open where `r` is a regular unit, it trivializes `𝒪_W`.
The divisor of that rational section is the principal divisor `div(r)`. Proof open.
-/

public section

open AlgebraicGeometry CategoryTheory Order AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry

/-- **`div_{𝒪_W}(r) = div(r)`.** For a nonzero rational function `r` on an integral locally
Noetherian scheme `W`, there is a rank-one trivialization `t` of `𝒪_W` on a dense open `V` whose
distinguished basis section represents `r` in the function field, and whose divisor is the
principal divisor of `r`. -/
@[blueprint "def.chow.rational_section_divisor_unit"]
theorem exists_rationalSectionDivisor_unit_eq_div {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (r : W.functionFieldˣ) :
    ∃ (V : W.Opens) (t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅
        (_root_.SheafOfModules.unit W.ringCatSheaf).over V) (hV : Dense (V : Set W)),
      (letI : Nonempty V := by
         obtain ⟨x, hx⟩ := hV.nonempty
         exact ⟨⟨x, hx⟩⟩
       AlgebraicGeometry.Scheme.Modules.trivializationGeneratorRationalUnit _
        (TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over V)) hV t :
          W.functionFieldˣ) = r ∧
      rationalSectionDivisor _ t hV = AlgebraicCycle.div r := by
  obtain ⟨V, hVAff, a, hVne, har, ha⟩ :=
    exists_isUnit_germ_eq W (r : W.functionField) r.ne_zero
  haveI : Nonempty V := hVne
  have hVdense : Dense (V : Set W) :=
    V.isOpen.dense ⟨genericPoint W, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V⟩
  let Mw : W.Modules := _root_.SheafOfModules.unit W.ringCatSheaf
  have hVnv : V ≤ Mw.nonvanishingLocus a := by
    apply (AlgebraicGeometry.Scheme.Modules.le_nonvanishingLocus_iff (M := Mw) a (𝟙 V)).2
    intro W' j
    let aW := W.presheaf.map (j ≫ 𝟙 V).op a
    have hu : IsUnit aW := IsUnit.map _ ha
    change Function.Bijective (fun q => q * aW)
    constructor
    · intro x y hxy
      change x * aW = y * aW at hxy
      have hxy' : x * (hu.unit : Γ(W, W')) = y * (hu.unit : Γ(W, W')) := by
        rw [← hu.unit_spec] at hxy
        exact hxy
      calc
        x = (x * (hu.unit : Γ(W, W'))) * (↑(hu.unit⁻¹) : Γ(W, W')) := by
          simp [mul_assoc]
        _ = (y * (hu.unit : Γ(W, W'))) * (↑(hu.unit⁻¹) : Γ(W, W')) := by rw [hxy']
        _ = y := by simp [mul_assoc]
    · intro y
      refine ⟨y * (↑(hu.unit⁻¹) : Γ(W, W')), ?_⟩
      calc
        (y * (↑(hu.unit⁻¹) : Γ(W, W'))) * aW =
            (y * (↑(hu.unit⁻¹) : Γ(W, W'))) * (hu.unit : Γ(W, W')) :=
          congrArg (fun z => (y * (↑(hu.unit⁻¹) : Γ(W, W'))) * z) hu.unit_spec.symm
        _ = y := by simp [mul_assoc]
  obtain ⟨t, hsec⟩ := HodgeAtoms.exists_trivialization_generator_eq Mw a hVnv
  let t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅
      (_root_.SheafOfModules.unit W.ringCatSheaf).over V := t
  haveI : Nonempty (⊤ : W.Opens) := ⟨⟨genericPoint W, Set.mem_univ _⟩⟩
  let e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over (⊤ : W.Opens)) PUnit ≅
      Mw.over ⊤ := TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over ⊤)
  have htop : Dense ((⊤ : W.Opens) : Set W) := by
    simpa using (dense_univ : Dense (Set.univ : Set W))
  have hgen :
      AlgebraicGeometry.Scheme.Modules.trivializationGeneratorRationalUnit Mw
        (TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over V)) hVdense t = r := by
    apply Units.ext
    rw [AlgebraicGeometry.Scheme.Modules.coe_trivializationGeneratorRationalUnit Mw
      (TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over V)) hVdense t, hsec,
      ← har]
    exact rationalFunction_unit_eq_germ hVdense a
  have hgenTop : AlgebraicGeometry.Scheme.Modules.trivializationGeneratorRationalUnit
      Mw e htop t = r := by
    apply Units.ext
    rw [AlgebraicGeometry.Scheme.Modules.coe_trivializationGeneratorRationalUnit Mw e htop t,
      hsec, ← har]
    exact rationalFunction_unit_eq_germ htop a
  have hdiv : rationalSectionDivisor _ t hVdense = AlgebraicCycle.div r := by
    have hself_e := trivializationGeneratorRationalUnit_self Mw e htop
    have hself_t := trivializationGeneratorRationalUnit_self Mw t hVdense
    have hcan : rationalSectionDivisor Mw e htop = 0 := by
      ext x
      rw [rationalSectionDivisor_apply Mw e htop e (by simp), hself_e]
      simp
    have key : ∀ (V' : W.Opens) [Nonempty V']
        (t' : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V') PUnit ≅ Mw.over V'),
        trivializationGeneratorRationalUnit Mw e htop t' *
            trivializationGeneratorRationalUnit Mw t hVdense e =
          trivializationGeneratorRationalUnit Mw t hVdense t' *
            trivializationGeneratorRationalUnit Mw e htop e := by
      intro V' _ t'
      obtain ⟨u, hu, -⟩ :=
        existsUnique_map_trivializationGenerator_eq_smul Mw t' e
          (𝟙 V') (homOfLE le_top)
      have h₁ := congrArg (rationalFunction Mw e htop V') hu
      have h₂ := congrArg (rationalFunction Mw t hVdense V') hu
      rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
        ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit]
        at h₁ h₂
      ext
      rw [Units.val_mul, Units.val_mul, h₁, h₂]
      ring
    have hk := key V t
    rw [hgenTop, hself_t, hself_e] at hk
    have hk' : r * trivializationGeneratorRationalUnit Mw t hVdense e = 1 := by
      simpa using hk
    have hrev : trivializationGeneratorRationalUnit Mw t hVdense e = r⁻¹ := by
      calc
        trivializationGeneratorRationalUnit Mw t hVdense e =
            1 * trivializationGeneratorRationalUnit Mw t hVdense e := by simp
        _ = (r⁻¹ * r) * trivializationGeneratorRationalUnit Mw t hVdense e := by simp
        _ = r⁻¹ * (r * trivializationGeneratorRationalUnit Mw t hVdense e) := by
          simp [mul_assoc]
        _ = r⁻¹ := by rw [hk']; simp
    let f : W.functionFieldˣ :=
      trivializationGeneratorRationalUnit Mw e htop e *
        (trivializationGeneratorRationalUnit Mw t hVdense e)⁻¹
    have hf : f = r := by
      dsimp [f]
      rw [hself_e, hrev]
      simp
    have hcycle : rationalSectionDivisor Mw t hVdense =
        rationalSectionDivisor Mw e htop + AlgebraicCycle.div f := by
      ext x
      obtain ⟨V', t', hxV'⟩ := exists_mem_trivialization Mw x
      haveI : Nonempty V' := ⟨⟨x, hxV'⟩⟩
      have hkx := key V' t'
      have hinv : (trivializationGeneratorRationalUnit Mw t hVdense t')⁻¹ =
          (trivializationGeneratorRationalUnit Mw e htop t')⁻¹ * f := by
        have hd : trivializationGeneratorRationalUnit Mw t hVdense t' =
            trivializationGeneratorRationalUnit Mw e htop t' *
              trivializationGeneratorRationalUnit Mw t hVdense e *
                (trivializationGeneratorRationalUnit Mw e htop e)⁻¹ := by
          rw [hkx, mul_inv_cancel_right]
        rw [hd]
        simp only [mul_inv_rev, inv_inv]
        dsimp [f]
        ac_rfl
      rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, AlgebraicCycle.div_apply,
        rationalSectionDivisor_apply Mw t hVdense t' hxV',
        rationalSectionDivisor_apply Mw e htop t' hxV', hinv, Units.val_mul,
        Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _)]
    calc
      rationalSectionDivisor Mw t hVdense =
          rationalSectionDivisor Mw e htop + AlgebraicCycle.div f := hcycle
      _ = AlgebraicCycle.div r := by rw [hcan, hf]; simp
  exact ⟨V, t, hVdense, hgen, hdiv⟩

end HodgeAtoms.Chow
