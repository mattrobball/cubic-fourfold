module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.minus_one_curve

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.minus_one_curve_h1_zero
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

/-- Step: a (−1)-curve is isomorphic to `P¹_ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.minus_one_curve_p1_iso"]
theorem HodgeAtoms.minusOneCurveP1Iso
    (S : SmoothProjectiveComplexVariety)
    [ConnectedSpace S.scheme]
    [SmoothOfRelativeDimension 2 S.structureMap]
    (E : Scheme) [IsIntegral E]
    (f : E ⟶ Spec ↧ℂ)
    (i : E ⟶ S.scheme) [IsClosedImmersion i]
    (hOver : i ≫ S.structureMap = f)
    (hDim : topologicalKrullDim E = 1)
    (hMinus :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve
        ℂ S.scheme S.structureMap E f i hOver hDim) :
    ∃ ι : TauCeti.AlgebraicGeometry.projectiveLine ℂ ≅ E,
      ι.hom ≫ f = (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec ↧ℂ) := by
  let : E.Over (Spec ↧ℂ) := ⟨f⟩
  have : IsProper f := hOver ▸ (inferInstance : IsProper (i ≫ S.structureMap))
  have : E.IsCurveOver ℂ := Scheme.isCurveOver_iff.mpr ⟨inferInstance, ‹IsProper f›, hDim⟩
  have hH1 := HodgeAtoms.minusOneCurveH1Zero S E f i hOver hDim hMinus
  have : Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial E).obj 1) :=
    (Scheme.Modules.trivialCohomologyBaseLinearEquiv ℂ E 1).toEquiv.subsingleton_congr.mpr hH1
  have hGenus : E.genus ℂ = 0 := by
    rw [Scheme.genus_def]
    exact Module.finrank_zero_of_subsingleton
  let N := (E.fromSpecStalk (genericPoint E)).normalization
  let ν : N ⟶ E := (E.fromSpecStalk (genericPoint E)).fromNormalization
  let : N.Over (Spec ↧ℂ) := ⟨ν ≫ f⟩
  have : ν.IsOver (Spec ↧ℂ) := ⟨rfl⟩
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (E ↘ Spec ↧ℂ)
  have : N.IsCurveOver ℂ := Scheme.IsCurveOver.isCurveOver_normalization ℂ
  have hConstants : Function.Surjective (Scheme.Modules.baseRingToGlobalSections ℂ N) := by
    intro s
    obtain ⟨r, hr⟩ :=
      (N.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace ℂ).surjective s
    refine ⟨(Scheme.ΓSpecIso (.of ℂ)).hom r, ?_⟩
    simpa only [Scheme.Modules.baseRingToGlobalSections_apply, Iso.hom_inv_id_apply] using hr
  have : IsRegular E := by
    apply (Scheme.IsCurveOver.isRegular_iff_genus_eq_genus_normalization ℂ hConstants).2
    have hle := Scheme.genus_le_of_isModification ℂ ν
    rw [hGenus] at hle ⊢
    exact (Nat.eq_zero_of_le_zero hle).symm
  have : ∀ x : CodimensionOnePoint E, IsDiscreteValuationRing (E.presheaf.stalk (x : E)) :=
    fun _ => inferInstance
  have : CompactSpace E := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨x, -, hx⟩ := IsClosed.exists_closed_singleton (S := (Set.univ : Set E))
    isClosed_univ Set.univ_nonempty
  let p := (pointEquivClosedPoint f).symm ⟨x, hx⟩
  obtain ⟨e, he⟩ := E.exists_iso_projectiveLine_of_genus_eq_zero_of_section (k := ℂ)
    Module.finrank_zero_of_subsingleton p.2
  refine ⟨e.symm, ?_⟩
  exact (Iso.inv_comp_eq e).2 he.comp_over.symm
