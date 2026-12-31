module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection

public section

open AlgebraicGeometry CategoryTheory Limits
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic universal cubic fiber at a complex point represented by `F`
is the fixed cubic, over `Spec ℂ` and over the ambient `ℙ⁵_ℂ` in both directions.

The only held proof is specialization of the universal defining ideal along `[F]`.
It is the fiberwise consequence of the evaluation-section chart calculation in
`chart_ideal_eq_zero_scheme` (held item 516). All isomorphism data, the inverse
identities, and compatibility with the two closed immersions use the existing
ideal-sheaf and closed-immersion API. No smoothness assumption is needed. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_scheme_iso"]
noncomputable def «def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : HodgeAtoms.IsCubicFormPoint F hhom b) :
    { e : Over.mk (pullback.snd
        «def.parameter_space_of_cubics.universal_hypersurface».hom b) ≅
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 //
      e.hom.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom =
        pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
          HodgeAtoms.universalAmbientProjection ∧
      e.inv.left ≫ pullback.fst
          «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
            HodgeAtoms.universalAmbientProjection =
        HodgeAtoms.cubicHypersurfaceInclusion F hF hhom } := by
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
  let U := «def.parameter_space_of_cubics.universal_hypersurface»
  let X := Over.mk (pullback.snd U.hom b)
  let H := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let iF : H.left ⟶ P5.left := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
  let iU : U.left ⟶ pullback PV.hom P5.hom := by
    unfold U «def.parameter_space_of_cubics.universal_hypersurface»
    exact Scheme.IdealSheafData.subschemeι _
  have hiU : IsClosedImmersion iU := by
    change IsClosedImmersion (Scheme.IdealSheafData.subschemeι _)
    infer_instance
  letI := hiU
  letI := private_decl% (HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom)
  have hiU_fst : iU ≫ pullback.fst PV.hom P5.hom = U.hom := rfl
  have hiU_snd : iU ≫ pullback.snd PV.hom P5.hom =
      HodgeAtoms.universalAmbientProjection := rfl
  let s : SplitEpi PV.hom := ⟨b, hb.1⟩
  let g : P5.left ⟶ pullback PV.hom P5.hom := (s.pullback P5.hom).section_
  let j : X.left ⟶ P5.left :=
    pullback.fst U.hom b ≫ HodgeAtoms.universalAmbientProjection
  have hj_base : j ≫ P5.hom = X.hom := by
    change (pullback.fst U.hom b ≫ iU ≫ pullback.snd PV.hom P5.hom) ≫
      P5.hom = pullback.snd U.hom b
    rw [Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc iU, hiU_fst, pullback.condition_assoc, hb.1,
      Category.comp_id]
  have hcomm : j ≫ g = pullback.fst U.hom b ≫ iU := by
    apply pullback.hom_ext
    · simp only [Category.assoc, g, s.pullback_section_fst]
      rw [← Category.assoc, hj_base]
      exact (pullback.condition (f := U.hom) (g := b)).symm
    · simp only [Category.assoc, g, (s.pullback P5.hom).id, Category.comp_id]
      exact congrArg (fun f => pullback.fst U.hom b ≫ f) hiU_snd.symm
  have hcart : IsPullback j (pullback.fst U.hom b) g iU := by
    apply IsPullback.of_right (h₁₂ := P5.hom) (h₂₂ := pullback.fst PV.hom P5.hom)
    · rw [hj_base, hiU_fst]
      exact (IsPullback.of_hasPullback U.hom b).flip
    · exact hcomm
    · exact (s.isPullback_pullback_section P5.hom).flip
  let I := iU.ker
  let J := I.comap g
  -- The one held Prop: specialization of the universal cubic ideal is (F).
  -- Its source is item 516, chart_ideal_eq_zero_scheme; this is not an Iso existence claim.
  have hIdeal : J = iF.ker := by
    simpa only [J, I] using
      «def.cubic_fourfold.fiber_identification.fiber_ideal_specialization»
        F hF hhom b hb
  let eU : U.left ≅ I.subscheme := asIso iU.toImage
  let ePB : pullback g iU ≅ pullback g I.subschemeι :=
    asIso (pullback.map g iU g I.subschemeι (𝟙 _) eU.hom (𝟙 _)
      (by simp) (by simp [eU, I]))
  have hker : iF.ker = J.subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hIdeal]
  letI : IsClosedImmersion J.subschemeι := by infer_instance
  let f := IsClosedImmersion.lift iF J.subschemeι hker.le
  letI : IsIso f := IsClosedImmersion.isIso_lift iF J.subschemeι hker
  let e : X.left ≅ H.left :=
    hcart.isoPullback ≪≫ ePB ≪≫ (I.comapIso g).symm ≪≫ asIso f
  have he : e.hom ≫ iF = j := by
    simp only [e, Iso.trans_hom, Category.assoc, asIso_hom, f,
      IsClosedImmersion.lift_fac, Iso.symm_hom, J,
      Scheme.IdealSheafData.comapIso_inv_subschemeι]
    simp [ePB]
  have hiF_base : iF ≫ P5.hom = H.hom := by
    obtain ⟨a, ha⟩ := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
    simpa only [ha, iF, P5, H, relativeProjOverComplex, Over.mk_hom, Proj.toSpecCoeff_def] using
      HodgeAtoms.cubicHypersurfaceStructureMapFactorization F hF hhom a ha
  let eo : X ≅ H := Over.isoMk e (by rw [← hiF_base, ← Category.assoc, he, hj_base])
  refine ⟨eo, he, ?_⟩
  change e.inv ≫ j = iF
  rw [← he, Iso.inv_hom_id_assoc]
