module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.degree_tensor_additive.curve_degree_laws
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_scheme_iso
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra


/-- For every nonzero cubic and every point represented by it, use the canonical scheme
isomorphism of the universal fiber with the cubic. It is compatible with the ambient
immersion, and identifies the pullback of the ambient Serre bundle with the intrinsic
degree-one Serre twist on the cubic. -/
@[blueprint "def.cubic_fourfold.fiber_identification.hyperplane_bundle"]
theorem «def.cubic_fourfold.fiber_identification.hyperplane_bundle» :
    ∀ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
      (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      (b : Spec (CommRingCat.of ℂ) ⟶
        «def.parameter_space_of_cubics.projective_space_of_forms».left)
      (hb : HodgeAtoms.IsCubicFormPoint F hhom b),
      let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
      let P5 := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      let U := «def.parameter_space_of_cubics.universal_hypersurface»
      let X := Over.mk (pullback.snd U.hom b)
      let R := MvPolynomial (Fin 6) ℂ
      let 𝒜 : ℕ → Submodule ℂ R := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
      letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
      let I : Ideal R := Ideal.span {F}
      let hI : Ideal.IsHomogeneous 𝒜 I :=
        Ideal.homogeneous_span 𝒜 {F} (by
          intro p hp
          rcases Set.mem_singleton_iff.mp hp with rfl
          exact ⟨3, hhom⟩)
      let B := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
      letI : GradedAlgebra B :=
        TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
      let H := relativeProjOverComplex (R ⧸ I) B
      let qAlg : R →ₐ[ℂ] (R ⧸ I) := Ideal.Quotient.mkₐ ℂ I
      let q : 𝒜 →+*ᵍ B :=
        { toRingHom := qAlg
          map_mem := fun {i x} hx =>
            TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hx }
      let hIrrelevant : HomogeneousIdeal.irrelevant B ≤
          (HomogeneousIdeal.irrelevant 𝒜).map q := by
        show (HomogeneousIdeal.irrelevant B).toIdeal ≤
          ((HomogeneousIdeal.irrelevant 𝒜).map q).toIdeal
        rw [HomogeneousIdeal.toIdeal_irrelevant_le]
        intro i hi y hy
        obtain ⟨x, hx, hxy⟩ :=
          (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hy
        rw [← hxy]
        exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
      let jF : H.left ⟶ P5 := Proj.map q hIrrelevant
      let iX : X.left ⟶ P5 :=
        pullback.fst U.hom b ≫ HodgeAtoms.universalAmbientProjection
      let O_P5_1 : P5.Modules := Proj.twistingSheaf 𝒜 1
      let O_H1 : H.left.Modules := Proj.twistingSheaf B 1
      let L_X := (Scheme.Modules.pullback iX).obj O_P5_1
      let jStarO1 := (Scheme.Modules.pullback jF).obj O_P5_1
      let t : jStarO1 ⟶ O_H1 := Proj.pullbackTwistingSheafMap q hIrrelevant 1
      let Hcanonical :=
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
      let jCanonical : Hcanonical.left ⟶ P5 :=
        HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
      let canonicalFiberIso :=
        «def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
          F hF hhom b hb
      ∃! h : Hcanonical ≅ H,
        let e : X ≅ H := canonicalFiberIso.1 ≪≫ h
        h.hom.left ≫ jF = jCanonical ∧
          ∃ he : e.hom.left ≫ jF = iX,
          e.inv.left ≫ iX = jF ∧
          IsIso t ∧
          let d : (Scheme.Modules.pullback e.hom.left).obj jStarO1 ≅ L_X :=
            (Scheme.Modules.pullbackComp e.hom.left jF).app O_P5_1 ≪≫
              (Scheme.Modules.pullbackCongr he).app O_P5_1
          Nonempty { fiberComparison :
              (Scheme.Modules.pullback e.hom.left).obj O_H1 ≅ L_X //
              fiberComparison.inv = d.inv ≫
                (Scheme.Modules.pullback e.hom.left).map t } := by
  intro F hF hhom b hb PV P5 U X R 𝒜 I hI B H qAlg q hIrrelevant jF iX O_P5_1 O_H1 L_X
    jStarO1 t Hcanonical jCanonical canonicalFiberIso
  let : GradedAlgebra B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  have hSerre := «def.cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback»
    F hF hhom
  have hjClosed : IsClosedImmersion jF := hSerre.1
  have htIso : IsIso t := hSerre.2
  let h0 : Hcanonical ≅ H := Over.isoMk (Iso.refl H.left) (by
    change 𝟙 _ ≫ Proj.toSpecCoeff B =
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom
    rw [Category.id_comp, HodgeAtoms.cubicHypersurface_structureMap_eq]
    exact (scheme_hypersurface_subscheme_ι_toSpecCoeff 𝒜 F 3 hhom).symm)
  have hjEq : h0.hom.left ≫ jF = jCanonical := Category.id_comp jF
  have hinv : h0.inv.left ≫ jCanonical = jF := Category.id_comp jF
  have hc1 : canonicalFiberIso.1.hom.left ≫ jCanonical = iX := canonicalFiberIso.2.1
  have hc2 : canonicalFiberIso.1.inv.left ≫ iX = jCanonical := canonicalFiberIso.2.2
  refine ⟨h0, ?_, ?_⟩
  · beta_reduce
    intro e
    have he : e.hom.left ≫ jF = iX := by
      change (canonicalFiberIso.1.hom.left ≫ h0.hom.left) ≫ jF = iX
      rw [Category.assoc, hjEq, hc1]
    refine ⟨hjEq, he, ?_, htIso, ?_⟩
    · change (h0.inv.left ≫ canonicalFiberIso.1.inv.left) ≫ iX = jF
      rw [Category.assoc, hc2, hinv]
    · intro d
      exact ⟨⟨((Scheme.Modules.pullback e.hom.left).mapIso (asIso t)).symm ≪≫ d, rfl⟩⟩
  · intro h' hh'
    have hh'1 : h'.hom.left ≫ jF = jCanonical := hh'.1
    have hleft : h'.hom.left = h0.hom.left :=
      (cancel_mono jF).1 (hh'1.trans hjEq.symm)
    exact Iso.ext (Over.OverMorphism.ext hleft)

namespace HodgeAtoms

open TauCeti.AlgebraicGeometry

/-- On an integral curve in a smooth cubic fourfold, the Euler degree of the
restriction of the `k`th tensor power of the hyperplane bundle is `k` times the
degree of the restricted hyperplane bundle. The first clause of `curveDegreeLaws`
identifies Euler degree with the difference of the full Euler characteristics. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.degree_scaling"]
theorem cubicFourfoldCurveDegreeScaling
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    (C : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ]
    (ι : C ⟶ («def.cubic_fourfold» F hF hhom hSmooth).2.1.left)
    (hclosed : IsClosedImmersion ι)
    (hstructure : (C ↘ AlgebraicGeometry.Spec (.of ℂ)) = ι ≫ («def.cubic_fourfold» F hF hhom hSmooth).2.1.hom) :
    ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf
          («def.cubic_fourfold» F hF hhom hSmooth).2.1.left) (k : ℤ),
      let OX : TauCeti.AlgebraicGeometry.InvertibleSheaf
          («def.cubic_fourfold» F hF hhom hSmooth).2.1.left :=
        ⟨HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth,
          by
            dsimp [HodgeAtoms.restrictedSerreBundle]
            let hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
                (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
                (Proj.twistingSheaf
                  (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
              HodgeAtoms.restrictedSerreBundle_ambientTwist_isInvertible
            exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
              _ _ (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
              (Proj.twistingSheaf
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) hAmbient⟩
      TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk OX ^ k →
        let LC := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι).obj L
        let HC := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι).obj OX
        LC.eulerDegree ℂ = k * HC.eulerDegree ℂ := by
  intro L k OX hclass
  let degree : Additive (LineBundleClass C) →+ ℤ :=
    AddMonoidHom.mk' (fun a => LineBundleClass.eulerDegree ℂ a.toMul) (by
      intro a b
      change LineBundleClass.eulerDegree ℂ (a.toMul * b.toMul) =
        LineBundleClass.eulerDegree ℂ a.toMul + LineBundleClass.eulerDegree ℂ b.toMul
      obtain ⟨A, hA⟩ := LineBundleClass.mk_surjective a.toMul
      obtain ⟨B, hB⟩ := LineBundleClass.mk_surjective b.toMul
      rw [← hA, ← hB, ← LineBundleClass.mk_tensorProduct,
        LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
        LineBundleClass.eulerDegree_mk]
      exact (curveDegreeLaws C).2.2.1 A B)
  have hpull := congrArg (LineBundleClass.pullback ι) hclass
  rw [LineBundleClass.pullback_zpow, LineBundleClass.pullback_mk,
    LineBundleClass.pullback_mk] at hpull
  have hdegree := degree.map_zsmul k
    (Additive.ofMul (LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj OX)))
  change LineBundleClass.eulerDegree ℂ
      (LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj OX) ^ k) =
    k * LineBundleClass.eulerDegree ℂ
      (LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj OX)) at hdegree
  rw [← hpull, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk] at hdegree
  exact hdegree

end HodgeAtoms

end
