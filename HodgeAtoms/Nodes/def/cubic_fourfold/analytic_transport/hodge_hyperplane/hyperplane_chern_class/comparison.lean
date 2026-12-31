module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import Mathlib.Algebra.Group.Action.Sigma
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.Topology.Algebra.Projectivization
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.complex_chern_naturality
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_scheme_iso
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_continuity
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.standard_projective_o1_hypotheses
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option quotPrecheck false

/-- Parts (1)-(6) of the hyperplane Chern class comparison: the fiber isomorphism
`φ` from `fiber_scheme_iso` and the coordinate homeomorphism `η` from
`cubicCoordinateBijection`/`cubicCoordinateContinuity` satisfy the ambient
factorization over `P^5`, the pointwise compatibility with `ψ`, the coordinate
criterion, the `O(1)` pullback identification from the common ambient `P^5`, and
the two complex Chern pullback equalities (the second via
`analyticTransport_complexChernPullback` along both inclusions into `P^5`).
The steps `h8`, `h2φ`, `h3`, `h26`, `h27` are adapted from grok-1215-8n1i's saved
`analytic_transport.lean` (dfac96e6bcb). This is the sign-independent part of
`def.cubic_fourfold.analytic_transport.hodge_hyperplane.hyperplane_chern_class`;
component (7) (complexification of the rational hyperplane class) is not included. -/
theorem universalCubicFiber_hyperplane_chern_comparison
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (_hb : IsCubicFormPoint F hhom b)
    (ψ : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
        cubicFourfoldComplexPoints F hF hhom)
    (_hψ : IsAmbientComparison b (fun x => (ψ x).1))
    (ι : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 ⟶
      (standardProjectiveO1 5).1) [IsClosedImmersion ι.left]
    (_hι : ι.left = cubicHypersurfaceInclusion F hF hhom) :
    let Xsch : Over (Spec (CommRingCat.of ℂ)) := Over.mk
      (pullback.snd «def.parameter_space_of_cubics.universal_hypersurface».hom b)
    let Hsch : Over (Spec (CommRingCat.of ℂ)) :=
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let P5 := (standardProjectiveO1 5).1
    let iX : Xsch.left ⟶ P5.left :=
      pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
        universalAmbientProjection
    let LX := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iX).obj
      (standardProjectiveO1 5).2
    let LH := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.left).obj
      (standardProjectiveO1 5).2
    let cX := HodgeAtoms.algebraicLineBundleComplexFirstChern Xsch LX
    let cH := HodgeAtoms.algebraicLineBundleComplexFirstChern Hsch LH
    let X : TopCat.{0} := TopCat.of (ComplexPoint Xsch)
    let T : TopCat.{0} := cubicFourfoldComplexPoints F hF hhom
    let HH : TopCat.{0} := TopCat.of (ComplexPoint Hsch)
    let fInv : T ⟶ X := TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩
    ∃ (φ : Xsch ≅ Hsch) (η : T ≃ₜ HH),
      (φ.hom.left ≫ ι.left = iX) ∧
      (∀ x, (η (ψ x)).left = x.left ≫ φ.hom.left) ∧
      (letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
       ∀ (p : cubicFourfoldComplexPoints F hF hhom) (v : Fin 6 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p.1 →
          ∀ (d : ℕ) (f : MvPolynomial (Fin 6) ℂ)
            (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d),
            f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
              ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
                (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
              MvPolynomial.eval v f = 0) ∧
      (Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom.left).obj LH ≅ LX)) ∧
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH = cX) ∧
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) fInv 2).hom cX =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨η, η.continuous⟩) 2).hom cH) := by
  intro Xsch Hsch P5 iX LX LH cX cH X T HH fInv
  have hb : IsCubicFormPoint F hhom b := _hb
  have hψamb : IsAmbientComparison b (fun x => (ψ x).1) := _hψ
  have hιeq : ι.left = cubicHypersurfaceInclusion F hF hhom := _hι
  haveI : Smooth Hsch.hom := hsmooth
  haveI hdH : SmoothOfRelativeDimension 4 Hsch.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  obtain ⟨φ, hφι, -⟩ := «def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
    F hF hhom b hb
  have h2φ : φ.hom.left ≫ ι.left = iX := by
    rw [hιeq]
    exact hφι
  haveI : IsIso φ.hom.left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (CommRingCat.of ℂ))).mapIso φ).hom)
  haveI : SmoothOfRelativeDimension 4 Xsch.hom := by
    have hw : φ.hom.left ≫ Hsch.hom = Xsch.hom := Over.w φ.hom
    haveI : SmoothOfRelativeDimension 0 φ.hom.left := inferInstance
    have hcomp : SmoothOfRelativeDimension (0 + 4) (φ.hom.left ≫ Hsch.hom) := inferInstance
    rw [zero_add] at hcomp
    exact hw ▸ hcomp
  haveI hdP5 : SmoothOfRelativeDimension 5 P5.hom := (standardProjectiveO1_hypotheses 5).1
  haveI : Smooth P5.hom := SmoothOfRelativeDimension.smooth 5 P5.hom
  haveI : Smooth Xsch.hom := SmoothOfRelativeDimension.smooth 4 Xsch.hom
  haveI : IsProper P5.hom := by
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
      MvPolynomial.gradedAlgebra
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec 5 ℂ))
  haveI : IsProper Hsch.hom := by
    rw [← Over.w ι]
    infer_instance
  haveI : IsProper Xsch.hom := by
    rw [← Over.w φ.hom]
    infer_instance
  haveI : QuasiCompact Xsch.hom := inferInstance
  haveI : QuasiCompact Hsch.hom := inferInstance
  haveI : QuasiCompact P5.hom := inferInstance
  haveI : IsSeparated Xsch.hom := inferInstance
  haveI : IsSeparated Hsch.hom := inferInstance
  haveI : IsSeparated P5.hom := inferInstance
  haveI : LocallyOfFiniteType Xsch.hom := inferInstance
  haveI : LocallyOfFiniteType Hsch.hom := inferInstance
  haveI : LocallyOfFiniteType P5.hom := inferInstance
  obtain ⟨ψc, hψc⟩ := cubicCoordinateBijection F hF hhom
  have hcont := cubicCoordinateContinuity F hF hhom ψc hψc
  set η : T ≃ₜ HH :=
    { toEquiv := ψc, continuous_toFun := hcont.1, continuous_invFun := hcont.2 } with hηdef
  have hfactor := ambientComparison_factorization F hF hhom b φ hφι ψc hψc
  have hψeq : ∀ x, ψ x = ψc.symm (AlgebraicGeometry.Point.map φ.hom x) :=
    hfactor.2 (fun x => ψ x) hψamb
  have h8 : ∀ x, (η (ψ x)).left = x.left ≫ φ.hom.left := by
    intro x
    have h1 : ψc (ψ x) = AlgebraicGeometry.Point.map φ.hom x := by
      rw [hψeq x]
      exact ψc.apply_symm_apply _
    exact congrArg (fun y => y.left) h1
  have h3 : Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom.left).obj LH ≅ LX) := by
    have h := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp φ.hom.left ι.left).app
      (standardProjectiveO1 5).2
    rw [h2φ] at h
    exact ⟨h⟩
  set iXo : Xsch ⟶ P5 := φ.hom ≫ ι with hiXo
  have hiXoleft : iXo.left = iX := h2φ
  have h26 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH = cX := by
    have stepHc : cH =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap ι)) 2).hom
          (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
            (standardProjectiveO1 5).2) :=
      (analyticTransport_complexChernPullback ι (standardProjectiveO1 5).2).symm
    have stepXc : cX =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap iXo)) 2).hom
          (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
            (standardProjectiveO1 5).2) := by
      have h := analyticTransport_complexChernPullback iXo
        (standardProjectiveO1 5).2
      rw [hiXoleft] at h
      exact h.symm
    have htop : TopCat.ofHom (Point.continuousMap φ.hom) ≫
        TopCat.ofHom (Point.continuousMap ι) = TopCat.ofHom (Point.continuousMap iXo) := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      apply Over.OverMorphism.ext
      show (x.left ≫ φ.hom.left) ≫ ι.left = x.left ≫ (φ.hom.left ≫ ι.left)
      rw [Category.assoc]
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap ι)) 2).hom
            (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
              (standardProjectiveO1 5).2)) := congrArg _ stepHc
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap iXo)) 2).hom
          (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
            (standardProjectiveO1 5).2) := by
          have hcomp := congrArg (fun φr => φr.hom
            (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
              (standardProjectiveO1 5).2))
            (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap φ.hom))
              (TopCat.ofHom (Point.continuousMap ι)) 2)
          rw [htop] at hcomp
          exact hcomp.symm
      _ = cX := stepXc.symm
  have hmapTop : TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩ ≫
      TopCat.ofHom (Point.continuousMap φ.hom) = TopCat.ofHom ⟨η, η.continuous⟩ := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    apply Over.OverMorphism.ext
    have hcompat := h8 (ψ.symm t)
    rw [ψ.apply_symm_apply] at hcompat
    exact hcompat.symm
  have h27 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom cX =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨η, η.continuous⟩) 2).hom cH := by
    have hcomp := congrArg (fun φr => φr.hom cH)
      (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) (TopCat.ofHom (Point.continuousMap φ.hom)) 2)
    rw [hmapTop] at hcomp
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom cX
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH) := congrArg _ h26.symm
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨η, η.continuous⟩) 2).hom cH := hcomp.symm
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    MvPolynomial.gradedAlgebra
  have hcoord3 : ∀ (p : cubicFourfoldComplexPoints F hF hhom) (v : Fin 6 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv = p.1 →
        ∀ (d : ℕ) (f : MvPolynomial (Fin 6) ℂ)
          (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d),
          f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
            ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
              (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
            MvPolynomial.eval v f = 0 := by
    intro p v hv hmk d f hf
    have hx := (isAmbientComparison_iff b (fun x => (ψ x).1)).mp hψamb (ψ.symm p) v hv
      (by rw [ψ.apply_symm_apply]; exact hmk) d f hf
    have h8p := h8 (ψ.symm p)
    rw [ψ.apply_symm_apply] at h8p
    have hm : (η p).left ≫ cubicHypersurfaceInclusion F hF hhom =
        (ψ.symm p).left ≫ pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
          universalAmbientProjection := by
      calc (η p).left ≫ cubicHypersurfaceInclusion F hF hhom
          = ((ψ.symm p).left ≫ φ.hom.left) ≫ cubicHypersurfaceInclusion F hF hhom := by
            rw [h8p]
        _ = (ψ.symm p).left ≫ (φ.hom.left ≫ cubicHypersurfaceInclusion F hF hhom) :=
            Category.assoc _ _ _
        _ = (ψ.symm p).left ≫
            (pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
              universalAmbientProjection) := by rw [hφι]
        _ = (ψ.symm p).left ≫
            pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
              universalAmbientProjection := (Category.assoc _ _ _).symm
    rw [hm]
    exact hx
  exact ⟨φ, η, h2φ, h8, hcoord3, h3, h26, h27⟩

end HodgeAtoms
