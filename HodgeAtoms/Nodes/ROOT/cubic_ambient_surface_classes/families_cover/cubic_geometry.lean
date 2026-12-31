module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Proj.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.point_form
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms.old_form
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.proper
import TauCeti.RingTheory.MvPolynomial.Finrank
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The universal smooth cubic is proper and locally of finite presentation over its finite-type
parameter scheme, with a projective ambient coordinate map giving closed immersions on fibers. -/
@[blueprint "cubic_generator_ambient_geometry"]
theorem cubicGeneratorAmbientGeometry :
    let C := «def.parameter_space_of_cubics»
    let p := C.2.1.ι ≫ C.1.hom
    let π := C.2.2.2
    LocallyOfFiniteType p ∧ QuasiCompact p ∧ IsProper π ∧ LocallyOfFinitePresentation π ∧
      ∃ a : C.2.2.1 ⟶ Proj (homogeneousSubmodule (Fin 6) ℂ),
        a ≫ Proj.projToSpec (Fin 6) ℂ = π ≫ p ∧
          ∀ b : Spec (.of ℂ) ⟶ C.2.1.toScheme, b ≫ p = 𝟙 _ →
            IsClosedImmersion (pullback.fst π b ≫ a) := by
  dsimp only
  let C := «def.parameter_space_of_cubics»
  let U := «def.parameter_space_of_cubics.universal_hypersurface»
  change LocallyOfFiniteType (C.2.1.ι ≫ C.1.hom) ∧ QuasiCompact (C.2.1.ι ≫ C.1.hom) ∧
    IsProper C.2.2.2 ∧ LocallyOfFinitePresentation C.2.2.2 ∧ _
  have hForms : IsProper C.1.hom := by
    let V := ↥(homogeneousSubmodule (Fin 6) ℂ 3)
    have : Module.Finite ℂ V := TauCeti.homogeneousSubmodule_moduleFinite 3
    have hProper : IsProper (TauCeti.SymmetricAlgebra.projToSpec ℂ (V →ₗ[ℂ] ℂ)) :=
      inferInstance
    change IsProper «def.parameter_space_of_cubics».1.hom
    rw [cubicParameterSpace_fst, projectiveSpaceOfForms_eq_toSpecZero]
    simpa only [TauCeti.SymmetricAlgebra.projToSpec_def, Over.mk_hom] using hProper
  have : IsLocallyNoetherian C.1.left := LocallyOfFiniteType.isLocallyNoetherian C.1.hom
  obtain ⟨_, _, _, hUProper, hUPresentation⟩ :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.proper»
  let j : C.2.2.1 ⟶ U.left := pullback.fst U.hom C.2.1.ι
  have hCart : IsPullback j C.2.2.2 U.hom C.2.1.ι := cubicParameterFamily_isPullback
  have hProper : IsProper C.2.2.2 :=
    MorphismProperty.of_isPullback (P := @IsProper) hCart hUProper
  have hPresentation : LocallyOfFinitePresentation C.2.2.2 :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hCart hUPresentation
  let q := Proj.projToSpec (Fin 6) ℂ
  refine ⟨inferInstance, inferInstance, hProper, hPresentation,
    j ≫ universalAmbientProjection, ?_, ?_⟩
  · have hOver : universalAmbientProjection ≫ q = U.hom ≫ C.1.hom :=
      universalAmbientProjection_comp_projToSpec
    calc
      (j ≫ universalAmbientProjection) ≫ q =
          j ≫ universalAmbientProjection ≫ q := Category.assoc _ _ _
      _ = j ≫ U.hom ≫ C.1.hom := congrArg (fun k => j ≫ k) hOver
      _ = (j ≫ U.hom) ≫ C.1.hom := (Category.assoc _ _ _).symm
      _ = (C.2.2.2 ≫ C.2.1.ι) ≫ C.1.hom := congrArg (fun k => k ≫ C.1.hom) hCart.w
      _ = C.2.2.2 ≫ C.2.1.ι ≫ C.1.hom := Category.assoc _ _ _
  · intro b hb
    let point : ComplexPoint (Over.mk (C.2.1.ι ≫ C.1.hom)) :=
      Over.homMk b (by simpa only [Over.mk_hom] using hb)
    obtain ⟨F, hF, hhom, hpoint⟩ := exists_cubicFormPoint_of_parameterPoint point
    obtain ⟨φ, hClosed, -, -, hTriangle, -⟩ :=
      «def.cubic_fourfold.fiber_identification» F hF hhom
    let hFiber := (IsPullback.of_hasPullback C.2.2.2 b).paste_horiz hCart
    let e := hFiber.isoPullback
    let u := (φ (b ≫ C.2.1.ι) hpoint).hom.left
    let i := cubicHypersurfaceInclusion F hF hhom
    let r := pullback.fst U.hom (b ≫ C.2.1.ι)
    let rB := pullback.fst C.2.2.2 b
    have hProjection : e.hom ≫ r = rB ≫ j := hFiber.isoPullback_hom_fst
    have hTriangle' : u ≫ i = r ≫ universalAmbientProjection := (hTriangle _ hpoint).1
    have hComposite : e.hom ≫ u ≫ i = rB ≫ j ≫ universalAmbientProjection := calc
      e.hom ≫ u ≫ i = e.hom ≫ r ≫ universalAmbientProjection :=
        congrArg (fun k => e.hom ≫ k) hTriangle'
      _ = (e.hom ≫ r) ≫ universalAmbientProjection := (Category.assoc _ _ _).symm
      _ = (rB ≫ j) ≫ universalAmbientProjection :=
        congrArg (fun k => k ≫ universalAmbientProjection) hProjection
      _ = rB ≫ j ≫ universalAmbientProjection := Category.assoc _ _ _
    have hIsoU : IsIso u :=
      inferInstanceAs (IsIso ((Over.forget _).mapIso (φ (b ≫ C.2.1.ι) hpoint)).hom)
    have hIsoE : IsIso e.hom := e.isIso_hom
    have hi : IsClosedImmersion i := hClosed
    have hClosedUI : IsClosedImmersion (u ≫ i) := IsClosedImmersion.comp u i
    have hFiberClosed : IsClosedImmersion (e.hom ≫ u ≫ i) :=
      @IsClosedImmersion.comp _ _ _ e.hom (u ≫ i) inferInstance hClosedUI
    exact hComposite ▸ hFiberClosed

end HodgeAtoms
