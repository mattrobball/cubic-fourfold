module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_resolution_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.target_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.fixed_source_smooth_differentials_affine_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Hironaka.Algebra.Proj.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The tangent sheaf of a smooth projective complex variety has a resolution on its small
étale site: a short exact sequence of finite locally free modules starting at a module that
computes the derived dual of the differentials, with generators on the other two terms. -/
@[blueprint "tangent_etale_resolution"]
theorem exists_tangent_etale_resolution (Y : SmoothProjectiveComplexVariety)
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ)))) :
    let Y' := schemeStack Y.scheme
    let y := schemeStackMap Y.structureMap
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y hS hY).structureMap).1
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := (derivedSheafMonoidalClosed (Ret[Y'])).some
    let tangent := (ihom Ω₀).obj (𝟙_ Der[Y'])
    ∃ S : ShortComplex (DifferentialStackModules Y'), S.ShortExact ∧
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) S.X₁ ∧
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) S.X₂ ∧
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) S.X₃ ∧
      (∃ (genA : S.X₂.GeneratingSections) (genB : S.X₃.GeneratingSections),
        genA.IsFiniteType ∧ genB.IsFiniteType) ∧
      Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj S.X₁ ≅
        tangent) := by
  intro Y' y Ω Ω₀ tangent
  haveI : Smooth Y.structureMap := Y.smooth
  haveI : IsProjective Y.structureMap := Y.projective
  obtain ⟨⟨eT⟩, hTY⟩ := smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap hY hS
  obtain ⟨Vsch, hVsch, ⟨eM⟩⟩ :=
    exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree Y.scheme _ hTY
  obtain ⟨N, iY, hiY⟩ : ∃ (N : ℕ)
      (i : Y.scheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)),
      IsClosedImmersion i := by
    obtain ⟨P⟩ := Y.projective.nonempty_presentation
    let R0 := ULift.{0, 0} ℤ
    let a0 : R0 →+* ℂ := RingHom.comp (Int.castRingHom ℂ) (ULift.ringEquiv.toRingHom)
    let hR0 : Limits.IsTerminal (Spec (.of R0)) := specULiftZIsTerminal
    let t0 : Spec (.of R0) ≅ ⊤_ Scheme := hR0.uniqueUpToIso Limits.terminalIsTerminal
    let h0 := @Proj.isPullback_projMap (Fin (P.ambientDimension + 1)) R0 _ ℂ _ a0.toAlgebra
    let h0' := h0.of_iso
      (P' := Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ))
      (X' := Spec (.of ℂ))
      (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) R0))
      (Z' := ⊤_ Scheme)
      (fst' := Proj.projToSpec (Fin (P.ambientDimension + 1)) ℂ)
      (snd' := @Proj.projMap (Fin (P.ambientDimension + 1)) R0 _ ℂ _ a0.toAlgebra)
      (f' := Limits.terminal.from (Spec (.of ℂ)))
      (g' := Limits.terminal.from
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) R0)))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) t0
      (by simp) (by simp) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    refine ⟨P.ambientDimension, P.immersion ≫ h0'.isoPullback.inv, ?_⟩
    haveI := P.isClosedImmersion
    infer_instance
  haveI : IsClosedImmersion iY := hiY
  obtain ⟨n₀, m₀, Bsch, fsch, gsch, wsch, hseSch, hBsch, hgenAsch, hgenBsch⟩ :=
    targetResolution N Y.scheme iY Vsch hVsch
  let Hn : Y.scheme.Modules :=
    (TauCeti.SheafOfModules.nFoldSheafTensorPower Y.scheme.sheaf
      ((Scheme.Modules.pullback iY).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
          (1 : ℤ))) n₀).1
  -- Transport the resolution to the small étale site of `schemeStack Y.scheme`.
  have hHn : SheafOfModules.isFiniteLocallyFree Y.scheme.ringCatSheaf Hn := by
    have hHinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.scheme
        ((Scheme.Modules.pullback iY).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
            (1 : ℤ))) := inferInstance
    have hTP : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.scheme
        (TauCeti.tensorPow ((Scheme.Modules.pullback iY).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
            (1 : ℤ))) n₀) := inferInstance
    obtain ⟨eTP⟩ := HodgeAtoms.nonempty_nFoldSheafTensorPower_iso_tensorPow
      Y.scheme.sheaf _ n₀
    have hHninv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.scheme Hn :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.scheme).prop_of_iso
        eTP.symm hTP
    have := hHninv
    exact ⟨inferInstance, inferInstance⟩
  have hAsch : SheafOfModules.isFiniteLocallyFree Y.scheme.ringCatSheaf
      (∐ fun _ : Fin m₀ => Hn) :=
    (SheafOfModules.isFiniteLocallyFree Y.scheme.ringCatSheaf).prop_of_iso
      (Limits.biproductIso (fun _ : Fin m₀ => Hn))
      ((SheafOfModules.isFiniteLocallyFree Y.scheme.ringCatSheaf).prop_product
        (fun _ => hHn))
  obtain ⟨Sres, hX1, hX2, hX3, hSres, hVres, hAres, hBres, genA, genB, hgenA, hgenB⟩ :=
    normalChartEtaleModule_transportResolution wsch hseSch hVsch hAsch hBsch hgenAsch.choose
      hgenAsch.choose_spec hgenBsch.choose hgenBsch.choose_spec
  exact ⟨Sres, hSres, hVres, hAres, hBres, ⟨genA, genB, hgenA, hgenB⟩,
    ⟨(DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).mapIso
      (eqToIso hX1 ≪≫ eM) ≪≫ eT⟩⟩

end HodgeAtoms.Stack
