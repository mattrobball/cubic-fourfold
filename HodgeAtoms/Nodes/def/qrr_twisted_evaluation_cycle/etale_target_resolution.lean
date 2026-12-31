module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_resolution_transport
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.target_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

/-- A finite locally free module on the small étale site of a smooth projective complex variety
embeds in a globally generated finite locally free module with globally generated finite locally
free cokernel. -/
@[blueprint "etale_target_resolution"]
theorem exists_etale_target_resolution (Y : SmoothProjectiveComplexVariety)
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) :
    ∃ (A B : ModEt[schemeStack Y.scheme]) (a : V ⟶ A) (b : A ⟶ B) (w : a ≫ b = 0),
      (ShortComplex.mk a b w).ShortExact ∧
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) A ∧
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) B ∧
      (∃ gen : A.GeneratingSections, gen.IsFiniteType) ∧
      (∃ gen : B.GeneratingSections, gen.IsFiniteType) := by
  -- A Zariski model of `V`.
  obtain ⟨M₀, hM₀, ⟨e₀⟩⟩ :=
    exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree Y.scheme V hV
  -- A closed immersion of `Y` into complex projective space.
  obtain ⟨P⟩ := Y.projective.nonempty_presentation
  let eP := HodgeAtoms.standardProjectiveComparison P.ambientDimension
  let ι : Y.scheme ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) :=
    P.immersion ≫ eP.inv
  have hP : IsClosedImmersion P.immersion := P.isClosedImmersion
  have hι : IsClosedImmersion ι := inferInstanceAs (IsClosedImmersion (P.immersion ≫ eP.inv))
  -- The two-term resolution of `M₀` on `Y`.
  obtain ⟨n₀, m₀, B₀, f₀, g₀, w₀, hse₀, hB₀, ⟨genA₀, hgenA₀⟩, ⟨genB₀, hgenB₀⟩⟩ :=
    targetResolution P.ambientDimension Y.scheme ι M₀ hM₀
  let Hn : Y.scheme.Modules :=
    (TauCeti.SheafOfModules.nFoldSheafTensorPower Y.scheme.sheaf
      ((Scheme.Modules.pullback ι).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) (1 : ℤ))) n₀).1
  have hHn : SheafOfModules.isFiniteLocallyFree Y.scheme.ringCatSheaf Hn := by
    have hHinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.scheme
        ((Scheme.Modules.pullback ι).obj (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) (1 : ℤ))) :=
      inferInstance
    have hTP : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.scheme
        (TauCeti.tensorPow ((Scheme.Modules.pullback ι).obj (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) (1 : ℤ))) n₀) :=
      inferInstance
    obtain ⟨eTP⟩ := HodgeAtoms.nonempty_nFoldSheafTensorPower_iso_tensorPow
      Y.scheme.sheaf ((Scheme.Modules.pullback ι).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) (1 : ℤ))) n₀
    have := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.scheme).prop_of_iso
      eTP.symm hTP
    exact ⟨inferInstance, inferInstance⟩
  have hA₀ : SheafOfModules.isFiniteLocallyFree Y.scheme.ringCatSheaf
      (∐ fun _ : Fin m₀ => Hn) :=
    (Scheme.Modules.isFiniteLocallyFree Y.scheme).prop_of_iso
      (Limits.biproductIso (fun _ : Fin m₀ => Hn))
      ((Scheme.Modules.isFiniteLocallyFree Y.scheme).prop_product (fun _ => hHn))
  obtain ⟨S, hS1, -, -, hSse, -, hSf2, hSf3, genA, genB, hgenA, hgenB⟩ :=
    normalChartEtaleModule_transportResolution w₀ hse₀ hM₀ hA₀ hB₀
      genA₀ hgenA₀ genB₀ hgenB₀
  let e₁ : V ≅ S.X₁ := e₀.symm ≪≫ eqToIso hS1.symm
  have w : (e₁.hom ≫ S.f) ≫ S.g = 0 := by rw [Category.assoc, S.zero, comp_zero]
  have i : ShortComplex.mk (e₁.hom ≫ S.f) S.g w ≅ S :=
    ShortComplex.isoMk e₁ (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  exact ⟨S.X₂, S.X₃, e₁.hom ≫ S.f, S.g, w, ShortComplex.shortExact_of_iso i.symm hSse,
    hSf2, hSf3, ⟨genA, hgenA⟩, ⟨genB, hgenB⟩⟩

end HodgeAtoms.Stack
