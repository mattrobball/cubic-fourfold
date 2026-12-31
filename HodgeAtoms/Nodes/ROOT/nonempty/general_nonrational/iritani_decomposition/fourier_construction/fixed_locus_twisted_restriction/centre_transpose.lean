module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_summand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_character
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false
local notation "FLF(" X "," M ")" => SheafOfModules.isFiniteLocallyFree
  (TauCeti.SheafOfModules.ringCatSheaf Ret[X]) M
local notation "L(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0
local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))

/-- **Centre summands, transposed.** Let V j, for j in a finite set Wt of nonzero integers,
be finite locally free sheaves on a scheme D with finite locally free small étale
realizations, χ a nonzero character, and l an operator on a complex C on D with a family s
of operators. If the dual of the realization of the dual of V j is a spectral summand of
l - s at the weight of j, and the dual of zero is one at every other nonzero weight, then
the weights of distinct j are distinct, the realizations of the V j are bundle complexes,
the realization of V j is a spectral summand at the weight of j, and zero is one at every
other nonzero weight. -/
theorem bigJFixed_centre_transpose {D : Scheme.{0}} {Wt : Finset ℤ} (hWt : 0 ∉ Wt)
    (V : Wt → FiniteLocallyFreeSheaf D)
    (hV : ∀ j, FLF(schemeStack D, (normalChartEtaleModule D).obj (V j).obj))
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    {C : D[schemeStack D]} (l : C ⟶ C) (s : wt → (C ⟶ C))
    (h1 : ∀ j : Wt, ∃ R : Retract (complexDual ((L(schemeStack D)).obj
      ((normalChartEtaleModule D).obj (V j).dual.obj))) C,
      bigJFixed_spectral_retract (l - s (idx χ j)) R)
    (h0 : ∀ v : wt, v ≠ 0 → v ∉ Set.range (fun j : Wt => idx χ j) →
      ∃ R : Retract (complexDual (0 : D[schemeStack D])) C,
      bigJFixed_spectral_retract (l - s v) R) :
    Function.Injective (fun j : Wt => idx χ j) ∧
    (∀ j, IsBundleComplex ((L(schemeStack D)).obj ((normalChartEtaleModule D).obj (V j).obj))) ∧
    (∀ j : Wt, ∃ R : Retract ((L(schemeStack D)).obj
      ((normalChartEtaleModule D).obj (V j).obj)) C,
      bigJFixed_spectral_retract (l - s (idx χ j)) R) ∧
    ∀ v : wt, v ≠ 0 → v ∉ Set.range (fun j : Wt => idx χ j) →
      ∃ R : Retract (0 : D[schemeStack D]) C, bigJFixed_spectral_retract (l - s v) R := by
  refine ⟨(bigJFixed_central_character hWt χ hχ).1, fun j => ⟨_, hV j, ⟨Iso.refl _⟩⟩,
    fun j => ?_, fun v hv0 hv => ?_⟩
  · obtain ⟨R, hR⟩ := h1 j
    obtain ⟨e⟩ := bigJFixed_normal_bidual D (V j) (hV j)
    obtain ⟨P', -, -, hP'⟩ := bigJFixed_spectral_summand_iso _ R e hR
    exact ⟨P', hP'⟩
  · obtain ⟨R, hR⟩ := h0 v hv0 hv
    have hz : IsZero (complexDual (0 : D[schemeStack D])) :=
      bigJFixed_complexDual_isZero (isZero_zero _)
    obtain ⟨P', -, -, hP'⟩ := bigJFixed_spectral_summand_iso _ R (hz.iso (isZero_zero _)) hR
    exact ⟨P', hP'⟩

end HodgeAtoms.Stack
