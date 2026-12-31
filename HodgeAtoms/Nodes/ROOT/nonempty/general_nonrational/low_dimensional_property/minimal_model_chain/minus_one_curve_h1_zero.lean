module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.minus_one_curve
public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Hironaka.Scheme.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

/-- Step: a (−1)-curve has vanishing `H¹` of its structure sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.minus_one_curve_h1_zero"]
theorem HodgeAtoms.minusOneCurveH1Zero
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
    letI : E.Over (Spec ↧ℂ) := ⟨f⟩
    Subsingleton
      (Cohomology (SheafOfModules.unit E.ringCatSheaf) 1) := by
  letI : E.Over (Spec ↧ℂ) := ⟨f⟩
  let hstruct : (E ↘ Spec ↧ℂ) = f := rfl
  haveI : IsProper (E ↘ Spec ↧ℂ) :=
    hstruct ▸ (hOver ▸ (inferInstance : IsProper (i ≫ S.structureMap)))
  have hSdim : topologicalKrullDim S.scheme = 2 :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension S.structureMap
  have hS : HodgeAtoms.AlgebraicSurfaceOverField S.scheme S.structureMap :=
    ⟨inferInstance, inferInstance, inferInstance, hSdim⟩
  have hCart : i.ker.IsEffectiveCartierIdeal :=
    HodgeAtoms.integral_curve_cartier S.over E i hDim
  haveI : TauCeti.SheafOfModules.IsInvertible i.ker.toModules :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible» i.ker hCart
  have hadj :=
    HodgeAtoms.adjunctionGenus S hSdim hS E f i hOver hDim
  have hdim : topologicalKrullDim E ≤ 1 := le_of_eq hDim
  letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
  letI : MonoidalCategory S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
  letI : MonoidalClosed S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
  have hSelf :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
          S E f i hOver hDim i.ker
          (HodgeAtoms.integral_curve_cartier S.over E i hDim) = -1 :=
    hMinus.1
  have hK :
      TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber ℂ i
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ⟨(SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
              (S.scheme.relativeDifferentials ℂ),
            HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩) = -1 :=
    hMinus.2
  have hAdj :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
          S E f i hOver hDim i.ker
          (HodgeAtoms.integral_curve_cartier S.over E i hDim) +
        TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber ℂ i
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ⟨(SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
                (S.scheme.relativeDifferentials ℂ),
              HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩) =
        2 * HodgeAtoms.arithmeticGenus ℂ E hdim - 2 :=
    hadj
  have hpa : HodgeAtoms.arithmeticGenus ℂ E hdim = 0 := by
    omega
  have hpure : TauCeti.IsPureDimensional 1 E := by
    rw [TauCeti.isPureDimensional_iff]
    intro Z hZ
    have hZu : Z = (Set.univ : Set E) := by
      simpa [irreducibleComponents_eq_singleton] using hZ
    have hhome :
        topologicalKrullDim (Set.univ : Set E) = topologicalKrullDim E :=
      IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ E)
        (Homeomorph.Set.univ E).isHomeomorph
    rw [hZu, hhome]
    exact_mod_cast hDim
  have hformula := HodgeAtoms.arithmetic_genus_formula ℂ E hpure
  have hH1 : Subsingleton
      (Cohomology (SheafOfModules.unit E.ringCatSheaf) 1) := by
    dsimp only at hformula
    obtain ⟨_, _, hiff⟩ := hformula
    have hpaPure :
        HodgeAtoms.arithmeticGenus ℂ E (HodgeAtoms.pure_dimension_one_bound E hpure) = 0 :=
      hpa
    exact hiff.mp hpaPure
  exact hH1
