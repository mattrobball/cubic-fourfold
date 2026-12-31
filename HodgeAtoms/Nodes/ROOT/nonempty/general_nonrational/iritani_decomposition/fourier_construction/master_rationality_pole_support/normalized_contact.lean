module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.component_residual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_bounds

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Bounds at the two ends on just one normalized component suffice to
subtract both fibre shifts from the full numerical degree. -/
theorem master_contact_effective_of_normalization
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (masterEquivariantTarget X I).over)} :
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) S)
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) S) }
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ g
    ∀ (F : Stack.GenusZeroStableMap (masterEquivariantTarget X I).over n β (Over.mk (𝟙 S))),
      β ∈ representedStableMapHomologyClasses (masterEquivariantTarget X I).over d →
      ∀ {V : Type} [Fintype V]
        (f : V → (Over.mk (ProjectiveSpace.toBase (Fin 2) S) ⟶ (masterEquivariantTarget X I).over)),
      stableMapPointNormalizedFactorization ℂ (masterEquivariantTarget X I).over n F.toStableMap.obj V f →
      ∀ (v : V) (a b : ℕ),
        let q := lat.1.2.1 (masterBlowupCurveEquiv X.over I
          (numericalCurveClassOfMap (masterEquivariantTarget X I).structureMap (f v).left))
        (a : ℤ) ≤ q.2 0 → (b : ℤ) ≤ q.2 0 + q.2 1 →
        ∃ e : lat.2.1.1, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
          (0, ![(a : ℤ), (b : ℤ) - a, 0]) + e.val := by
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  let : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  let : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) S)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) S) }
  intro lat F hβ V inst f hfac v a b q ha hb
  obtain ⟨e, he⟩ := stableMap_normalized_component_residual
    (masterEquivariantTarget X I) d F hβ f hfac v
  let c : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap :=
    ⟨_, numericalCurveClassOfMap_mem_effective (masterEquivariantTarget X I).structureMap (f v).left⟩
  let φ := masterEffectiveEquiv X I r hr hcodim g
  have hc : (φ c).val = q := masterEffectiveEquiv_val X I r hr hcodim g c
  have hq : q ∈ lat.2.1.1 := hc ▸ (φ c).property
  obtain ⟨u, hu⟩ := BlowupCoefficientRings.master_contact_effective_of_degree_bounds
    X.over I r hr hcodim _ g q hq a b ha hb
  refine ⟨u + φ e, ?_⟩
  have hd : d = c + e := Subtype.ext he
  have hd' : (φ d).val = lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) :=
    masterEffectiveEquiv_val X I r hr hcodim g d
  rw [← hd', hd, map_add, AddSubmonoid.coe_add, hc, hu, add_assoc, AddSubmonoid.coe_add]

end HodgeAtoms
