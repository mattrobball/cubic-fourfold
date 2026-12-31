module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinity_contact_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.marked_normalization_contact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_construction

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- If a genus-zero stable map over `Spec ℂ` to the master blowup has finite positive contact
order at least `k > 0` with the infinity divisor at some marking, then subtracting `(0, ![k, -k, 0])`
from its numerical curve coordinates remains in the effective monoid of the equivariant curve
lattice. -/
theorem master_infinity_contact_effective_of_marking_order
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
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ g
    ∀ (F : Stack.GenusZeroStableMap (masterEquivariantTarget X I).over n β (Over.mk (𝟙 S))),
      β ∈ representedStableMapHomologyClasses (masterEquivariantTarget X I).over d →
      ∀ (i : Fin n) (k : ℕ), 0 < k →
        let m : F.toStableMap.obj.of.obj.curve.total ⟶ (masterEquivariantTarget X I).over.left :=
          F.toStableMap.obj.of.obj.map ≫
            Limits.pullback.fst (masterEquivariantTarget X I).over.hom (𝟙 S)
        let Dinf : (masterEquivariantTarget X I).over.left.IdealSheafData :=
          g.infinityComponent.left.ker
        let p : F.toStableMap.obj.of.obj.curve.total :=
          F.toStableMap.obj.of.obj.curve.marking i (default : S)
        (Dinf.comap m).stalkIdeal p ≠ ⊥ →
        (Dinf.comap m).stalkIdeal p ≤
          IsLocalRing.maximalIdeal (F.toStableMap.obj.of.obj.curve.total.presheaf.stalk p) ^ k →
        ∃ e : lat.2.1.1, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
          (0, ![(k : ℤ), -(k : ℤ), 0]) + e.val := by
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  intro lat F hβ i k hk m Dinf p hne hord
  obtain ⟨V, hV, f, hfac⟩ := stableMapPoint_normalizedConstruction ℂ
    (masterEquivariantTarget X I).over F.toStableMap.obj
  obtain ⟨v, x, hx, hgen, hle⟩ := markedMap_finite_contact_normalized_component
    (masterEquivariantTarget X I).over F.toStableMap.obj f hfac i Dinf k hne hord
  have ker_eqToHom_comap : ∀ {Z A B : Scheme.{0}} (q : Z ⟶ A) (heq : A = B),
      (q ≫ eqToHom heq).ker.comap (eqToHom heq) = q.ker := by
    rintro Z A B q rfl
    simp
  have hDinf_comap :
      (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)).ker.comap
        ((f v).left ≫ eqToHom (masterBlowup_left X.over I)) = Dinf.comap (f v).left := by
    have h1 : (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)).ker.comap
        ((f v).left ≫ eqToHom (masterBlowup_left X.over I)) =
        ((g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)).ker.comap
          (eqToHom (masterBlowup_left X.over I))).comap (f v).left :=
      Scheme.IdealSheafData.comap_comp _ (f v).left (eqToHom (masterBlowup_left X.over I))
    exact h1.trans (congrArg (fun J : (masterBlowup X.over I).left.IdealSheafData =>
      J.comap (f v).left) (ker_eqToHom_comap g.infinityComponent.left (masterBlowup_left X.over I)))
  refine master_infinity_contact_effective_of_normalization X I r hr hcodim g d F hβ f hfac
    v x hx k hk ?_ ?_
  · intro hmem
    apply hgen
    have h1 : genericPoint (Pline).left ∈
        ((g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)).ker.comap
          ((f v).left ≫ eqToHom (masterBlowup_left X.over I))).support := by
      rwa [Scheme.IdealSheafData.support_comap]
    rw [hDinf_comap, Scheme.IdealSheafData.support_comap] at h1
    exact h1
  · rwa [hDinf_comap]

end HodgeAtoms
