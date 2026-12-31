module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinity_marking_contact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stalk_order
import Mathlib.RingTheory.Spectrum.Prime.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)

/-- If a genus-zero stable map over `Spec ℂ` to the master blowup has exact finite positive contact
order `k > 0` with the infinity divisor at some marking in the affine-neighborhood sense, then
subtracting `(0, ![k, -k, 0])` from its numerical curve coordinates remains in the effective monoid
of the equivariant curve lattice. -/
theorem master_infinity_effective_of_exact_contact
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
        Dinf.IsEffectiveCartier →
        (∃ Ω : F.toStableMap.obj.of.obj.curve.total.Opens,
          Set.range (F.toStableMap.obj.of.obj.curve.marking i) ⊆
            (Ω : Set F.toStableMap.obj.of.obj.curve.total) ∧
          ∀ W' : F.toStableMap.obj.of.obj.curve.total.affineOpens, W'.val ≤ Ω →
            (Dinf.comap m).ideal W' ≤
              ((F.toStableMap.obj.of.obj.curve.marking i).ker ^ k).ideal W') →
        ¬ (∃ Ω : F.toStableMap.obj.of.obj.curve.total.Opens,
          Set.range (F.toStableMap.obj.of.obj.curve.marking i) ⊆
            (Ω : Set F.toStableMap.obj.of.obj.curve.total) ∧
          ∀ W' : F.toStableMap.obj.of.obj.curve.total.affineOpens, W'.val ≤ Ω →
            (Dinf.comap m).ideal W' ≤
              ((F.toStableMap.obj.of.obj.curve.marking i).ker ^ (k + 1)).ideal W') →
        ∃ e : lat.2.1.1, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
          (0, ![(k : ℤ), -(k : ℤ), 0]) + e.val := by
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  intro lat F hβ i k hk m Dinf hD hge hlt
  have hpt : (IsLocalRing.closedPoint ℂ : Spec (CommRingCat.of ℂ)) = (default : S) :=
    Subsingleton.elim _ _
  have hclosed :
      F.toStableMap.obj.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ) =
        F.toStableMap.obj.of.obj.curve.marking i (default : S) :=
    congrArg (F.toStableMap.obj.of.obj.curve.marking i) hpt
  have hge_stalk :=
    (pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow
      F.toStableMap.obj.of.obj.curve i m Dinf hD k).mp hge
  have hlt_stalk :
      ¬ (Dinf.comap m).stalkIdeal
          (F.toStableMap.obj.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ)) ≤
        IsLocalRing.maximalIdeal
          (F.toStableMap.obj.of.obj.curve.total.presheaf.stalk
            (F.toStableMap.obj.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ))) ^ (k + 1) :=
    fun h =>
      hlt ((pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow
        F.toStableMap.obj.of.obj.curve i m Dinf hD (k + 1)).mpr h)
  have hle_congr : ∀ (j : ℕ) {a b : F.toStableMap.obj.of.obj.curve.total}, a = b →
      ((Dinf.comap m).stalkIdeal a ≤
          IsLocalRing.maximalIdeal (F.toStableMap.obj.of.obj.curve.total.presheaf.stalk a) ^ j ↔
        (Dinf.comap m).stalkIdeal b ≤
          IsLocalRing.maximalIdeal (F.toStableMap.obj.of.obj.curve.total.presheaf.stalk b) ^ j) := by
    rintro j a _ rfl
    rfl
  have hord :
      (Dinf.comap m).stalkIdeal
          (F.toStableMap.obj.of.obj.curve.marking i (default : S)) ≤
        IsLocalRing.maximalIdeal
          (F.toStableMap.obj.of.obj.curve.total.presheaf.stalk
            (F.toStableMap.obj.of.obj.curve.marking i (default : S))) ^ k :=
    (hle_congr k hclosed).mp hge_stalk
  have hnot :
      ¬ (Dinf.comap m).stalkIdeal
          (F.toStableMap.obj.of.obj.curve.marking i (default : S)) ≤
        IsLocalRing.maximalIdeal
          (F.toStableMap.obj.of.obj.curve.total.presheaf.stalk
            (F.toStableMap.obj.of.obj.curve.marking i (default : S))) ^ (k + 1) :=
    fun h => hlt_stalk ((hle_congr (k + 1) hclosed).mpr h)
  have hne :
      (Dinf.comap m).stalkIdeal
        (F.toStableMap.obj.of.obj.curve.marking i (default : S)) ≠ ⊥ := by
    intro hbot
    apply hnot
    rw [hbot]
    exact bot_le
  exact master_infinity_contact_effective_of_marking_order X I r hr hcodim g d F hβ i k hk hne hord

end HodgeAtoms
