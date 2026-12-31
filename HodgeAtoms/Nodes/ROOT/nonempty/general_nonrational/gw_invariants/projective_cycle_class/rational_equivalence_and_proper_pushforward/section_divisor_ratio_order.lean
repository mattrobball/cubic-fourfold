module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- If the quotient of two nonzero global sections of one line bundle is `g` on a dense
trivialization, their section divisors differ coefficientwise by the order of `g`. -/
@[blueprint "section_divisor_ratio_order"]
theorem sectionDivisorRatioOrder
    (d : ℕ) (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left]
    [SmoothOfRelativeDimension d W.hom]
    [IsProjective W.hom] [ConnectedSpace W.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left)
    (s t : Γ(L.obj, ⊤)) (hs : s ≠ 0) (ht : t ≠ 0)
    (U : W.left.Opens) (hU : Dense (U : Set W.left))
    (e : SheafOfModules.free (R := W.left.ringCatSheaf.over U) PUnit ≅ L.obj.over U)
    (g : W.left.functionFieldˣ)
    (hRatio : Scheme.Modules.rationalFunction L.obj e hU ⊤ s =
      (g : W.left.functionField) * Scheme.Modules.rationalFunction L.obj e hU ⊤ t)
    (E : TauCeti.AlgebraicGeometry.CodimensionOnePoint W.left) :
    W.left.ord (g : W.left.functionField) E =
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
          (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := d) L.obj s hs) E -
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff
          (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := d) L.obj t ht) E := by
  let fₛ := Scheme.Modules.rationalFunction L.obj e hU ⊤ s
  let fₜ := Scheme.Modules.rationalFunction L.obj e hU ⊤ t
  have hfₛ : fₛ ≠ 0 := by
    intro h
    exact hs ((Scheme.Modules.rationalFunction_eq_zero_iff L.obj e hU ⊤ s).mp h)
  have hfₜ : fₜ ≠ 0 := by
    intro h
    exact ht ((Scheme.Modules.rationalFunction_eq_zero_iff L.obj e hU ⊤ t).mp h)
  cases d with
  | zero =>
      have hdim : topologicalKrullDim W.left = 0 := by
        exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          W.hom
      have hcoe := TauCeti.coheight_le_topologicalKrullDim (E : W.left)
      have hE := E.property
      rw [hdim] at hcoe
      rw [hE] at hcoe
      norm_num at hcoe
  | succ k =>
      letI : AlgebraicGeometry.IsNoetherian W.left := AlgebraicGeometry.isNoetherian_of_isProjective W
      letI : Smooth W.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := W.hom)
      letI : ∀ x : W.left, IsRegularLocalRing (W.left.presheaf.stalk x) :=
        fun x => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth W.hom x
      obtain ⟨V, frame, hE⟩ :=
        Scheme.Modules.exists_mem_trivialization L.obj (E : W.left)
      letI : Nonempty V := ⟨(E : W.left), hE⟩
      let j : V ⟶ ⊤ := homOfLE le_top
      let sV : Γ(L.obj, V) := L.obj.presheaf.map j.op s
      let tV : Γ(L.obj, V) := L.obj.presheaf.map j.op t
      have hsMap : Scheme.Modules.rationalFunction L.obj e hU V sV = fₛ := by
        dsimp [sV]
        exact Scheme.Modules.rationalFunction_map L.obj e hU j s
      have htMap : Scheme.Modules.rationalFunction L.obj e hU V tV = fₜ := by
        dsimp [tV]
        exact Scheme.Modules.rationalFunction_map L.obj e hU j t
      obtain ⟨a, ha⟩ :=
        Scheme.Modules.exists_rationalFunction_eq_mul L.obj e hU frame (𝟙 V) sV
      obtain ⟨b, hb⟩ :=
        Scheme.Modules.exists_rationalFunction_eq_mul L.obj e hU frame (𝟙 V) tV
      let q := Scheme.Modules.trivializationGeneratorRationalUnit L.obj e hU frame
      have hsectionA : sV = a • Scheme.Modules.trivializationGenerator L.obj frame := by
        apply Scheme.Modules.rationalFunction_injective L.obj e hU V
        calc
          Scheme.Modules.rationalFunction L.obj e hU V sV =
              W.left.germToFunctionField V a * (q : W.left.functionField) := ha
          _ = W.left.germToFunctionField V a *
              Scheme.Modules.rationalFunction L.obj e hU V
                (Scheme.Modules.trivializationGenerator L.obj frame) := by
              rw [← Scheme.Modules.coe_trivializationGeneratorRationalUnit L.obj e hU frame]
          _ = Scheme.Modules.rationalFunction L.obj e hU V
                (a • Scheme.Modules.trivializationGenerator L.obj frame) :=
              (Scheme.Modules.rationalFunction_smul L.obj e hU V a
                (Scheme.Modules.trivializationGenerator L.obj frame)).symm
      have hsectionB : tV = b • Scheme.Modules.trivializationGenerator L.obj frame := by
        apply Scheme.Modules.rationalFunction_injective L.obj e hU V
        calc
          Scheme.Modules.rationalFunction L.obj e hU V tV =
              W.left.germToFunctionField V b * (q : W.left.functionField) := hb
          _ = W.left.germToFunctionField V b *
              Scheme.Modules.rationalFunction L.obj e hU V
                (Scheme.Modules.trivializationGenerator L.obj frame) := by
              rw [← Scheme.Modules.coe_trivializationGeneratorRationalUnit L.obj e hU frame]
          _ = Scheme.Modules.rationalFunction L.obj e hU V
                (b • Scheme.Modules.trivializationGenerator L.obj frame) :=
              (Scheme.Modules.rationalFunction_smul L.obj e hU V b
                (Scheme.Modules.trivializationGenerator L.obj frame)).symm
      have hqA : fₛ = W.left.germToFunctionField V a * (q : W.left.functionField) :=
        hsMap.symm.trans ha
      have hqB : fₜ = W.left.germToFunctionField V b * (q : W.left.functionField) :=
        htMap.symm.trans hb
      have hscaled : W.left.germToFunctionField V a * (q : W.left.functionField) =
          ((g : W.left.functionField) * W.left.germToFunctionField V b) *
            (q : W.left.functionField) := by
        calc
          _ = fₛ := hqA.symm
          _ = (g : W.left.functionField) * fₜ := hRatio
          _ = (g : W.left.functionField) *
              (W.left.germToFunctionField V b * (q : W.left.functionField)) := by rw [hqB]
          _ = _ := by ring
      have hlocalRatio : W.left.germToFunctionField V a =
          (g : W.left.functionField) * W.left.germToFunctionField V b :=
        mul_right_cancel₀ (Units.ne_zero q) hscaled
      have ha0 : W.left.germToFunctionField V a ≠ 0 := by
        intro hz
        apply hfₛ
        rw [hqA, hz]
        simp
      have hb0 : W.left.germToFunctionField V b ≠ 0 := by
        intro hz
        apply hfₜ
        rw [hqB, hz]
        simp
      have hlocalUnits :
          Units.mk0 (W.left.germToFunctionField V a) ha0 =
            g * Units.mk0 (W.left.germToFunctionField V b) hb0 := by
        apply Units.ext
        exact hlocalRatio
      have hlocalOrderUnits :
          TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt E
              (Additive.ofMul (Units.mk0 (W.left.germToFunctionField V a) ha0)) =
            TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt E (Additive.ofMul g) +
              TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt E
                (Additive.ofMul (Units.mk0 (W.left.germToFunctionField V b) hb0)) := by
        rw [hlocalUnits]
        change TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt E
            (Additive.ofMul g +
              Additive.ofMul (Units.mk0 (W.left.germToFunctionField V b) hb0)) = _
        rw [map_add]
      have hlocalOrder : W.left.ord (W.left.germToFunctionField V a) E =
          W.left.ord (g : W.left.functionField) E +
            W.left.ord (W.left.germToFunctionField V b) E := by
        simpa using hlocalOrderUnits
      have hcoordA : Scheme.Modules.trivializationCoordinate L.obj frame (𝟙 V)
          (L.obj.presheaf.map j.op s) = a := by
        change Scheme.Modules.trivializationCoordinate L.obj frame (𝟙 V) sV = a
        rw [hsectionA, LinearEquiv.map_smul]
        simp
      have hcoordB : Scheme.Modules.trivializationCoordinate L.obj frame (𝟙 V)
          (L.obj.presheaf.map j.op t) = b := by
        change Scheme.Modules.trivializationCoordinate L.obj frame (𝟙 V) tV = b
        rw [hsectionB, LinearEquiv.map_smul]
        simp
      have hCoeffS := (OfflineLineSectionDivisor.lineBundleSectionDivisor_coeff
        (k := k) L.obj s hs V frame V frame E hE hE).1
      have hCoeffT := (OfflineLineSectionDivisor.lineBundleSectionDivisor_coeff
        (k := k) L.obj t ht V frame V frame E hE hE).1
      rw [hcoordA] at hCoeffS
      rw [hcoordB] at hCoeffT
      rw [hCoeffS, hCoeffT]
      omega

end HodgeAtoms
