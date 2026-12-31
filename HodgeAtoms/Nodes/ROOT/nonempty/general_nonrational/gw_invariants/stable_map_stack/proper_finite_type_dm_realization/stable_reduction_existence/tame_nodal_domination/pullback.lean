module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- Normalization commutes with the two etale maps out of a chart: if `W` is etale over
both `X` and `Z` over a common base `S`, with compatible cartesian squares exhibiting `WK`
as the common generic fibre, and the normalization of `Z` in its generic fibre is at worst
nodal over `S`, then the pullback-chart `W ×_X (normalization of X)` mapping to `S` is at
worst nodal. The chart scheme is identified with the normalization of `WK`, which is etale
over the normalization of `Z`. -/
theorem atWorstNodal_pullback_fst_fromNormalization {S X Z C ZK W WK : Scheme.{u}}
    {g : X ⟶ S} {h : Z ⟶ S} {jC : C ⟶ X} {jZ : ZK ⟶ Z} {jW : WK ⟶ W}
    {w : W ⟶ X} {u : W ⟶ Z} {tX : WK ⟶ C} {tZ : WK ⟶ ZK}
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact h] [QuasiSeparated h]
    [QuasiCompact jC] [QuasiSeparated jC] [QuasiCompact jZ] [QuasiSeparated jZ]
    [QuasiCompact jW] [QuasiSeparated jW] [Etale w] [Etale u]
    (sqX : IsPullback tX jW jC w) (sqZ : IsPullback tZ jW jZ u)
    (hw : w ≫ g = u ≫ h)
    (hZ : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (jZ.fromNormalization ≫ h)) :
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (pullback.fst jC.fromNormalization w ≫ (jC.fromNormalization ≫ g)) := by
  classical
  have use1 := Stacks.AlgebraicGeometry.isPullback_normalizationMap_of_smooth jC w sqX
  have use2 := Stacks.AlgebraicGeometry.isPullback_normalizationMap_of_smooth jZ u sqZ
  set e1 : pullback jC.fromNormalization w ≅ Scheme.Hom.normalization jW :=
    use1.isoPullback.symm with he1
  set normMap2 := Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap jZ jW tZ u sqZ.w with hnorm2
  set θ : pullback jC.fromNormalization w ⟶ Scheme.Hom.normalization jZ :=
    e1.hom ≫ normMap2 with hθdef
  have hsnd : e1.hom ≫ jW.fromNormalization = pullback.snd jC.fromNormalization w := by
    show use1.isoPullback.inv ≫ jW.fromNormalization =
      pullback.snd jC.fromNormalization w
    rw [Iso.inv_comp_eq, use1.isoPullback_hom_snd]
  have hnorm : normMap2 ≫ jZ.fromNormalization = jW.fromNormalization ≫ u :=
    Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization
      jZ jW tZ u sqZ.w
  have key : θ ≫ (jZ.fromNormalization ≫ h) =
      pullback.fst jC.fromNormalization w ≫ (jC.fromNormalization ≫ g) := by
    calc θ ≫ (jZ.fromNormalization ≫ h)
        = e1.hom ≫ (jW.fromNormalization ≫ (u ≫ h)) := by
          rw [hθdef, Category.assoc, ← Category.assoc normMap2 jZ.fromNormalization h, hnorm,
            Category.assoc]
      _ = e1.hom ≫ (jW.fromNormalization ≫ (w ≫ g)) := by rw [← hw]
      _ = (pullback.snd jC.fromNormalization w ≫ w) ≫ g := by
          rw [← Category.assoc e1.hom jW.fromNormalization (w ≫ g), hsnd, Category.assoc]
      _ = pullback.fst jC.fromNormalization w ≫ (jC.fromNormalization ≫ g) := by
          rw [← Category.assoc, pullback.condition]
  have hθet : Etale θ := by
    have h1 : normMap2 =
        use2.isoPullback.hom ≫ pullback.fst jZ.fromNormalization u :=
      (use2.isoPullback_hom_fst).symm
    rw [hθdef, h1]
    infer_instance
  haveI := hθet
  rw [← key]
  exact hZ.comp_of_etale θ

end HodgeAtoms.Stack
