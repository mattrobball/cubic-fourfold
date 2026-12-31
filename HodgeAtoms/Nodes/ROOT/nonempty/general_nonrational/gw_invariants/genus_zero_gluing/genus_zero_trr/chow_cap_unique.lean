module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.SmoothChowCohomology
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.SmoothIntersectionProductMixed
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.CompletedCapFundamental
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.ChowCohomologyOverFieldIso
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.EnvelopeDescent

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X Y : Scheme}
  (sX : X ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sX]
  (sY : Y ⟶ (fieldChowSituation k).S) [Smooth sY] {f : X ⟶ Y} [LocallyOfFiniteType f]
  (hf : f ≫ sY = sX) (e : ℕ) (he : Stacks.AlgebraicGeometry.RelativeDimension sY e)

include he in
/-- Two bivariant classes on a map to a smooth pure target that carry the target
fundamental class to the source fundamental class agree. -/
@[blueprint "HodgeAtoms.trrChow_cap_unique"]
theorem trrChow_cap_unique (p : ℤ)
    (a b : BivariantClass (fieldChowSituation k) (gysinSystemOfInvertible (fieldChowSituation k))
      sX sY f hf p)
    (ha : a.cap (𝟙 Y) e (fundamentalChowClass (fieldChowSituation k) (𝟙 Y ≫ sY) e) =
      fundamentalChowClass (fieldChowSituation k) (pullback.fst f (𝟙 Y) ≫ sX) (e - p))
    (hb : b.cap (𝟙 Y) e (fundamentalChowClass (fieldChowSituation k) (𝟙 Y ≫ sY) e) =
      fundamentalChowClass (fieldChowSituation k) (pullback.fst f (𝟙 Y) ≫ sX) (e - p)) :
    a = b := by
  subst sX
  let C := fieldChowSituation k
  apply (smoothShiftForward_bijective C (f ≫ sY) sY (𝟙 C.S) f sY rfl
    (Category.comp_id sY) e he p).injective
  apply (bivariantToBaseEval_bijective_field k (f ≫ sY) (p + -(e : ℤ))).injective
  rw [bivariantToBaseEval_apply, bivariantToBaseEval_apply]
  apply congrArg
  have h := bivariantCompositeOfInvertible_flatPullback_cap_fundamentalChowClass
    C (f ≫ sY) sY (𝟙 C.S) f rfl sY (Category.comp_id sY) e he (p := p)
  exact (h a 0 (schemeDeltaDimension_id_fieldChowSituation_le k) (by rw [zero_sub, neg_neg]; exact ha)).trans
    (h b 0 (schemeDeltaDimension_id_fieldChowSituation_le k) (by rw [zero_sub, neg_neg]; exact hb)).symm

include he in
/-- For a map between smooth pure schemes, the fundamental class test
identifies a bivariant class with the Gysin class in the expected degree. -/
@[blueprint "HodgeAtoms.trrChow_cap_gysin"]
theorem trrChow_cap_gysin [Smooth sX] (d : ℕ)
    (hd : Stacks.AlgebraicGeometry.RelativeDimension sX d)
    (a : BivariantClass (fieldChowSituation k) (gysinSystemOfInvertible (fieldChowSituation k))
      sX sY f hf ((e : ℤ) - d))
    (ha : a.cap (𝟙 Y) e (fundamentalChowClass (fieldChowSituation k) (𝟙 Y ≫ sY) e) =
      fundamentalChowClass (fieldChowSituation k) (pullback.fst f (𝟙 Y) ≫ sX)
        ((e : ℤ) - ((e : ℤ) - d))) :
    a = smoothGysinClass (fieldChowSituation k) sX sY hf ((e : ℤ) - d) := by
  refine trrChow_cap_unique sX sY hf e he _ _ _ ha ?_
  have h := smoothGysinChow_fundamentalChowClass sX sY hf d e hd he
  rw [smoothGysinChow, lciGysinChow, BivariantClass.capTargetHom_apply, BivariantClass.capTarget,
    chowGroupCongr_fundamentalChowClass] at h
  apply chowPushforwardOfIso_injective (fieldChowSituation k)
    (pullback.fst f (𝟙 Y) ≫ sX) sX (pullbackIdIso f).inv (pullbackIdIso_inv_comp _ _) _
  rw [chowPushforwardOfIso_fundamentalChowClass]
  exact h

end HodgeAtoms
