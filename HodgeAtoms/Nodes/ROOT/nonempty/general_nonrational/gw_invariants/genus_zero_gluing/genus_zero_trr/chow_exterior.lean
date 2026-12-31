module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RealizationChowBridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ExteriorProductIntersection

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Chow Stacks.WeilCohomology
open scoped TensorProduct

namespace HodgeAtoms

theorem trrChow_exterior {k : Type} [Field k] {X Y : Scheme.{0}}
    (sX : X ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sX] [Smooth sX]
    (sY : Y ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sY] [Smooth sY]
    {d e : ℕ} (hX : Stacks.AlgebraicGeometry.RelativeDimension sX d)
    (hY : Stacks.AlgebraicGeometry.RelativeDimension sY e)
    (a b i j : ℤ) (ha : a + i = d) (hb : b + j = e)
    (x : chowGroup (fieldChowSituation k) sX a) (y : chowGroup (fieldChowSituation k) sY b) :
    chowGroupToCodimension (pullback.fst sX sY ≫ sX) (a + b) (i + j)
      (chowExteriorProduct (fieldChowSituation k) (fieldChowSituation_dimensionFunction_of_isClosed k)
        sX sY a b (x ⊗ₜ[ℤ] y)) =
    codimensionIntersectionProduct k (pullback.fst sX sY ≫ sX) i j
      (codimensionGysin (pullback.fst sX sY ≫ sX) sX (f := pullback.fst sX sY) rfl i
        (chowGroupToCodimension sX a i x))
      (codimensionGysin (pullback.fst sX sY ≫ sX) sY (f := pullback.snd sX sY) pullback.condition.symm j
        (chowGroupToCodimension sY b j y)) := by
  have hW := relativeDimension_prodBase k sX sY hX hY
  have h₁ := relativeDimension_fst k sX sY hY
  have h₂ := relativeDimension_snd k sX sY hX
  rw [codimensionGysin_chowGroupToCodimension_of_flat' _ _ rfl hW hX h₁ rfl a i (by omega),
    codimensionGysin_chowGroupToCodimension_of_flat' _ _ pullback.condition.symm hW hY h₂
      (Nat.add_comm d e) b j (by omega),
    ← chowGroupToCodimension_selfIntersectionProduct _ hW _ _ i j (by omega) (by omega)]
  exact eq_of_heq (chowGroupToCodimension_congr _ rfl (by omega) _
    (selfIntersectionProduct_flatPullbackChow_fst_snd sX sY hX hY a b x y).symm)

end HodgeAtoms
