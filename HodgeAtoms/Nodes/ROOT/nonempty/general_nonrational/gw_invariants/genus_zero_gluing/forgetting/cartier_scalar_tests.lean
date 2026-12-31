module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Test a map on generators of the two lines. Vanishing detects the actual
parameter, while injectivity is equivalent to its regularity. -/
theorem forgettingCartier_scalar_tests {Y : StackInGroupoids.{u}}
    (Q : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (f : M ⟶ N) (m : M.val.obj (op Q.object)) (n : N.val.obj (op Q.object))
    (hm : Function.Bijective (fun r : Γ(Q.U, ⊤) => dmChartFunction Q r • m))
    (hn : Function.Bijective (fun r : Γ(Q.U, ⊤) => dmChartFunction Q r • n))
    (a : Γ(Q.U, ⊤)) (ha : f.val.app (op Q.object) m = dmChartFunction Q a • n) :
    (Function.Injective (f.val.app (op Q.object)) ↔ Function.Injective (fun r => r * a)) ∧
      (f.val.app (op Q.object) = 0 ↔ a = 0) := by
  obtain ⟨e, he⟩ := exists_dmChartFunction_equiv Q
  have h (r : Γ(Q.U, ⊤)) : f.val.app (op Q.object) (dmChartFunction Q r • m) =
      dmChartFunction Q (r * a) • n := by
    rw [map_smul, ha, ← mul_smul, he, he, he, map_mul]
  constructor
  · constructor
    · intro hf r s hrs
      apply hm.1
      apply hf
      exact (h r).trans ((congrArg (fun z => dmChartFunction Q z • n) hrs).trans (h s).symm)
    · intro hinj x y hxy
      obtain ⟨r, rfl⟩ := hm.2 x
      obtain ⟨s, rfl⟩ := hm.2 y
      exact congrArg (fun z => dmChartFunction Q z • m)
        (hinj (hn.1 ((h r).symm.trans (hxy.trans (h s)))))
  · constructor
    · intro hf
      apply hn.1
      change dmChartFunction Q a • n = dmChartFunction Q 0 • n
      rw [← ha, hf, he, map_zero, zero_smul]
      rfl
    · rintro rfl
      ext x
      obtain ⟨r, rfl⟩ := hm.2 x
      change f.val.app (op Q.object) (dmChartFunction Q r • m) = 0
      rw [h, mul_zero, he, map_zero, zero_smul]

end HodgeAtoms.Stack
