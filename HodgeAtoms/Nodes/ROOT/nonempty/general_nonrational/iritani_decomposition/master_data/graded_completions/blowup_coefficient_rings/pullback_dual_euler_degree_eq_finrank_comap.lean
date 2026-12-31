module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

universe u

/-- Let `k` be a field, `X` a scheme over `Spec k`, and `Y` a scheme. Let `f : X ⟶ Y` be a
morphism. Let `D` be an effective Cartier divisor on `Y` such that the inverse image
`D.comap f` is again an effective Cartier divisor on `X`, the subscheme of `D.comap f` is
finite over `Spec k`, and the structure sheaf of `X` has finite-dimensional cohomology groups
over `k` in degrees zero and one. For any point `s` of `Spec k`, the Euler-characteristic
degree over `k` of the pullback along `f` of the dual of the ideal line bundle `𝒪_Y(-D)`
equals, as an integer, the rank over `Spec k` of `D.comap f` at `s`. -/
@[blueprint "pullback_dual_euler_degree_eq_finrank_comap"]
theorem pullbackDualEulerDegreeEqFinrankComap
    {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
    (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hI : I.IsEffectiveCartier) (hI' : (I.comap f).IsEffectiveCartier)
    [IsFinite ((I.comap f).subschemeι ≫ X ↘ Spec (.of k))]
    [FiniteDimensional k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (s : Spec (.of k)) :
    ((InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf.dual).eulerDegree k =
      (((I.comap f).subschemeι ≫ X ↘ Spec (.of k)).finrank s : ℤ) := by
  have hcard : LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf) =
      LineBundleClass.mk hI'.toInvertibleSheaf :=
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf
      hI hI'
  calc ((InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf.dual).eulerDegree k
      = LineBundleClass.eulerDegree k
          (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf.dual)) :=
        (LineBundleClass.eulerDegree_mk k _).symm
    _ = LineBundleClass.eulerDegree k
          (LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf.dual)) := by
        rw [LineBundleClass.pullback_mk]
    _ = LineBundleClass.eulerDegree k
          (LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) := by
        rw [← LineBundleClass.inv_mk]
    _ = LineBundleClass.eulerDegree k
          ((LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf))⁻¹) := by
        rw [LineBundleClass.pullback_inv]
    _ = LineBundleClass.eulerDegree k (LineBundleClass.mk hI'.toInvertibleSheaf)⁻¹ := by
        rw [hcard]
    _ = (((I.comap f).subschemeι ≫ X ↘ Spec (.of k)).finrank s : ℤ) :=
        _root_.AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf k (I.comap f) hI' s

end HodgeAtoms.BlowupCoefficientRings
