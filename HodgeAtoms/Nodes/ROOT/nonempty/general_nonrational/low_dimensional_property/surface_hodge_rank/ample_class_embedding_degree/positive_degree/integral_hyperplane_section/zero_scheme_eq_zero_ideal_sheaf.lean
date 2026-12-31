module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.ZeroScheme
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
import StacksFrontier.AlgebraicGeometry.Variety.Projective.HyperplaneDegreeOneSurjective
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace HodgeAtoms

/-- After transport by an isomorphism of line bundles the local-functional and dual-evaluation
ideals agree. Both represent the same vanishing condition on morphisms to the base. -/
@[blueprint "zero_scheme_eq_zero_ideal_sheaf"]
theorem zeroScheme_eq_zeroIdealSheaf
    {X : Scheme.{u}} (M : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (e : M ≅ L.obj)
    (s : M.presheaf.obj (op ⊤)) :
    Stacks.Divisors.zeroScheme X M s = L.zeroIdealSheaf (e.hom.app ⊤ s) := by
  let t := e.hom.app ⊤ s
  let I := Stacks.Divisors.zeroScheme X M s
  let J := L.zeroIdealSheaf t
  have h (W : Scheme.{u}) (f : W ⟶ X) : I ≤ f.ker ↔ J ≤ f.ker := by
    refine (Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker M s f).symm.trans ?_
    refine (Stacks.Divisors.pullbackGlobalSections_iso_eq_zero_iff f e s).symm.trans ?_
    change Stacks.AlgebraicGeometry.pullbackGlobalSections f L.obj t = 0 ↔ L.zeroIdealSheaf t ≤ f.ker
    rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot,
      ← L.zeroIdealSheaf_pullbackSections f t, Stacks.AlgebraicGeometry.pullbackGlobalSections_apply]
    refine Iff.trans ?_
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L).zeroIdealSheaf_eq_bot_iff
        (f.pullbackSections L.obj ⊤ t)).symm
    exact (congrArg (fun v => v = 0) (Scheme.Hom.pullbackSections_apply f L.obj ⊤ t)).symm.to_iff
  have hJ := h _ J.subschemeι
  have hI := h _ I.subschemeι
  rw [Scheme.IdealSheafData.ker_subschemeι] at hJ hI
  exact le_antisymm (hJ.mpr le_rfl) (hI.mp le_rfl)

end HodgeAtoms
