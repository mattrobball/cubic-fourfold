module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The ideal pullback comparison stays invertible after any further pullback when the
chart map to the thickening is flat. -/
@[blueprint "fixed_source_obstruction_change_ideal_flat_chart_compatibility"]
theorem fixedSourceObstructionChangeIdealFlatChartCompatibility
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    {V V' : Scheme.{u}}
    (p' : V' ⟶ Spec (CommRingCat.of (E.pushout m).Ring)) [Flat p']
    (jV : V ⟶ V') :
    IsIso ((Scheme.Modules.pullback jV).map
      ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.pullbackSheafHom p')) := by
  exact Functor.map_isIso _ _

end HodgeAtoms.Stack
