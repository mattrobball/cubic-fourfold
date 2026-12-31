module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Computability.Primrec.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.flat_chart_compatibility

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

/-- The canonical pullback identifications and the flat ideal comparison combine to identify
the square-zero ideal on every flat thickening chart. -/
@[blueprint "fixed_source_obstruction_change_ideal_flat_chart_composite"]
theorem fixedSourceObstructionChangeIdealFlatChartComposite
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    (eN : (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf ≅
      tilde (ModuleCat.of (CommRingCat.of R) N))
    {V V' : Scheme.{u}}
    (p : V ⟶ Spec (CommRingCat.of R))
    (p' : V' ⟶ Spec (CommRingCat.of (E.pushout m).Ring)) [Flat p']
    (jV : V ⟶ V')
    (sV : IsPullback jV p p'
      (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))) :
    IsIso ((Scheme.Modules.pullback p).map eN.inv ≫
      ((Scheme.Modules.pullbackComp p
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).app
          (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf).hom ≫
      ((Scheme.Modules.pullbackCongr sV.w.symm).app
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf).hom ≫
      ((Scheme.Modules.pullbackComp jV p').app
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf).inv ≫
      (Scheme.Modules.pullback jV).map
        ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.pullbackSheafHom p')) := by
  have := fixedSourceObstructionChangeIdealFlatChartCompatibility E m p' jV
  infer_instance

end HodgeAtoms.Stack
