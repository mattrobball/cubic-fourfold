module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The generic fibre of a dominant morphism of integral schemes locally of finite type
over a field, whose source has dimension one more than the target, is integral of
dimension one. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.generic_fibre_scheme_dimension"]
theorem genericFibre_scheme_dimension {L : Type u} [Field L] {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (pX : X ⟶ Spec (CommRingCat.of L)) (pY : Y ⟶ Spec (CommRingCat.of L))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [IsDominant f]
    (n : ℕ) (hXdim : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞))
    (hYdim : topologicalKrullDim Y = ((n : ℕ) : WithBot ℕ∞)) :
    AlgebraicGeometry.IsIntegral (f.fiber (genericPoint Y)) ∧
      topologicalKrullDim (f.fiber (genericPoint Y)) = 1 := by
  letI : X.Over (Spec (CommRingCat.of L)) := ⟨pX⟩
  letI : Y.Over (Spec (CommRingCat.of L)) := ⟨pY⟩
  letI : f.IsOver (Spec (CommRingCat.of L)) := ⟨hf⟩
  haveI : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of L)) :=
    inferInstanceAs (LocallyOfFiniteType pX)
  haveI : LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of L)) :=
    inferInstanceAs (LocallyOfFiniteType pY)
  have hmap : f (genericPoint X) = genericPoint Y :=
    Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant f
  have hint : AlgebraicGeometry.IsIntegral (f.fiber (genericPoint Y)) :=
    Stacks.AlgebraicGeometry.isIntegral_fiber_genericPoint f
  refine ⟨hint, ?_⟩
  have hfib : f.fiber (f (genericPoint X)) = f.fiber (genericPoint Y) :=
    congrArg _ hmap
  have hAsFib : IsGenericPoint (f.asFiber (genericPoint X)) Set.univ :=
    Stacks.AlgebraicGeometry.isGenericPoint_asFiber_of_isGenericPoint f
      (genericPoint X) (genericPoint_spec ↥X)
  have hdimFib : ((Order.height (f.asFiber (genericPoint X)) : ℕ∞) : WithBot ℕ∞)
      = topologicalKrullDim (f.fiber (f (genericPoint X))) :=
    hAsFib.height_eq_topologicalKrullDim
  have hdimX : ((Order.height (genericPoint X) : ℕ∞) : WithBot ℕ∞)
      = topologicalKrullDim X :=
    (genericPoint_spec (α := X)).height_eq_topologicalKrullDim
  have hdimY : ((Order.height (genericPoint Y) : ℕ∞) : WithBot ℕ∞)
      = topologicalKrullDim Y :=
    (genericPoint_spec (α := Y)).height_eq_topologicalKrullDim
  have hheight := TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber L f
    (genericPoint X)
  have hhY : Order.height (f (genericPoint X)) = Order.height (genericPoint Y) :=
    congrArg _ hmap
  rw [hhY] at hheight
  have h_eq : ((n : WithBot ℕ∞) + (Order.height (f.asFiber (genericPoint X)) : WithBot ℕ∞))
      = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    have h1 : (((Order.height (genericPoint X) : ℕ∞) : WithBot ℕ∞))
        = (((Order.height (genericPoint Y) : ℕ∞) : WithBot ℕ∞)
          + ((Order.height (f.asFiber (genericPoint X)) : ℕ∞) : WithBot ℕ∞)) := by
      rw [← WithBot.coe_add, hheight]
    rw [hdimX, hXdim, hdimY, hYdim] at h1
    exact h1.symm
  rw [← hfib, ← hdimFib]
  have h2 : (n : ℕ∞) + (Order.height (f.asFiber (genericPoint X)) : ℕ∞) = (n + 1 : ℕ∞) := by
    have := WithBot.coe_injective h_eq
    simpa using this
  have h3 : (Order.height (f.asFiber (genericPoint X)) : ℕ∞) = 1 := by
    have hn : ((n : ℕ∞)) ≠ ⊤ := by simp
    refine WithTop.add_left_cancel hn ?_
    exact_mod_cast h2
  rw [h3]
  simp

end HodgeAtoms
