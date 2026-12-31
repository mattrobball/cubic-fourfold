module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
import StacksFrontier.AlgebraicGeometry.Chow.PointClosureFractionFieldOrder

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SchemeFundamentalCyclePreparation

namespace HodgeAtoms

universe u

/-- Read the order of a local equation of a strict parameter fibre
as its scheme-theoretic generic multiplicity. -/
theorem ord_eq_length_zero_fibre {X Z : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) (hz : z ∈ genericPoints Z)
    (hx : Order.coheight (i z) = 1)
    (r : X.presheaf.stalk (i z)) (hr : r ≠ 0)
    (hker : RingHom.ker (i.stalkMap z).hom = Ideal.span {r}) :
    X.ord (algebraMap _ X.functionField r) (i z) = genericComponentLengthCycle Z z := by
  let R := X.presheaf.stalk (i z)
  let S := Z.presheaf.stalk z
  let : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  let : Algebra R S := (i.stalkMap z).hom.toAlgebra
  have hs : Function.Surjective (algebraMap R S) :=
    SurjectiveOnStalks.stalkMap_surjective i z
  have e : (R ⧸ Ideal.span {r}) ≃ₗ[R] S :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective (Algebra.linearMap R S) hs)
  have he : Ring.ord R r = Module.length S S :=
    e.length_eq.trans (Module.length_eq_of_surjective hs)
  rw [genericComponentLengthCycle_apply Z z hz, ← he, Scheme.ord_eq_iff hx
    ((map_ne_zero_iff _ (IsFractionRing.injective R X.functionField)).mpr hr)]
  exact Stacks.Chow.ordFrac_algebraMap_eq_ofAdd hr

end HodgeAtoms
