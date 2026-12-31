module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Topology.Sober
@[expose] public section
open AlgebraicGeometry
namespace SchemeFundamentalCyclePreparation
/-- A locally Noetherian scheme has finite local length at the generic point of every irreducible
component: the stalk there is a Noetherian local ring of dimension zero, hence Artinian. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.generic_stalk_length_finite"] theorem genericStalk_length_ne_top (T : Scheme) [IsLocallyNoetherian T] (x : genericPoints T) :
    Module.length (T.presheaf.stalk x.1) (T.presheaf.stalk x.1) ≠ ⊤ := by
  have hcoheight : Order.coheight x.1 = 0 := by
    rw [Order.coheight_eq_zero, isMax_iff_forall_not_lt]
    intro y hy
    have hsp : y ⤳ x.1 := hy.le
    have := TauCeti.mem_genericPoints_iff.mp x.2 y hsp
    exact hy.ne this.symm
  have hdim : ringKrullDim (T.presheaf.stalk x.1) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, hcoheight]; rfl
  have : Ring.KrullDimLE 0 (T.presheaf.stalk x.1) := by
    rw [Ring.krullDimLE_iff, hdim]; rfl
  have : IsArtinianRing (T.presheaf.stalk x.1) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  exact Module.length_ne_top
end SchemeFundamentalCyclePreparation
