module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_stalk_length
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardClosedSubscheme
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.Topology.Sober

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A point lying over a generic point under a finite morphism is generic. -/
theorem cartier_mem_genericPoints_of_finite {X Y : Scheme.{u}} (m : X ⟶ Y)
    [AlgebraicGeometry.IsFinite m] (x : X) (hx : m.base x ∈ genericPoints Y) :
    x ∈ genericPoints X := by
  rw [TauCeti.mem_genericPoints_iff]
  intro x' hx'
  have h1 : m.base x' = m.base x :=
    (TauCeti.mem_genericPoints_iff.mp hx) _ (hx'.map m.continuous)
  haveI : DiscreteTopology (m.base ⁻¹' {m.base x}) :=
    (AlgebraicGeometry.Scheme.Hom.isDiscrete_preimage_singleton m (m.base x)).to_subtype
  have h2 : (⟨x', h1⟩ : m.base ⁻¹' {m.base x}) ⤳ ⟨x, rfl⟩ := (subtype_specializes_iff _ _).mpr hx'
  exact congrArg Subtype.val h2.eq

/-- The coefficient of the fundamental cycle of a scheme at a generic point of
the right dimension is the length of the local ring there. -/
theorem cartier_cycle_bot_apply {K : Type u} [Field K] {T : Scheme.{u}}
    [IsLocallyNoetherian T] (pT : T ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pT]
    (k : ℤ) (x : T) (hx : x ∈ genericPoints T)
    (hd : Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation K).dimensionFunction pT x = k) :
    (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation K) pT
        (⊥ : T.IdealSheafData).subschemeι k).val x =
      @SchemeFundamentalCyclePreparation.genericComponentLengthCycle T inferInstance x := by
  classical
  haveI : CategoryTheory.IsIso (⊥ : T.IdealSheafData).subschemeι :=
    (AlgebraicGeometry.Scheme.isIso_subschemeι_iff_eq_bot ⊥).mpr rfl
  have key : ∀ {Z : Scheme.{u}} (i : Z ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
      [IsIso i],
      (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation K) pT
          i k).val x =
        @SchemeFundamentalCyclePreparation.genericComponentLengthCycle T inferInstance x := by
    intro Z i _ _
    obtain ⟨y, hy⟩ : ∃ y : Z, i.base y = x := by
      refine ⟨(inv i).base x, ?_⟩
      change ((inv i) ≫ i).base x = x
      rw [IsIso.inv_hom_id]
      rfl
    have hgen : y ∈ genericPoints Z :=
      cartier_mem_genericPoints_of_finite i y (hy.symm ▸ hx)
    subst hy
    have h := Stacks.Chow.cycleAssociatedToClosedSubscheme_apply
      (Stacks.Chow.fieldChowSituation K) pT i k ⟨y, hgen⟩ hd
    rw [h.trans (Stacks.Chow.componentMultiplicity_eq_length_stalk i ⟨y, hgen⟩),
      SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply T _ hx,
      HodgeAtoms.Stack.etaleStalkLengthInvariant i inferInstance y _ rfl]
  exact key _

end HodgeAtoms.Stack
