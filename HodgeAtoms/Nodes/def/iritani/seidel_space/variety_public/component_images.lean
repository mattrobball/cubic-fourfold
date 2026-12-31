module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.OrderOfElement
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents

public section

namespace HodgeAtoms

open scoped Pointwise
open TopologicalSpace

/-- A complex torus acts trivially on each finite orbit, since every
element has a root of order the cardinality of the permutation group. -/
theorem complexTorus_fixed_of_finite_orbit {ι : Type*} {X : Type*}
    [MulAction (ι → ℂˣ) X] (x : X) (hf : (MulAction.orbit (ι → ℂˣ) x).Finite)
    (t : ι → ℂˣ) : t • x = x := by
  classical
  let O := MulAction.orbit (ι → ℂˣ) x
  letI : Fintype O := hf.fintype
  let n := Fintype.card (Equiv.Perm O)
  have hn : 0 < n := Fintype.card_pos
  have hr : ∀ i, ∃ z : ℂˣ, z ^ n = t i := by
    intro i
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t i : ℂ) hn
    have hne : z ≠ 0 := by
      intro he
      rw [he, zero_pow hn.ne'] at hz
      exact (t i).ne_zero hz.symm
    refine ⟨Units.mk0 z hne, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact hz
  choose s hs using hr
  have e : s ^ n = t := funext fun i => (Pi.pow_apply s n i).trans (hs i)
  let ρ := MulAction.toPermHom (ι → ℂˣ) ↥(MulAction.orbit (ι → ℂˣ) x)
  have hp : ρ t = 1 := by
    rw [← e, map_pow]
    exact pow_card_eq_one
  let x' : ↥(MulAction.orbit (ι → ℂˣ) x) := ⟨x, MulAction.mem_orbit_self x⟩
  exact congrArg (fun p : Equiv.Perm ↥(MulAction.orbit (ι → ℂˣ) x) => (p x').val) hp

/-- Even when the lifts of individual torus elements are chosen independently,
each irreducible component has invariant image on points. -/
theorem complexTorus_component_image_invariant {ι C P Y : Type*}
    [TopologicalSpace C] [NoetherianSpace C] [MulAction (ι → ℂˣ) Y]
    (pt : P → C) (f : P → Y)
    (hlift : ∀ t : ι → ℂˣ, ∃ (e : C ≃ₜ C) (p : P ≃ P),
      (∀ x, pt (p x) = e (pt x)) ∧ ∀ x, f (p x) = t • f x)
    {Z : Set C} (hZ : Z ∈ irreducibleComponents C) (t : ι → ℂˣ) :
    t • (f '' (pt ⁻¹' Z)) = f '' (pt ⁻¹' Z) := by
  let D := fun W : Set C => f '' (pt ⁻¹' W)
  apply complexTorus_fixed_of_finite_orbit
  refine (NoetherianSpace.finite_irreducibleComponents (α := C) |>.image D).subset ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨e, p, he, hp⟩ := hlift s
  refine ⟨e '' Z, Stacks.Homeomorph.image_mem_irreducibleComponents e hZ, ?_⟩
  ext y
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, rfl⟩ := p.surjective x
    rw [he] at hax
    exact ⟨f b, ⟨b, (show pt b ∈ Z from e.injective hax ▸ ha), rfl⟩, (hp b).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨p x, ⟨pt x, hx, (he x).symm⟩, hp x⟩

end HodgeAtoms
