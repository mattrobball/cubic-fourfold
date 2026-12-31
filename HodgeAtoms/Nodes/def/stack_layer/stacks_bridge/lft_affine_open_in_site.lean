module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import StacksFrontier.AlgebraicGeometry.Size.Cutoff

public section

open CategoryTheory AlgebraicGeometry Cardinal

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- A big fppf site sees every point of a scheme locally of finite type over one of its schemes:
each point has an affine open neighbourhood lying in the site (Stacks 000R (5)/(7)). This is the
size fact behind the one-site reverse bridge. -/
@[blueprint "def.stack_layer.stacks_bridge.lft_affine_open_in_site"]
theorem exists_isAffineOpen_contains_of_locallyOfFiniteType (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    {V Z : Scheme.{u}} (f : V ⟶ Z) [LocallyOfFiniteType f] (hZ : B.Contains Z) (x : V) :
    ∃ W : V.Opens, IsAffineOpen W ∧ x ∈ W ∧ B.Contains W := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  refine ⟨W, hW, hxW, ?_⟩
  have : IsAffine (W : Scheme.{u}) := hW
  have hcov : (⨆ _ : ULift.{u} Unit,
      (⟨⊤, isAffineOpen_top (W : Scheme.{u})⟩ : (W : Scheme.{u}).affineOpens).val) = ⊤ := by
    ext y; simp
  have hI : Cardinal.mk (ULift.{u} Unit) ≤ (Stacks.AlgebraicGeometry.Scheme.size Z) ^ ℵ₀ :=
    calc
      Cardinal.mk (ULift.{u} Unit) ≤ ℵ₀ := Cardinal.mk_le_aleph0
      _ ≤ (Stacks.AlgebraicGeometry.Scheme.size Z) := Stacks.AlgebraicGeometry.Scheme.aleph0_le_size _
      _ ≤ (Stacks.AlgebraicGeometry.Scheme.size Z) ^ ℵ₀ := Cardinal.self_le_power _ (by simp)
  exact Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_affineCover B.aleph0_lt_cutoff
    B.cutoff_isStrongPrelimit (W.ι ≫ f)
    (fun _ => ⟨⊤, isAffineOpen_top (W : Scheme.{u})⟩) hcov hI hZ

/-- Hence the spectrum of the residue field at every point of such a scheme lies in the site. -/
theorem residueField_spec_contains_of_locallyOfFiniteType (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    {V Z : Scheme.{u}} (f : V ⟶ Z) [LocallyOfFiniteType f] (hZ : B.Contains Z) (x : V) :
    ∃ W : V.Opens, ∃ hx : x ∈ W,
      B.Contains (Spec (.of ((W : Scheme.{u}).residueField ⟨x, hx⟩))) := by
  obtain ⟨W, -, hxW, hW⟩ := exists_isAffineOpen_contains_of_locallyOfFiniteType B f hZ x
  exact ⟨W, hxW, Stacks.AlgebraicGeometry.BigFppfSite.residueField_spec_contains B hW ⟨x, hxW⟩⟩

end HodgeAtoms.Stack.StacksBridge
