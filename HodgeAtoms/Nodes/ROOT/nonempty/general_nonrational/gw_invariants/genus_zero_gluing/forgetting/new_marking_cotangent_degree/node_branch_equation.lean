module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.Geometric
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.normalization_component_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.node_branch_stalk_lift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On any affine neighbourhood of a node on two distinct components, an equation
vanishing on the second component pulls back to a uniformizer on the first branch. -/
@[blueprint "HodgeAtoms.Stack.exists_local_equation_of_node"]
theorem exists_local_equation_of_node {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (ρ : X ⟶ Spec (.of K)) [PrestableFamily ρ] (hρ : GenusZero ρ)
    {v w : Set X} (hv : v ∈ irreducibleComponents X) (hw : w ∈ irreducibleComponents X)
    (hne : v ≠ w) :
    let g := X.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    ∀ (p : g.normalization), IsClosed ({p} : Set g.normalization) →
      ν p ∈ w → ν p ∉ ρ.smoothLocus →
      ∀ (U : X.affineOpens) (hpU : ν p ∈ U.val),
        ∃ x ∈ (Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨w, hw⟩).ideal U,
          Irreducible (g.normalization.presheaf.germ (ν ⁻¹ᵁ U.val) p hpU (ν.app U.val x)) := by
  intro g ν p hp hpw hc U hpU
  have hdvr := normalization_component_isDVR ρ v hv p hp
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_irreducible (g.normalization.presheaf.stalk p)
  obtain ⟨s, hs, hsb⟩ := nodeBranchStalkLift ρ hρ hv hw hne p
    (fromNormalization_range_subset ρ v hv p) hpw hc b hb.not_isUnit
  let J := Stacks.AlgebraicGeometry.irreducibleComponentIdeal (X := X) ⟨w, hw⟩
  have hs' : s ∈ J.stalkIdeal (ν p) := by
    rw [J.stalkIdeal_eq_map U (ν p) hpU]
    rwa [Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ J (ν p) U hpU] at hs
  obtain ⟨x, hx, t, ht, he⟩ := (J.mem_stalkIdeal_iff U (ν p) hpU s).mp hs'
  have ht' : IsUnit ((X.presheaf.germ U.val (ν p) hpU).hom t) := by
    let := X.presheaf.algebra_section_stalk ⟨ν p, hpU⟩
    have := U.property.isLocalization_stalk ⟨ν p, hpU⟩
    rw [← X.presheaf.stalk_open_algebraMap ⟨ν p, hpU⟩]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (U.property.primeIdealOf ⟨ν p, hpU⟩).asIdeal t).mpr ht
  refine ⟨x, hx, ?_⟩
  rw [← ν.germ_stalkMap_apply U.val p hpU x]
  change Irreducible ((ν.stalkMap p).hom ((X.presheaf.germ U.val (ν p) hpU).hom x))
  rw [← he, map_mul, hsb]
  exact (irreducible_mul_isUnit (ht'.map (ν.stalkMap p).hom)).mpr hb

end HodgeAtoms.Stack
