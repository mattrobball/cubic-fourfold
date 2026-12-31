module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.Geometric
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.nodal_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.torsor
import StacksFrontier.AlgebraicGeometry.Curves.NodeMinimalPrimesSup
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionStalks
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.IntersectionInvertibleSheaf
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.SmoothPullback
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.ProperRestriction

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A germ vanishing at the preimage of a node on one normalized component lifts to a
germ on the curve vanishing along the other component. -/
@[blueprint "HodgeAtoms.Stack.nodeBranchStalkLift"]
theorem nodeBranchStalkLift {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (ρ : X ⟶ Spec (.of K)) [PrestableFamily ρ] (hρ : GenusZero ρ)
    {v w : Set X} (hv : v ∈ irreducibleComponents X) (hw : w ∈ irreducibleComponents X)
    (hne : v ≠ w) :
    let g := X.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    ∀ (p : g.normalization), ν p ∈ v → ν p ∈ w → ν p ∉ ρ.smoothLocus →
      ∀ b ∈ IsLocalRing.maximalIdeal (g.normalization.presheaf.stalk p),
        ∃ x ∈ Stacks.AlgebraicGeometry.IdealSheafData.stalk
          (Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨w, hw⟩) (ν p),
          (ν.stalkMap p).hom x = b := by
  intro g ν p hpv hpw hc b hb
  letI : X.Over (Spec (.of K)) := ⟨ρ⟩
  have hPF : PrestableFamily (X ↘ Spec (.of K)) := inferInstanceAs (PrestableFamily ρ)
  have hNoeth : AlgebraicGeometry.IsNoetherian X := Stacks.Duality.isNoetherian_of_isProper ρ
  let I := Stacks.AlgebraicGeometry.irreducibleComponentIdeal (X := X) ⟨v, hv⟩
  let J := Stacks.AlgebraicGeometry.irreducibleComponentIdeal (X := X) ⟨w, hw⟩
  obtain ⟨e, he⟩ := exists_normalizationIso_vanishingIdeal_component K ρ
    (subsingleton_cohomology_one_of_genusZero ρ hρ) hv
  change e.hom ≫ I.subschemeι = ν at he
  have hclosed : IsClosedImmersion ν := by rw [← he]; infer_instance
  have hk : RingHom.ker (ν.stalkMap p).hom =
      Stacks.AlgebraicGeometry.IdealSheafData.stalk I (ν p) := by
    rw [← he, Stacks.AlgebraicGeometry.ker_stalkMap_comp_of_isIso,
      Stacks.Chow.ker_stalkMap_subschemeι_eq_stalk]
    rfl
  have hsup : RingHom.ker (ν.stalkMap p).hom ⊔
      Stacks.AlgebraicGeometry.IdealSheafData.stalk J (ν p) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (ν p)) := by
    rw [hk]
    letI : Algebra K (X.presheaf.stalk (ν p)) :=
      (((Scheme.ΓSpecIso (.of K)).inv ≫ ρ.appTop ≫ X.presheaf.germ ⊤ (ν p) trivial).hom).toAlgebra
    exact Stacks.Curves.sup_eq_maximalIdeal_of_isNodalAlgebra K _
      (isNodalAlgebra_stalk_of_notMem_smoothLocus (K := K) (X := X) (x := ν p) hc)
      (Stacks.AlgebraicGeometry.stalk_vanishingIdeal_mem_minimalPrimes (ν p) ⟨v, hv⟩ hpv)
      (Stacks.AlgebraicGeometry.stalk_vanishingIdeal_mem_minimalPrimes (ν p) ⟨w, hw⟩ hpw)
      (Stacks.AlgebraicGeometry.stalk_vanishingIdeal_ne_of_ne hv hw hne hpv hpw)
  obtain ⟨a, ha⟩ := Scheme.Hom.stalkMap_surjective ν p b
  have hm : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (ν p)) := by
    intro hu
    exact hb (ha ▸ hu.map (ν.stalkMap p).hom)
  rw [← hsup] at hm
  obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.mp hm
  refine ⟨x, hx, ?_⟩
  change (ν.stalkMap p).hom y = 0 at hy
  rw [← hxy, map_add, hy, zero_add] at ha
  exact ha

end HodgeAtoms.Stack
