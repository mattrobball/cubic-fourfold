module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Scheme-level lift through an fppf covering sieve: a geometric point of the scheme stack of
`T` comes from a scheme morphism `s : Spec x.K ⟶ T`; some flat member `f : T' ⟶ T` of the
sieve admits a lift of `s` to `T'` over the same field. An fppf covering family is flat, locally
of finite presentation and jointly surjective, so some member hits the image point of `s`; in
the (nonempty) fibre over that point a point closed in the fibre has finite residue field
extension, which embeds into the algebraically closed field `x.K` over the residue field of
the image point. -/
@[blueprint "fppf_sieve_scheme_point_lift"]
theorem exists_lift_schemePoint_of_fppfSieve {T : Scheme.{u}} {R : Sieve T}
    (hR : R ∈ Scheme.fppfTopology T) (x : GeometricPoint (schemeStack T)) :
    ∃ (s : Spec (CommRingCat.of x.K) ⟶ T), schemeStackMap s = x.point ∧
      ∃ (T' : Scheme.{u}) (f : T' ⟶ T), R f ∧ AlgebraicGeometry.Flat f ∧
        ∃ s' : Spec (CommRingCat.of x.K) ⟶ T', s' ≫ f = s := by
  letI : Field x.K := x.instField
  letI : IsAlgClosed x.K := x.instIsAlgClosed
  -- Step 1: extract `s` from `x.point` by Yoneda for stacks.
  have hstep1 : ∃ s : Spec (CommRingCat.of x.K) ⟶ T, schemeStackMap s = x.point := by
    obtain ⟨α, hα⟩ := CategoryTheory.Pseudofunctor.exists_eq_ofPresheafMap
      (show (CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj
          (Spec (CommRingCat.of x.K)))).StrongTrans
        (CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj T)) from x.point)
    refine ⟨yoneda.preimage α, ?_⟩
    rw [schemeStackMap_def, yoneda.map_preimage]
    exact hα.symm
  obtain ⟨s, hs⟩ := hstep1
  refine ⟨s, hs, ?_⟩
  -- Step 2: the fppf sieve contains a jointly surjective family of flat, locally
  -- finitely presented morphisms; pick a member hitting the image point of `s`.
  have hstep2 : ∃ (T' : Scheme.{u}) (f : T' ⟶ T), R f ∧ AlgebraicGeometry.Flat f ∧
      AlgebraicGeometry.LocallyOfFinitePresentation f ∧
      s (IsLocalRing.closedPoint x.K) ∈ Set.range f := by
    have : AlgebraicGeometry.Scheme.fppfPrecoverage.HasIsos :=
      AlgebraicGeometry.Scheme.hasIsos_fppfPrecoverage
    rw [CategoryTheory.Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
    obtain ⟨Rr, hRr, hle⟩ := hR
    obtain ⟨hsurj, hprop⟩ := hRr
    obtain ⟨_, _, hg, ht⟩ := hsurj (s (IsLocalRing.closedPoint x.K))
    cases hg with
    | @of Y g hg => exact ⟨Y, g, hle Y g hg, (hprop hg).1, (hprop hg).2, ht⟩
  obtain ⟨T', f, hfR, hfFlat, hfLFP, hmem⟩ := hstep2
  refine ⟨T', f, hfR, hfFlat, ?_⟩
  haveI : AlgebraicGeometry.LocallyOfFinitePresentation f := hfLFP
  haveI : AlgebraicGeometry.LocallyOfFiniteType f := by infer_instance
  exact (AlgebraicGeometry.Scheme.Hom.exists_comp_eq_iff_mem_range f s).2 hmem

end HodgeAtoms.Stack
