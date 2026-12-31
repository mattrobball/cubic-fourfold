module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.fppf_sieve_scheme_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.schemeStack_etale_point_lift_matching
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.schemeStackMap_structureStalk_faithfullyFlat

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A geometric point of a scheme lifts through an fppf covering sieve, with faithfully flat
stalk ring map: for a scheme `T`, an fppf covering sieve `R` of `T`, and a point `p` of the
small étale site of the scheme stack of `T` represented by a geometric point, there is a member
`f : T' ⟶ T` of `R`, a point `p'` of the small étale site of the scheme stack of `T'` represented
by a geometric point and matched with `p` along `f`, such that the stalk ring homomorphism at
`p'` of the structure map of the induced étale ringed-topos morphism of `f` is faithfully flat.
An fppf covering family is flat and jointly surjective, so its members induce flat, hence
faithfully flat, local maps on geometric stalks (Stacks Project, Morphisms of Algebraic Spaces,
Lemma 67.30.8, Tag 04NG), and every geometric point of `T` lifts to a member. -/
@[blueprint "fppf_sieve_geometric_point_lift"]
theorem exists_lift_geometricPoint_of_fppfSieve {T : Scheme.{u}} {R : Sieve T}
    (hR : R ∈ Scheme.fppfTopology T)
    (p : GrothendieckTopology.Point.{u + 1}
      (etaleTopology (schemeStack T).toSchPseudofunctor))
    (hp : ∃ x : GeometricPoint (schemeStack T),
      Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) :
    ∃ (T' : Scheme.{u}) (f : T' ⟶ T), R f ∧
      ∃ (p' : GrothendieckTopology.Point.{u + 1}
          (etaleTopology (schemeStack T').toSchPseudofunctor)),
        (∃ x' : GeometricPoint (schemeStack T'),
          Nonempty (p'.fiber ≅ geometricPointEtaleFiber x'.point)) ∧
        Nonempty (p.sheafFiber (A := Type (u + 1)) ≅
          (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')).geometric.L ⋙
            p'.sheafFiber (A := Type (u + 1))) ∧
        RingHom.FaithfullyFlat
          (((p'.sheafFiber (A := CommRingCat.{u + 1})).map
            (inducedEtaleRingedToposMorphism (schemeStackMap f)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T')).structureMap).hom) := by
  obtain ⟨x, ⟨e⟩⟩ := hp
  -- Scheme-level lift: `x` comes from a scheme point `s : Spec x.K ⟶ T`, and a flat member
  -- `f` of `R` admits a lift `s'` of `s` over the same field.
  obtain ⟨s, hs, T', f, hfR, hfFlat, s', hss'⟩ :=
    exists_lift_schemePoint_of_fppfSieve hR x
  have e' : p.fiber ≅ geometricPointEtaleFiber (schemeStackMap s) := by
    rw [hs]; exact e
  -- The lifted scheme point gives a matched point `p'` on `T'`.
  obtain ⟨p', ⟨e''⟩, ⟨hmatch⟩⟩ :=
    exists_matching_point_schemeStackMap f p s s' hss' e'
  refine ⟨T', f, hfR, p', ⟨⟨x.K, schemeStackMap s'⟩, ⟨e''⟩⟩, ⟨hmatch⟩, ?_⟩
  exact @schemeStackMap_structureStalk_faithfullyFlat.{u} _ _ f hfFlat p' ⟨x.K, schemeStackMap s'⟩ e''

end HodgeAtoms.Stack
