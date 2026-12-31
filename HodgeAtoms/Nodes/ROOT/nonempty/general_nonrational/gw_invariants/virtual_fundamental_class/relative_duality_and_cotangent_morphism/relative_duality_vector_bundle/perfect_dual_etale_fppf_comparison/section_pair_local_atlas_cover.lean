module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor

variable {Y Z : StackInGroupoids.{u}}

/-- Every chart on the source of a morphism of Deligne–Mumford stacks is covered, in the étale
topology, by charts over which there is a section pair at a chart of the target given by a
scheme. -/
@[blueprint "section_pair_local_atlas_cover"]
theorem sectionPair_localAtlasCover
    (g : StackInGroupoids.Hom Z Y) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (W : Site(Z)) :
    ∃ (A : AlgebraicGeometry.Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) Y)
      (hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) p),
      ∃ S ∈ J(Z) W, ∀ ⦃W' : Site(Z)⦄ (b : W' ⟶ W), S b →
        Nonempty ((sectionPairPresheaf g ⟨AlgSpace.ofScheme.obj A, p, hp⟩ hY hZ).obj (op W')) := by
  obtain ⟨A, p, hp, _, π, R, hW, f, _, hcov, φ, s, _⟩ := sectionPairLocalCoverLifting g hY hZ W
  refine ⟨A, p, hp, _, hcov, fun W' b hb => ?_⟩
  obtain ⟨_, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hb
  exact ⟨(sectionPairPresheaf g _ hY hZ).map a.op s⟩

end HodgeAtoms.Stack
