module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_local_atlas_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import Mathlib.CategoryTheory.Sites.Grothendieck
import StacksFrontier.CategoryTheory.Sites.JointlyLocallySurjective

@[expose] public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A source étale cover remains locally visible in the section-pair presheaves over the target:
every target site object has a covering sieve on which its arrows factor through a member of the
source cover, compatibly with the stack morphism. -/
@[blueprint "section_pair_cover_refinement_of_cover"]
theorem sectionPairCoverRefinementOfCover {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (I : Type (u + 2)) (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : (etaleTopology X.toSchPseudofunctor).CoversTop U) :
    ∀ c : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor,
      ∃ (S : Sieve c), S ∈ etaleTopology X'.toSchPseudofunctor c ∧
        ∀ {W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W ⟶ c),
          S.arrows f →
            ∃ i : I,
              Nonempty ((sectionPairPresheaf g (U i) hX hX').obj (op W)) := by
  intro c
  obtain ⟨A, p, hp, S₀, hS₀, hsec⟩ := sectionPair_localAtlasCover g hX hX' c
  set V₀ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A, p, hp⟩ with hV₀def
  -- Every arrow `b : W' ⟶ c` of the atlas sieve admits, locally on `W'`, a section of some
  -- `u_g(U i)`: the covering family `U` covers the atlas object, so a section of `u_g` at the
  -- atlas object lifts locally through the coproduct over the arrows of `Sieve.ofObjects U V₀`,
  -- whose arrows land in some `U i`; postcompose along `d ⟶ U i`.
  have key : ∀ ⦃W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor⦄ (b : W' ⟶ c),
      S₀.arrows b → ∃ T : Sieve W', T ∈ etaleTopology X'.toSchPseudofunctor W' ∧
        ∀ ⦃W''⦄ (d' : W'' ⟶ W'), T.arrows d' → ∃ i : I,
          Nonempty ((sectionPairPresheaf g (U i) hX hX').obj (op W'')) := by
    intro W' b hb
    obtain ⟨s₀⟩ := hsec b hb
    have hT : Sieve.ofObjects U V₀ ∈ etaleTopology X.toSchPseudofunctor V₀ := hU V₀
    let J := etaleTopology X'.toSchPseudofunctor
    letI : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
    letI : CategoryTheory.Limits.HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    have hEpi := sectionPair_coveringSieve_epi g hX hX' V₀ (Sieve.ofObjects U V₀) hT
    have hLS := (Sheaf.isLocallySurjective_iff_epi _).2 hEpi
    obtain ⟨T', hT', hlift⟩ := Stacks.CategoryTheory.Sheaf.exists_sieve_of_isLocallySurjective_sigmaDesc _ hLS s₀
    refine ⟨T', hT', fun W'' d' hd' => ?_⟩
    obtain ⟨idx, t, -⟩ := hlift d' hd'
    obtain ⟨i₀, he⟩ := (Sieve.mem_ofObjects_iff U idx.1.2).1 idx.2
    obtain ⟨e⟩ := he
    exact ⟨i₀, ⟨((sectionPairFunctor g hX hX').map e).hom.app (op W'') t⟩⟩
  choose Tfun hTfun hTmem using key
  refine ⟨Sieve.bind S₀.arrows (fun W' b hb => Tfun b hb),
    (etaleTopology X'.toSchPseudofunctor).bind_covering hS₀ (fun W' b hb => hTfun b hb), ?_⟩
  intro W f hf
  obtain ⟨Y, d', b, hb, hd', rfl⟩ := hf
  exact hTmem b hb d' hd'

end HodgeAtoms.Stack
