module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.base_change_is_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- For a 2-Cartesian square of stacks over a field with closed bottom `j : C → V` and a
deformation `D` of the pulled-back closed immersion `u : Z → C`, a deformation `L` of
`z : F → V` induces a parameter-preserving map `m : D.total → L.deformation.total` that is
a closed immersion (hence proper), together with a closed-immersion map `m₀` of zero fibres
making the zero-fibre square 2-Cartesian and hence proper. -/
theorem exists_coneDeformationMap
    {K : Type u} [Field K]
    {F V C Z : StackOver (Spec (CommRingCat.of K))}
    (hF : IsSeparatedDMFiniteType F)
    (hV : IsSeparatedDMFiniteType V)
    (hC : IsSeparatedDMFiniteType C)
    {z : StackOver.Hom F V} {j : StackOver.Hom C V}
    (hj : Stack.IsClosedImmersion j.left)
    {q : StackOver.Hom Z F} {u : StackOver.Hom Z C}
    (hsq : IsTwoCartesian q.left u.left z.left j.left)
    (D : StackDeformationSpace u) (hD : IsSeparatedDMFiniteType D.total)
    (h₀ : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    {t : ℕ} {E : StackFiniteLocallyFreeModule F.X}
    (L : NormalConeEmbeddingInBundle z hF t E) :
    ∃ (m : StackOver.Hom D.total L.deformation.total)
      (m₀ : StackOver.Hom (D.zero.toStackOver D.total)
        (L.deformation.zero.toStackOver L.deformation.total)),
      IsProperMorphismDMStacks hD L.deformationFinite m ∧
      Stack.IsClosedImmersion m.left ∧
      m.left.vcomp L.deformation.parameter = D.parameter ∧
      (let A := D.total.X.toSchPseudofunctor
       let f : A ⟶ V.X.toSchPseudofunctor := m.left.vcomp L.deformation.projection.left
       let g : A ⟶ V.X.toSchPseudofunctor := D.projection.left.vcomp j.left
       Nonempty (f ≅ g)) ∧
      IsTwoCartesian m₀.left (D.zero.inclusionOver D.total).left
        (L.deformation.zero.inclusionOver L.deformation.total).left m.left ∧
      Stack.IsClosedImmersion m₀.left ∧
      IsProperMorphismDMStacks h₀ L.coneFinite m₀ := by
  classical
  obtain ⟨m, hpar, hiso, ⟨e, he, ⟨e₁⟩, hm_eq⟩, -⟩ :=
    stackDeformation_baseChange_square j q hsq L.deformation D hV hC
  let snd : StackOver.Hom (StackOver.twoFibreProduct j L.deformation.projection)
      L.deformation.total :=
    StackOver.twoFibreProductSnd j L.deformation.projection
  have hsndClosed : Stack.IsClosedImmersion snd.left :=
    twoFibreProductSnd_isClosedImmersion j.left L.deformation.projection.left hj
  have hmClosed : Stack.IsClosedImmersion m.left := by
    have hm_eq' : e.left.vcomp snd.left = m.left := hm_eq
    rw [← hm_eq']
    exact closedImmersionCompositionOnStacks e.left snd.left he hsndClosed
  have hmProper : IsProperMorphismDMStacks hD L.deformationFinite m :=
    isProperMorphismDMStacks_of_isClosedImmersion hD L.deformationFinite m hmClosed
  obtain ⟨m₀, hm₀sq⟩ := exists_zero_fibre_map L.deformation D m hpar
  have hm₀Closed : Stack.IsClosedImmersion m₀.left :=
    isRepresentableWith_fst_of_isTwoCartesian
      (P := fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
      hm₀sq hmClosed
  have pm : IsProperMorphismDMStacks h₀ L.coneFinite m₀ :=
    isProperMorphismDMStacks_of_isClosedImmersion h₀ L.coneFinite m₀ hm₀Closed
  exact ⟨m, m₀, hmProper, hmClosed, hpar, hiso, hm₀sq, hm₀Closed, pm⟩

end HodgeAtoms
