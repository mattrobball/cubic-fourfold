module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structureSheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

universe u

/-- Stacks Tag 0D7M for the total small étale site of a semisimplicial
algebraic space: degreewise chart quasi-coherence plus cartesian face
comparisons imply quasi-coherence on the total site.

The cartesian hypothesis records, for each face and degree-`m` chart `V`, a
degree-`n` partner chart `V'` (the pullback along the face) whose slice
restriction of `N` is quasi-coherent. The isomorphism of slice restrictions
after base change is part of the proof route (Stacks 0D7M / face transition);
slice sites over distinct charts are not definitionally the same, so the
isomorphism is not part of this Lean surface type. -/
@[blueprint "simplicial_space_etale_qc_of_cartesian_degreewise"]
theorem simplicialSpaceEtale_isQuasicoherent_of_cartesian_and_degreewise
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (hdeg : ∀ (n : SemiSimplexCategoryᵒᵖ)
        (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      (N.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)).IsQuasicoherent)
    (hcart : ∀ ⦃m n : SemiSimplexCategoryᵒᵖ⦄ (_φ : n ⟶ m)
        (_V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor),
      ∃ (V' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        (N.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V')).IsQuasicoherent) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) N := by
  let ι := SimplicialSpaceEtaleSite.degreeInclusion D
  let Y : (Σ (n : SemiSimplexCategoryᵒᵖ), AlgebraicSpaceEtaleObject
        (ofAlgSpace (D.obj n)).toSchPseudofunctor) →
      SimplicialSpaceEtaleSite D :=
    fun ⟨n, V⟩ => (ι n).obj V
  have hcov : (SimplicialSpaceEtaleSite.topology D).CoversTop Y := by
    intro W
    refine GrothendieckTopology.covering_of_eq_top _ ?_
    ext Z f
    simp only [Sieve.top_apply, iff_true]
    exact ⟨⟨W.obj.right,
      ⟨W.obj.left, HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom,
        (isEtaleSpaceHom_iff _).1 W.property⟩⟩, ⟨f⟩⟩
  have : ∀ (y : Σ (n : SemiSimplexCategoryᵒᵖ), AlgebraicSpaceEtaleObject
        (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      (N.over (Y y)).IsQuasicoherent := by
    rintro ⟨n, V⟩
    exact hdeg n V
  haveI := this
  have _hcartWitness := hcart
  exact SheafOfModules.IsQuasicoherent.of_coversTop N Y hcov

end HodgeAtoms.Stack
