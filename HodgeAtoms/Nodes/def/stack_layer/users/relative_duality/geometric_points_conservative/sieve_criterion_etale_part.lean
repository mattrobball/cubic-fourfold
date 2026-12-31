module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The underlying map of every arrow in the small étale site is étale. -/
@[blueprint "stack_etale_geometric_points_conservative.sieve_criterion.etale_part"]
theorem sieveCriterion_etalePart {X : StackInGroupoids.{u}}
    {W V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : W ⟶ V) :
    IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
  rw [isEtaleSpaceHom_iff]
  refine ⟨fun T => (ofAlgSpace W.V).isGroupoid T, fun T => (ofAlgSpace V.V).isGroupoid T,
    fun T t => ?_⟩
  let tX : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    t ≫ (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  obtain ⟨RW, hW⟩ := W.isEtale.2.2 T tX
  obtain ⟨RV, hV⟩ := V.isEtale.2.2 T tX
  obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation
    (W.v : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (EtaleSiteHom.φ f) (EtaleSiteHom.α f) (fun k x => EtaleSiteHom.α_naturality f k x) t RW RV
  have hq := holdsViaSome_etale_of_section_pullback RV.isAlgebraicSpace RW.toBase RV.toBase
    ψ σ _ eP h₁ h₂ h₃ hW hV
  obtain ⟨R, e, hb⟩ := exists_spaceRep_toBase_eq (X := W.V) (Y := V.V)
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ f).hom) (t := t)
    (isAlgebraicSpace_pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)
      W.V.property (IsAlgebraicSpace.yoneda_obj T) V.V.property)
    (IsPullback.of_hasPullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t))
  refine ⟨R, ?_⟩
  have key : ∀ {S : SchemePresheaf.{u}}
      (e : S = pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)),
      HoldsViaSome @Etale (eqToHom e ≫ pullback.snd (EtaleSiteHom.φ f).hom
        (homOfStrongTrans t)) := by
    rintro S rfl
    rw [eqToHom_refl, Category.id_comp]
    exact hq
  rw [hb]
  exact key e

end HodgeAtoms.Stack
