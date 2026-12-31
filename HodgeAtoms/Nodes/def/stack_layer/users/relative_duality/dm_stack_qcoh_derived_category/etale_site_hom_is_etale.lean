module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# Morphisms of the small étale site of a Deligne--Mumford stack are étale

Split out of `dm_stack_qcoh_derived_category.lean` (moved verbatim; name and statement unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a Deligne--Mumford stack `X`, the underlying morphism of algebraic spaces of every
morphism of `X_et` is étale. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale"]
theorem etaleSiteHom_isEtale (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : U ⟶ V) :
    IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
  rw [isEtaleSpaceHom_iff]
  refine ⟨fun T => (ofAlgSpace U.V).isGroupoid T, fun T => (ofAlgSpace V.V).isGroupoid T,
    fun T t => ?_⟩
  let tX : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    t ≫ (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  obtain ⟨RU, hU⟩ := U.isEtale.2.2 T tX
  obtain ⟨RV, hV⟩ := V.isEtale.2.2 T tX
  obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation
    (U.v : (ofAlgSpace U.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (EtaleSiteHom.φ f) (EtaleSiteHom.α f) (fun k x => EtaleSiteHom.α_naturality f k x) t RU RV
  have hq := holdsViaSome_etale_of_section_pullback RV.isAlgebraicSpace RU.toBase RV.toBase
    ψ σ _ eP h₁ h₂ h₃ hU hV
  obtain ⟨R, e, hb⟩ := exists_spaceRep_toBase_eq (X := U.V) (Y := V.V)
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ f).hom) (t := t)
    (isAlgebraicSpace_pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)
      U.V.property (IsAlgebraicSpace.yoneda_obj T) V.V.property)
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
