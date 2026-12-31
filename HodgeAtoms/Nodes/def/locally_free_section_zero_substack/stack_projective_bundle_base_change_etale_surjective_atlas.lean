module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every scheme base change of a stack projective bundle admits an étale surjective scheme atlas. -/
@[blueprint "stack_projective_bundle_base_change_etale_surjective_atlas"]
theorem stackProjectiveBundle_baseChange_hasEtaleSurjectiveAtlas
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      ∃ (U : AlgebraicGeometry.Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} (stackProjectiveBundleProj Y hY F hF).left t)),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p := by
  intro T t
  -- the projective bundle of a DM stack is DM, and the 2-fibre product of DM stacks is DM
  have hP : IsDeligneMumford (stackProjectiveBundleStack Y hY F hF).X :=
    stackProjectiveBundle_isDeligneMumford hY F hF
  have hFP : IsDeligneMumford
      (twoFibreProductStack (stackProjectiveBundleProj Y hY F hF).left t) :=
    dmStackFibreProduct_isDeligneMumford _ _ hP hY (schemeStack_isDeligneMumford T)
  obtain ⟨U, p, hE, hS⟩ := hFP.exists_etale_atlas
  exact ⟨U, p, hE, hS⟩

end HodgeAtoms.Stack
