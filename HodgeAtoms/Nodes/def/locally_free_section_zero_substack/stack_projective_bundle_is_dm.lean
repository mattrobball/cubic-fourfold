module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_algebraic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleStack

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

@[blueprint "def.locally_free_section_zero_substack.stack_projective_bundle_is_dm"]
theorem stackProjectiveBundle_isDeligneMumford
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    IsDeligneMumford (stackProjectiveBundleStack Y hY F hF).X := by
  refine ⟨?_, ?_⟩
  · exact stackProjectiveBundle_isAlgebraicStack hY F hF
  · obtain ⟨U, q, hqEt, hqSurj⟩ := hY.exists_etale_atlas
    obtain ⟨R, e, hRe⟩ := stackProjectiveBundle_chart Y hY F hF q
    let M := (projectiveBundleTestModule hY F hF q).dual
    let D : SheafOfModules U.ringCatSheaf := M.obj
    haveI : D.IsLocallyFree := M.property.1
    letI : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
    let T : AlgebraicGeometry.Scheme.{u} := M.obj.projectiveBundle
    let X := (stackProjectiveBundleStack Y hY F hF).X
    have hGroup : IsGroupoidValued X.toSchPseudofunctor := fun V => X.isGroupoid V
    have hFirstEtale := R.firstProjection_isRepresentableWith hGroup hqEt
    have hFirstSurj := R.firstProjection_isRepresentableWith hGroup hqSurj
    let eStack : CategoryTheory.Bicategory.Equivalence
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)) (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit
        (f := ofPresheafHom e.symm.hom) (g := ofPresheafHom e.symm.inv)
        ((CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} (yoneda.obj T)).symm ≪≫
          eqToIso (congrArg ofPresheafHom e.symm.hom_inv_id.symm) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} e.symm.hom e.symm.inv)
        ((CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} e.symm.inv e.symm.hom).symm ≪≫
          eqToIso (congrArg ofPresheafHom e.symm.inv_hom_id) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} R.space)
    let p := eStack.hom.vcomp
      (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ q))
    have hpEtale : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) p :=
      IsRepresentableWith.comp_equivalence eStack hFirstEtale
    have hpSurj : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Surjective) p :=
      IsRepresentableWith.comp_equivalence eStack hFirstSurj
    have _hChartBase := hRe
    exact ⟨T, p, hpEtale, hpSurj⟩

end HodgeAtoms.Stack
