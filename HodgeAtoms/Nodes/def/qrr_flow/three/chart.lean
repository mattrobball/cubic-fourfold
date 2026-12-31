module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Over a scheme base, the representing scheme for the identity chart is
fiberwise equivalent to the entire source, with the prescribed projection. -/
theorem qrrFlowSchemeChart {X : StackInGroupoids.{0}} {T Z : Scheme.{0}}
    (p : StackInGroupoids.Hom X (schemeStack T)) (f : Z ⟶ T)
    (R : SpaceRep p (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor))
    (e : R.space ≅ yoneda.obj Z) (he : R.toBase = e.hom ≫ yoneda.map f) :
    ∃ q : StackInGroupoids.Hom (schemeStack Z) X, q.IsFiberwiseEquiv ∧
      q.vcomp p = schemeStackMap f := by
  let a := Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor
  have hs := spaceRep_isTwoCartesian p a R e.symm
  let q : StackInGroupoids.Hom (schemeStack Z) X :=
    (HodgeAtoms.Stack.ofPresheafHom e.inv :
      (schemeStack Z).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{1} R.space) ≫
    R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} p a
  have hf : yoneda.preimage (e.symm.hom ≫ R.toBase) = f := by
    rw [he, Iso.symm_hom, Iso.inv_hom_id_assoc, Functor.preimage_map]
  change IsTwoCartesian q (schemeStackMap (yoneda.preimage (e.symm.hom ≫ R.toBase))) p a at hs
  rw [hf] at hs
  refine ⟨q, isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hs
    (StackInGroupoids.Hom.isFiberwiseEquiv_id _), ?_⟩
  obtain ⟨cell, _⟩ := hs.exists_lift_isEquivalence
  exact (hom_schemeStack_eq_of_iso cell).trans
    (hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.rightUnitor (schemeStackMap f)))

/-- The projective stack of lines over a scheme has its scheme projective
bundle of the dual identity-chart module as a global presentation. -/
theorem qrrFlowProjectiveChart {K : Type} [Field K] (T : Over (Spec (.of K)))
    (hT : IsDeligneMumford (schemeStack T.left))
    (F : SheafOfModules.{1} (structureSheaf (schemeStack T.left).toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    let Y : StackOver (Spec (.of K)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let a := Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor
    let M := (projectiveBundleTestModule hT F hF a).dual
    let D : SheafOfModules T.left.ringCatSheaf := M.obj
    haveI : D.IsLocallyFree := M.property.1
    letI : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
    ∃ q : StackInGroupoids.Hom (schemeStack M.obj.projectiveBundle)
        (stackProjectiveBundleStack Y hT F hF).X,
      q.IsFiberwiseEquiv ∧ q.vcomp (stackProjectiveBundleProj Y hT F hF).left =
        schemeStackMap M.obj.projectiveBundleπ := by
  intro Y a M D
  obtain ⟨R, e, he⟩ := stackProjectiveBundle_chart Y hT F hF a
  exact qrrFlowSchemeChart _ _ R e he
end HodgeAtoms.Stack
