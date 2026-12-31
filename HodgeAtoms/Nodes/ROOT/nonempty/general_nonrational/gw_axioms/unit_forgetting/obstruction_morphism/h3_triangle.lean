module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public noncomputable section

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- The two cotangent comparisons from the common base intertwine the
contraction map via the canonical pullback triangle. -/
theorem forgettingCurveCotangent_paste
    {M C Ct Q0 P Q : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hC : IsAlgebraicStack C)
    (hCt : IsAlgebraicStack Ct) (hQ0 : IsAlgebraicStack Q0)
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q)
    {d : M.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {q0 : Q0.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {r0 : Ct.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {R : Ct.toSchPseudofunctor ⟶ Q0.toSchPseudofunctor}
    {pQ : Q.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {pQ0 : Q.toSchPseudofunctor ⟶ Q0.toSchPseudofunctor}
    {commQ : pQ ≫ d ≅ pQ0 ≫ q0}
    {pP : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {pC : P.toSchPseudofunctor ⟶ Ct.toSchPseudofunctor}
    {rho : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {commM : rho ≫ pQ ≅ pP}
    {cellR : R ≫ q0 ≅ r0}
    {commR : rho ≫ pQ0 ≅ pC ≫ R}
    {commP : pP ≫ d ≅ pC ≫ r0}
    (A : RelativeDmCotangentPresentation d)
    (AQ0 : RelativeDmCotangentPresentation pQ0)
    (AP : RelativeDmCotangentPresentation pC)
    (coh : whiskerRightIso commM.symm d ≪≫
      ((Bicategory.associator rho pQ d ≪≫ whiskerLeftIso rho commQ ≪≫
        (Bicategory.associator rho pQ0 q0).symm ≪≫ whiskerRightIso commR q0 ≪≫
        Bicategory.associator pC R q0) ≪≫ whiskerLeftIso pC cellR) = commP) :
    (dmStackDerivedPullback rho hQ hP).map
        (RelativeDmCotangentDescent hM hQ hC hQ0 d pQ0 pQ q0 commQ A AQ0).val ≫
      (RelativeDmCotangentDescent hQ hP hQ0 hCt pQ0 pC rho R commR AQ0 AP).val =
      ((dmDerivedPullbackCompIso pQ rho hM hQ hP).symm ≪≫
        dmEtaleDerivedTwoMorphism hM hP commM).hom.app (A.cotangentObject hM hC) ≫
      (RelativeDmCotangentDescent hM hP hC hCt d pC pP r0 commP A AP).val := by
  let pasted := Bicategory.associator rho pQ d ≪≫ whiskerLeftIso rho commQ ≪≫
    (Bicategory.associator rho pQ0 q0).symm ≪≫ whiskerRightIso commR q0 ≪≫
    Bicategory.associator pC R q0
  have ht := relativeDmCotangentDescent_val_transport hM hP hC hCt
    (A := A) (A' := AP) (e₁ := pasted) (e₂ := commP) commM cellR (by
      rw [← coh]
      apply Iso.ext
      simp [pasted])
  have hp := relativeDmCotangentDescent_comp hM hQ hP hC hQ0 hCt
    (e := commQ) (e' := commR) A AQ0 AP
  rw [ht, hp, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, Iso.symm_hom, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
