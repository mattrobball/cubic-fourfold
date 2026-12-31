module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

/-- Changing the base of a cotangent comparison through a square with
identity source leaves a comparison over the composed base map. -/
theorem bigJFixed_cotangent_paste
    {X S X' S' S'' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X'.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (e : g ≫ f ≅ f' ≫ h) (e' : 𝟙 X'.toSchPseudofunctor ≫ f' ≅ f'' ≫ h')
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    (C : RelativeDmCotangentPresentation f'')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    ∃ t : g ≫ f ≅ f'' ≫ h' ≫ h,
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A B).val ≫
        (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS') ≫
        (RelativeDmCotangentDescent hX' hX' hS' hS'' f' f'' (𝟙 X'.toSchPseudofunctor)
          h' e' B C).val =
      (RelativeDmCotangentDescent hX hX' hS hS'' f f'' g (h' ≫ h) t A C).val := by
  let α := Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g
  let β := Iso.refl (h' ≫ h)
  have step (s : (𝟙 X'.toSchPseudofunctor ≫ g) ≫ f ≅ f'' ≫ h' ≫ h) :
      ∃ t : g ≫ f ≅ f'' ≫ h' ≫ h,
        (dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS) ≫
          (RelativeDmCotangentDescent hX hX' hS hS'' f f'' (𝟙 _ ≫ g) (h' ≫ h) s A C).val =
        (RelativeDmCotangentDescent hX hX' hS hS'' f f'' g (h' ≫ h) t A C).val := by
    let u := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f
    let v := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f'' β
    refine ⟨u.symm ≪≫ s ≪≫ v, ?_⟩
    symm
    apply relativeDmCotangentDescent_val_transport hX hX' hS hS'' α β
    change u ≪≫ u.symm ≪≫ s ≪≫ v = s ≪≫ v
    simp
  simp_rw [relativeDmCotangentDescent_comp_rightId hX hX' hS hS' hS'']
  exact step _

end HodgeAtoms
