module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
/-- An equivariant morphism intertwines the translation differences at identified endpoints. -/
theorem bigJFixed_marked_difference {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    {hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase)}
    {K₁ K₂ : DerivedCategory.{1} (DifferentialStackModules X)}
    (desc₁ : EquivariantActionGroupoidDescent S G hX action K₁ hProd (smallEtaleHasDerivedCategory _)
      hTriple (smallEtaleHasDerivedCategory _))
    (desc₂ : EquivariantActionGroupoidDescent S G hX action K₂ hProd (smallEtaleHasDerivedCategory _)
      hTriple (smallEtaleHasDerivedCategory _))
    (f : K₁ ⟶ K₂)
    (hi : IsEquivariantDerivedHom hX action desc₁ desc₂ f)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (i : StackInGroupoids.Hom Q X)
    (τ : StackInGroupoids.Hom Q (groupSchemeActionProduct G ⟨X,toBase⟩).X)
    (ep : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Q.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (τ.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨X,toBase⟩)) i)
    (ea : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Q.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (τ.vcomp action.smul) i) :
    let F := dmStackDerivedPullback i hX hQ
    let L := dmStackDerivedPullback τ hProd hQ
    let p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X,toBase⟩).X X := groupSchemeActionProjectionPseudofunctor G ⟨X,toBase⟩
    let e := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G ⟨X,toBase⟩).X) (S := X) (T := Q) p τ i ep hProd hX hQ
    let d := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G ⟨X,toBase⟩).X) (S := X) (T := Q) action.smul τ i ea hProd hX hQ
    let u := e.symm.app K₁ ≪≫ L.mapIso desc₁.descentIso ≪≫ d.app K₁
    let v := e.symm.app K₂ ≪≫ L.mapIso desc₂.descentIso ≪≫ d.app K₂
    (u.hom - 𝟙 _) ≫ F.map f = F.map f ≫ (v.hom - 𝟙 _) := by
  intro F L p e d u v
  rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id]
  exact congrArg (· - F.map f) (bigJFixed_translateSquare
    (P := dmStackDerivedPullback p hX hProd) (A := dmStackDerivedPullback action.smul hX hProd)
    L e d desc₁.descentIso desc₂.descentIso f ((isEquivariantDerivedHom_iff _ _ _ _ _).mp hi))

end HodgeAtoms
