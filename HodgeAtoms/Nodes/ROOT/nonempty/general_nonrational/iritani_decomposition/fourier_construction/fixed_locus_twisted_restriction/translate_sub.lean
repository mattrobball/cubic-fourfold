module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- Subtracting the identity from the evaluated descent on each object
preserves equivariance of the pulled arrow. -/
theorem bigJFixed_translate_sub {S : Scheme.{0}} {G : Over S} [GrpObj G]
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
    let u := e.inv.app K₁ ≫ L.map desc₁.descentIso.hom ≫ d.hom.app K₁
    let v := e.inv.app K₂ ≫ L.map desc₂.descentIso.hom ≫ d.hom.app K₂
    (u - 𝟙 _) ≫ F.map f = F.map f ≫ (v - 𝟙 _) := by
  intro F L p e d u v
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
  exact congrArg (· - F.map f) (bigJFixed_translateSquare
    (P := dmStackDerivedPullback p hX hProd) (A := dmStackDerivedPullback action.smul hX hProd)
    L e d desc₁.descentIso desc₂.descentIso f ((isEquivariantDerivedHom_iff _ _ _ _ _).mp hi))

end HodgeAtoms.Stack
