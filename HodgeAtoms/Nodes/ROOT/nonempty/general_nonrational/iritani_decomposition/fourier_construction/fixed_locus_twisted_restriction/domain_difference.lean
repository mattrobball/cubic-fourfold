module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.absolute_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.difference_transport
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- The translation difference intertwines the absolute obstruction map
with an endomorphism annihilating the term from the prestable base. -/
theorem bigJFixed_domain_difference {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} (hX : IsDeligneMumford X.X)
    {action : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {b : DmStackGroupAction (S := S) (G := G) (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)}
    (m : EquivariantDmStackMorphism X.X (schemeStack S) X.toBase
      (𝟙 (schemeStack S).toSchPseudofunctor) X.toBase action b)
    (hS : IsAlgebraicStack (schemeStack S))
    (hProd : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hT : IsAlgebraicStack (groupSchemeActionProduct G
      ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X)
    (R : RelativeDmCotangentPresentation m.onProduct) (hf : Flat G.hom)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (i : Q.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (τ : Q.toSchPseudofunctor ⟶ (groupSchemeActionProduct G X).X.toSchPseudofunctor)
    (ep : Cell(Q,X.X; τ.vcomp (groupSchemeActionProjectionPseudofunctor G X),i))
    (ea : Cell(Q,X.X; τ.vcomp action.smul,i))
    (E : EquivariantPerfectObstructionTheory (X := X)
      (Y := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩) m hX hS hProd hT hf)
    {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B)
    (g : X.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (h : StackInGroupoids.Hom B (schemeStack S))
    (hp : X.toBase = g.vcomp h)
    (V : RelativePerfectObstructionTheory g hX hB) (J : RelativeDmCotangentPresentation X.toBase)
    (U : StackCotangentTransitivityForComposite g h hX hB hS V.presentation (hp ▸ J))
    (A : StableMapAbsoluteObstructionTheory g h X.toBase hp hX hB hS V J U)
    (marked : E.underlying.presentation = J) (j : E.E ≅ A.homotopyFiber.fiber)
    (c : Cell((groupSchemeActionProduct G X).X,B;
      (groupSchemeActionProjectionPseudofunctor G X).vcomp g,action.smul.vcomp g))
    (hc : (Bicategory.associator (B := SchPseudofunctor.{0}) τ
        (groupSchemeActionProjectionPseudofunctor G X) g).inv ≫ ep.hom ▷ g =
      τ ◁ c.hom ≫ (Bicategory.associator (B := SchPseudofunctor.{0}) τ action.smul g).inv ≫
        ea.hom ▷ g)
    (ht : (hp ▸ J : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS =
      J.cotangentObject hX hS)
    (hr : E.underlying.morphism ≫ eqToHom (congrArg
      (fun C : RelativeDmCotangentPresentation X.toBase => C.cotangentObject hX hS) marked) =
      j.hom ≫ A.morphism ≫ eqToHom ht) :
    let F := dmStackDerivedPullback i hX hQ
    let L := dmStackDerivedPullback τ hProd hQ
    let p := groupSchemeActionProjectionPseudofunctor G X
    let e := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := Q) p τ i ep hProd hX hQ
    let d := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := Q) action.smul τ i ea hProd hX hQ
    let M := E.E
    let u := e.symm.app M ≪≫ L.mapIso E.sourceDescent.descentIso ≪≫ d.app M
    ∃ k, (u.hom - 𝟙 _) ≫ F.map (j.hom ≫ A.morphism) = F.map (j.hom ≫ A.morphism) ≫ k ∧
      F.map U.first ≫ k = 0 := by
  subst J
  have hr₀ : E.underlying.morphism = j.hom ≫ A.morphism ≫ eqToHom ht := by
    refine (Category.comp_id E.underlying.morphism).symm.trans ?_
    exact hr
  intro F L p e d M u
  exact bigJFixed_difference_transport F E.underlying.morphism
    (j.hom ≫ A.morphism) U.first ht (hr₀.trans (Category.assoc _ _ _).symm) (u.hom - 𝟙 _) _
    (bigJFixed_absolute_difference (X := X) hX m hS hProd hT R hf hQ i τ ep ea E)
    (bigJFixed_middle_invariant (X := X) hX m hS hProd hT _ R hf hQ i τ ep ea
      hB g h hp V.presentation U c hc ht)
end HodgeAtoms
