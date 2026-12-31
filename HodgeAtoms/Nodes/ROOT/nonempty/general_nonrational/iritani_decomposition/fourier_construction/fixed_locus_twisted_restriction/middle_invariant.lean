module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_equality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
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
/-- The first arrow of absolute cotangent transitivity is fixed by a translation whose comparison over the prestable stack is the identity. -/
theorem bigJFixed_middle_invariant {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} (hX : IsDeligneMumford X.X)
    {action : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {b : DmStackGroupAction (S := S) (G := G) (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)}
    (m : EquivariantDmStackMorphism X.X (schemeStack S) X.toBase
      (𝟙 (schemeStack S).toSchPseudofunctor) X.toBase action b)
    (hS : IsAlgebraicStack (schemeStack S))
    (hProd : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hT : IsAlgebraicStack (groupSchemeActionProduct G
      ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X)
    (J : RelativeDmCotangentPresentation X.toBase)
    (R : RelativeDmCotangentPresentation m.onProduct) (hf : Flat G.hom)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (i : Q.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (τ : Q.toSchPseudofunctor ⟶ (groupSchemeActionProduct G X).X.toSchPseudofunctor)
    (ep : Cell(Q,X.X; τ.vcomp (groupSchemeActionProjectionPseudofunctor G X),i))
    (ea : Cell(Q,X.X; τ.vcomp action.smul,i))
    {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B)
    (g : X.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (h : StackInGroupoids.Hom B (schemeStack S))
    (hp : X.toBase = g.vcomp h) (P : RelativeDmCotangentPresentation g)
    (U : StackCotangentTransitivityForComposite g h hX hB hS P (hp ▸ J))
    (c : Cell((groupSchemeActionProduct G X).X,B;
      (groupSchemeActionProjectionPseudofunctor G X).vcomp g,action.smul.vcomp g))
    (hc : (Bicategory.associator (B := SchPseudofunctor.{0}) τ
        (groupSchemeActionProjectionPseudofunctor G X) g).inv ≫ ep.hom ▷ g =
      τ ◁ c.hom ≫ (Bicategory.associator (B := SchPseudofunctor.{0}) τ action.smul g).inv ≫
        ea.hom ▷ g)
    (ht : (hp ▸ J : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS =
      J.cotangentObject hX hS) :
    let F := dmStackDerivedPullback i hX hQ
    let L := dmStackDerivedPullback τ hProd hQ
    let p := groupSchemeActionProjectionPseudofunctor G X
    let e := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := Q) p τ i ep hProd hX hQ
    let d := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := Q) action.smul τ i ea hProd hX hQ
    let K := J.cotangentObject hX hS
    let θ := dmCotangentTorusLinearization (X := X)
      (Y := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩) m hX hS hProd hT J R hf
    F.map (U.first ≫ eqToHom ht) ≫ ((e.symm.app K ≪≫ L.mapIso θ ≪≫ d.app K).hom - 𝟙 _) = 0 := by
  rcases X with ⟨X,x⟩
  dsimp -zeta only at hX action m hProd J R i τ ep ea g hp P U c hc ht ⊢
  subst hp
  intro F L p e d K θ
  let Z : StackOver S := ⟨X,g.vcomp h⟩
  let z := p.vcomp (g.vcomp h)
  let N := RelativeDmCotangentPresentation.ofSmoothAtlas (f := z) hProd hS (schemeStackSmoothAtlas S)
  let cp := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) z).symm
  have ha : action.smul.vcomp (g.vcomp h) = z := action.smul_over
  let ca : Cell((groupSchemeActionProduct G Z).X,schemeStack S; action.smul.vcomp (g.vcomp h), z.vcomp (𝟙 (schemeStack S).toSchPseudofunctor)) := eqToIso ha ≪≫ cp
  rw [eqToHom_refl, Category.comp_id]
  exact bigJFixed_torus_differential (X := Z) hX m hS hProd hT J R hf hQ i τ ep ea z N cp ca _
    (bigJFixed_graph_equality hX hB hS hProd hQ U p action.smul τ i ep ea c hc z N cp ca)

end HodgeAtoms
