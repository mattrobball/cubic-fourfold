module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_difference
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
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
/-- The marked absolute obstruction arrow intertwines the two translation differences. -/
theorem bigJFixed_absolute_difference {S : Scheme.{0}} {G : Over S} [GrpObj G]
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
    :
    let J := E.underlying.presentation
    let F := dmStackDerivedPullback i hX hQ
    let L := dmStackDerivedPullback τ hProd hQ
    let p := groupSchemeActionProjectionPseudofunctor G X
    let e := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := Q) p τ i ep hProd hX hQ
    let d := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := Q) action.smul τ i ea hProd hX hQ
    let K := J.cotangentObject hX hS
    let θ := dmCotangentTorusLinearization (X := X)
      (Y := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩) m hX hS hProd hT J R hf
    let M := E.E
    let u := e.symm.app M ≪≫ L.mapIso E.sourceDescent.descentIso ≪≫ d.app M
    let r := E.underlying.morphism
    (u.hom - 𝟙 _) ≫ F.map r =
      F.map r ≫ ((e.symm.app K ≪≫ L.mapIso θ ≪≫ d.app K).hom - 𝟙 _) := by
  intro J F L p e d K θ M u r
  have he := bigJFixed_marked_difference hX action E.sourceDescent _
    E.underlying.morphism (E.equivariant R) hQ i τ ep ea
  dsimp only at he
  rw [dmCotangentActionDescent_descentIso] at he
  exact he
end HodgeAtoms
