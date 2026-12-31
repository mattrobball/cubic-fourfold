module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_restrict

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{0}}
local notation "X" => (schemeStack S)

/-- The action-side cell and its restriction identity follow from the
single comparison of target lifts, including at a fixed marking. -/
theorem bigJFixed_target_action_cell {T U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom T X) (i : StackInGroupoids.Hom U T)
    {F G : StackInGroupoids.Hom U X} (u : Cell(U,X;i.vcomp p,F)) (v : Cell(U,X;i.vcomp a,G))
    (K : D[X]) (α : (dmStackDerivedPullback a hX hT).obj K ⟶ (dmStackDerivedPullback p hX hT).obj K)
    (χ : (dmStackDerivedPullback G hX hU).obj K ⟶ (dmStackDerivedPullback F hX hU).obj K)
    (hχ : bigJFixed_target_coefficient hX hT hU p a i u v K α χ)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (l : StackInGroupoids.Hom P U) (j : StackInGroupoids.Hom P T)
    (e : Cell(P,T;j,l.vcomp i))
    {F' G' : StackInGroupoids.Hom P X} (u' : Cell(P,X;j.vcomp p,F')) (v' : Cell(P,X;j.vcomp a,G'))
    (χ' : (dmStackDerivedPullback G' hX hP).obj K ⟶ (dmStackDerivedPullback F' hX hP).obj K)
    (hχ' : bigJFixed_target_coefficient hX hT hP p a j u' v' K α χ')
    (b : Cell(P,X;l.vcomp F,F')) :
    ∃ c : Cell(P,X;l.vcomp G,G'),
    χ' = ((dmDerivedPullbackCompIso G l hX hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hX hP c).inv.app K ≫
      (dmStackDerivedPullback l hU hP).map χ ≫
      ((dmDerivedPullbackCompIso F l hX hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hX hP b).hom.app K := by
  let c := (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e a ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) l i a ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l v).symm ≪≫ v'
  exact ⟨c, bigJFixed_target_restrict hX hT hU p a i u v K α χ hχ hP l j e u' v' χ' hχ' b c⟩

end HodgeAtoms.Stack
