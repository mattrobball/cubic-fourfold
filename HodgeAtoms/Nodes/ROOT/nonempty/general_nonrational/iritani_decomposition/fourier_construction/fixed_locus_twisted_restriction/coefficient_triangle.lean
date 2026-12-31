module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_change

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

/-- A coefficient evaluated at a new lift over a piece is the pullback
of the original coefficient followed by the given comparison to that piece. -/
theorem bigJFixed_coefficient_triangle {T U P : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hT : IsDeligneMumford T)
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (p : StackInGroupoids.Hom T X) (i : StackInGroupoids.Hom U T)
    (l : StackInGroupoids.Hom P U) (j : StackInGroupoids.Hom P T)
    (e : Cell(P,T;j,l.vcomp i))
    {F : StackInGroupoids.Hom U X} {F' : StackInGroupoids.Hom P X}
    (a : Cell(U,X;i.vcomp p,F)) (b : Cell(P,X;l.vcomp F,F'))
    (d : Cell(P,X;j.vcomp p,F')) (K : D[X]) :
    let E := dmEtaleDerivedTwoMorphism hT hP e ≪≫ dmDerivedPullbackCompIso i l hT hU hP
    (dmEtaleDerivedTriangleComparison p j F' d hT hX hP).hom.app K =
      E.hom.app ((dmStackDerivedPullback p hX hT).obj K) ≫
      (dmStackDerivedPullback l hU hP).map
        ((dmEtaleDerivedTriangleComparison p i F a hT hX hU).hom.app K) ≫
      (dmEtaleDerivedTriangleComparison F l F' b hU hX hP).hom.app K := by
  intro E
  let v := Bicategory.associator (B := SchPseudofunctor.{0}) l i p ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l a ≪≫ b
  rw [bigJFixed_triangle_change hX hP hT p j _ F' e d v K]
  unfold v
  rw [bigJFixed_triangle_expand hX hT hU hP p i l F F' a b K]
  simp only [E,Iso.trans_hom,NatTrans.comp_app,Category.assoc]

end HodgeAtoms.Stack
