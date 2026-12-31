module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coefficient.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coefficient_triangle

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

/-- Coefficients arising from the same target action agree after restriction.
The map can be an inclusion of a piece, a section, or their composite. -/
theorem bigJFixed_target_restrict {T U : StackInGroupoids.{0}}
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
    (b : Cell(P,X;l.vcomp F,F')) (c : Cell(P,X;l.vcomp G,G')) :
    χ' = ((dmDerivedPullbackCompIso G l hX hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hX hP c).inv.app K ≫
      (dmStackDerivedPullback l hU hP).map χ ≫
      ((dmDerivedPullbackCompIso F l hX hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hX hP b).hom.app K := by
  let E := dmEtaleDerivedTwoMorphism hT hP e ≪≫ dmDerivedPullbackCompIso i l hT hU hP
  have hn := E.hom.naturality α
  simp only [Functor.comp_map] at hn
  have hu := bigJFixed_coefficient_triangle hX hT hU hP p i l j e u b u' K
  have hv := bigJFixed_coefficient_triangle hX hT hU hP a i l j e v c v' K
  have eg := dmEtaleDerivedTriangleComparison_eq G l G' c hU hX hP
  have ef := dmEtaleDerivedTriangleComparison_eq F l F' b hU hX hP
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2] at eg ef
  rw [← eg, ← ef]
  rw [(bigJFixed_target_coefficient_iff ..).mp hχ, (bigJFixed_target_coefficient_iff ..).mp hχ']
  apply (cancel_epi ((dmEtaleDerivedTriangleComparison a j G' v' hT hX hP).hom.app K)).mp
  rw [Iso.hom_inv_id_app_assoc,hu,hv,← Category.assoc,hn]
  simp only [E,Category.assoc,Iso.hom_inv_id_app_assoc,← Functor.map_comp_assoc]

end HodgeAtoms.Stack
