module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translate_conjugate
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Restrict an equivariant morphism to a section before any further
base change. Both faces are compared with the same trivialization. -/
theorem bigJFixed_section_conjugate {X F TX TF : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (r : StackInGroupoids.Hom TF F)
    (s : StackInGroupoids.Hom F TF) (u : Cell(F,F;s.vcomp r,𝟙 F.toSchPseudofunctor))
    (b : Cell(TF,X;r.vcomp i,h.vcomp p)) (z : Cell(TF,X;r.vcomp i,h.vcomp a))
    (K : D[X])
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K) :
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    let c := (dmEtaleDerivedTriangleComparison r s (𝟙 F.toSchPseudofunctor) u hTF hF hF ≪≫
      dmDerivedPullbackIdentityIso F hF).app ((dmStackDerivedPullback i hX hF).obj K)
    let B := dmDerivedPullbackSquareOfTwoCell i r p h b hX hF hTX hTF
    let A := dmDerivedPullbackSquareOfTwoCell i r a h z hX hF hTX hTF
    let P := dmEtaleDerivedTriangleComparison p l i ep hTX hX hF
    let R := dmEtaleDerivedTriangleComparison a l i ea hTX hX hF
    P.inv.app K ≫ (dmStackDerivedPullback l hTX hF).map δ.hom ≫ R.hom.app K =
      c.inv ≫ (dmStackDerivedPullback s hTF hF).map
        (B.hom.app K ≫ (dmStackDerivedPullback h hTX hTF).map δ.hom ≫ A.inv.app K) ≫ c.hom := by
  intro v l ep ea c B A P R
  let C := dmDerivedPullbackCompIso h s hTX hTF hF
  exact bigJFixed_translate_conjugate (dmStackDerivedPullback s hTF hF)
    ((dmStackDerivedPullback l hTX hF).mapIso δ) ((dmStackDerivedPullback h hTX hTF).mapIso δ)
    (C.app _) (C.app _) c.symm (B.app K).symm (A.app K).symm (P.app K) (R.app K)
    (bigJFixed_section_face hX hF hTX hTF i h p r s u b K)
    (bigJFixed_section_face hX hF hTX hTF i h a r s u z K)
    (C.hom.naturality δ.hom)
end HodgeAtoms.Stack
