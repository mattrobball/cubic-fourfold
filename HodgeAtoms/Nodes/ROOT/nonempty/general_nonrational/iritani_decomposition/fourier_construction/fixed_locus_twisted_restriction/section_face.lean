module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_paste
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Evaluating one face of the descent square on a section. -/
theorem bigJFixed_section_face {X F TX TF : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p : StackInGroupoids.Hom TX X) (r : StackInGroupoids.Hom TF F)
    (s : StackInGroupoids.Hom F TF) (u : Cell(F,F;s.vcomp r,𝟙 F.toSchPseudofunctor))
    (b : Cell(TF,X;r.vcomp i,h.vcomp p)) (K : D[X]) :
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b.symm ≪≫ v
    let c := dmEtaleDerivedTriangleComparison r s (𝟙 F.toSchPseudofunctor) u hTF hF hF ≪≫
      dmDerivedPullbackIdentityIso F hF
    let B := dmDerivedPullbackSquareOfTwoCell i r p h b hX hF hTX hTF
    (dmEtaleDerivedTriangleComparison p (s.vcomp h) i ep hTX hX hF).hom.app K =
      (dmDerivedPullbackCompIso h s hTX hTF hF).hom.app ((dmStackDerivedPullback p hX hTX).obj K) ≫
      (dmStackDerivedPullback s hTF hF).map (B.inv.app K) ≫
      c.hom.app ((dmStackDerivedPullback i hX hF).obj K) := by
  intro v ep c B
  have he : (dmEtaleDerivedTriangleComparison p h (r.vcomp i) b.symm hTX hX hTF).hom.app K =
      B.inv.app K ≫ (dmDerivedPullbackCompIso i r hX hF hTF).inv.app K := by
    apply (cancel_epi (B.hom.app K)).mp
    rw [Iso.hom_inv_id_app_assoc]
    dsimp only [B]
    rw [dmDerivedPullbackSquareOfTwoCell_hom_app, dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_symm_hom_app,
      Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  dsimp only [ep]
  rw [bigJFixed_triangle_expand hX hTX hTF hF p h s (r.vcomp i) i b.symm v K,
    he, Functor.map_comp, Category.assoc, bigJFixed_section_paste hX hF hTF i r s u K]
end HodgeAtoms.Stack
