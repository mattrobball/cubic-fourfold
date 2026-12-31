module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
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

/-- Pasting a triangle on the source side of a pullback comparison. -/
theorem bigJFixed_triangle_paste_right {X Y Z W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hW : IsDeligneMumford W)
    (i : StackInGroupoids.Hom Y X) (p : StackInGroupoids.Hom Z Y)
    (s : StackInGroupoids.Hom W Z) (r : StackInGroupoids.Hom W Y)
    (e : Cell(W,Y;s.vcomp p,r)) (K : D[X]) :
    let b := (Bicategory.associator (B := SchPseudofunctor.{0}) s p i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e i
    (dmStackDerivedPullback s hZ hW).map ((dmDerivedPullbackCompIso i p hX hY hZ).inv.app K) ≫
      (dmEtaleDerivedTriangleComparison (p.vcomp i) s (r.vcomp i) b hZ hX hW).hom.app K =
      (dmEtaleDerivedTriangleComparison p s r e hZ hY hW).hom.app
        ((dmStackDerivedPullback i hX hY).obj K) ≫
      (dmDerivedPullbackCompIso i r hX hY hW).inv.app K := by
  intro b
  let A := dmStackDerivedPullback i hX hY
  let L := dmStackDerivedPullback s hZ hW
  have ha : (dmEtaleDerivedTwoMorphism hX hW (Bicategory.associator (B := SchPseudofunctor.{0}) s p i)).hom.app K ≫
      (dmDerivedPullbackCompIso (p.vcomp i) s hX hZ hW).hom.app K ≫
      L.map ((dmDerivedPullbackCompIso i p hX hY hZ).hom.app K) =
      (dmDerivedPullbackCompIso i (s.vcomp p) hX hY hW).hom.app K ≫
      (dmDerivedPullbackCompIso p s hY hZ hW).hom.app (A.obj K) :=
    dmDerivedPullbackCompIso_assoc_app hX hY hZ hW i p s K
  have he := dmDerivedPullbackCompIso_whiskerRight_app hX hY hW i e K
  rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq]
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2, b,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_trans_app,
    dmEtaleDerivedTwoMorphism_symm_hom_app, Category.assoc]
  apply (cancel_epi ((dmDerivedPullbackCompIso p s hY hZ hW).hom.app (A.obj K))).mp
  apply (cancel_epi ((dmDerivedPullbackCompIso i (s.vcomp p) hX hY hW).hom.app K)).mp
  rw [← Category.assoc, ← ha]
  simp only [Category.assoc]
  rw [← Category.assoc (L.map _) (L.map _), ← L.map_comp, Iso.hom_inv_id_app,
    L.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  dsimp only [A]
  rw [Iso.hom_inv_id_app_assoc, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm
end HodgeAtoms.Stack
