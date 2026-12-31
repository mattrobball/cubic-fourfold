module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translate_conjugate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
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

/-- An isomorphism of test lifts preserving the two faces preserves
the induced action on a pulled back complex. -/
theorem bigJFixed_action_cell {X Z U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom Z X)
    (k l : StackInGroupoids.Hom U Z) (r : StackInGroupoids.Hom U X)
    (α : Cell(U,Z;k,l))
    (jp : Cell(U,X;k.vcomp p,r)) (ja : Cell(U,X;k.vcomp a,r))
    (ep : Cell(U,X;l.vcomp p,r)) (ea : Cell(U,X;l.vcomp a,r))
    (hp : jp = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫ ep)
    (ha : ja = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a ≪≫ ea)
    (K : D[X]) (δ : (dmStackDerivedPullback p hX hZ).obj K ⟶ (dmStackDerivedPullback a hX hZ).obj K) :
    (dmEtaleDerivedTriangleComparison p k r jp hZ hX hU).inv.app K ≫
      (dmStackDerivedPullback k hZ hU).map δ ≫
      (dmEtaleDerivedTriangleComparison a k r ja hZ hX hU).hom.app K =
    (dmEtaleDerivedTriangleComparison p l r ep hZ hX hU).inv.app K ≫
      (dmStackDerivedPullback l hZ hU).map δ ≫
      (dmEtaleDerivedTriangleComparison a l r ea hZ hX hU).hom.app K := by
  have face (f : StackInGroupoids.Hom Z X) (b : Cell(U,X;k.vcomp f,r))
      (d : Cell(U,X;l.vcomp f,r))
      (hb : b = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α f ≪≫ d) :
      (dmEtaleDerivedTriangleComparison f k r b hZ hX hU).hom.app K =
        (dmEtaleDerivedTwoMorphism hZ hU α).hom.app ((dmStackDerivedPullback f hX hZ).obj K) ≫
        (dmEtaleDerivedTriangleComparison f l r d hZ hX hU).hom.app K := by
    have hw := dmDerivedPullbackCompIso_whiskerRight_app hX hZ hU f α K
    rw [hb, dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_trans_app]
    apply (cancel_epi ((dmDerivedPullbackCompIso f k hX hZ hU).hom.app K)).mp
    rw [Iso.hom_inv_id_app_assoc, ← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id_app_assoc]
  apply (cancel_epi ((dmEtaleDerivedTriangleComparison p k r jp hZ hX hU).hom.app K)).mp
  rw [Iso.hom_inv_id_app_assoc, face p jp ep hp, face a ja ea ha, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← Category.assoc, NatTrans.naturality, Category.assoc]
end HodgeAtoms.Stack
