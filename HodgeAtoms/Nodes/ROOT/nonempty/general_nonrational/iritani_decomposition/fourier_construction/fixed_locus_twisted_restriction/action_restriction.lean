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


set_option cleanup.letToHave false in
/-- The point action on a test stack is the conjugate of the action on
the marked family, using the given identifications on both faces. -/
theorem bigJFixed_action_restriction {X Z W U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hW : IsDeligneMumford W) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom Z X) (j : StackInGroupoids.Hom W Z)
    (τ : StackInGroupoids.Hom W X) (ep : Cell(W,X;j.vcomp p,τ)) (ea : Cell(W,X;j.vcomp a,τ))
    (w : StackInGroupoids.Hom U W) (k : StackInGroupoids.Hom U Z)
    (r : StackInGroupoids.Hom U X) (c : Cell(U,X;w.vcomp τ,r)) (α : Cell(U,Z;k,w.vcomp j))
    (jp : Cell(U,X;k.vcomp p,r)) (ja : Cell(U,X;k.vcomp a,r))
    (hp : jp = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c)
    (ha : ja = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ea ≪≫ c)
    (K : D[X]) (δ : (dmStackDerivedPullback p hX hZ).obj K ≅ (dmStackDerivedPullback a hX hZ).obj K) :
    let cmp := (dmEtaleDerivedTriangleComparison τ w r c hW hX hU).symm.app K
    let u := (dmEtaleDerivedTriangleComparison p j τ ep hZ hX hW).inv.app K ≫
      (dmStackDerivedPullback j hZ hW).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison a j τ ea hZ hX hW).hom.app K
    let t := (dmEtaleDerivedTriangleComparison p k r jp hZ hX hU).inv.app K ≫
      (dmStackDerivedPullback k hZ hU).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison a k r ja hZ hX hU).hom.app K
    t = cmp.hom ≫ (dmStackDerivedPullback w hW hU).map u ≫ cmp.inv := by
  intro cmp u t
  let L := dmStackDerivedPullback w hW hU
  let C := dmEtaleDerivedTwoMorphism hZ hU α ≪≫ dmDerivedPullbackCompIso j w hZ hW hU
  have face (f : StackInGroupoids.Hom Z X) (e : Cell(W,X;j.vcomp f,τ))
      (b : Cell(U,X;k.vcomp f,r))
      (hb : b = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α f ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) w j f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w e ≪≫ c) :
      (dmEtaleDerivedTriangleComparison f k r b hZ hX hU).hom.app K =
        C.hom.app ((dmStackDerivedPullback f hX hZ).obj K) ≫
        L.map ((dmEtaleDerivedTriangleComparison f j τ e hZ hX hW).hom.app K) ≫ cmp.inv := by
    let d := Bicategory.associator (B := SchPseudofunctor.{0}) w j f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w e ≪≫ c
    have hw := dmDerivedPullbackCompIso_whiskerRight_app hX hZ hU f α K
    have ht : (dmEtaleDerivedTriangleComparison f k r b hZ hX hU).hom.app K =
        (dmEtaleDerivedTwoMorphism hZ hU α).hom.app ((dmStackDerivedPullback f hX hZ).obj K) ≫
        (dmEtaleDerivedTriangleComparison f (w.vcomp j) r d hZ hX hU).hom.app K := by
      rw [show b = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α f ≪≫ d from hb, dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq]
      simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
        Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_trans_app]
      apply (cancel_epi ((dmDerivedPullbackCompIso f k hX hZ hU).hom.app K)).mp
      rw [Iso.hom_inv_id_app_assoc, ← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [ht, show (dmEtaleDerivedTriangleComparison f (w.vcomp j) r d hZ hX hU).hom.app K = _
      from bigJFixed_triangle_expand hX hZ hW hU f j w τ r e c K]
    simp only [C, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rfl
  exact bigJFixed_translate_conjugate L
    ((dmStackDerivedPullback k hZ hU).mapIso δ) ((dmStackDerivedPullback j hZ hW).mapIso δ)
    (C.app _) (C.app _) cmp
    ((dmEtaleDerivedTriangleComparison p j τ ep hZ hX hW).app K)
    ((dmEtaleDerivedTriangleComparison a j τ ea hZ hX hW).app K)
    ((dmEtaleDerivedTriangleComparison p k r jp hZ hX hU).app K)
    ((dmEtaleDerivedTriangleComparison a k r ja hZ hX hU).app K)
    (face p ep jp hp) (face a ea ja ha) (C.hom.naturality δ.hom)
end HodgeAtoms.Stack
