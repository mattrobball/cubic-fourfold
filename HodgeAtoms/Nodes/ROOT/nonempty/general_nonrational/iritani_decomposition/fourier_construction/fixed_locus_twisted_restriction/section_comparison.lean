module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_right
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_change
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

variable {S : Scheme.{0}}
local notation "Y" => (schemeStack S)

/-- Compare a face of the restricted descent with the corresponding target face
on a test stack, allowing a change of both intermediate maps. -/
theorem bigJFixed_section_comparison {X U TU TY V : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hTU : IsDeligneMumford TU) (hTY : IsDeligneMumford TY) (hV : IsDeligneMumford V)
    (F : StackInGroupoids.Hom U Y) (H : StackInGroupoids.Hom TU TY)
    (p : StackInGroupoids.Hom TY Y) (k : StackInGroupoids.Hom TU U)
    (b : Cell(TU,Y;k.vcomp F,H.vcomp p))
    (i : StackInGroupoids.Hom X TU) (r : StackInGroupoids.Hom X U)
    (e : Cell(X,U;i.vcomp k,r))
    (g : StackInGroupoids.Hom V Y) (D : StackInGroupoids.Hom X V)
    (cell : Cell(X,Y;r.vcomp F,D.vcomp g))
    (τ : StackInGroupoids.Hom V TY) (ep : Cell(V,Y;τ.vcomp p,g))
    (h : Cell(X,TY;i.vcomp H,D.vcomp τ)) (Z : D[Y]) :
    let ψ := (dmDerivedPullbackCompIso g D hY hV hX).symm ≪≫
      (dmEtaleDerivedTwoMorphism hY hX cell).symm ≪≫ dmDerivedPullbackCompIso F r hY hU hX
    let C := (dmDerivedPullbackCompIso H i hTY hTU hX).symm ≪≫
      dmEtaleDerivedTwoMorphism hTY hX h ≪≫ dmDerivedPullbackCompIso τ D hTY hV hX
    let B := dmDerivedPullbackSquareOfTwoCell F k p H b hY hU hTY hTU
    (dmStackDerivedPullback i hTU hX).map (B.inv.app Z) ≫
      (dmEtaleDerivedTriangleComparison k i r e hTU hU hX).hom.app
        ((dmStackDerivedPullback F hY hU).obj Z) =
      C.hom.app ((dmStackDerivedPullback p hY hTY).obj Z) ≫
        (dmStackDerivedPullback D hV hX).map
          ((dmEtaleDerivedTriangleComparison p τ g ep hTY hY hV).hom.app Z) ≫ ψ.hom.app Z := by
  intro ψ C B
  let v := (Bicategory.associator (B := SchPseudofunctor.{0}) i k F).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e F
  have he : (dmEtaleDerivedTriangleComparison p H (k.vcomp F) b.symm hTY hY hTU).hom.app Z =
      B.inv.app Z ≫ (dmDerivedPullbackCompIso F k hY hU hTU).inv.app Z := by
    apply (cancel_epi (B.hom.app Z)).mp
    rw [Iso.hom_inv_id_app_assoc]
    dsimp only [B]
    rw [dmDerivedPullbackSquareOfTwoCell_hom_app, dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_symm_hom_app,
      Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  have eq := bigJFixed_triangle_change hY hX hTY p (i.vcomp H) (D.vcomp τ) (r.vcomp F) h
    (Bicategory.associator (B := SchPseudofunctor.{0}) i H p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i b.symm ≪≫ v)
    (Bicategory.associator (B := SchPseudofunctor.{0}) D τ p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) D ep ≪≫ cell.symm) Z
  rw [bigJFixed_triangle_expand hY hTY hTU hX p H i (k.vcomp F) (r.vcomp F) b.symm v Z,
    bigJFixed_triangle_expand hY hTY hV hX p τ D g (r.vcomp F) ep cell.symm Z, he, Functor.map_comp,
    Category.assoc, bigJFixed_triangle_paste_right hY hU hTU hX F k i r e Z] at eq
  apply (cancel_epi ((dmDerivedPullbackCompIso H i hTY hTU hX).hom.app
    ((dmStackDerivedPullback p hY hTY).obj Z))).mp
  apply (cancel_mono ((dmDerivedPullbackCompIso F r hY hU hX).inv.app Z)).mp
  simp only [C, ψ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [eq, dmEtaleDerivedTriangleComparison_eq g D (r.vcomp F) cell.symm]
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_symm_hom_app]

end HodgeAtoms.Stack
