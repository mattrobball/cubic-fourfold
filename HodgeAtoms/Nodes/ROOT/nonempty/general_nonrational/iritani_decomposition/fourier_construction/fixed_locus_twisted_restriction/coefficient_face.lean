module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_right
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_change
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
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

variable {S : Scheme.{0}}
local notation "Y" => (schemeStack S)

/-- One coefficient face on the pulled curve is the restriction of
the corresponding ambient action square. -/
theorem bigJFixed_coefficient_face {X U TU TY : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hTU : IsDeligneMumford TU) (hTY : IsDeligneMumford TY)
    (F : StackInGroupoids.Hom U Y) (H : StackInGroupoids.Hom TU TY)
    (p : StackInGroupoids.Hom TY Y) (k : StackInGroupoids.Hom TU U)
    (b : Cell(TU,Y;k.vcomp F,H.vcomp p))
    (i : StackInGroupoids.Hom X TU) (r : StackInGroupoids.Hom X U)
    (e : Cell(X,U;i.vcomp k,r))
    (δ : Cell(X,Y;(i.vcomp H).vcomp p,r.vcomp F)) (Z : D[Y]) :
    let B := dmDerivedPullbackSquareOfTwoCell F k p H b hY hU hTY hTU
    (dmEtaleDerivedTriangleComparison p (i.vcomp H) (r.vcomp F) δ hTY hY hX).hom.app Z =
      (dmDerivedPullbackCompIso H i hTY hTU hX).hom.app ((dmStackDerivedPullback p hY hTY).obj Z) ≫
      (dmStackDerivedPullback i hTU hX).map (B.inv.app Z) ≫
      (dmEtaleDerivedTriangleComparison k i r e hTU hU hX).hom.app
        ((dmStackDerivedPullback F hY hU).obj Z) ≫
      (dmDerivedPullbackCompIso F r hY hU hX).inv.app Z := by
  intro B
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
  have eq : δ = Bicategory.associator (B := SchPseudofunctor.{0}) i H p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i b.symm ≪≫ v := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro x
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext y
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := S) x _ _
  rw [eq, bigJFixed_triangle_expand hY hTY hTU hX p H i (k.vcomp F) (r.vcomp F) b.symm v Z,
    he, Functor.map_comp, Category.assoc,
    bigJFixed_triangle_paste_right hY hU hTU hX F k i r e Z]

end HodgeAtoms.Stack
