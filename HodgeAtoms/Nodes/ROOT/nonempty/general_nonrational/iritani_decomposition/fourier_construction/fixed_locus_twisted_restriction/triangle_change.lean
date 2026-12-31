module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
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
local notation "X" => (schemeStack S)

/-- Change the intermediate map in a triangle ending in a scheme stack.
Discreteness makes the given comparison cell equal to the pasted cell. -/
theorem bigJFixed_triangle_change {F Z : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hZ : IsDeligneMumford Z)
    (p : StackInGroupoids.Hom Z X) (k l : StackInGroupoids.Hom F Z)
    (g : StackInGroupoids.Hom F X) (α : Cell(F,Z;k,l))
    (β : Cell(F,X;k.vcomp p,g)) (δ : Cell(F,X;l.vcomp p,g)) (A : D[X]) :
    (dmEtaleDerivedTriangleComparison p k g β hZ hX hF).hom.app A =
      (dmEtaleDerivedTwoMorphism hZ hF α).hom.app ((dmStackDerivedPullback p hX hZ).obj A) ≫
        (dmEtaleDerivedTriangleComparison p l g δ hZ hX hF).hom.app A := by
  have he : β = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫ δ := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := S) b _ _
  have hw := dmDerivedPullbackCompIso_whiskerRight_app hX hZ hF p α A
  rw [he, dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq]
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_trans_app]
  apply (cancel_epi ((dmDerivedPullbackCompIso p k hX hZ hF).hom.app A)).mp
  rw [Iso.hom_inv_id_app_assoc, ← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
