module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
variable {F X TF TX : StackInGroupoids.{u}}
  (i : StackInGroupoids.Hom F X)
  (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hTX : IsDeligneMumford TX)
  (hTF : IsDeligneMumford TF)
/-- Replacing a projection by an isomorphic one transports the comparison of derived pullbacks. -/
theorem dmDerivedPullbackSquareOfTwoCell_change_projection
    (q' : StackInGroupoids.Hom TF F) (q : StackInGroupoids.Hom TX X)
    (h : StackInGroupoids.Hom TF TX) {j : StackInGroupoids.Hom F X} (g : Cell(F, X; i, j))
    (c : Cell(TF, X; q'.vcomp j, h.vcomp q)) (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareOfTwoCell i q' q h
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' g ≪≫ c) hX hF hTX hTF).hom.app K =
      (dmStackDerivedPullback q' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app K) ≫
        (dmDerivedPullbackSquareOfTwoCell j q' q h c hX hF hTX hTF).hom.app K := by
  have hw := dmDerivedPullbackCompIso_whiskerLeft_app hX hF hTF q' g K
  have hw' : (dmDerivedPullbackCompIso i q' hX hF hTF).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hX hTF
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' g)).hom.app K =
      (dmStackDerivedPullback q' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app K) ≫
        (dmDerivedPullbackCompIso j q' hX hF hTF).inv.app K :=
    ((Iso.inv_comp_eq ((dmDerivedPullbackCompIso i q' hX hF hTF).app K)).mpr
      ((Iso.eq_comp_inv ((dmDerivedPullbackCompIso j q' hX hF hTF).app K)).mpr hw |>.trans
        (Category.assoc _ _ _)))
  rw [dmDerivedPullbackSquareOfTwoCell_hom_app, dmDerivedPullbackSquareOfTwoCell_hom_app,
    dmEtaleDerivedTwoMorphism_trans_app]
  exact (congrArg (fun z => (dmDerivedPullbackCompIso i q' hX hF hTF).inv.app K ≫ z)
    (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ (dmEtaleDerivedTwoMorphism hX hTF c).hom.app K ≫
        (dmDerivedPullbackCompIso q h hX hTX hTF).hom.app K) hw').trans (Category.assoc _ _ _)))
end HodgeAtoms
