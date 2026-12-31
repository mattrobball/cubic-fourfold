module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

/-- The loop at a preserved section acts on a pulled-back object through
the pullback of the base comparison. -/
theorem bigJFixed_section_pasting {M U : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (π : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (z : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (k : U.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (c : π ≅ k ≫ π) (n : z ≅ z ≫ k)
    (h : Bicategory.whiskerRightIso n π ≪≫ (α_ z k π) = Bicategory.whiskerLeftIso z c)
    (W : DerivedCategory (DifferentialStackModules M)) :
    (dmEtaleDerivedTwoMorphism hU hM n ≪≫ dmDerivedPullbackCompIso k z hU hU hM).hom.app
        ((dmStackDerivedPullback π hM hU).obj W) =
      (dmStackDerivedPullback z hU hM).map
        ((dmEtaleDerivedTwoMorphism hM hU c ≪≫ dmDerivedPullbackCompIso π k hM hU hU).hom.app W) := by
  have hl := dmDerivedPullbackCompIso_whiskerLeft_app hM hU hM z c W
  have hr := dmDerivedPullbackCompIso_whiskerRight_app hM hU hM π n W
  have ha := dmDerivedPullbackCompIso_assoc_app hM hU hU hM π k z W
  rw [← h, dmEtaleDerivedTwoMorphism_trans_app] at hl
  apply (cancel_epi ((dmDerivedPullbackCompIso π z hM hU hM).hom.app W)).mp
  simp only [Iso.trans_hom, NatTrans.comp_app, CategoryTheory.Functor.map_comp]
  rw [← Category.assoc, ← hr, Category.assoc, ← ha, ← Category.assoc,
    ← Category.assoc, hl, Category.assoc]
end HodgeAtoms.Stack
