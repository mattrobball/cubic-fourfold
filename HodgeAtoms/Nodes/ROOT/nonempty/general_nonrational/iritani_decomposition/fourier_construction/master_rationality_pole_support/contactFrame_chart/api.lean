module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_tensor_frame_of_pair
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_tensor_frame_of_pair
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
theorem contactFrame_trans_map {Q Q' : StackInGroupoids.{u}}
    (ψ : StackInGroupoids.Hom Q' Q) (B : StackFiniteLocallyFreeModule Q)
    {w y : Q'.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ y) :
    contactTransIso (stackFiniteLocallyFree_pullback ψ B) a =
      contactTransIso B ((Pseudofunctor.CoGrothendieck.map ψ).map a) := by
  unfold contactTransIso
  rw [stackFiniteLocallyFree_trans_pullback]

set_option backward.isDefEq.respectTransparency false in
theorem contactFrame_trans_aligned {Q : StackInGroupoids.{u}} (B : StackFiniteLocallyFreeModule Q)
    {w y : Q.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ y)
    {M : w.base.Modules} (l : (B.pullback w).obj ≅ M)
    (m : (pullback a.base).obj (B.pullback y).obj ⟶ M)
    (h : (stackFiniteLocallyFree_trans B a).hom.hom ≫ l.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (B.pullback y)) ≫ m) :
    (contactTransIso B a).hom ≫ l.hom = m := by
  dsimp only [contactTransIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  rw [Category.assoc]
  change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (B.pullback y)).symm ≫
    (stackFiniteLocallyFree_trans B a).hom.hom ≫ l.hom = m
  rw [h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end HodgeAtoms
