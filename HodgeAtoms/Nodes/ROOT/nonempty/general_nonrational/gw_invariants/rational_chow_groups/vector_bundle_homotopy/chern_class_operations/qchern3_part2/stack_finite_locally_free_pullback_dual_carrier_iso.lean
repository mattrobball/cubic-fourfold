module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cartesian pullback commutes with Cartesian duality on carriers: the carrier of the
pullback of the dual is isomorphic to the carrier of the dual of the pullback. -/
@[blueprint "stackFiniteLocallyFree_pullback_dual_carrierIso"]
theorem stackFiniteLocallyFree_pullback_dual_carrierIso {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X) :
    Nonempty ((stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier ≅
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback g M)).carrier) := by
  -- The two carriers agree on sections: both restrictions are the dual
  -- restriction along the image morphism.
  have hmap : ∀ {y' y : X'.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (s : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier.val.obj
        (op y)),
      (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier.val.map f.op s =
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback g M)).carrier.val.map
          f.op s := by
    intro y' y f s
    change (stackFiniteLocallyFree_restrictOfTrans
        (fun z => (M.pullback z).dual)
        (fun {z' z} (h : z' ⟶ z) => FiniteLocallyFreeSheaf.pullbackDualIso h.base
          (M.pullback z) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans M h).op).symm)
        ((Pseudofunctor.CoGrothendieck.map g).map f)) s =
      (stackFiniteLocallyFree_restrictOfTrans
        (fun z => ((stackFiniteLocallyFree_pullback g M).pullback z).dual)
        (fun {z' z} (h : z' ⟶ z) => FiniteLocallyFreeSheaf.pullbackDualIso h.base
          ((stackFiniteLocallyFree_pullback g M).pullback z) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M) h).op).symm)
        f) s
    change ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          ((Pseudofunctor.CoGrothendieck.map g).map f).base
          ((M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).dual)).symm ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso
            ((Pseudofunctor.CoGrothendieck.map g).map f).base
            (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackFiniteLocallyFree_trans M
              ((Pseudofunctor.CoGrothendieck.map g).map f)).op).symm).hom.hom).app ⊤
        (((Pseudofunctor.CoGrothendieck.map g).map f).base.pullbackSections
          ((M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).dual).obj ⊤ s)) =
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (((stackFiniteLocallyFree_pullback g M).pullback y).dual)).symm ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base
            ((stackFiniteLocallyFree_pullback g M).pullback y) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M) f).op).symm).hom.hom).app ⊤
        (f.base.pullbackSections
          (((stackFiniteLocallyFree_pullback g M).pullback y).dual).obj ⊤ s))
    rw [stackFiniteLocallyFree_trans_pullback]
    rfl
  have hpres : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier.val ≅
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback g M)).carrier.val :=
    PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun {X₁ X₂} φ => by
      apply ModuleCat.hom_ext
      ext s
      simp only [CategoryTheory.comp_apply, Iso.refl_hom]
      exact hmap φ.unop s)
  exact ⟨{
    hom := ⟨hpres.hom⟩
    inv := ⟨hpres.inv⟩
    hom_inv_id := SheafOfModules.hom_ext hpres.hom_inv_id
    inv_hom_id := SheafOfModules.hom_ext hpres.inv_hom_id }⟩

end HodgeAtoms.Stack
