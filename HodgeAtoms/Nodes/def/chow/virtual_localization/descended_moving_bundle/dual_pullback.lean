module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
/-!
# The dual of a pullback of a finite locally free module on a stack
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The sections of the pullback of the dual of `M` are the sections of the dual of the pullback, and an
isomorphism of the two modules is the identity on them. -/
theorem exists_dualPullbackIso {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X) :
    ∃ d : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier ≅
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback g M)).carrier,
      ∀ (y : X'.toSchPseudofunctor.CoGrothendieck)
        (s : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier.val.obj (op y)),
        (d.hom.val.app (op y)).hom s = s := by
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
  let hpres : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier.val ≅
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
    inv_hom_id := SheafOfModules.hom_ext hpres.inv_hom_id }, fun _ _ => rfl⟩

/-- The canonical isomorphism from the pullback of the dual to the dual of the pullback. -/
def dualPullbackIso {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X) :
    (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier ≅
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback g M)).carrier :=
  (exists_dualPullbackIso g M).choose

/-- The canonical isomorphism is the identity on sections. -/
theorem dualPullbackIso_hom_app {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X)
    (y : X'.toSchPseudofunctor.CoGrothendieck)
    (s : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)).carrier.val.obj (op y)) :
    ((dualPullbackIso g M).hom.val.app (op y)).hom s = s :=
  (exists_dualPullbackIso g M).choose_spec y s

/-- The canonical isomorphism on the étale site, for the comparison with differentials. -/
def dualPullbackEtaleIso {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X) :
    (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M))) ≅
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback g M))) :=
  (SheafOfModules.restrictScalars (structureSheafComparison X').hom).mapIso
    { hom := stackFiniteLocallyFree_toEtaleMap (dualPullbackIso g M).hom
      inv := stackFiniteLocallyFree_toEtaleMap (dualPullbackIso g M).inv
      hom_inv_id := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, (dualPullbackIso g M).hom_inv_id,
          stackFiniteLocallyFree_toEtaleMap_id]
      inv_hom_id := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, (dualPullbackIso g M).inv_hom_id,
          stackFiniteLocallyFree_toEtaleMap_id] }

/-- The isomorphism on the étale site is the restriction of the isomorphism of the modules. -/
theorem dualPullbackEtaleIso_hom {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X) :
    (dualPullbackEtaleIso g M).hom =
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
        (stackFiniteLocallyFree_toEtaleMap (dualPullbackIso g M).hom) := by rfl

/-- The inverse on the étale site is the restriction of the inverse. -/
theorem dualPullbackEtaleIso_inv {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X) :
    (dualPullbackEtaleIso g M).inv =
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
        (stackFiniteLocallyFree_toEtaleMap (dualPullbackIso g M).inv) := by rfl

end HodgeAtoms.Stack
