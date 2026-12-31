module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- If an endomorphism of a sheaf of modules kills the sections of a finite free cover
corresponding to the basis sections at the chosen object `W`, then its restriction to the
slice over `W` (as an endomorphism over `W`) is zero. -/
theorem overFunctor_map_eq_zero_of_free_basis
    {X : StackInGroupoids.{u}}
    (H : DifferentialStackModules X)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {I : Type (u + 1)}
    (e : SheafOfModules.free
        (R := (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over W) I ≅ H.over W)
    (P : H ⟶ H)
    (h0 : ∀ j : I,
      (P.val.app (op W))
        (e.hom.val.app (op (Over.mk (𝟙 W)))
          ((SheafOfModules.ιFree
              (R := (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over W) j).val.app
            (op (Over.mk (𝟙 W)))
            (1 : ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over W).obj.obj
              (op (Over.mk (𝟙 W)))))) = 0) :
    (SheafOfModules.overFunctor
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) W).map P = 0 := by
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  have hphi (j : I) :
      SheafOfModules.ιFree (R := R.over W) j ≫ e.hom ≫
        (SheafOfModules.overFunctor R W).map P = 0 := by
    let φ : SheafOfModules.unit (R.over W) ⟶ H.over W :=
      SheafOfModules.ιFree (R := R.over W) j ≫ e.hom ≫
        (SheafOfModules.overFunctor R W).map P
    change φ = 0
    let t : H.val.obj (op W) :=
      (P.val.app (op W))
        (e.hom.val.app (op (Over.mk (𝟙 W)))
          ((SheafOfModules.ιFree (R := R.over W) j).val.app (op (Over.mk (𝟙 W)))
            (1 : (R.over W).obj.obj (op (Over.mk (𝟙 W))))))
    have ht : t = 0 := h0 j
    have hsec : H.overSectionsEquiv W ((H.over W).unitHomEquiv φ) = t := by
      rw [SheafOfModules.overSectionsEquiv_apply]
      rw [show ((H.over W).unitHomEquiv φ).eval (op (Over.mk (𝟙 W))) =
          ((H.over W).unitHomEquiv φ).val (op (Over.mk (𝟙 W))) from rfl]
      rw [SheafOfModules.unitHomEquiv_apply_coe]
      change ((SheafOfModules.overFunctor R W).map P).val.app (op (Over.mk (𝟙 W)))
        (e.hom.val.app (op (Over.mk (𝟙 W)))
          ((SheafOfModules.ιFree (R := R.over W) j).val.app (op (Over.mk (𝟙 W)))
            (1 : (R.over W).obj.obj (op (Over.mk (𝟙 W)))))) = t
      rw [Stacks.SheafOfModules.overFunctor_map_val_app_apply]
      change (P.val.app (op W))
        (e.hom.val.app (op (Over.mk (𝟙 W)))
          ((SheafOfModules.ιFree (R := R.over W) j).val.app (op (Over.mk (𝟙 W)))
            (1 : (R.over W).obj.obj (op (Over.mk (𝟙 W)))))) = t
      rfl
    have hrep : φ = (H.over W).unitHomEquiv.symm
        ((H.overSectionsEquiv W).symm t) := by
      calc φ = (H.over W).unitHomEquiv.symm ((H.over W).unitHomEquiv φ) :=
            ((H.over W).unitHomEquiv.symm_apply_apply φ).symm
        _ = (H.over W).unitHomEquiv.symm
              ((H.overSectionsEquiv W).symm
                (H.overSectionsEquiv W ((H.over W).unitHomEquiv φ))) := by
              rw [(H.overSectionsEquiv W).symm_apply_apply]
        _ = (H.over W).unitHomEquiv.symm
              ((H.overSectionsEquiv W).symm t) := by rw [hsec]
    rw [hrep, ht]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Y
    induction Y with | op Y =>
    apply ConcreteCategory.hom_ext
    intro r
    change ((H.over W).unitHomEquiv.symm
        ((H.overSectionsEquiv W).symm (0 : H.val.obj (op W)))).val.app (op Y) r = 0
    rw [TauCeti.SheafOfModules.unitHomEquiv_symm_overSectionsEquiv_symm_val_app]
    rw [map_zero, smul_zero]
  have hcomp : e.hom ≫ (SheafOfModules.overFunctor R W).map P = 0 := by
    refine Cofan.IsColimit.hom_ext
      (SheafOfModules.isColimitFreeCofan (R := R.over W) I) _ _ fun j => ?_
    simpa using hphi j
  calc (SheafOfModules.overFunctor R W).map P
      = e.inv ≫ (e.hom ≫ (SheafOfModules.overFunctor R W).map P) := by
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = 0 := by rw [hcomp, Limits.comp_zero]

end HodgeAtoms
