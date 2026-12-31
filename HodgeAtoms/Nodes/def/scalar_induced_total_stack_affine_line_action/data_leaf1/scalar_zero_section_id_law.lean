module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_data

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {O : Sheaf J CommRingCat.{w}}
  (L : StructureSheafLinearPicardStack J O P)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_zero_section_id_law"]
theorem scalarZeroIdLaw (T : C) :
    ∀ x, scalarZeroMap L T (𝟙 x) = 𝟙 (scalarZeroObj L T x) := by
  intro x
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ}
    (f : c ⟶ d), (P.map f).toFunctor.Monoidal)
  have hε : ∀ (φ : LocallyDiscrete.mk (op ((ι X T).obj x)) ⟶
        LocallyDiscrete.mk (op ((ι X T).obj x))) (hφ : φ = 𝟙 _),
      Functor.LaxMonoidal.ε ((P.map φ).toFunctor) =
        (P.mapId ⟨op ((ι X T).obj x)⟩).inv.toNatTrans.app
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)) ≫
          eqToHom (congrArg (fun f => (P.map f).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩))) hφ.symm) := by
    intro φ hφ
    subst hφ
    letI := L.restrictionIdMonoidal ((ι X T).obj x)
    change Functor.LaxMonoidal.ε ((P.map (𝟙 _)).toFunctor) =
      (P.mapId ⟨op ((ι X T).obj x)⟩).inv.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)) ≫ 𝟙 _
    rw [Category.comp_id]
    apply (cancel_mono ((P.mapId ⟨op ((ι X T).obj x)⟩).hom.toNatTrans.app
      (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)))).mp
    have hunit : Functor.LaxMonoidal.ε ((P.map (𝟙 _)).toFunctor) ≫
        (P.mapId ⟨op ((ι X T).obj x)⟩).hom.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)) =
        Functor.LaxMonoidal.ε (𝟭 (P.obj ⟨op ((ι X T).obj x)⟩)) :=
      NatTrans.IsMonoidal.unit
    rw [hunit, Functor.LaxMonoidal.id_ε]
    have hinv : (P.mapId ⟨op ((ι X T).obj x)⟩).inv.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)) ≫
        (P.mapId ⟨op ((ι X T).obj x)⟩).hom.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)) = 𝟙 _ := by
      simp
    exact hinv.symm
  have hbase : (scalarZeroMap L T (𝟙 x)).base =
      ((𝟙 (scalarZeroObj L T x) : scalarZeroObj L T x ⟶ scalarZeroObj L T x)).base := rfl
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
  change Functor.LaxMonoidal.ε ((P.map ((ι X T).map (𝟙 x)).op.toLoc).toFunctor) =
    ((𝟙 (scalarZeroObj L T x) : scalarZeroObj L T x ⟶ scalarZeroObj L T x)).fiber ≫ eqToHom _
  have hφ : ((ι X T).map (𝟙 x)).op.toLoc =
      𝟙 (LocallyDiscrete.mk (op ((ι X T).obj x))) := by
    rw [CategoryTheory.Functor.map_id]
    simp
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
  simp [Pseudofunctor.comp_mapId, PrelaxFunctor.map₂_eqToHom]
  change Functor.LaxMonoidal.ε ((P.map ((ι X T).map (𝟙 x)).op.toLoc).toFunctor) =
    (P.mapId ⟨op ((ι X T).obj x)⟩).inv.toNatTrans.app
        (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)) ≫ eqToHom _
  exact hε _ hφ

end HodgeAtoms.Stack
