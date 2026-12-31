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
@[blueprint "scalar_zero_section_comp_law"]
theorem scalarZeroCompLaw (T : C) :
    ∀ {x y z} (k : x ⟶ y) (l : y ⟶ z),
      scalarZeroMap L T (k ≫ l) = scalarZeroMap L T k ≫ scalarZeroMap L T l := by
  intro x y z k l
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ} (f : c ⟶ d),
    (P.map f).toFunctor.Monoidal)
  letI := (L.restrictionCompMonoidal : ∀ {c d e : X.CoGrothendieck} (f : d ⟶ c) (g : e ⟶ d),
    NatTrans.IsMonoidal
      (show (P.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
          (P.map f.op.toLoc).toFunctor ⋙ (P.map g.op.toLoc).toFunctor
        from (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans))
  have hf : ∀ {x y : X.obj ⟨op T⟩} (a : x ⟶ y),
      (scalarZeroMap L T a).fiber =
        Functor.LaxMonoidal.ε (P.map ((ι X T).map a).op.toLoc).toFunctor := fun a => rfl
  have hb : ∀ {x y : X.obj ⟨op T⟩} (a : x ⟶ y), (scalarZeroMap L T a).base = a := fun a => rfl
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · rw [hb, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hb, hb]
  · have hcomp : (scalarZeroMap L T k ≫ scalarZeroMap L T l).fiber =
        (scalarZeroMap L T k).fiber ≫
        (((ι X T).op.toPseudofunctor.comp P).map k.op.toLoc).toFunctor.map
          (scalarZeroMap L T l).fiber ≫
        (((ι X T).op.toPseudofunctor.comp P).mapComp l.op.toLoc k.op.toLoc).inv.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) := rfl
    rw [hf, hcomp, hf, hf]
    simp only [eqToHom_refl, Category.comp_id]
    have hι : ((ι X T).map (k ≫ l)).op.toLoc =
        ((ι X T).map l).op.toLoc ≫ ((ι X T).map k).op.toLoc := by simp
    have key : Functor.LaxMonoidal.ε
        (P.map (((ι X T).map l).op.toLoc ≫ ((ι X T).map k).op.toLoc)).toFunctor =
        Functor.LaxMonoidal.ε (P.map ((ι X T).map k).op.toLoc).toFunctor ≫
        (P.map ((ι X T).map k).op.toLoc).toFunctor.map
          (Functor.LaxMonoidal.ε (P.map ((ι X T).map l).op.toLoc).toFunctor) ≫
        (P.mapComp ((ι X T).map l).op.toLoc ((ι X T).map k).op.toLoc).inv.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) := by
      have hunit : Functor.LaxMonoidal.ε
            (P.map (((ι X T).map l).op.toLoc ≫ ((ι X T).map k).op.toLoc)).toFunctor ≫
            (P.mapComp ((ι X T).map l).op.toLoc ((ι X T).map k).op.toLoc).hom.toNatTrans.app
              (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) =
          Functor.LaxMonoidal.ε
            ((P.map ((ι X T).map l).op.toLoc).toFunctor ⋙
              (P.map ((ι X T).map k).op.toLoc).toFunctor) :=
        NatTrans.IsMonoidal.unit
      rw [Functor.LaxMonoidal.comp_ε] at hunit
      simp only [← Category.assoc]
      rw [← hunit, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
    have hbridge : (((ι X T).op.toPseudofunctor.comp P).mapComp l.op.toLoc k.op.toLoc).inv.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) =
        (P.mapComp ((ι X T).map l).op.toLoc ((ι X T).map k).op.toLoc).inv.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) ≫
        eqToHom (show (P.map (((ι X T).map l).op.toLoc ≫ ((ι X T).map k).op.toLoc)).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) =
          (((ι X T).op.toPseudofunctor.comp P).map (l.op.toLoc ≫ k.op.toLoc)).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))
          from congrArg (fun m => (P.map m).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))) hι.symm) := by
      simp [Pseudofunctor.comp_mapComp, Functor.toPseudofunctor_mapComp,
        PrelaxFunctor.map₂_eqToHom, Quiver.Hom.toLoc,
        Functor.op_map]
      rfl
    rw [hbridge]
    show Functor.LaxMonoidal.ε (P.map ((ι X T).map (k ≫ l)).op.toLoc).toFunctor =
      Functor.LaxMonoidal.ε (P.map ((ι X T).map k).op.toLoc).toFunctor ≫
      (P.map ((ι X T).map k).op.toLoc).toFunctor.map
        (Functor.LaxMonoidal.ε (P.map ((ι X T).map l).op.toLoc).toFunctor) ≫
      (P.mapComp ((ι X T).map l).op.toLoc ((ι X T).map k).op.toLoc).inv.toNatTrans.app
        (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) ≫
      eqToHom (show (P.map (((ι X T).map l).op.toLoc ≫ ((ι X T).map k).op.toLoc)).toFunctor.obj
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) =
        (((ι X T).op.toPseudofunctor.comp P).map (l.op.toLoc ≫ k.op.toLoc)).toFunctor.obj
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))
        from congrArg (fun m => (P.map m).toFunctor.obj
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))) hι.symm)
    rw [← Category.assoc
        ((P.map ((ι X T).map k).op.toLoc).toFunctor.map
          (Functor.LaxMonoidal.ε (P.map ((ι X T).map l).op.toLoc).toFunctor))
        ((P.mapComp ((ι X T).map l).op.toLoc ((ι X T).map k).op.toLoc).inv.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)))
        (eqToHom (show (P.map (((ι X T).map l).op.toLoc ≫ ((ι X T).map k).op.toLoc)).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) =
          (((ι X T).op.toPseudofunctor.comp P).map (l.op.toLoc ≫ k.op.toLoc)).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))
          from congrArg (fun m => (P.map m).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))) hι.symm)),
      ← Category.assoc
        (Functor.LaxMonoidal.ε (P.map ((ι X T).map k).op.toLoc).toFunctor)
        (((P.map ((ι X T).map k).op.toLoc).toFunctor.map
            (Functor.LaxMonoidal.ε (P.map ((ι X T).map l).op.toLoc).toFunctor)) ≫
          ((P.mapComp ((ι X T).map l).op.toLoc ((ι X T).map k).op.toLoc).inv.toNatTrans.app
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))))
        (eqToHom (show (P.map (((ι X T).map l).op.toLoc ≫ ((ι X T).map k).op.toLoc)).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) =
          (((ι X T).op.toPseudofunctor.comp P).map (l.op.toLoc ≫ k.op.toLoc)).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))
          from congrArg (fun m => (P.map m).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))) hι.symm)),
      ← key]
    have hε : ∀ {a b : (⟨op ((ι X T).obj z)⟩ : LocallyDiscrete X.CoGrothendieckᵒᵖ) ⟶
        ⟨op ((ι X T).obj x)⟩} (h : a = b),
        Functor.LaxMonoidal.ε (P.map a).toFunctor =
          Functor.LaxMonoidal.ε (P.map b).toFunctor ≫
          eqToHom (congrArg (fun m => (P.map m).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))) h.symm) := by
      intro a b h
      cases h
      simp
    rw [show eqToHom (show (P.map (((ι X T).map l).op.toLoc ≫ ((ι X T).map k).op.toLoc)).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩)) =
          (((ι X T).op.toPseudofunctor.comp P).map (l.op.toLoc ≫ k.op.toLoc)).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))
          from congrArg (fun m => (P.map m).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))) hι.symm) =
        eqToHom (congrArg (fun m => (P.map m).toFunctor.obj
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj z)⟩))) hι.symm) from rfl,
      hε hι]

end HodgeAtoms.Stack
