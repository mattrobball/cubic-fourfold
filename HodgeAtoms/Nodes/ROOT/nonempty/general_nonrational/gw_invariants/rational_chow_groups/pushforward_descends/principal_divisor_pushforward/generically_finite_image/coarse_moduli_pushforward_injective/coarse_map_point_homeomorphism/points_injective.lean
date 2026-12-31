module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.def.stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "coarse_map_point_homeomorphism_points_injective"]
theorem coarseMap_pointsBijective_injective {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Z hZ.1 hZ.2.1 hZ.2.2 M.left π.left) :
    Function.Injective (Classical.choose (stackPoints_map_continuous π.left)) := by
  classical
  let f := Classical.choose (stackPoints_map_continuous π.left)
  have hf := (Classical.choose_spec (stackPoints_map_continuous π.left)).2
  intro p₁ p₂ hp
  refine StackPoints.ind (fun a => ?_) p₁ hp
  refine StackPoints.ind (fun b => ?_) p₂
  intro hab
  let ma : StackFieldPoint (StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor :=
    ⟨a.S, a.isSpecOfField, (π.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
  let mb : StackFieldPoint (StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor :=
    ⟨b.S, b.isSpecOfField, (π.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩
  have hmk_eq : (StackPoints.mk ma : StackPoints (StackOver.ofAlgSpace M).toOver.left) =
      StackPoints.mk mb := by
    have ha := hf a
    have hb := hf b
    rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at hab
    exact (StackPoints.mk_eq_quot_mk ma).trans
      ((ha.symm.trans (hab.trans hb)).trans (StackPoints.mk_eq_quot_mk mb).symm)
  have heqv : Relation.EqvGen StackPoints.Rel ma mb := StackPoints.mk_eq_mk.mp hmk_eq
  have hrel_of_eqv : ∀ {x y : StackFieldPoint (StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel x y → StackPoints.Rel x y := by
    intro x y h
    induction h with
    | rel x y h => exact h
    | refl x =>
      exact StackPoints.rel_iff.mpr ⟨x.S, x.isSpecOfField, 𝟙 x.S, 𝟙 x.S, ⟨Iso.refl _⟩⟩
    | symm x y _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
      exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans x y z _ _ ih1 ih2 =>
      exact StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp ih1) (StackPoints.rel_iff.mp ih2))
  have hrel : StackPoints.Rel ma mb := hrel_of_eqv heqv
  obtain ⟨L, hL, i, j, ⟨eM⟩⟩ := StackPoints.rel_iff.mp hrel
  obtain ⟨kL, hkL, ⟨eL⟩⟩ := (IsSpecOfField.iff L).mp hL
  let k := (kL : Type u)
  let _ : Field k := hkL.toField
  let Ω := AlgebraicClosure k
  let _ : Field Ω := inferInstance
  let _ : IsAlgClosed Ω := AlgebraicClosure.isAlgClosed k
  let SΩ := Spec (CommRingCat.of Ω)
  have hSΩ : IsSpecOfField SΩ := IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω)
  let u : SΩ ⟶ L := Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ eL.inv
  let i' : SΩ ⟶ a.S := u ≫ i
  let j' : SΩ ⟶ b.S := u ≫ j
  let x₁ := (Z.X.toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj a.x
  let x₂ := (Z.X.toSchPseudofunctor.map j'.op.toLoc).toFunctor.obj b.x
  have hM_eq : M.left.obj.map i.op (pt M.left.obj ma.x) = M.left.obj.map j.op (pt M.left.obj mb.x) :=
    (pt_map M.left.obj i ma.x).symm.trans ((hom_eq M.left.obj eM.hom).trans (pt_map M.left.obj j mb.x))
  have hpt₁ : pt M.left.obj ((π.left.app ⟨op SΩ⟩).toFunctor.obj x₁) =
      M.left.obj.map u.op (M.left.obj.map i.op (pt M.left.obj ma.x)) := by
    have hnat : pt M.left.obj ((π.left.app ⟨op SΩ⟩).toFunctor.obj x₁) =
        pt M.left.obj (((StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj ma.x) :=
      hom_eq M.left.obj ((Cat.Hom.toNatIso (π.left.naturality i'.op.toLoc)).hom.app a.x)
    have h1 : pt M.left.obj ((π.left.app ⟨op SΩ⟩).toFunctor.obj x₁) =
        M.left.obj.map i'.op (pt M.left.obj ma.x) :=
      hnat.trans (pt_map M.left.obj i' ma.x)
    rw [h1]
    change M.left.obj.map (i.op ≫ u.op) (pt M.left.obj ma.x) = _
    rw [M.left.obj.map_comp]
    rfl
  have hpt₂ : pt M.left.obj ((π.left.app ⟨op SΩ⟩).toFunctor.obj x₂) =
      M.left.obj.map u.op (M.left.obj.map j.op (pt M.left.obj mb.x)) := by
    have hnat : pt M.left.obj ((π.left.app ⟨op SΩ⟩).toFunctor.obj x₂) =
        pt M.left.obj (((StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor.map j'.op.toLoc).toFunctor.obj mb.x) :=
      hom_eq M.left.obj ((Cat.Hom.toNatIso (π.left.naturality j'.op.toLoc)).hom.app b.x)
    have h2 : pt M.left.obj ((π.left.app ⟨op SΩ⟩).toFunctor.obj x₂) =
        M.left.obj.map j'.op (pt M.left.obj mb.x) :=
      hnat.trans (pt_map M.left.obj j' mb.x)
    rw [h2]
    change M.left.obj.map (j.op ≫ u.op) (pt M.left.obj mb.x) = _
    rw [M.left.obj.map_comp]
    rfl
  obtain ⟨eZ⟩ := hCoarse.2.nonempty_iso_obj Ω (hpt₁.trans ((congrArg _ hM_eq).trans hpt₂.symm))
  exact StackPoints.mk_eq_of_pullback_iso a.isSpecOfField b.isSpecOfField hSΩ i' j' eZ

end HodgeAtoms.Stack
