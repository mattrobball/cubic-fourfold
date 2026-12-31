module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.api.genericStabilizerOrder_eq_choose
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- At a geometric point `w` of an integral closed substack `Y` representing the
generic point of `Y`, the automorphism group is finite of cardinality the generic
stabilizer order `e(Y)`: the defining dense open substack of `e(Y)` has open dense
image in `|Y|`, the generic point lies in that image, and `w` is isomorphic to a
geometric point of the open. -/
@[blueprint "generic_point_aut_card_eq"]
theorem genericPoint_aut_card_eq {B : Scheme.{u}}
    {X : StackOver B}
    (Y : IntegralClosedSubstack X)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (w : Y.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of Ω))⟩)
    (hgen : closure {StackPoints.ofObj w (IsLocalRing.closedPoint Ω)} = Set.univ) :
    Finite (Aut w) ∧ Nat.card (Aut w) = genericStabilizerOrder X Y := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Y.W.toStack
  have hspec := Classical.choose_spec (genericStabilizerOrder_existsUnique X Y).exists
  obtain ⟨U, i, f, himm, hcompat, hdense, hcard⟩ := hspec
  have he := genericStabilizerOrder_eq_choose X Y
  haveI : IsIso ((Spec (CommRingCat.of Ω)).fromSpecResidueField
      (IsLocalRing.closedPoint Ω)) :=
    AlgebraicGeometry.Spec.isIso_fromSpecResidueField _
  -- The stack point of `w`, written with the representative over `Spec Ω`.
  have hη : StackPoints.ofObj w (IsLocalRing.closedPoint Ω) =
      (show dmFiniteTypeProperStacks.points Y.W.toStack from
        Quot.mk _ ⟨Spec (CommRingCat.of Ω),
          ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, w⟩) := by
    have h1 := StackPoints.ofObj_eq_quot_mk w (IsLocalRing.closedPoint Ω)
    rw [h1]
    refine Quot.sound ⟨Spec (CommRingCat.of Ω),
      ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩,
      inv ((Spec (CommRingCat.of Ω)).fromSpecResidueField (IsLocalRing.closedPoint Ω)), 𝟙 _,
      ⟨?_⟩⟩
    exact ((Cat.Hom.toNatIso (Y.W.toStack.toSchPseudofunctor.mapComp
        ((Spec (CommRingCat.of Ω)).fromSpecResidueField
          (IsLocalRing.closedPoint Ω)).op.toLoc
        (inv ((Spec (CommRingCat.of Ω)).fromSpecResidueField
          (IsLocalRing.closedPoint Ω))).op.toLoc)).symm.app w) ≪≫
      eqToIso (congrArg (fun u : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω) =>
        ((Y.W.toStack.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj w)
        (IsIso.inv_hom_id ((Spec (CommRingCat.of Ω)).fromSpecResidueField
          (IsLocalRing.closedPoint Ω))))
  have hgenη : closure {(show dmFiniteTypeProperStacks.points Y.W.toStack from
        Quot.mk _ ⟨Spec (CommRingCat.of Ω),
          ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, w⟩)} = Set.univ := by
    rw [← hη]
    exact hgen
  have hopen : IsOpen (Set.range f) :=
    representableOpenImmersion_points_range_isOpen i.left himm.2.2.2.2.2.2 f hcompat
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points Y.W.toStack) := Y.irreducible
  have hne : (Set.range f).Nonempty := by
    haveI := hdense.nonempty
    exact Set.range_nonempty f
  have hηmem : (show dmFiniteTypeProperStacks.points Y.W.toStack from
        Quot.mk _ ⟨Spec (CommRingCat.of Ω),
          ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, w⟩) ∈ Set.range f := by
    by_contra hmem
    have hsub : closure {(show dmFiniteTypeProperStacks.points Y.W.toStack from
          Quot.mk _ ⟨Spec (CommRingCat.of Ω),
            ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, w⟩)} ⊆ (Set.range f)ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hmem) hopen.isClosed_compl
    rw [hgenη] at hsub
    obtain ⟨x, hx⟩ := hne
    exact hsub (Set.mem_univ x) hx
  obtain ⟨x, ⟨ex⟩⟩ := representableOpenImmersion_lift_field_point i.left himm.2.2.2.2.2.2 f
    hcompat Ω w hηmem
  haveI hfin : Finite (Aut ((i.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj x)) :=
    (hcard Ω x).1
  let w' : ↥((Y.W.toStackOver X).toOver.left.toSchPseudofunctor.obj
      ⟨op (Spec (CommRingCat.of Ω))⟩) := w
  let eAut : Aut ((i.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj x) ≃ Aut w' :=
    { toFun := fun e => .of (ex.symm ≪≫ e.asIso ≪≫ ex)
      invFun := fun e => .of (ex ≪≫ e.asIso ≪≫ ex.symm)
      left_inv := fun e => by
        ext
        calc (ex ≪≫ (ex.symm ≪≫ e.asIso ≪≫ ex) ≪≫ ex.symm).hom
            = ex.hom ≫ ((ex.symm ≪≫ e.asIso ≪≫ ex) ≪≫ ex.symm).hom :=
              Iso.trans_hom _ _
          _ = ex.hom ≫ ((ex.symm ≪≫ e.asIso ≪≫ ex).hom ≫ ex.symm.hom) :=
              congrArg (ex.hom ≫ ·) (Iso.trans_hom _ _)
          _ = ex.hom ≫ ((ex.symm ≪≫ e.asIso ≪≫ ex).hom ≫ ex.inv) :=
              congrArg (fun f => ex.hom ≫ ((ex.symm ≪≫ e.asIso ≪≫ ex).hom ≫ f))
                (Iso.symm_hom ex)
          _ = ex.hom ≫ ((ex.symm.hom ≫ (e.asIso ≪≫ ex).hom) ≫ ex.inv) :=
              congrArg (fun f => ex.hom ≫ (f ≫ ex.inv)) (Iso.trans_hom _ _)
          _ = ex.hom ≫ ((ex.inv ≫ (e.asIso ≪≫ ex).hom) ≫ ex.inv) :=
              congrArg (fun f => ex.hom ≫ ((f ≫ (e.asIso ≪≫ ex).hom) ≫ ex.inv))
                (Iso.symm_hom ex)
          _ = ex.hom ≫ ((ex.inv ≫ (e.asIso.hom ≫ ex.hom)) ≫ ex.inv) :=
              congrArg (fun f => ex.hom ≫ ((ex.inv ≫ f) ≫ ex.inv)) (Iso.trans_hom _ _)
          _ = ex.hom ≫ (ex.inv ≫ ((e.asIso.hom ≫ ex.hom) ≫ ex.inv)) :=
              congrArg (ex.hom ≫ ·) (Category.assoc _ _ _)
          _ = ex.hom ≫ (ex.inv ≫ (e.asIso.hom ≫ (ex.hom ≫ ex.inv))) :=
              congrArg (ex.hom ≫ ·) (congrArg (ex.inv ≫ ·) (Category.assoc _ _ _))
          _ = ex.hom ≫ (ex.inv ≫ (e.asIso.hom ≫ 𝟙 _)) :=
              congrArg (fun f => ex.hom ≫ (ex.inv ≫ (e.asIso.hom ≫ f))) (Iso.hom_inv_id ex)
          _ = ex.hom ≫ (ex.inv ≫ e.asIso.hom) :=
              congrArg (fun f => ex.hom ≫ (ex.inv ≫ f)) (Category.comp_id _)
          _ = e.asIso.hom := Iso.hom_inv_id_assoc ex _
      right_inv := fun e => by
        ext
        calc (ex.symm ≪≫ (ex ≪≫ e.asIso ≪≫ ex.symm) ≪≫ ex).hom
            = ex.symm.hom ≫ ((ex ≪≫ e.asIso ≪≫ ex.symm) ≪≫ ex).hom :=
              Iso.trans_hom _ _
          _ = ex.symm.hom ≫ ((ex ≪≫ e.asIso ≪≫ ex.symm).hom ≫ ex.hom) :=
              congrArg (ex.symm.hom ≫ ·) (Iso.trans_hom _ _)
          _ = ex.inv ≫ ((ex ≪≫ e.asIso ≪≫ ex.symm).hom ≫ ex.hom) :=
              congrArg (fun f => f ≫ ((ex ≪≫ e.asIso ≪≫ ex.symm).hom ≫ ex.hom))
                (Iso.symm_hom ex)
          _ = ex.inv ≫ ((ex.hom ≫ (e.asIso ≪≫ ex.symm).hom) ≫ ex.hom) :=
              congrArg (fun f => ex.inv ≫ (f ≫ ex.hom)) (Iso.trans_hom _ _)
          _ = ex.inv ≫ ((ex.hom ≫ (e.asIso.hom ≫ ex.symm.hom)) ≫ ex.hom) :=
              congrArg (fun f => ex.inv ≫ ((ex.hom ≫ f) ≫ ex.hom)) (Iso.trans_hom _ _)
          _ = ex.inv ≫ ((ex.hom ≫ (e.asIso.hom ≫ ex.inv)) ≫ ex.hom) :=
              congrArg (fun f => ex.inv ≫ ((ex.hom ≫ (e.asIso.hom ≫ f)) ≫ ex.hom))
                (Iso.symm_hom ex)
          _ = ex.inv ≫ (ex.hom ≫ ((e.asIso.hom ≫ ex.inv) ≫ ex.hom)) :=
              congrArg (ex.inv ≫ ·) (Category.assoc _ _ _)
          _ = ex.inv ≫ (ex.hom ≫ (e.asIso.hom ≫ (ex.inv ≫ ex.hom))) :=
              congrArg (ex.inv ≫ ·) (congrArg (ex.hom ≫ ·) (Category.assoc _ _ _))
          _ = ex.inv ≫ (ex.hom ≫ (e.asIso.hom ≫ 𝟙 _)) :=
              congrArg (fun f => ex.inv ≫ (ex.hom ≫ (e.asIso.hom ≫ f))) (Iso.inv_hom_id ex)
          _ = ex.inv ≫ (ex.hom ≫ e.asIso.hom) :=
              congrArg (fun f => ex.inv ≫ (ex.hom ≫ f)) (Category.comp_id _)
          _ = e.asIso.hom := Iso.inv_hom_id_assoc ex _ }
  refine ⟨Finite.of_equiv _ eAut, ?_⟩
  rw [he]
  exact (Nat.card_congr eAut).symm.trans (hcard Ω x).2

end HodgeAtoms.Stack
