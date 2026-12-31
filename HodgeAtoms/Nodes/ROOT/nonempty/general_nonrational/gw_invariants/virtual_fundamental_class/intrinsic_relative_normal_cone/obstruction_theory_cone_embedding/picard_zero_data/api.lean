module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.picard_zero_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.picard_zero_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v a b

/-- The unit isomorphisms of an additive comparison intertwine the
restriction maps of the two zero sections. -/
theorem PicardStackDiagram.Hom.preservesZeroData
    {C : Type u} [Category.{v} C] {P Q : PicardStackDiagram.{u, v, a, b} Cᵒᵖ}
    {R : P.Transition} {S : Q.Transition} (F : P.Hom Q R S) :
    let A := PicardZeroData.ofDiagram P R
    let B := PicardZeroData.ofDiagram Q S
    ∃ i : ∀ X, B.obj X ≅ (F.toStrongTrans.app X).toFunctor.obj (A.obj X),
      ∀ {X Y} (f : X ⟶ Y),
        ((i Y).hom ≫ (F.toStrongTrans.app Y).toFunctor.map (A.res f).hom) ≫
          (F.toStrongTrans.naturality f).hom.toNatTrans.app (A.obj X) =
        (B.res f).hom ≫ (Q.diagram.map f).toFunctor.map (i X).hom := by
  let unit (X : LocallyDiscrete Cᵒᵖ) :
      (Q.monoidal X).tensorUnit ≅
        (F.toStrongTrans.app X).toFunctor.obj (P.monoidal X).tensorUnit := by
    letI := P.monoidal X
    letI := Q.monoidal X
    letI := P.symmetric X
    letI := Q.symmetric X
    letI := F.braided X
    exact Functor.Monoidal.εIso (F.toStrongTrans.app X).toFunctor
  refine ⟨unit, ?_⟩
  intro X Y f
  exact (F.naturalityMonoidal f).unit

section

universe w
variable {C : Type u} [Category.{v} C]

/-- A diagram's zero uses its fibre units and the unit maps of restriction. -/
theorem PicardZeroData.ofDiagram_def (D : PicardStackDiagram.{u, v, a, b} Cᵒᵖ)
    (T : D.Transition) :
    PicardZeroData.ofDiagram D T = {
      obj X := (D.monoidal X).tensorUnit
      res f := @Functor.Monoidal.εIso _ _ (D.monoidal _) _ _ (D.monoidal _)
        (D.diagram.map f).toFunctor (T f)
    } := by rfl

/-- Extract or construct the restriction-compatible isomorphisms of units. -/
theorem matchesPicardZero_iff {J : GrothendieckTopology C} {O : Sheaf J CommRingCat.{w}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{b, a}}
    (L : StructureSheafLinearPicardStack J O P) (Z : PicardZeroData P) :
    MatchesPicardZero L Z ↔
      ∃ i : ∀ X : LocallyDiscrete Cᵒᵖ,
          (L.monoidal X.as.unop).tensorUnit ≅ Z.obj X,
        ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
          (@Functor.Monoidal.εIso _ _ (L.monoidal X.as.unop) _ _ (L.monoidal Y.as.unop)
            (P.map f).toFunctor (L.restrictionMonoidal f)).hom ≫
              (P.map f).toFunctor.map (i X).hom = (i Y).hom ≫ (Z.res f).hom := by
  rfl

end

end HodgeAtoms.Stack
