module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.lift_restriction
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.lift_restriction
public import HodgeAtoms.Nodes.def.stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Reindex a slice transformation, keeping its components on the
composite tests without transports from reassociation. -/
def reindexSliceToRestriction {B S : Scheme.{0}} (b : B ⟶ S)
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (p : D ⟶ (Over.forget S).op.toPseudofunctor.comp M) :
    (Over.map b).op.toPseudofunctor.comp D ⟶
      (Over.forget B).op.toPseudofunctor.comp M where
  app x := p.app ⟨op ((Over.map b).obj x.as.unop)⟩
  naturality f := p.naturality ((Over.map b).op.map f.as).toLoc
  naturality_naturality {x y f g} e := by
    obtain rfl := LocallyDiscrete.eq_of_hom e
    rw [show e = 𝟙 f from Subsingleton.elim _ _]
    simp
  naturality_id x := by
    let K := (Over.map b).op.toPseudofunctor
    have l : ((Over.forget B).op.toPseudofunctor.comp M).mapId x =
        (K.comp ((Over.forget S).op.toPseudofunctor.comp M)).mapId x :=
      Pseudofunctor.toPseudofunctor_comp_comp_mapId (Over.map b).op (Over.forget S).op M x
    rw [l]
    exact (K.whiskerLeft p).naturality_id x
  naturality_comp f g := by
    let K := (Over.map b).op.toPseudofunctor
    have l : ((Over.forget B).op.toPseudofunctor.comp M).mapComp f g =
        (K.comp ((Over.forget S).op.toPseudofunctor.comp M)).mapComp f g :=
      Pseudofunctor.toPseudofunctor_comp_comp_mapComp (Over.map b).op (Over.forget S).op M f g
    rw [l]
    exact (K.whiskerLeft p).naturality_comp f g

/-- The comparison with the family of marked curves reindexes with
unchanged components on the composed tests. -/
theorem reindexSliceToRestriction_iso {B S : Scheme.{0}} (b : B ⟶ S)
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (n : ℕ)
    (p : D ⟶ (Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n))
    (r : D.comp catULift.{1} ⟶ (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n))
    (m : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies n S ≅ r) :
    ∃ e : liftStrongTrans.{1} (reindexSliceToRestriction b p) ≫
          markedCurveStackLiftToFamilies n B ≅ reindexLiftedRestriction b r,
      ∀ (T : Over B) (x : D.obj ⟨op ((Over.map b).obj T)⟩),
      HEq ((e.hom.as.app ⟨op T⟩).toNatTrans.app x)
        ((m.hom.as.app ⟨op ((Over.map b).obj T)⟩).toNatTrans.app x) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun T => Pseudofunctor.StrongTrans.isoApp m ⟨op ((Over.map b).obj T.as.unop)⟩) ?_,
    ?_⟩
  · intro T V f
    simp only [Pseudofunctor.StrongTrans.isoApp_hom]
    exact m.hom.as.naturality ((Over.map b).op.map f.as).toLoc
  · intro T x
    simp only [Pseudofunctor.StrongTrans.isoMk_hom_as_app, Pseudofunctor.StrongTrans.isoApp_hom]
    <;> rfl

end HodgeAtoms.Stack
