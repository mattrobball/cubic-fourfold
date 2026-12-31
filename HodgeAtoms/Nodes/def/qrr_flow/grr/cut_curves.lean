module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open

/-! # The curves of a cut and their maps to the target -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
/-- The map to the target of the stable map at the object `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (Pseudofunctor.CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y)
      ((stableMapFamily Y n β).obj z).base.hom

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
  {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver (Spec (.of ℂ))}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- The gluing maps of the curves over a cut restrict the map to the target of the glued stable map to the
maps of the two pieces. -/
theorem qrrFlowGRRCutCurves (G : OneNodeCutGluing Y i₁ i₂ e x y g) :
    let X := CoGrothendieck.map x.left
    let X' := CoGrothendieck.map y.left
    let Z := CoGrothendieck.map g.left
    ∃ (L : X ⋙ stableMapCurve Y n₁ β₁ ⟶ Z ⋙ stableMapCurve Y k β)
      (R : X' ⋙ stableMapCurve Y n₂ β₂ ⟶ Z ⋙ stableMapCurve Y k β),
      ((∀ z, L.app z ≫ stableMapCurveBase (Z.obj z) = stableMapCurveBase (X.obj z)) ∧
        ∀ z, R.app z ≫ stableMapCurveBase (Z.obj z) = stableMapCurveBase (X'.obj z)) ∧
      ((∀ z, IsClosedImmersion (L.app z)) ∧ ∀ z, IsClosedImmersion (R.app z)) ∧
      (∀ z, IsPushout (stableMapCurveMark i₁ (X.obj z)).1 (stableMapCurveMark i₂ (X'.obj z)).1
        (L.app z) (R.app z)) ∧
      (∀ z, L.app z ≫ target(Y,k,β,(Z.obj z)) = target(Y,n₁,β₁,(X.obj z))) ∧
      ∀ z, R.app z ≫ target(Y,k,β,(Z.obj z)) = target(Y,n₂,β₂,(X'.obj z)) := by
  intro X X' Z
  obtain ⟨L, R, ⟨eL, eR⟩, o, c, po, -, -⟩ := exists_glued_curve_maps_app X X' Z
    (stableMapFamily Y n₁ β₁) (stableMapFamily Y n₂ β₂) (stableMapFamily Y k β) G.glue G.baseLeft
    G.baseRight G.left_comm G.right_comm (fun z => z.base) (fun z => stableMapFamily_base (X.obj z))
    (fun z => stableMapFamily_base (X'.obj z)) (fun z => stableMapFamily_base (Z.obj z))
  refine ⟨L, R, o, c, po, fun z => ?_, fun z => ?_⟩
  · exact (congrArg (· ≫ target(Y,k,β,(Z.obj z))) (eL z)).trans (G.glue z).left_map
  · exact (congrArg (· ≫ target(Y,k,β,(Z.obj z))) (eR z)).trans (G.glue z).right_map

/-- A mark of the stable maps that `x` attaches to the objects of `Q`, as a map of families from the test
schemes to the curves. -/
theorem qrrFlowGRRCutMark (x : StackOver.Hom Q M(Y,n₁,β₁)) (i : Fin n₁) :
    ∃ m : CoGrothendieck.forget Q.X.toSchPseudofunctor ⟶
        CoGrothendieck.map x.left ⋙ stableMapCurve Y n₁ β₁,
      (∀ z, m.app z = (stableMapCurveMark i ((CoGrothendieck.map x.left).obj z)).1) ∧
      ∀ z, IsClosedImmersion (m.app z) := by
  refine ⟨{ app := fun z => (stableMapCurveMark i ((CoGrothendieck.map x.left).obj z)).1
            naturality := fun z w f =>
              (stableMapCurveMark_natural i ((CoGrothendieck.map x.left).map f)).symm },
    fun _ => rfl, fun z => ?_⟩
  change IsClosedImmersion (eqToHom _ ≫ PointedPrestableFamily.marking _ i)
  have := PointedPrestableFamily.isClosedImmersion_marking
    ((stableMapFamily Y n₁ β₁).obj ((CoGrothendieck.map x.left).obj z)).fiber.of.obj.curve i
  infer_instance

end HodgeAtoms
