module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_diagram
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.equivariant_rigidity
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_unit_test
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.normalized_loops
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_backward
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_split
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Obj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

/-- No compatibility between the given symmetries is required. The one at
the universal point determines a normalized action. -/
theorem torusFixedStage_of_symmetries
    {S : Scheme.{u}} {T : Grp (Over S)} (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) (U : Over S) (x : X.val.obj ⟨op U⟩)
    (h : ∀ (W : Over S) (π : W ⟶ U) (g : i.presheaf.obj (op W)),
    let y := (X.val.map π.op.toLoc).toFunctor.obj x
    ∃ l : (actionFiberInclusion A W).obj y ⟶ (actionFiberInclusion A W).obj y,
      l.base = eqToHom (actionFiberInclusion_obj_base A W y) ≫
        Stack.singleObjSectionLabel (P := yonedaGrp.obj T) (op W) ((i.overTarget.app (op W)).hom g) ≫
          eqToHom (actionFiberInclusion_obj_base A W y).symm) :
    (HomotopyFixedFiber.evaluateToFiber i.overTarget A U).essImage x := by
  rcases U with ⟨U, ⟨⟩, b⟩
  obtain ⟨H, I, hfin, ⟨e⟩, pts, hn, hc⟩ := torusReparametrization_baseChange_splitSetup i b
  have hcomm := (IsSplitTorusOver.of_iso_splitTorusOver e).isCommMonObj
  obtain ⟨Z, L, hb, ho, hl, -, hnat, hone, hmul⟩ :=
    torusFixedStage_loopModel_diagram X A i b x H hcomm pts hn
  have : ∀ c, IsGroupoid (A.action.obj c) :=
    fun ⟨c⟩ => action_fiber_isGroupoid A X.property.1 c
  have universal : ∃ l : Z.obj (op H.X) ⟶ Z.obj (op H.X), l.base = L H.X (𝟙 _) := by
    rw [hl]
    have transport : ∀ (y : A.action.Grothendieck)
        (hy : y.base = (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op ((Over.map b).obj H.X))),
        y = (actionFiberInclusion A ((Over.map b).obj H.X)).obj
            ((X.val.map (Over.homMk H.X.hom rfl :
              (Over.map b).obj H.X ⟶ Over.mk b).op.toLoc).toFunctor.obj x) →
        ∃ l : y ⟶ y, l.base = eqToHom hy ≫
          Stack.singleObjSectionLabel (P := yonedaGrp.obj T) (op ((Over.map b).obj H.X))
            ((i.overTarget.app _).hom (pts H.X (𝟙 _))) ≫ eqToHom hy.symm := by
      rintro y hy rfl
      exact h ((Over.map b).obj H.X) (Over.homMk H.X.hom rfl) (pts H.X (𝟙 _))
    exact transport _ _ (ho H.X)
  obtain ⟨l, hlift⟩ := universal
  obtain ⟨m, hm1, hmn⟩ := Stack.groth_normalized_loops H Z L hnat hone l hlift
  exact torusFixedStage_loopModel_backward X A i b x H pts hn hc Z ho hb L hl hone m
    (Stack.groth_loops_mul_of_unit_test H Z L hmul m hm1 hmn
      (torusFixedStage_loopModel_unit_test X hDM hSep A i b H pts hn Z hb)) hmn

end HodgeAtoms
