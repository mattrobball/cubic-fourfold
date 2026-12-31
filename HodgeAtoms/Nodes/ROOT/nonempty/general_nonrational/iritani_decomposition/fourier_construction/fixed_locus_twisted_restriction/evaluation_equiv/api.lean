module

public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.degree_zero_three_point_equiv.api
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- The actual marking in the fixed-component integral presents the target
on every scheme test in degree zero with three marks. -/
theorem bigJFixed_evaluation_equiv (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (i : Fin 3) (U : Scheme.{0}) :
    ((stableMapMarkedEvaluationOver Y T hT 3 0 ρ i).left.app ⟨op U⟩).toFunctor.IsEquivalence := by
  let _ := degreeStableMapProperty_isClosed Y 3 0
  let X := (stableMapEquivariantChowStack Y T hT 3 0 ρ).stack
  let e : X.val ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over) :=
    stableMapSliceMarkedEvaluation Y 3 0 i
  let E (g : U ⟶ S) : X.val.obj ⟨op (Over.mk g)⟩ ⥤ ULift.{1} (Discrete (Over.mk g ⟶ Y.over)) :=
    (e.app ⟨op (Over.mk g)⟩).toFunctor
  have eqv (g : U ⟶ S) : (E g).IsEquivalence :=
    degreeZero_threePoint_evaluation_isEquivalence Y (Over.mk g) i _ (stableMapSliceMarkedEvaluation_obj Y 3 0 i _)
  let F : (totalProj X.val).Fiber U ⥤ ULift.{1} (Discrete (U ⟶ Y.scheme)) :=
    ((stableMapMarkedEvaluationOver Y T hT 3 0 ρ i).left.app ⟨op U⟩).toFunctor
  change F.IsEquivalence
  let I := fun g : U ⟶ S => inclFibre (F := X.val) U g
  have he (g : U ⟶ S) (x) : F.obj ((I g).obj x) =
      ULift.up (Discrete.mk ((E g).obj x).down.as.left) :=
    eq_of_heq ((sliceStackMapToScheme (X := X) e).property (Over.mk g) x)
  have aux (a b) (f : F.obj a ⟶ F.obj b) : Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b) := by
    obtain ⟨g,x,rfl⟩ := exists_inclFibre_obj_eq (F := X.val) a
    obtain ⟨h,y,rfl⟩ := exists_inclFibre_obj_eq (F := X.val) b
    have hxy := IsDiscrete.eq_of_hom f
    rw [he,he] at hxy
    have hl := congrArg (fun z => z.down.as) hxy
    change ((E g).obj x).down.as.left = ((E h).obj y).down.as.left at hl
    have gh : g = h := (Over.w ((E g).obj x).down.as).symm.trans
      ((congrArg (· ≫ Y.over.hom) hl).trans (Over.w ((E h).obj y).down.as))
    subst h
    have : (E g).IsEquivalence := eqv g
    have ee : (E g).obj x = (E g).obj y := ULift.ext (Discrete.ext (Over.OverMorphism.ext hl))
    refine ⟨⟨(I g).map ((E g).preimage (eqToHom ee))⟩, ⟨fun p q => ?_⟩⟩
    obtain ⟨p,rfl⟩ := (I g).map_surjective p
    obtain ⟨q,rfl⟩ := (I g).map_surjective q
    exact congrArg (I g).map ((E g).map_injective (Subsingleton.elim _ _))
  have : F.Full := ⟨fun {a b} f => ⟨(aux a b f).1.some,Subsingleton.elim _ _⟩⟩
  have : F.Faithful := ⟨fun {a b} p q _ => (aux a b (F.map p)).2.elim p q⟩
  have : F.EssSurj := by
    constructor
    rintro ⟨⟨y⟩⟩
    let g := y ≫ Y.over.hom
    let z : ULift.{1} (Discrete (Over.mk g ⟶ Y.over)) := ⟨⟨Over.homMk y rfl⟩⟩
    have : (E g).IsEquivalence := eqv g
    let x := (E g).objPreimage z
    let hx : (E g).obj x ≅ z := (E g).objObjPreimageIso z
    refine ⟨(I g).obj x,⟨eqToIso ?_⟩⟩
    rw [he, IsDiscrete.eq_of_hom hx.hom]
    rfl
  exact Functor.IsEquivalence.mk inferInstance inferInstance inferInstance

end HodgeAtoms
