module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_scale_point_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_scalar_section_scale_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_public.stackScaling
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Sites.Abelian

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CartesianMonoidalCategory MonoidalCategory CategoricalPullback
open scoped CommRingObj MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

attribute [local instance] CategoryTheory.uliftCategory

open RepresentedCone

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" =>
  (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩

local notation "scalarAction(" q ", " p ", " a ", " T ", " s ")" =>
  scalarSectionOnTest q p T s ⋙ ((a).app ⟨op T⟩).toFunctor

/-- Scaling on the represented cone has the three scalar law comparisons on every test. -/
@[blueprint "cone_represented_scalar_isos"]
theorem representedScalarIsos {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
    (vertex : Over.mk (𝟙 U) ⟶ C)
    (scaling : ModObj ((AffineSpace PUnit.{u + 1} U).asOver U) C)
    (scalingZero :
      lift (0 : C ⟶ (AffineSpace PUnit.{u + 1} U).asOver U) (𝟙 C) ≫ scaling.smul =
        Over.homMk C.hom (Category.comp_id _) ≫ vertex) :
    let q := HodgeAtoms.schemeStackMap C.hom
    let p := HodgeAtoms.schemeStackMap sU
    let a := stackScaling sU C scaling.smul
    let e := HodgeAtoms.schemeStackMap vertex.left
    Nonempty (
      (∀ T : Scheme.{u}, 𝟭 (fibre(C.left, T)) ≅ scalarAction(q, p, a, T, 1)) ×
      (∀ T : Scheme.{u}, scalarAction(q, p, a, T, 0) ≅
        (q.app ⟨op T⟩).toFunctor ⋙ (e.app ⟨op T⟩).toFunctor) ×
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)), scalarAction(q, p, a, T, s * t) ≅
        scalarAction(q, p, a, T, t) ⋙ scalarAction(q, p, a, T, s))) := by
  let act (T : Scheme.{u}) (s : Γ(T, ⊤)) :=
    scalarSectionOnTest (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU) T s ⋙
      ((stackScaling sU C scaling.smul).app ⟨op T⟩).toFunctor
  have scalarOnPoints (T : Scheme.{u}) (s : Γ(T, ⊤))
      (z : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩) :
      ((act T s).obj z).down.as = scalePoint C scaling.smul T s z.down.as :=
    scalarSectionScalePoint sU C scaling.smul s z
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro T
    refine schemePointNatIso (W := C.left) (T := T) (fun z => ?_)
    exact ((scalarOnPoints T 1 z).trans (scalePointLaws C vertex scaling scalingZero z.down.as).1).symm
  · intro T
    refine schemePointNatIso (W := C.left) (T := T) (fun z => ?_)
    exact (scalarOnPoints T 0 z).trans (scalePointLaws C vertex scaling scalingZero z.down.as).2.1
  · intro T s t
    refine schemePointNatIso (W := C.left) (T := T) (fun z => ?_)
    calc
      _ = scalePoint C scaling.smul T (s * t) z.down.as := scalarOnPoints T (s * t) z
      _ = scalePoint C scaling.smul T s (scalePoint C scaling.smul T t z.down.as) :=
        (scalePointLaws C vertex scaling scalingZero z.down.as).2.2 s t
      _ = scalePoint C scaling.smul T s ((act T t).obj z).down.as :=
        congrArg (scalePoint C scaling.smul T s) (scalarOnPoints T t z).symm
      _ = _ := (scalarOnPoints T s ((act T t).obj z)).symm

end HodgeAtoms.Cones
