module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
public import TauCeti.CategoryTheory.Discrete.Basic

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
theorem degreeZero_threePoint_evaluation_isEquivalence
    (Y : SmoothProjectiveComplexVariety) (U : Over (Spec (CommRingCat.of ℂ))) (i : Fin 3) :
    letI := degreeStableMapProperty_isClosed Y 3 0
    ∀ (F : (degreeStableMapProperty Y 3 0).fullsubcategory.obj ⟨op U⟩ ⥤
        ULift.{1} (Discrete (U ⟶ Y.over))),
      (∀ x, (F.obj x).down.as = degreeEvaluationOver Y 3 0 U i x) → F.IsEquivalence := by
  intro F hF
  let := degreeStableMapProperty_isClosed Y 3 0
  let A := (degreeStableMapProperty Y 3 0).fullsubcategory
  let R := U.left
  let I := inclFibre (F := A) R U.hom
  let π : (schemePower Y.over 3).left ⟶ Y.scheme :=
    WidePullback.π (fun _ : Fin 3 => Y.over.hom) i
  let E := ((evaluationProductMorphism Y 3 0).left.app ⟨op R⟩).toFunctor ⋙
    ((schemeStackMap π).app ⟨op R⟩).toFunctor
  have hE (s : R ⟶ Spec (CommRingCat.of ℂ)) (x : A.obj ⟨op (Over.mk s)⟩) :
      (E.obj ((inclFibre (F := A) R s).obj x)).down.as =
      (degreeEvaluationOver Y 3 0 (Over.mk s) i x).left := by
    refine (congrArg (fun f => f ≫ π) (evaluationProductMorphism_onFamily Y 3 0 R s x)).trans ?_
    exact congrArg Over.Hom.left (schemePowerLift_proj Y.over 3
      (fun j => degreeEvaluationOver Y 3 0 (Over.mk s) j x) i)
  obtain ⟨c, hc, -, hfam⟩ := degreeZero_threePoint_constantFamily Y
  let C := (c.left.app ⟨op R⟩).toFunctor
  have : C.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hc R
  have hsec (T : Over (Spec (CommRingCat.of ℂ))) (y : T ⟶ Y.over) :
      ∃ ξ : A.obj ⟨op (Over.mk T.hom)⟩,
        (inclFibre (F := A) T.left T.hom).obj ξ =
          (c.left.app ⟨op T.left⟩).toFunctor.obj ⟨⟨y.left⟩⟩ ∧
        degreeEvaluationOver Y 3 0 T i ξ = y := by
    obtain ⟨ξ, he, e, hb, -, hm⟩ := hfam T y
    refine ⟨ξ, he, Over.OverMorphism.ext ?_⟩
    rw [degreeEvaluationOver_left, hm, ← Category.assoc e.hom, hb, ← Category.assoc,
      ξ.obj.of.obj.curve.marking_comp_toBase]
    exact Category.id_comp _
  have thin {x y : ULift.{1} (Discrete (R ⟶ Y.scheme))} (f g : x ⟶ y) : f = g :=
    Subsingleton.elim _ _
  have hCE : C ⋙ E ≅ 𝟭 _ := by
    refine NatIso.ofComponents (fun y => eqToIso ?_) (fun _ => thin _ _)
    obtain ⟨⟨y⟩⟩ := y
    obtain ⟨ξ, he, hy⟩ := hsec (Over.mk (y ≫ Y.structureMap)) (Over.homMk y rfl)
    apply ULift.ext
    apply Discrete.ext
    exact (congrArg (fun x => (E.obj x).down.as) he.symm).trans
      ((hE _ ξ).trans (congrArg Over.Hom.left hy))
  have : (C ⋙ E).IsEquivalence := Functor.isEquivalence_of_iso hCE.symm
  have : E.IsEquivalence := Functor.isEquivalence_of_comp_left C E
  have : F.Full := by
    constructor
    intro x y f
    have hxy := congrArg (fun z => z.down.as.left) (IsDiscrete.eq_of_hom f)
    rw [hF, hF] at hxy
    have he : (I ⋙ E).obj x = (I ⋙ E).obj y :=
      ULift.ext (Discrete.ext ((hE U.hom x).trans (hxy.trans (hE U.hom y).symm)))
    exact ⟨(I ⋙ E).preimage (eqToHom he), Subsingleton.elim _ _⟩
  have : F.Faithful := by
    constructor
    intro x y f g _
    exact (I ⋙ E).map_injective (thin _ _)
  have : F.EssSurj := by
    constructor
    intro y
    obtain ⟨ξ, -, hy⟩ := hsec U y.down.as
    exact ⟨ξ, ⟨eqToIso (ULift.ext (Discrete.ext ((hF ξ).trans hy)))⟩⟩
  exact Functor.IsEquivalence.mk inferInstance inferInstance inferInstance

end HodgeAtoms
