module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.single_curve_section_algebra_proj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.section_algebra_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_polarization_relatively_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_descent_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_descent_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_pullback_component_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

/-- Descent data for stable maps are effective, and the descended marked curve is the relative
Proj of its polarized section algebra. -/
@[blueprint "stable_map_descent_via_relative_proj"]
theorem stableMapDescentViaRelativeProj (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n : ℕ) (d : ℤ) :
    let sectionAlgebra {C S : Scheme.{0}} (π : C ⟶ S) (L : C.Modules)
        (A : GradedQuasicoherentAlgebra S) : Prop :=
      ∃ e : ∀ m, A.obj.X m ≅ (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L m),
        A.obj.toMon.one ≫ (e 0).hom = Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ∧
        ∀ i j, A.obj.toMon.mul i j ≫ (e (i+j)).hom =
          ((e i).hom ⊗ₘ (e j).hom) ≫ Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
          (Scheme.Modules.pushforward π).map ((TauCeti.tensorPowAddIso L i j).hom ≫
            eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm j i)))
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let F := stableMapSlicePseudofunctor Y.over.hom n
    let J := Scheme.fppfTopology.over (Spec (.of ℂ))
    ∀ (S : Over (Spec (.of ℂ))) (R : Sieve S) (_ : R ∈ J S),
      let arrows := fun (i : R.arrows.category) => i.obj.hom
      ∀ D : F.DescentData arrows, ∃ ξ : F.obj ⟨op S⟩,
        Nonempty ((F.toDescentData arrows |>.obj ξ) ≅ D) ∧
        let v := ξ.obj.of.obj
        let f := v.map ≫ pullback.fst Y.over.hom S.hom
        let L := stableMapPolarization v.curve f H
        ∃ A : GradedQuasicoherentAlgebra S.left,
          sectionAlgebra v.curve.toBase L.obj A ∧
          Nonempty (Over.mk v.curve.toBase ≅ Over.mk A.obj.relativeProjToBase) ∧
          ∀ i, let g := (arrows i).left
               let z := (D.obj i).obj.of.obj
               let f' := z.map ≫ pullback.fst Y.over.hom (i.obj.left).hom
               let L' := stableMapPolarization z.curve f' H
               sectionAlgebra z.curve.toBase L'.obj ((GradedQuasicoherentAlgebra.pullback g).obj A) ∧
               ∃ c : z.curve.total ⟶ v.curve.total,
                 IsPullback c z.curve.toBase v.curve.toBase g ∧
                 (∀ k, z.curve.marking k ≫ c = g ≫ v.curve.marking k) ∧
                 c ≫ f = f' ∧ Nonempty ((InvertibleSheaf.pullback c).obj L ≅ L') := by
  refine fun S R hR D => ?_
  have hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      @HodgeAtoms.IsVeryAmple K _ (pullback Y.over.hom s) ⟨pullback.snd Y.over.hom s⟩
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) := by
    intro K _ _ s
    letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
    have hji : IsClosedImmersion j.left := inferInstance
    haveI : Nonempty (pullback Y.over.hom s : Scheme) := by
      haveI := Stacks.AlgebraicGeometry.IsIntegral.pullback_of_isAlgClosed ℂ Y.over.hom s
      infer_instance
    refine @closedImmersion_proj_baseChange_isVeryAmple ℂ K _ _ s N _ _ _ _ _ j.left
      hji ?_ (pullback.fst Y.over.hom s) ?_
      ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
        ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) ?_
    · rw [← standardProjectiveO1_hom_eq_projToSpec]
      exact j.w
    · exact ⟨⟨pullback.condition (f := Y.over.hom) (g := s)⟩, ⟨pullbackIsPullback _ _⟩⟩
    · exact ⟨(Scheme.Modules.pullbackComp (pullback.fst Y.over.hom s) j.left).app _⟩
  obtain ⟨C, π, A₀, hsq₀, hA₀⟩ := stableMapDescentCurve Y.over.hom n
    ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hH R hR D
  obtain ⟨ξ, ⟨hiso⟩, hφ⟩ := stableMapDescentGlue Y.over.hom n R hR D π A₀ hsq₀ hA₀
  have hgenus : GenusZero ξ.obj.of.obj.curve.toBase := ξ.obj.of.property
  have hstable : ξ.obj.of.obj.IsStableMap := ξ.property
  haveI : Stacks.Ample.IsInvertibleModule ξ.obj.of.obj.curve.total
      (stableMapPolarization ξ.obj.of.obj.curve
        (ξ.obj.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
        ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)).obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  obtain ⟨hample, hvan⟩ := stableMapPolarizationRelativelyAmple Y.over.hom S.hom
    ξ.obj.of.obj ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)
    hH hgenus hstable
  haveI : IsProper ξ.obj.of.obj.curve.toBase := inferInstance
  haveI : Flat ξ.obj.of.obj.curve.toBase := inferInstance
  haveI : LocallyOfFinitePresentation ξ.obj.of.obj.curve.toBase := inferInstance
  obtain ⟨A, hAsect, hAproj⟩ := singleCurveSectionAlgebraProj ξ.obj.of.obj.curve.toBase
    (stableMapPolarization ξ.obj.of.obj.curve
      (ξ.obj.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) hample
  refine ⟨ξ, ⟨hiso⟩, A, hAsect, hAproj, fun i => ?_⟩
  obtain ⟨φi⟩ := hφ i
  obtain ⟨c, hsq, hmark, hf⟩ := stableMapPullbackComponentSquare Y.over.hom n i.obj.hom ξ
    (D.obj i) φi
  have hpol : (InvertibleSheaf.pullback c).obj
        (stableMapPolarization ξ.obj.of.obj.curve
          (ξ.obj.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) ≅
      stableMapPolarization (D.obj i).obj.of.obj.curve
        ((D.obj i).obj.of.obj.map ≫ pullback.fst Y.over.hom (i.obj.left).hom)
        ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) :=
    stableMapPolarizationPullbackIso ξ.obj.of.obj.curve (D.obj i).obj.of.obj.curve
      hsq hmark hf _
  have hloc := sectionAlgebraBaseChange hsq
    (stableMapPolarization ξ.obj.of.obj.curve
      (ξ.obj.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))
    (stableMapPolarization (D.obj i).obj.of.obj.curve
      ((D.obj i).obj.of.obj.map ≫ pullback.fst Y.over.hom (i.obj.left).hom)
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))
    hpol A hAsect hvan
  exact ⟨hloc, c, hsq, hmark, hf, ⟨hpol⟩⟩

end HodgeAtoms.HilbertGraph
