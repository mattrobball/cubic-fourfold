module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_curve_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_family_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_form
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.holds_via_some_strong_trans_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import TauCeti.CategoryTheory.Sites.Descent.Over

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Let `Y` be smooth over a smooth projective variety `B` and étale locally on `B` a product, and let `β` be
the class of curves which are contracted in `B`. Then all stable maps of class `β` are stable maps to the
fibres of `Y` over `B`, and their virtual class is the class of the obstruction theory of these maps relative
to the curves over `B`. -/
@[blueprint "HodgeAtoms.Stack.virtualClass_eq_vertical"]
theorem virtualClass_eq_vertical {B : Scheme.{0}} (b₀ : B ⟶ SC) [Smooth b₀] [IsProjective b₀] [IsIntegral B]
    (s : ℕ)
    (V : SmoothProjectiveComplexVariety) (p : V.scheme ⟶ B) (hp : p ≫ b₀ = V.structureMap)
    [Smooth p] [IsProper p]
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack B, schemeStackMap b₀⟩ (s : ℤ))
    (hloc : IsEtaleLocallyProduct p b₀) :
    ∀ (n : ℕ) (m : Fin n) (δ : effectiveNumericalCurveClasses V.structureMap)
      (_ : properNumericalCurvePushforward (v := V.structureMap) (w := b₀) p hp δ.val = 0)
      (β : IntegralSingularHomology 2 (ComplexPoint V.over))
      (_ : β ∈ representedStableMapHomologyClasses V.over δ),
      let M := stableMapDMRealization V n β
      ∀ (hM : IsSeparatedDMFiniteType M) (bm : StackInGroupoids.Hom M.X (schemeStack B))
        (_ : Nonempty ((show St[M.X] ⟶ St[schemeStack B] from bm) ≅
          (show St[M.X] ⟶ St[schemeStack (schemePower V.over n).left] from
            (evaluationProductMorphism V n β).left) ≫
          (show St[schemeStack (schemePower V.over n).left] ⟶ St[schemeStack B] from
            schemeStackMap (WidePullback.π (fun _ : Fin n => V.over.hom) m ≫ p)))),
      ∃ Φ : St[M.X] ⟶ sliceExtension (stableMapSlicePseudofunctor p n),
        Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor p n)) ≅ bm) ∧
        IsVerticalForm V p b₀ hp n m β Φ ∧
        ∃ (pc : stableMapSlicePseudofunctor p n ⟶ prestableCurveStack n B)
          (mp : liftStrongTrans.{1} pc ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism p n)
          (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
          (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
          (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
          (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
        let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
        let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
        let pp : StackInGroupoids.Hom M.X BB.X :=
          Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap pc)
        let qq : StackInGroupoids.Hom CC.X BB.X :=
          sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
        let C : StackOver SC := ⟨BB.X, BB.toBase.vcomp (schemeStackMap b₀)⟩
        ∃ (D : StableMapRelativePOTData (U := twoFibreProductStack pp qq) p ((n : ℤ) - 3 + s)
              (⟨M.X, bm⟩ : StackOver B) pp qq (TauCeti.Stack.twoFiberProduct.fst pp qq)
              (TauCeti.Stack.twoFiberProduct.snd pp qq) (twoFibreProductComm pp qq)
              (fun _ F => IsMixedStableMapTargetMap (Over.mk p) n Φ pc mp F))
          (hC : SmoothAlgebraicStackOfDimension C ((n : ℤ) - 3 + s))
          (hG : pp.vcomp C.toBase = M.toBase) (r₁ r₀ : ℕ)
          (J : BehrendFantechiConeWitness (B := C) (E := D.pot) hM hC (Over.homMk pp hG) r₁ r₀),
          D.b = BB.toBase ∧ bm = pp.vcomp BB.toBase ∧ D.pot.HasRanks r₁ r₀ ∧
          let v := (n : ℤ) - 3 + s + r₀ - r₁
          v = gwVirtualDimension V n β ∧
          behrendFantechiVirtualClass (B := C) hM hC (Over.homMk pp hG) D.pot J =
            virtualFundamentalClass V n β v := by
  intro n m δ hδ0 β hβrep M hM bm hbmiso
  haveI : SmoothOfRelativeDimension s b₀ :=
    smoothOfRelativeDimension_of_atlas hB.1 b₀ (𝟙 (schemeStack B))
      (by show (𝟙 (schemeStack B)) ≫ (schemeStackMap b₀) = schemeStackMap b₀
          exact Category.id_comp _)
      (isRepresentableWith_strongTrans_id (fun W => inferInstance))
      (isRepresentableWith_strongTrans_id (fun W => inferInstance))
      inferInstance rfl hB.2.2
  have wb : bm.vcomp (schemeStackMap b₀) = M.toBase := by
    obtain ⟨e0⟩ := hbmiso
    letI : Category (St[M.X] ⟶ St[schemeStack SC]) := Pseudofunctor.StrongTrans.homCategory
    letI : Category (((stableMapDMRealization V n β).toOver.left).toSchPseudofunctor ⟶
        (schemeStack SC).toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    have e : (show St[M.X] ⟶ St[schemeStack SC] from bm.vcomp (schemeStackMap b₀)) ≅
        (show St[M.X] ⟶ St[schemeStack SC] from M.toBase) := by
      refine (Bicategory.whiskerRightIso e0 (schemeStackMap b₀)).trans ?_
      refine (Bicategory.associator _ _ _).trans ?_
      refine (eqToIso (congrArg ((evaluationProductMorphism V n β).left ≫ ·)
        (schemeStackMap_comp_eq _ _).symm)).trans ?_
      have hEq : (WidePullback.π (fun _ : Fin n => V.over.hom) m ≫ p) ≫ b₀ =
          (schemePower V.over n).hom := by
        rw [Category.assoc]
        exact (congrArg (WidePullback.π (fun _ : Fin n => V.over.hom) m ≫ ·) hp).trans
          (WidePullback.π_arrow (fun _ : Fin n => V.over.hom) m)
      refine (eqToIso (congrArg (fun g => (evaluationProductMorphism V n β).left ≫
        schemeStackMap g) hEq)).trans ?_
      exact eqToIso (evaluationProductMorphism V n β).w
    exact hom_schemeStack_eq_of_iso e
  obtain ⟨Φ, hΦb, hΦv, hΦf⟩ := exists_verticalForm b₀ V p hp n m δ hδ0 β hβrep bm hbmiso
  obtain ⟨pc, ⟨mp⟩⟩ := exists_stableMap_to_prestableCurve p n
  have hBG : ∀ T : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨T⟩) :=
    fun T => markedCurveStack_isGroupoid n (op T.unop.left)
  have hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B) := by
    haveI : (markedCurveStack n).IsStack Scheme.fppfTopology := markedCurveStack_isStack n
    exact Pseudofunctor.isStack_over (F := markedCurveStack n) (U := B)
      (J := Scheme.fppfTopology)
  have hCG : ∀ T : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨T⟩) :=
    fun T => (universalPrestableCurve.{0} n).data.isGroupoid T.unop.left
  have hCS : ((universalPrestableCurve.{0} n).over B).IsStack
      (Scheme.fppfTopology.over B) := by
    haveI := (universalPrestableCurve.{0} n).isStack
    exact Pseudofunctor.isStack_over (F := (universalPrestableCurve.{0} n).data.curve)
      (U := B) (J := Scheme.fppfTopology)
  refine ⟨Φ, hΦb, hΦv, pc, mp, hBG, hBS, hCG, hCS, ?_⟩
  obtain ⟨Y, g⟩ := V
  dsimp only at p hp
  subst hp
  have : IsIntegral (Over.mk p).left := inferInstanceAs (IsIntegral Y)
  have : Smooth (Over.mk p).hom := inferInstanceAs (Smooth p)
  have : IsProjective ((Over.mk p).hom ≫ b₀) := inferInstanceAs (IsProjective (p ≫ b₀))
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y) ((Over.mk p).hom ≫ b₀) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y) (p ≫ b₀))
  have hv := hΦv.iso
  rw [verticalInclusion_rfl] at hv
  exact verticalFamilyClass b₀ s (TopologicalSpace.dim Y) hB (Over.mk p) hloc n m β hM bm wb Φ hΦb hv
    (fun T => (hΦf T).2) pc mp hBG hBS hCG hCS

end HodgeAtoms.Stack
