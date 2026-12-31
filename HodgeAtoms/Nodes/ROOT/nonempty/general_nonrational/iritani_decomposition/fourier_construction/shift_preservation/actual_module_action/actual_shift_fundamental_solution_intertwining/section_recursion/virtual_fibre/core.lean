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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.target_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.curve_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.gysin_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.locally_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.gysin_degree

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open scoped Classical

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- The push-forward of numerical curve classes depends only on the morphism. -/
theorem properNumericalCurvePushforward_congr {X Z : Scheme.{0}} {v : X ⟶ SC} {w : Z ⟶ SC} [IsProper v]
    [IsProper w] {f g : X ⟶ Z} [IsProper f] [IsProper g] (h : f = g) (hf : f ≫ w = v) (hg : g ≫ w = v) :
    properNumericalCurvePushforward f hf = properNumericalCurvePushforward g hg := by
  subst h
  rfl

/-- Let `Y ⟶ B` be smooth and étale locally a product over a smooth projective variety, let `Y'` be its base
change to a smooth divisor `B'` and let `δ` be a class of curves of `Y'` contracted in `B'`, which is determined
by its image in `Y`. The intersection with `B'` of the virtual class of the stable maps to `Y` is the sum of the
virtual classes of the stable maps to `Y'`, over the homology classes with the given image. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_virtualClass_baseChange"]
theorem refinedGysin_virtualClass_baseChange {B B' : Scheme.{0}} (b₀ : B ⟶ SC) (i : B' ⟶ B)
    [Smooth b₀] [IsProjective b₀] [Smooth (i ≫ b₀)] [IsProjective (i ≫ b₀)]
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral B']
    [AlgebraicGeometry.IsClosedImmersion i] (s : ℕ)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack B, schemeStackMap b₀⟩ ((s + 1 : ℕ) : ℤ))
    (hB' : SmoothAlgebraicStackOfDimension ⟨schemeStack B', schemeStackMap (i ≫ b₀)⟩ (s : ℤ))
    (V V' : SmoothProjectiveComplexVariety) (p : V.scheme ⟶ B) (hp : p ≫ b₀ = V.structureMap)
    (p' : V'.scheme ⟶ B') (hp' : p' ≫ i ≫ b₀ = V'.structureMap) (u : V'.scheme ⟶ V.scheme)
    (sq : IsPullback u p' p i) [Smooth p] [Smooth p'] [IsProper p] [IsProper p']
    (hloc : IsEtaleLocallyProduct p b₀) :
    ∀ (j : V'.over ⟶ V.over) (_ : j.left = u) [AlgebraicGeometry.IsClosedImmersion j.left]
      (n : ℕ) (m : Fin n) (δ : effectiveNumericalCurveClasses V'.structureMap)
      (_ : properNumericalCurvePushforward (v := V'.structureMap) (w := i ≫ b₀) p' hp' δ.val = 0)
      (_ : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
        numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
      (β : IntegralSingularHomology 2 (ComplexPoint V.over))
      (_ : β ∈ representedStableMapHomologyClasses V.over (numericalInclusionPushforward j.left (Over.w j) δ)),
    let M := stableMapDMRealization V n β
    let M' := fun β' => stableMapDMRealization V' n β'
    let A : StackOver SC := ⟨schemeStack B, schemeStackMap b₀⟩
    let A' : StackOver SC := ⟨schemeStack B', schemeStackMap (i ≫ b₀)⟩
    ∀ (hA : IsSeparatedDMFiniteType A) (hA' : IsSeparatedDMFiniteType A') (hM : IsSeparatedDMFiniteType M)
      (iS : StackOver.Hom A' A) (_ : iS.left = schemeStackMap i)
      (hreg : IsStackRegularClosedImmersionOfCodimension 1 iS.left) (t : StackOver.Hom M A)
      (_ : Nonempty ((show St[M.X] ⟶ St[schemeStack B] from t.left) ≅
        (show St[M.X] ⟶ St[schemeStack (schemePower V.over n).left] from
          (evaluationProductMorphism V n β).left) ≫
        (show St[schemeStack (schemePower V.over n).left] ⟶ St[schemeStack B] from
          schemeStackMap (WidePullback.π (fun _ : Fin n => V.over.hom) m ≫ p))))
      (e e' : ℤ) (_ : gwVirtualDimension V n β = e) (he' : e - ((1 : ℕ) : ℤ) = e')
      (_ : ∀ β' ∈ representedStableMapHomologyClasses V'.over δ,
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β →
          gwVirtualDimension V' n β' = e'),
    let W := StackOver.twoFibreProduct t iS
    let J : schemePower V'.over n ⟶ schemePower V.over n :=
      schemePowerLift V.over n (fun k => (Over.homMk
        (WidePullback.π (fun _ : Fin n => V'.over.hom) k)
        (WidePullback.π_arrow (fun _ : Fin n => V'.over.hom) k) : schemePower V'.over n ⟶ V'.over) ≫ j)
    ∃ h : ∀ β' : IntegralSingularHomology 2 (ComplexPoint V'.over),
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β →
          StackOver.Hom (M' β') W,
      (∀ β' hβ', Nonempty
        ((((show St[(M' β').X] ⟶ St[W.X] from (h β' hβ').left) ≫
            (show St[W.X] ⟶ St[M.X] from (StackOver.twoFibreProductFst t iS).left)) ≫
          (show St[M.X] ⟶ St[schemeStack (schemePower V.over n).left] from
            (evaluationProductMorphism V n β).left)) ≅
        ((show St[(M' β').X] ⟶ St[schemeStack (schemePower V'.over n).left] from
            (evaluationProductMorphism V' n β').left) ≫
          (show St[schemeStack (schemePower V'.over n).left] ⟶ St[schemeStack (schemePower V.over n).left]
            from schemeStackMap J.left)))) ∧
      ∀ (hW : IsSeparatedDMFiniteType W) (hM' : ∀ β', IsSeparatedDMFiniteType (M' β'))
        (hh : ∀ β' hβ', IsProperMorphismDMStacks (hM' β') hW (h β' hβ')),
        rationalChowReindex he' (refinedGysin hA' hA hM iS t 1 hreg e (virtualFundamentalClass V n β e)) =
          ∑ x ∈ ((representedStableMapHomologyClasses_finite V' δ).toFinset.filter (fun β' =>
              IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)).attach,
            chowProperPushforward ℂ e' (hM' x.1) hW
              (h x.1 (Finset.mem_filter.mp x.2).2) (hh x.1 (Finset.mem_filter.mp x.2).2)
              (virtualFundamentalClass V' n x.1 e') := by
  intro j hj _ n m δ hδ huniq β hβ M M' A A' hA hA' hM iS hiS hreg t ht e e' he he' hdim W J
  have : Smooth (Over.mk p).hom := inferInstanceAs (Smooth p)
  have : IsProper (Over.mk p).hom := inferInstanceAs (IsProper p)
  have : Smooth (Over.mk p').hom := inferInstanceAs (Smooth p')
  have : IsProper (Over.mk p').hom := inferInstanceAs (IsProper p')
  obtain ⟨α, hα, rel⟩ := stableMapTargetChange_relative (Over.mk p) (Over.mk p') i u sq n
  have hδV : properNumericalCurvePushforward (v := V.structureMap) (w := b₀) p hp
      (numericalInclusionPushforward j.left (Over.w j) δ).val = 0 := by
    have hju : j.left ≫ p = p' ≫ i := by rw [hj]; exact sq.w
    rw [BlowupCoefficientRings.numericalInclusionPushforward_coe,
      BlowupCoefficientRings.properNumericalCurvePushforward_comp_apply,
      properNumericalCurvePushforward_congr hju _ (by rw [Category.assoc, hp']),
      ← BlowupCoefficientRings.properNumericalCurvePushforward_comp_apply (w := i ≫ b₀) p' hp' i rfl,
      hδ, map_zero]
  obtain ⟨Φ, hΦb, hΦn, pc, mp, g1, g2, g3, g4, D, hC, hG, r₁, r₀, I, hDb, hbm, hr, hv, hcl⟩ :=
    virtualClass_eq_vertical b₀ (s + 1) V p hp hB hloc n m _ hδV β hβ hM t.left ht
  obtain ⟨h, hev, hnat, hff, ho, part, hpart⟩ :=
    stableMap_baseChange_partition b₀ i V V' p hp p' hp' u sq j hj n m δ hδ huniq β hβ α hα iS hiS t Φ hΦb hΦn
  refine ⟨h, hev, fun hW hM' hh => ?_⟩
  let BB := StackOver.ofSlice (prestableCurveStack n B) g1 g2
  let C : StackOver SC := ⟨BB.X, BB.toBase.vcomp (schemeStackMap b₀)⟩
  let T : StackOver.Hom C A := Over.homMk BB.toBase rfl
  let G : StackOver.Hom M C := Over.homMk (Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap pc)) hG
  obtain ⟨b₁, b₂, b₃⟩ := prestableCurve_baseChange b₀ i s hB' n g1 g2 T rfl iS hiS
  have tG : t = @CategoryStruct.comp _ _ M.toOver C.toOver A.toOver G T := Over.OverMorphism.ext hbm
  let ι := {β' // β' ∈ (representedStableMapHomologyClasses_finite V' δ).toFinset.filter (fun β' =>
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)}
  have hι : ∀ x : ι, x.1 ∈ representedStableMapHomologyClasses V'.over δ := fun x =>
    (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp x.2).1
  let bm : ∀ x : ι, StackInGroupoids.Hom (M' x.1).X (schemeStack B') := fun x =>
    (show StackInGroupoids.Hom (M' x.1).X (schemeStack (schemePower V'.over n).left) from
      (evaluationProductMorphism V' n x.1).left).vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin n => V'.over.hom) m ≫ p'))
  have vert := fun x : ι => virtualClass_eq_vertical (i ≫ b₀) s V' p' hp' hB' (hloc.baseChange sq) n m δ hδ x.1 (hι x)
    (hM' x.1) (bm x) ⟨Iso.refl _⟩
  choose Φ' hΦb' hΦn' pc' mp' k1 k2 k3 k4 D' hC' hG' s₁ s₀ I' hDb' hbm' hr' hv' hcl' using vert
  choose k w hw hcomp using fun x : ι => rel pc mp (pc' x) (mp' x) g1 g2 g3 g4 (k1 x) (k2 x) (k3 x) (k4 x)
  choose ℓ hℓ hkℓ using fun x : ι => b₃ (k1 x) (k2 x) (k x) (w x) (hw x)
  obtain rfl : (n : ℤ) - 3 + ((s + 1 : ℕ) : ℤ) + r₀ - r₁ = e := hv.trans he
  have hb : (n : ℤ) - 3 + ((s + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (n : ℤ) - 3 + (s : ℤ) := by
    push_cast; ring
  subst tG
  have key := refinedGysin_virtualClass_eq_sum hb hM hA' hA hC G T iS hreg D.pot hr I hW b₁ b₂ part
    (fun x => M' x.1) (fun x => hM' x.1) (fun x => h x.1 (Finset.mem_filter.mp x.2).2)
    (fun x => hff x.1 _) (fun x => ho x.1 _) (fun x => hh x.1 _) hpart
    (fun x => ⟨(StackOver.ofSlice (prestableCurveStack n B') (k1 x) (k2 x)).X,
      (StackOver.ofSlice (prestableCurveStack n B') (k1 x) (k2 x)).toBase.vcomp
        (schemeStackMap (i ≫ b₀))⟩) hC' ℓ hℓ k hkℓ
    (fun x => Over.homMk (Pseudofunctor.StrongTrans.vcomp (Φ' x) (sliceExtensionMap (pc' x))) (hG' x))
    (fun x => (D' x).pot) s₁ s₀ (fun x => I' x)
    (fun x => hcomp x _ _ (hM' x.1) _ (bm x) Φ (Φ' x) _ (hnat x.1 _ (Φ' x) (hΦn' x)) D (D' x) hDb (hDb' x))
    e' he' (fun x => (hv' x).trans (hdim x.1 (hι x) (Finset.mem_filter.mp x.2).2))
  rw [← hcl]
  refine key.trans ?_
  refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
  rw [← rationalChowReindex_family (fun v => virtualFundamentalClass V' n x.1 v)
    ((hv' x).trans (hdim x.1 (hι x) (Finset.mem_filter.mp x.2).2)), ← hcl' x]

end HodgeAtoms.Stack
