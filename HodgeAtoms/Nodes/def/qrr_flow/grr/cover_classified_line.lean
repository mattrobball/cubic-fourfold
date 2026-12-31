module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_lines
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_untwist
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_moving_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_divisor_comparison
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_marked_model
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_prestable
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.rank_one_of_isInvertible
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
/-! # The dualizing bundle of the ambient curve of a scheme cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)
local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

attribute [local instance] CategoryTheory.uliftCategory

theorem qrrCover_classifiedLine {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n} {σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i}
    (Λ : QrrFlowGRRDualizingLine F n β stable σ) (i : Fin n)
    (T : Over B₀) [LocallyOfFiniteType T.hom]
    (E : StackFiniteLocallyFreeModule M(F,n+1,β).X)
    (hr : ∀ x t, (E.pullback x).rank t = 1)
    (eE : stackFiniteLocallyFree_toEtale E ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison M(F,n+1,β).X).inv).obj (Λ.line 0)) :
    letI := degreeStableMapProperty_isClosed F (n+1) β
    ∀ A₀ : PrestableMap (pullback.snd F.structureMap T.hom) n,
    let C : Over B₀ := Over.mk (A₀.curve.toBase ≫ T.hom)
    ∀ (L : StackOver.Hom h(C) M(F,n+1,β))
      (η : (degreeStableMapProperty F (n+1) β).fullsubcategory.obj ⟨op C⟩),
    let G := A₀.pullback A₀.curve.toBase
    let B := η.obj.of.obj
    GenusZero A₀.curve.toBase →
    Nonempty ((L.left.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ ≅
      HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk
        (F := (degreeStableMapProperty F (n+1) β).fullsubcategory) C.hom η) →
    (∀ (j : Fin n) (Z : Scheme.{0}) (z : Z ⟶ C.left),
      ((σ j).hom.left.app ⟨op Z⟩).toFunctor.essImage
        ((L.left.app ⟨op Z⟩).toFunctor.obj ⟨⟨z⟩⟩) ↔
        z ≫ A₀.curve.toBase ≫ A₀.curve.marking j = z) →
    ∀ (e : pullback (pullback.snd F.structureMap T.hom) A₀.curve.toBase ≅
        pullback F.structureMap (A₀.curve.toBase ≫ T.hom))
      (r : B.curve.total ⟶ G.curve.total)
      (hb : r ≫ G.curve.toBase = B.curve.toBase)
      (hs : (B.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _),
      B.curve.marking 0 ≫ r ≫ pullback.fst A₀.curve.toBase A₀.curve.toBase = 𝟙 _ →
      extraMarkFiberDescription (Nat.succ_pos n) B G e r hb (B.curve.marking 0 ≫ r) hs →
      Nonempty ((E.pullback (schemePointObject L.left)).obj ≅
        @schemeNodalDualizingLine T.left T.left A₀.curve.total (𝟙 T.left) A₀.curve.toBase A₀.curve.toBase
          (Category.comp_id _) A₀.curve.prestableFamily) := by
  have := degreeStableMapProperty_isClosed F (n+1) β
  intro A₀ C L η G B hA hval hmark e r hb hs h0 hd
  have : PrestableFamily A₀.curve.toBase := A₀.curve.prestableFamily
  let Q := η.obj.of.obj.curve
  let N : InvertibleSheaf A₀.curve.total :=
    ⟨HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine Q.toBase (Q.marking 0),
      gwMarkedSectionCotangentLine_isInvertible_ofPointed Q 0⟩
  have hz := (hmark i T.left (A₀.curve.marking i)).mpr
    (by rw [← Category.assoc, A₀.curve.marking_comp_toBase, Category.id_comp])
  let a : StackInGroupoids.Hom (schemeStack A₀.curve.total) M(F,n+1,β).X := L.left
  have hN := qrrCover_movingLine F n β C (hM(F,n+1,β)).1
    (chosenStableMapMarkedCotangentPresentation F (n+1) β (hM(F,n+1,β)).1) a η hval
  dsimp only [C, Over.mk_left] at hN
  have hobj : N.obj = HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine
      η.obj.of.obj.curve.toBase (η.obj.of.obj.curve.marking 0) := rfl
  rw [← hobj] at hN
  have ht := qrrCover_markingTrivial F n β stable i (σ i) (C := A₀.curve.total) (T := T.left) a N (A₀.curve.marking i) hz hN
  have hlog := qrrFlowGRRMovingComparison F n T i A₀ hA η.obj.of.obj
    η.obj.of.property e r hb hs h0 hd ht
  let W := (schemeNodalDualizingDescent (𝟙 T.left) A₀.curve.toBase A₀.curve.toBase (Category.comp_id _)).1
  have div (j : Fin n) := qrrCover_divisorComparison (X := M(F,n+1,β).X) (hM(F,n+1,β)).1
    (Λ.divisor j) A₀.curve j a
  have d (j : Fin n) : Nonempty ((dmModulePullback a (hM(F,n+1,β)).1 (schemeStack_isDeligneMumford A₀.curve.total)).obj
      (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1 (Λ.divisor j)) ≅
    (normalChartEtaleModule A₀.curve.total).obj (InvertibleSheaf.dual
      (A₀.curve.isRelativeEffectiveCartier_ker_marking j).isEffectiveCartier.toInvertibleSheaf).obj) := by
    apply div j
    intro Z z
    exact (Λ.divisor_iff j Z ((a.app ⟨op Z⟩).toFunctor.obj ⟨⟨z⟩⟩)).trans (hmark j Z z)
  have eq := qrrCover_untwist (F := F) (n := n) (β := β) (σ := σ) (stable := stable)
    Λ (T := T.left) A₀.curve a E hr eE N W d hN hlog
  exact eq

end HodgeAtoms
