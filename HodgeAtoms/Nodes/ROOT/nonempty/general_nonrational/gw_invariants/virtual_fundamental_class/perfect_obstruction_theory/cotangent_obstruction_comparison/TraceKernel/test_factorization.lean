module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_second_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.class_coevaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_coevaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_intrinsic_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pulled_trace_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_boundary_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_lift_match
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g



attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction ringedToposTotalLeftPullback
  dmDerivedPullbackCompIso dmEtaleDerivedTwoMorphism
set_option cleanup.letToHave false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- On a further pullback, coevaluation and the second factor of a
test class give a factorization through the transported differential. -/
theorem traceKernel_test_factorization {Y U P T X : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hT : IsDeligneMumford T) (hX : IsDeligneMumford X)
    (F : StackInGroupoids.Hom U Y) (r : StackInGroupoids.Hom P U)
    (t : StackInGroupoids.Hom P T) (v : StackInGroupoids.Hom X P)
    (Ω : Modules Y) (J : Modules T) (J' : Modules X) (i : ℤ)
    (μ : dmModulePullbackObj hT hX (v.vcomp t) J ⟶ J') :
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω)
    let D := (DerivedCategory.singleFunctor (Modules Y) 0).obj Ω
    let B := (DerivedCategory.singleFunctor (Modules T) i).obj J
    let S := DerivedCategory.singleFunctor (Modules X) i
    let L := dmStackDerivedPullback v hP hX
    let G := inducedEtaleRingedToposMorphism v hP hX
    let K := dmStackDerivedPullback (v.vcomp r) hU hX
    let a := Bicategory.associator (B := SchPseudofunctor.{0}) v r F
    let p := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hU) 0 Ω
    let d := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hP F r).hom.app D ≫
        (dmStackDerivedPullback r hU hP).map p
    let j := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) i J
    let u := ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism (v.vcomp t) hT hX) i J ≫ S.map μ
    let l := (etaleModuleCompIso t v hT hP hX).inv.app J ≫ μ
    ∀ (TY : Modules Y) (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
      (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) TY)
      [pairY : ExactPairing ((DerivedCategory.singleFunctor (Modules Y) 0).obj TY) D],
    let f := r.vcomp F
    let G' := dmStackDerivedPullback (v.vcomp f) hY hX
    let R := modulePullback (Ret[P]) (Ret[X]) G
    letI := moduleDirectImageLaxMonoidal (Ret[P]) (Ret[X]) G
    letI := modulePullbackMonoidal (Ret[P]) (Ret[X]) G
    letI : L.Braided := pullback_symmetric_monoidal _ _ G
    letI : G'.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (v.vcomp f) hY hX)
    let V := (DerivedCategory.singleFunctor (Modules Y) 0).obj TY
    letI := G'.mapExactPairing V D
    let W := dmModulePullbackObj hY hP f TY
    let N := dmModulePullbackObj hT hP t J
    let W' := dmModulePullbackObj hY hX (v.vcomp f) TY
    let a₁ := (etaleModuleCompIso f v hY hP hX).inv.app TY
    let p' := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (v.vcomp f) hY hX) 0 TY
    let W₀ := (DerivedCategory.singleFunctor (Modules P) 0).obj W
    let Lr := dmStackDerivedPullback r hU hP
    letI := (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pairY).choose
    ∀ (β : (dmStackDerivedPullback r hU hP).obj A ⟶ (dmStackDerivedPullback t hT hP).obj B)
      (z : K.obj A ⟶ S.obj J'),
    (dmDerivedPullbackCompIso r v hU hP hX).hom.app A ≫ L.map β ≫
      (dmDerivedPullbackCompIso t v hT hP hX).inv.app B ≫ u = z →
    ∀ (hW : _root_.Flat.{1} (Ret[P]) W)
      (x : 𝟙_ (Der P) ⟶ (DerivedCategory.singleFunctor (Modules P) i).obj (W ⊗ N)),
    x = η_ W₀ (Lr.obj A) ≫ W₀ ◁ (β ≫ j) ≫
      (flatSingleTensorComparison (Ret[P]) W hW i).choose_spec.choose.hom.app N →
    ∃ (hW' : _root_.Flat.{1} (Ret[X]) W') (m : G'.obj D ⟶ S.obj J'),
      (dmEtaleDerivedTwoMorphism hY hX a).hom.app D ≫ m =
        (dmDerivedPullbackCompIso F (v.vcomp r) hY hU hX).hom.app D ≫ K.map p ≫ z ∧
      Functor.LaxMonoidal.ε L ≫ L.map x ≫ ringedToposSinglePullbackComparison G i (W ⊗ N) ≫
        S.map (Functor.OplaxMonoidal.δ R W N ≫ (a₁ ⊗ₘ l)) =
      η_ (G'.obj V) (G'.obj D) ≫ (p' ⊗ₘ m) ≫
        (flatSingleTensorComparison (Ret[X]) W' hW' i).choose_spec.choose.hom.app J' := by
  intro A D B S L G K a p d j u l TY hΩ hTY pairY f G' R V W N W' a₁ p' W₀ Lr β z hz hW x hx
  have hW' := isFiniteLocallyFree_flat (Ret[X]) W'
    (isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree (Ret[Y]) (Ret[X])
      (inducedEtaleRingedToposMorphism (v.vcomp f) hY hX) hTY)
  subst x
  refine ⟨hW', _, traceKernel_curve_second_factor hY hU hP hT hX F r t v Ω J J' i μ β z hz, ?_⟩
  have he := @traceKernel_pull_contracted_class Y P X f v hY hP hX Ω TY N J' i pairY
    (Lr.obj A) (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pairY).choose
    d (β ≫ j) l hW hW' (@dmTraceKernel_test_coevaluation Y U P F r hY hU hP Ω TY hΩ hTY pairY)

  dsimp only [W₀, Lr, W, W', N, p', S, V, D, a₁, l, R, G', L, G, f, A, d, p, j, B, dmModulePullbackObj] at he ⊢
  with_reducible exact he
end HodgeAtoms.Stack
