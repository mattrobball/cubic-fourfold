module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_period
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mark_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mark_rigidity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
open Stack

/-- A nonsingleton fixed component through a mark on one fibre
allows every torsion label to lift by a symmetry acting trivially
near that mark throughout the family. -/
theorem bigJFixed_stationary_near :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∀ (U : Over S) [PreconnectedSpace U.left] [IsLocallyNoetherian U.left]
      {n : ℕ} (F : MarkedMapObject Y.over.hom U.hom n)
      (s : Over.mk (𝟙 S) ⟶ U) (a : Fin n),
    let A := TargetPresheafAction.ofModObj T' Y.over
    let ξ := (markedMapPull Y.over.hom n s).obj F
    let C := ξ.of.obj.curve
    let Z := (ξ.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left
    let x := C.marking a (IsLocalRing.closedPoint ℂ)
    F.of.obj.IsStableMap →
    (∀ l : Over.mk (𝟙 S) ⟶ (T').X, IsOfFinOrder l →
      ∃ e : F.of.obj.curve ≅ F.of.obj.curve, IsOfFinOrder (End.of e.hom.hom) ∧
        e.hom.hom ≫ F.of.obj.map =
          F.of.obj.map ≫ (A.act U (SemiCartesianMonoidalCategory.toUnit U ≫ l)).hom) →
    x ∈ Z → connectedComponentIn Z x ≠ {x} →
    ∀ g : Over.mk (𝟙 S) ⟶ (T').X, IsOfFinOrder g →
    ∃ σ : F.of.obj.curve ≅ F.of.obj.curve,
      σ.hom.hom ≫ F.of.obj.map =
        F.of.obj.map ≫ (A.act U (SemiCartesianMonoidalCategory.toUnit U ≫ g)).hom ∧
      ∀ y : U.left, ∃ V : F.of.obj.curve.total.Opens,
        F.of.obj.curve.marking a y ∈ V ∧ V.ι ≫ σ.hom.hom = V.ι := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have test := fun {n : ℕ} => bigJFixed_branch_test Y F₀ i₀ hfix b (n := n)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro U _ _ n F s a A ξ C Z x stable per hit ne g hg
  have : Subsingleton (Over.mk (𝟙 S)).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : IsNoetherian C.total := isNoetherian_of_finiteType (show C.total ⟶ S from C.toBase)
  have hz : IsClosed Z := i₀.left.isClosedEmbedding.isClosed_range.preimage
    (ξ.of.obj.map ≫ pullback.fst _ _).continuous
  obtain ⟨E,hE,sub,hx⟩ := bigJFixed_mark_component C a Z hz (IsLocalRing.closedPoint ℂ) hit ne
  let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
  let Q := Over.mk (ν ≫ C.toBase)
  have ha : Set.range (C.marking a) ⊆ E := by
    rintro _ ⟨y,rfl⟩
    rw [show y = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    exact interior_subset hx
  obtain ⟨_,f,_,_,hf,st⟩ := test ξ hE (C.marking a) (C.marking_comp_toBase a) ha (ha.trans sub)
  have fixed (l : Over.mk (𝟙 S) ⟶ (T').X) (_ : IsOfFinOrder l) :
      ν ≫ ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) l).hom = ν ≫ ξ.of.obj.map := by
    rw [← Category.assoc]
    apply bigJFixed_fixed_translation T' Y.over Q l f (st.mpr sub)
    · rw [Category.assoc]; exact hf
    · erw [Category.assoc,ξ.of.obj.w]; rfl
  obtain ⟨σ,ht,hm,hσ⟩ := bigJFixed_stationary_period Y.over U F s
    (HilbertGraph.markedMapPull_isStableMap Y.over.hom n s F stable) per hE fixed g hg
  refine ⟨σ,hm,bigJFixed_mark_rigidity U F.of.obj.curve σ ht a s ?_⟩
  obtain ⟨_,_,mono,_,_⟩ := bigJFixed_normalized_branch Y.over.hom (𝟙 S) n ξ hE
  have : IsFinite ν := isFinite_fromNormalization_fromSpecResidueField ℂ C.toBase hE.1.genericPoint
  have : IsClosedImmersion ν := (IsClosedImmersion.iff_isProper_and_mono ν).mpr ⟨inferInstance,mono⟩
  have : IsReduced C.total := isReduced_of_prestableFamily_field ℂ C.toBase
  have ran : Set.range ν = E :=
    (component_fromNormalization_injective_range ℂ C.toBase (A0 C.toBase ξ.of.property) hE).2
  exact bigJFixed_normal_germ ν (x := x) (by rw [ran]; exact hx) _ _ hσ
end HodgeAtoms
