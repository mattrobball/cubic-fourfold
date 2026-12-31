module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.isogeny_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_bt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_two_squares

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient T (W).stack (W).action
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

/-- Let the quotient of a torus action be equivalent, by `e`, to a separated Deligne–Mumford stack
`M` of finite type, and let `c` be a stable pair whose codimension exceeds `dim M - n`. Then flat
pullback in degree `n` along the projection of the mixed space of `c` to `M` is bijective. -/
theorem mixed_torsor_flatPullback_bijective (W : AffineEquivariantDMStack ℂ 1) (M : StackOver S)
    (hM : IsSeparatedDMFiniteType M) (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Q W) M)
    (he : ∀ U : Scheme.{0}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) (n : ℤ)
    (c : EdidinGrahamStablePair (K := ℂ) 1 (n + ((1 : ℕ) : ℤ)) W.toStackOver.chowDimension)
    (hc : M.chowDimension - n < c.codim)
    (hV : IsSeparatedDMFiniteType (c.mixed (qMap W))) :
    let p : StackOver.Hom (c.mixed (qMap W)) M := @CategoryStruct.comp (Over (schemeStack S)) _
      (c.mixed (qMap W)).toOver (Q W).toOver M.toOver (c.toQuotient (qMap W)) e
    ∀ (hp : IsFlatMorphismDMStacks p.left)
      (dp : IsPureRelativeDimensionDMStacks p.left c.pair.dimension),
      Function.Bijective (rationalChowFlatPullback hV hM p hp c.pair.dimension dp n) := by
  intro p hp dp
  obtain ⟨F, hF⟩ := equivariantChowTorsorComparison_exists W M hM hW e he n
  obtain ⟨hp', dp', h⟩ := hF c hc
  have hb : Function.Bijective (fun z => equivariantChowEval W (n + ((1 : ℕ) : ℤ)) hW c (F z)) :=
    (equivariantChowEval W (n + ((1 : ℕ) : ℤ)) hW c).bijective.comp F.bijective
  have heq : ∀ z, equivariantChowEval W (n + ((1 : ℕ) : ℤ)) hW c (F z) = rationalChowReindex (by omega)
      (rationalChowFlatPullback hV hM p hp c.pair.dimension dp n z) :=
    fun z => LinearMap.congr_fun h z
  constructor
  · intro x y hxy
    exact hb.1 ((heq x).trans ((congrArg _ hxy).trans (heq y).symm))
  · intro y
    obtain ⟨z, hz⟩ := hb.2 (rationalChowReindex (by omega) y)
    exact ⟨z, rationalChowReindex_injective _ ((heq z).symm.trans hz)⟩

/-- Let `b` be an isogeny of the one-dimensional torus and `a` a standard stable pair of level
`u + 1` for the action on `X` restricted along `b`, where `u + 1` also exceeds `dim X - j`. For an
induced test `w` of `a` and a stable pair `c` for `X`, flat pullback from the mixed space of `X` to
the mixed space of the test is bijective in the degree computing the degree-`j` classes. -/
theorem isogeny_induced_test_flatPullback_bijective (b : T ⟶ T)
    (hb : TauCeti.GroupScheme.IsIsogeny b) (X : AffineEquivariantDMStack ℂ 1) (j : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X)) (u : ℕ)
    (hu : (X.restrictGroup b).toStackOver.chowDimension - j < ((u + 1 : ℕ) : ℤ))
    (hu' : X.toStackOver.chowDimension - j < ((u + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) j
      (X.restrictGroup b).toStackOver.chowDimension (u + 1) hu
    ∀ (w : EquivariantChowTest X) (e : StackOver.Hom (Q w.source) (a.mixed (qMap (X.restrictGroup b))))
      (_ : ∀ U : Scheme.{0}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
      (_ : IsEquivariantChowInducedTest b (EquivariantChowTest.mk (X.restrictGroup b)
        (𝟙 (X.restrictGroup b).action.action)) a w e)
      (c : EdidinGrahamStablePair (K := ℂ) 1 j X.toStackOver.chowDimension),
      let q := stackActionMixedQuotientMapAlong T w.source.stack w.source.action c.classifying
        X.stack X.action w.hom
      ∀ (hV : IsSeparatedDMFiniteType (c.mixed (qMap w.source)))
        (hq : IsFlatMorphismDMStacks q.left)
        (dq : IsPureRelativeDimensionDMStacks q.left a.pair.dimension),
        Function.Bijective (rationalChowFlatPullback hV ((X.comparisons j).mixedDM c)
          q hq a.pair.dimension dq (j + c.pair.dimension - ((1 : ℕ) : ℤ))) := by
  intro a w e he hi c q hV hq dq
  obtain ⟨m, hm⟩ := changeGroupMap_classifying_cartesian b
  obtain ⟨cX, hcX⟩ := exists_identityEvaluationCocone_concrete T X.stack X.action
  obtain ⟨tri⟩ := equivariantChowInducedTest_triangle b X j cX hcX a w e hi
  let Z := X.restrictGroup b
  let sa : StackInGroupoids.Hom (a.mixed (qMap Z)).X (schemeStack a.pair.quotient.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} (qMap Z).left a.classifying.left
  have ha : IsTwoCartesian (a.toQuotient (qMap Z)).left sa (qMap Z).left a.classifying.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian (qMap Z).left a.classifying.left
  have h₁ := HodgeAtoms.bigJFixed_precompose
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => he (op U)) tri
    (isTwoCartesian_paste_left (hm X cX hcX) ha rfl rfl)
  have h₂ := isTwoCartesian_paste_left (isTwoCartesian_swap h₁)
    (mixedQuotientMap_isTwoCartesian w.source X w.hom c) rfl rfl
  let qM : StackOver.Hom (c.mixed (qMap X)) BT :=
    Over.homMk ((c.toQuotient (qMap X)).left ≫ (qMap X).left)
      (by rw [Category.assoc, Over.w (qMap X), Over.w (c.toQuotient (qMap X))])
  obtain ⟨hs, hinj⟩ := isogeny_base_change_flatPullback b hb m hm u j
    Z.toStackOver.chowDimension j X.toStackOver.chowDimension hu hu'
    ((X.comparisons j).mixedDM c) hV qM q hq dq _ h₂
  refine ⟨hinj _ fun c' _ => ?_, hs _⟩
  refine ⟨c.common c' (qMap X), (X.comparisons j).comparisonDM c c', c.commonFst c' (qMap X),
    (X.comparisons j).fstFlat c c', (X.comparisons j).fstDim c c',
    (c.commonSnd c' (qMap X)).left.vcomp
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (qMap X).left c'.classifying.left), ?_, ?_⟩
  · have h₃ : IsTwoCartesian (c'.toQuotient (qMap X)).left
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (qMap X).left c'.classifying.left)
        (qMap X).left c'.classifying.left :=
      stackTwoFibreProductCartesianCell_isTwoCartesian (qMap X).left c'.classifying.left
    have h₄ : IsTwoCartesian (c.commonFst c' (qMap X)).left (c.commonSnd c' (qMap X)).left
        (c.toQuotient (qMap X)).left (c'.toQuotient (qMap X)).left :=
      stackTwoFibreProductCartesianCell_isTwoCartesian (c.toQuotient (qMap X)).left
        (c'.toQuotient (qMap X)).left
    exact isTwoCartesian_paste_left (isTwoCartesian_swap h₃) (isTwoCartesian_swap h₄) rfl rfl
  · exact ((egPairPullbacksBijective 1 X.stack X.action X.isDM j (X.comparisons j) hX).1 c c').1

end HodgeAtoms.Stack
