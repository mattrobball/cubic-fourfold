module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

open Opposite
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
theorem bigJFixed_flat_reindex {M G : StackOver S}
    (hM : IsSeparatedDMFiniteType M) (hG : IsSeparatedDMFiniteType G)
    (ρ : StackOver.Hom M G) (hf : IsFlatMorphismDMStacks ρ.left)
    (a s : ℕ) (ha : a = s)
    (h : IsPureRelativeDimensionDMStacks ρ.left a) (h' : IsPureRelativeDimensionDMStacks ρ.left s)
    (j k l : ℤ) (hk : j + a = k) (hl : j + s = l) (x : rationalChowGroup G.X j) :
    HEq (rationalChowReindex hk (rationalChowFlatPullback hM hG ρ hf a h j x))
        (rationalChowReindex hl (rationalChowFlatPullback hM hG ρ hf s h' j x)) := by
  subst s k l
  rfl

theorem bigJFixed_geometry_push {M V W D P : StackOver S}
    (hM : IsSeparatedDMFiniteType M) (hV : IsSeparatedDMFiniteType V)
    (hW : IsSeparatedDMFiniteType W) (hD : IsSeparatedDMFiniteType D)
    (hP : IsSeparatedDMFiniteType P)
    (i : StackOver.Hom M V) (q : StackOver.Hom V W) (he : W = D) (e : StackOver.Hom D P)
    (hi : IsProperMorphismDMStacks hM hV i) (hq : IsProperMorphismDMStacks hV hW q)
    (hp : IsProperMorphismDMStacks hD hP e)
    (k l : ℤ) (hkl : k = l) (d : ℕ)
    (y : rationalChowGroup M.X k) (y' : rationalChowGroup M.X l) (hy : HEq y y')
    (z : rationalChowGroup W.X k) (v : rationalChowGroup D.X l) (hz : HEq v z)
    (hc : (d : ℚ) • z = chowProperPushforward ℂ k hV hW q hq
      (chowProperPushforward ℂ k hM hV i hi y)) :
    let f : StackOver.Hom M P := ((i ≫ q) ≫ eqToHom (congrArg StackOver.toOver he)) ≫ e
    ∃ hf : IsProperMorphismDMStacks hM hP f,
      chowProperPushforward ℂ l hD hP e hp ((d : ℚ) • v) =
        chowProperPushforward ℂ l hM hP f hf y' := by
  subst D l
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hz
  simp only [eqToHom_refl, Category.comp_id]
  let j : M.toOver ⟶ W.toOver := i ≫ q
  have hj := dmStackProperComposition hM hV hW i q hi hq
  let f : M.toOver ⟶ P.toOver := j ≫ e
  have hf : IsProperMorphismDMStacks hM hP f := dmStackProperComposition hM hW hP j e hj hp
  refine ⟨hf, ?_⟩
  have h₁ := chowProperPushforward_comp_eq_of_iso hM hV hW i q j hi hq hj ⟨Iso.refl _⟩ k
  have h₂ := chowProperPushforward_comp_eq_of_iso hM hW hP j e f hj hp hf ⟨Iso.refl _⟩ k
  rw [hc, h₂, LinearMap.comp_apply, h₁, LinearMap.comp_apply]

theorem bigJFixed_geometry_proper {M G : StackOver S}
    (hM : IsSeparatedDMFiniteType M) (hG : IsSeparatedDMFiniteType G)
    (P : Over S) [IsProjective P.hom] (hP : IsSeparatedDMFiniteType Rep(P))
    (f : StackOver.Hom M Rep(P)) (hf : IsProperMorphismDMStacks hM hP f)
    (ρ : StackOver.Hom M G) :
    dmFiniteTypeProperStacks.IsProperStack M ∧ IsProperMorphismDMStacks hM hG ρ := by
  have hp := properDMStack_hom_isProper hP (baseStackL_dm ℂ)
    (schemeStackOver_isProper P) (toBaseHomL Rep(P))
  have hw : (show M.toOver ⟶ (baseStackL S).toOver from f ≫ toBaseHomL Rep(P)).left = M.toBase := by
    change f.left.vcomp (toBaseHomL Rep(P)).left = _
    rw [toBaseHomL_left]
    exact Over.w f
  have h := isProperStack_of_isProperMorphismDMStacks_toBase hM (baseStackL_dm ℂ)
    (dmStackProperComposition hM hP (baseStackL_dm ℂ) f (toBaseHomL Rep(P)) hf hp) hw
  exact ⟨h, properDMStack_hom_isProper hM hG h ρ⟩

theorem bigJFixed_test_factor (A Y : Type) [TopologicalSpace A] [TopologicalSpace Y]
    [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (ht : ∀ (t : ℂˣ) (x : A), t • x = x) (Z : TopCat.{0}) (s n : ℕ)
    (ev : Fin n → C(A,Y)) (he : ∀ i (t : ℂˣ) (x : A), ev i (t • x) = t • ev i x)
    (g : C(Z,A)) (p : Z ⟶ borelApproximation PUnit.{1} s)
    (f : Fin n → (Z ⟶ borelApproximation Y s))
    (h : ∀ i (w : Z), ∃ v : {v : Fin (s+1) → ℂ // v ≠ 0},
      f i w = Quotient.mk _ (v, ev i (g w)) ∧ p w = Quotient.mk _ (v, PUnit.unit)) :
    ∃ r : Z ⟶ borelApproximation A s,
      (∀ i, f i = r ≫ borelApproximationMap (ev i) (he i) s) ∧
      (∀ w : Z, ∃ v : {v : Fin (s+1) → ℂ // v ≠ 0},
        r w = Quotient.mk _ (v, g w) ∧ p w = Quotient.mk _ (v, PUnit.unit)) := by
  let B := borelApproximation PUnit.{1}
  let M := borelApproximation A
  let V := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)
  let qB : V × PUnit.{1} → B s := fun z =>
    TauCeti.BalancedProduct.mk ℂˣ z.1 z.2
  have hqB : IsOpenQuotientMap qB := by
    change IsOpenQuotientMap
      (Quotient.mk (MulAction.orbitRel ℂˣ (V × PUnit.{1})))
    exact MulAction.isOpenQuotientMap_quotientMk
  let swapPt : V × A ≃ₜ (V × PUnit.{1}) × A :=
    { toFun := fun z => ((z.1, PUnit.unit), z.2)
      invFun := fun z => (z.1.1, z.2)
      left_inv := by rintro ⟨v, x⟩; rfl
      right_inv := by rintro ⟨⟨v, y⟩, x⟩; cases y; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hswapPt : IsOpenQuotientMap swapPt := ⟨swapPt.surjective, swapPt.continuous, swapPt.isOpenMap⟩
  let Q : V × A → B s × A := (Prod.map qB id) ∘ swapPt
  have hQ : IsOpenQuotientMap Q := by
    exact (hqB.prodMap IsOpenQuotientMap.id).comp hswapPt
  let liftA : B s × A → M s := fun z =>
    TauCeti.BalancedProduct.mapRight (fun _ : PUnit.{1} => z.2)
      (fun t _ => (ht t z.2).symm) z.1
  have hgQ : liftA ∘ Q = fun z : V × A =>
      TauCeti.BalancedProduct.mk ℂˣ z.1 z.2 := by
    funext z
    rcases z with ⟨v, x⟩
    change TauCeti.BalancedProduct.mapRight (fun _ : PUnit.{1} => x)
      (fun t _ => (ht t x).symm)
      (TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit) = _
    rw [TauCeti.BalancedProduct.mapRight_mk]
  have hgcont : Continuous liftA := by
    apply hQ.isQuotientMap.continuous_iff.mpr
    rw [hgQ]
    exact continuous_quotient_mk'
  have hg_mk (v : V) (x : A) :
      liftA (TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit, x) =
        TauCeti.BalancedProduct.mk ℂˣ v x := by
    change TauCeti.BalancedProduct.mapRight (fun _ : PUnit.{1} => x)
      (fun t _ => (ht t x).symm) (TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit) = _
    rw [TauCeti.BalancedProduct.mapRight_mk]
  let r : Z ⟶ borelApproximation A s := TopCat.ofHom
    ⟨fun z => liftA (p z, g z), hgcont.comp (p.hom.continuous.prodMk g.continuous)⟩
  have hr (z : Z) (v : V) (hv : p z = TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit) :
      r z = TauCeti.BalancedProduct.mk ℂˣ v (g z) := by
    change liftA (p z, g z) = _
    rw [hv, hg_mk]
  refine ⟨r, ?_, ?_⟩
  · intro i
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    obtain ⟨v, hi, hv⟩ := h i z
    change f i z = borelApproximationMap (ev i) (he i) s (r z)
    rw [hr z v hv, borelApproximationMap_mk]
    exact hi
  · intro z
    obtain ⟨⟨v, u⟩, hv⟩ := Quotient.exists_rep (p z)
    cases u
    exact ⟨v, hr z v hv.symm, hv.symm⟩

def bigJFixed_mapped_cover
    (ρ : T ⟶ T) (X₀ : AffineEquivariantDMStack ℂ 1)
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (X : AffineEquivariantDMStack ℂ 1) (inc : (trivialEquivariantDMStack F hF 1).action.action ⟶ X.action.action)
    (_hi : IsProperMorphismDMStacks hF X.isDM
      (coherentActionUnderlyingMap T F (trivialEquivariantDMStack F hF 1).action X.stack X.action inc))
    (k0 s : ℕ) (hc : X₀.toStackOver.chowDimension - (k0 : ℤ) < ((s+1 : ℕ) : ℤ))
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2) (StackOver.ofAlgSpace U))
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {n : ℕ} (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation Y s) (borelApproximation PUnit.{1} s))
    (dCov : ℕ) (ev : Fin n → C(complexAlgebraicSpaceRealization.obj U,Y)) : Prop :=
    let FF := trivialEquivariantDMStack F hF 1
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) (k0 : ℤ) X₀.toStackOver.chowDimension (s+1) hc
    ∀ heq : a₀.mixed (qMap X₀) = D.M PUnit.unit,
    let A := complexAlgebraicSpaceRealization.obj U
    letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    let W := a₀.mixed (qMap X₀)
    let hW := (X₀.comparisons (k0 : ℤ)).mixedDM a₀
    ∀ (a : EdidinGrahamStablePair (K := ℂ) 1 (k0 : ℤ) X.toStackOver.chowDimension)
      (hs : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - (k0 : ℤ) < (a.codim : ℤ))
      (_hr : 1 ≤ a.pair.dimension),
    let aF : EdidinGrahamStablePair (K := ℂ) 1 (k0 : ℤ) (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension :=
      ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩
    let H := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
      F X.stack (trivialEquivariantDMStack F hF 1).action X.action hF X.isDM inc
    let M := a.mixed (stackActionQuotientForget T X.stack X.action)
    let f := stackActionMixedQuotientMapAlong T F (trivialEquivariantDMStack F hF 1).action a.classifying X.stack X.action inc
    ∀ (g : a.pair.quotient ⟶ a₀.pair.quotient) (q : StackOver.Hom M W)
      (_hq : IsProperMorphismDMStacks H.2.1 hW q),
      a.pair.dimension = s+1 → Nonempty (a.pair.quotient ≅ a₀.pair.quotient) →
      IsFinite g.left → Flat g.left → 0 < dCov → Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left dCov →
      IsTwoCartesian (StackOver.twoFibreProductSnd (qMap X) a.classifying).left q.left
        (schemeStackMap g.left) (StackOver.twoFibreProductSnd (qMap X₀) a₀.classifying).left →
      (∃ (c : X₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
          (stackActionQuotientSliceStack T X₀.stack X₀.action).val).action)
        (D : StackOver.Hom (stackActionQuotient T X.stack X.action)
          (stackActionQuotient T X₀.stack X₀.action)),
        IsTorsorQuotientCoconeEvaluationId T X₀.stack
          (stackActionQuotientSliceStack T X₀.stack X₀.action) X₀.action c (𝟙 _) ∧
        HEq (stackActionQuotientChangeGroupMap T ρ X₀.stack X₀.action c) D ∧
        Nonempty ((q.left ≫ (a₀.toQuotient (qMap X₀)).left :
          M.X.toSchPseudofunctor ⟶ (stackActionQuotient T X₀.stack X₀.action).X.toSchPseudofunctor) ≅
          (a.toQuotient (qMap X)).left ≫ D.left)) →
    let MF := aF.mixed (qMap FF)
    let ρF := trivialActionMixedProjection 1 F hdesc aF
    let bF := StackOver.twoFibreProductSnd (qMap FF) aF.classifying
    let fP : StackOver.Hom MF Rep(D.P) :=
      ((f ≫ q) ≫ eqToHom (congrArg StackOver.toOver heq)) ≫ D.ev PUnit.unit
    ∃ (gP : a.pair.quotient ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec s ℂ))
      (pF : StackOver.Hom MF (projStack ℂ s)), IsFinite gP.left ∧ Flat gP.left ∧
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank gP.left dCov ∧
      pF.left = bF.left.vcomp (schemeStackMap gP.left) ∧
      ∀ (Z : Over S) [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left]
        [IsProjective Z.hom] [SmoothOfRelativeDimension (k0+s) Z.hom]
        [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
        (u : StackOver.Hom Rep(Z) MF),
        ∃ (c : Z ⟶ D.P) (a : (Over.post AlgSpace.ofScheme).obj Z ⟶ U)
          (l : Z ⟶ (standardProjectiveO1 s).1),
          schemeStackMap c.left = u.left.vcomp fP.left ∧
          HodgeAtoms.Stack.ofPresheafHom a.left.hom = (u.left.vcomp ρF.left).vcomp π.left ∧
          schemeStackMap l.left = u.left.vcomp pF.left ∧
          (∀ i (w : ComplexPoint Z), ∃ v : {v : Fin (s+1) → ℂ // v ≠ 0},
            D.pr i (Point.map c w) = Quotient.mk _ (v, ev i ((complexAlgebraicSpaceSchemeMap Z a).hom w)) ∧
            D.p (Point.map c w) = Quotient.mk _ (v, PUnit.unit)) ∧
          (∀ w : ComplexPoint Z, Point.map l w = standardProjectiveComplexPointMap s
            (finiteModelProjectiveProjection PUnit.{1} s (D.p (Point.map c w))))

end HodgeAtoms
