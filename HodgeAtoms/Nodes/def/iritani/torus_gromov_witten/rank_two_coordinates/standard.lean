module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.chart
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_orientation
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_basic
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_dimension.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.api
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- In every rank the standard base at positive level is integral, smooth of
the expected dimension, and projective. -/
theorem standardPairBaseGeometry (r s : ℕ) (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := r) v d (s + 1) hc
    let B := a.pair.quotient
    AlgebraicGeometry.IsIntegral B.left ∧ SmoothOfRelativeDimension (r*s) B.hom ∧
      AlgebraicGeometry.IsProjective B.hom := by
  intro a B
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  let := a.pair.action
  let := a.pair.torsorObject.act
  have hT := a.pair.torsorObject.isTorsor
  have : Nonempty a.pair.openTorsor.E.left :=
    edidinGrahamGoodPair_openTorsor_nonempty (K := ℂ) (t := r) (Nat.succ_pos s) a.pair
  have : AlgebraicGeometry.IsIntegral U.left := by
    change AlgebraicGeometry.IsIntegral a.pair.openTorsor.E.left
    have : AlgebraicGeometry.IsIntegral (Over.mk
        ((AffineSpace (ULift.{0} (Fin a.pair.dimension)) S) ↘ S)).left := by
      change AlgebraicGeometry.IsIntegral (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S)
      infer_instance
    have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
    exact AlgebraicGeometry.isIntegral_of_isOpenImmersion a.pair.openTorsor.eps.left
  have : Flat π.left := hT.isFlat
  have surj : Surjective π.left := hT.isSurjective
  have : IsReduced B.left := Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective π.left
  have : IrreducibleSpace B.left := surj.surj.irreducibleSpace π.left.continuous
  refine ⟨AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced B.left, ?_,
    mkStandardStablePair_quotient_isProjective r v d (s+1) hc⟩
  have h := pair_quotient_smoothOfRelativeDimension r a
  have he : a.pair.dimension - r = r*s := by
    dsimp only [a]
    rw [mkStandardStablePair_dimension, max_eq_left (by omega), Nat.mul_succ, Nat.add_sub_cancel]
  rw [he] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Standard pair coordinates provide compatible base and target charts and
a fundamental class identification on the rank-two base. -/
theorem standardPairRankTwoCharts (s : ℕ) (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ))
    (X : SmoothProjectiveComplexVariety) [ModObj (G₂).X X.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint X.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint X.over)]
    (hAct : ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (x : ComplexPoint X.over),
      (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
        ⟨finTwoEquiv.symm i⟩) • x = lift g x ≫ γ[(G₂).X, X.over]) :
    let a := mkStandardStablePair (k := ℂ) (r := 2) v d (s + 1) hc
    let B := a.pair.quotient
    let U := a.pair.torsorObject.E
    letI := a.pair.torsorObject.act
    let π := a.pair.torsorObject.π
    let N := torusBorelApproximation Bool PUnit.{1} s
    ∀ (Y : Over B.left) (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y),
      IsAlgebraicAssociatedBundle γ[(G₂).X, U] γ[(G₂).X, X.over] π Y cover →
      letI := a.pair.action
      letI := (standardPairBaseGeometry 2 s v d hc).1
      letI := (standardPairBaseGeometry 2 s v d hc).2.1
      letI := (standardPairBaseGeometry 2 s v d hc).2.2
      ∃ (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 2) × ULift.{0} (Fin (s+1)))
        (u : ComplexPoint U ≃ₜ TorusVectors Bool s)
        (eB : ComplexPoint B ≃ₜ N)
        (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ torusBorelApproximation Bool (ComplexPoint X.over) s)
        (h : T2Space N) (c : CompactSpace N) (b : ChartedSpace (Fin (2*(2*s)) → ℝ) N)
        (o : @TauCeti.HomologicalOrientation N (Fin (2*(2*s)) → ℝ) _ h _ _ _ b (2*(2*s))),
        (∀ (z : ComplexPoint U) i k, (u z i).val k =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((z ≫ a.pair.openTorsor.eps).left.appTop
            (AffineSpace.coord S (labels.symm (⟨finTwoEquiv.symm i⟩, ⟨k⟩))))) ∧
        (∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (z : ComplexPoint U),
          u (lift g z ≫ γ[(G₂).X, U]) =
            (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
              ⟨finTwoEquiv.symm i⟩) • u z) ∧
        (∀ z : ComplexPoint U, eB (z ≫ π) = TauCeti.BalancedProduct.mk (Bool → ℂˣ) (u z) PUnit.unit ∧
          ∀ x : ComplexPoint X.over, eY (lift z x ≫ cover) =
            TauCeti.BalancedProduct.mk (Bool → ℂˣ) (u z) x) ∧
        homologyMap ℂ (2*(2*s)) (TopCat.ofHom eB.toContinuousMap)
          (qToCHomology _ _ (rationalFundamentalClass (2*s) B)) =
          @coefficientFundamentalClass ℂ _ (2*(2*s)) N _ h b c o := by
  intro a B U π N Y cover hy
  let := a.pair.torsorObject.act
  let := a.pair.action
  have : AlgebraicGeometry.IsIntegral B.left := (standardPairBaseGeometry 2 s v d hc).1
  have : SmoothOfRelativeDimension (2*s) B.hom := (standardPairBaseGeometry 2 s v d hc).2.1
  have : AlgebraicGeometry.IsProjective B.hom := (standardPairBaseGeometry 2 s v d hc).2.2
  have : IsFppfGTorsor (G := (G₂).X) π := a.pair.torsorObject.isTorsor
  have : AlgebraicGeometry.IsProjective ((Over.map B.hom).obj Y).hom :=
    (torusBorelAssociatedBundle_properties X hc a rfl Y cover hy).2.2.2.2.2.2
  obtain ⟨labels,u,hu,heq⟩ := mkStandardStablePair_rankTwo_coordinates v d s hc
  have he : ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (z : ComplexPoint U),
      u (lift g z ≫ γ[(G₂).X, U]) =
        (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
          ⟨finTwoEquiv.symm i⟩) • u z := by
    intro g z
    simp only [SeidelVarietyHelpers.torusPt_apply]
    exact heq g z
  obtain ⟨eB,eY,hchart⟩ := exists_rankTwoAssociatedBundleChart s U B π u he X hAct Y cover hy
  obtain ⟨h,c,b,o,ho⟩ := exists_rankTwoOrientation (2*s) B N eB
  exact ⟨labels,u,eB,eY,h,c,b,o,hu,he,hchart,ho⟩

end HodgeAtoms
