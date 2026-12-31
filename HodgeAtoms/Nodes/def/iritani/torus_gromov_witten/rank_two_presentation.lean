module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.standard
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology.Singular CartesianMonoidalCategory
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- A fixed mixed cone and its evaluation product in standard rank-two coordinates. -/
def IsRankTwoStagePresentation
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (ρ : G ⟶ T) (n s : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ))
    [MulAction (Bool → ℂˣ) (ComplexPoint X.over)]
    (D : FiniteBorelDescendantStage PUnit.{1} n (2*s) (2*(2*s))
      (torusBorelApproximation Bool (ComplexPoint X.over) s)
      (torusBorelApproximation Bool PUnit.{1} s)) :=
    let a := mkStandardStablePair (k := ℂ) (r := 2) v d (s + 1) hc
    let B := a.pair.quotient
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget G M.stack M.action
    let A := schemeActionEquivariantChowStack T X.over ρ
    let z := stackActionQuotientForget G A.stack A.action
    let U := a.pair.torsorObject.E
    letI := a.pair.torsorObject.act
    let π := a.pair.torsorObject.π
    let N := torusBorelApproximation Bool PUnit.{1} s
    let Z := torusBorelApproximation Bool (ComplexPoint X.over) s
    fun (hM : IsSeparatedDMFiniteType (a.mixed q)) (base : StackOver S)
      (smooth : SmoothAlgebraicStackOfDimension base ((2 * s : ℕ) : ℤ))
      (f : StackOver.Hom (a.mixed q) base)
      (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
      (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀) =>
    ∃ (Y : Over B.left) (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map B.hom).obj Y),
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (G).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y cover ∧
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
        (∀ (g : 𝟙_ (Over S) ⟶ (G).X) (z : ComplexPoint U),
          u (lift g z ≫ γ[(G).X, U]) =
            (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
              ⟨finTwoEquiv.symm i⟩) • u z) ∧
        (∀ z : ComplexPoint U, eB (z ≫ π) = TauCeti.BalancedProduct.mk (Bool → ℂˣ) (u z) PUnit.unit ∧
          ∀ x : ComplexPoint X.over, eY (lift z x ≫ cover) =
            TauCeti.BalancedProduct.mk (Bool → ℂˣ) (u z) x) ∧
        homologyMap ℂ (2*(2*s)) (TopCat.ofHom eB.toContinuousMap)
          (qToCHomology _ _ (rationalFundamentalClass (2*s) B)) =
          @coefficientFundamentalClass ℂ _ (2*(2*s)) N _ h b c o ∧
    let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y)
    let p₀ : P ⟶ B := Over.homMk (∏ᶜ fun _ : Fin n => Y).hom rfl
    let p : TopCat.of (ComplexPoint P) ⟶ N :=
      TopCat.ofHom ⟨fun x => eB (Point.map p₀ x), eB.continuous.comp (Point.continuous_map p₀)⟩
    let pr (i : Fin n) : TopCat.of (ComplexPoint P) ⟶ Z :=
      let l := (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i)
      TopCat.ofHom ⟨fun x => eY (Point.map l x), eY.continuous.comp (Point.continuous_map l)⟩
    let br : StackOver.Hom (schemeOverStack B) (schemeOverStack B) :=
      StackOver.Hom.mk' (Pseudofunctor.StrongTrans.id (schemeStack B.left).toSchPseudofunctor)
        (fun _ _ => rfl)
    let m := (r₀ : ℤ) - r₁
    ∃ (rep : A.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
      (yr : StackOver.Hom (a.mixed z) (schemeOverStack ((Over.map B.hom).obj Y)))
      (hP : IsSeparatedDMFiniteType (schemeOverStack P))
      (ev : StackOver.Hom (a.mixed q) (schemeOverStack P)),
      MixedAssociatedBundleQuotientChart a A.stack A.action X.over ((Over.map B.hom).obj Y)
        rep cover yr ∧
      IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev ∧
      D.charts = b ∧ HEq D.orientation o ∧
      D.P = P ∧ HEq D.p p ∧ HEq D.pr pr ∧
      ∀ c, D.v c = m ∧ D.M c = a.mixed q ∧ D.E c = H.presentation.bundle ∧
        HEq (D.bundle c) H.presentation.projection ∧ D.rank c = r₁ ∧ HEq (D.ev c) ev ∧
        HEq (D.cone c) (closedSubstackFundamentalChowClass H.presentation.bundle
          H.presentation.bundleDM (H.presentation.cone.subcone.inverseImage
            H.presentation.quotient.left) (m + (2 * s : ℕ) + r₁))

end HodgeAtoms
