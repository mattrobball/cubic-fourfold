module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.stable_base
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.mixed_cartesian
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.coordinate
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.virtual_target
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.roof_map
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.families.api
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] stableMapObjectProperty_isClosed smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The quotient of a good pair, as a stack over the ground field, is smooth of the dimension of
the pair minus the rank of the torus. -/
theorem goodPairQuotient_smoothStack {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d) :
    SmoothAlgebraicStackOfDimension
      ⟨schemeStack a.pair.quotient.left, schemeStackMap a.pair.quotient.hom⟩
      ((a.pair.dimension - r : ℕ) : ℤ) := by
  have hdim := pair_quotient_smoothOfRelativeDimension r a
  exact ⟨(schemeStack_isDeligneMumford _).isAlgebraicStack,
    schemeStack_smoothOver a.pair.quotient.hom
      (SmoothOfRelativeDimension.smooth (a.pair.dimension - r) a.pair.quotient.hom),
    smoothSchemeStack_hasDimensionAt a.pair.quotient.hom hdim⟩

/-- Choose the source family from its obstruction arrow alone, so that the
two projections of a common mixed space use the same marked curves. -/
theorem mixedVirtualClass_roof_fixed_source
    (X : SmoothProjectiveComplexVariety) (G H : Grp (Over S))
    [ModObj G.X X.over] [ModObj H.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hG : IsSplitTorusOver G) (hH : IsSplitTorusOver H)
    {m r : ℕ} (σ : GT(m) ⟶ G) (ρ : GT(r) ⟶ H) (hm : m = 1 ∨ m = 2) (hr : r = 1 ∨ r = 2)
    {v d v' d' : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    (Y : Over a.pair.quotient.left) (Z : Over b.pair.quotient.left)
    (c : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (c' : b.pair.torsorObject.E ⊗ X.over ⟶ (Over.map b.pair.quotient.hom).obj Z)
    {K : Over S} {actU : K ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : K ⊗ X.over ⟶ X.over}
    (hassoc : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y c)
    (hsqA : IsPullback c.left (fst a.pair.torsorObject.E X.over).left Y.hom a.pair.torsorObject.π.left)
    (hsq : IsPullback c'.left (fst b.pair.torsorObject.E X.over).left Z.hom b.pair.torsorObject.π.left)
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E) (u : Y.left ⟶ Z.left)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hb₀ : b₀ ≫ b.pair.quotient.hom = a.pair.quotient.hom)
    (hu : IsPullback u Y.hom Z.hom b₀)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (hc : c.left ≫ u = (l ▷ X.over).left ≫ c'.left)
    {s : ℕ} (hs : SmoothOfRelativeDimension s b₀) :
    let M := stableMapEquivariantChowStack X G hG n β σ
    let N := stableMapEquivariantChowStack X H hH n β ρ
    let p := stackActionQuotientForget GT(m) M.stack M.action
    let q := stackActionQuotientForget GT(r) N.stack N.action
    ∀ (hA : IsSeparatedDMFiniteType (a.mixed p)) (hB : IsSeparatedDMFiniteType (b.mixed q))
      {base base' : StackOver S} {e e' : ℤ} (smooth : SmoothAlgebraicStackOfDimension base e)
      (smooth' : SmoothAlgebraicStackOfDimension base' e')
      (_ : e = ((b.pair.dimension - r : ℕ) : ℤ)) (_ : e' = ((a.pair.dimension - m : ℕ) : ℤ))
      (degree : e + s = e')
      (f₁ : StackOver.Hom (b.mixed q) base) (f₂ : StackOver.Hom (a.mixed p) base')
      (E₁ : RelativePerfectObstructionTheory f₁.left hB.1 smooth.1)
      (E₂ : RelativePerfectObstructionTheory f₂.left hA.1 smooth'.1)
      {r₁ r₀ s₁ s₀ : ℕ} (H₁ : BehrendFantechiConeWitness hB smooth f₁ E₁ r₁ r₀)
      (H₂ : BehrendFantechiConeWitness hA smooth' f₂ E₂ s₁ s₀)
      (hd : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁),
      IsMixedStableMapObstructionArrow X H hH ρ n β b Z c' hB base smooth f₁ E₁ →
      ∀ h₂ : IsMixedStableMapObstructionArrow X G hG σ n β a Y c hA base' smooth' f₂ E₂,
      let Φ := ((isMixedStableMapObstructionArrow_iff X G hG σ n β a Y c hA base' smooth' f₂ E₂).mp
        h₂).choose_spec.choose
      ∃ (Ψ : (b.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n))
        (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
          (StackOver.twoFibreProductSnd p a.classifying).left))
        (_ : Nonempty ((Ψ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅
          (StackOver.twoFibreProductSnd q b.classifying).left))
        (_ : IsNaturalMixedStableMap X G hG σ n β a Y c Φ)
        (_ : IsNaturalMixedStableMap X H hH ρ n β b Z c' Ψ)
        (α : sliceExtension (stableMapSlicePseudofunctor Y.hom n) ⟶
          sliceExtension (stableMapSlicePseudofunctor Z.hom n)),
        (let T := sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)
        let L := Pseudofunctor.CoGrothendieck.map α ⋙
          sliceExtensionTotalComparison (stableMapSlicePseudofunctor Z.hom n)
        ∃ R : L ⋙ Pseudofunctor.CoGrothendieck.forget (stableMapSlicePseudofunctor Z.hom n) ≅
          T ⋙ Pseudofunctor.CoGrothendieck.forget (stableMapSlicePseudofunctor Y.hom n) ⋙ Over.map b₀,
        (∀ x, (R.hom.app x).left ≫
            (sliceExtensionTotalComparisonProjection (stableMapSlicePseudofunctor Y.hom n)).hom.app x =
          (sliceExtensionTotalComparisonProjection (stableMapSlicePseudofunctor Z.hom n)).hom.app
            ((Pseudofunctor.CoGrothendieck.map α).obj x)) ∧
        ∃ k : ∀ x, (L.obj x).fiber.obj.of.obj.curve.total ≅ (T.obj x).fiber.obj.of.obj.curve.total,
        (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap (stableMapObjectProperty Z.hom n) (L.map f) ≫ (k y).hom =
          (k x).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty Y.hom n) (T.map f)) ∧
        ∀ x, (k x).hom ≫ (T.obj x).fiber.obj.of.obj.curve.toBase =
            (L.obj x).fiber.obj.of.obj.curve.toBase ≫ (R.hom.app x).left ∧
          (∀ i, (L.obj x).fiber.obj.of.obj.curve.marking i ≫ (k x).hom =
            (R.hom.app x).left ≫ (T.obj x).fiber.obj.of.obj.curve.marking i) ∧
          (L.obj x).fiber.obj.of.obj.map ≫ pullback.fst Z.hom (L.obj x).base.hom =
            (k x).hom ≫ (T.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (T.obj x).base.hom ≫ u) ∧
        ∃ (τ : StackOver.Hom (a.mixed p) (b.mixed q)) (flat : IsFlatMorphismDMStacks τ.left)
          (pure : IsPureRelativeDimensionDMStacks τ.left s)
          (t : (τ.left ≫ (StackOver.twoFibreProductSnd q b.classifying).left :
              (a.mixed p).X.toSchPseudofunctor ⟶ (schemeStack b.pair.quotient.left).toSchPseudofunctor) ≅
            (StackOver.twoFibreProductSnd p a.classifying).left ≫ schemeStackMap b₀),
          IsTwoCartesianWithCell (StackOver.twoFibreProductSnd q b.classifying).left
            (schemeStackMap b₀) τ.left (StackOver.twoFibreProductSnd p a.classifying).left t ∧
          Nonempty ((τ.left ≫ Ψ : (a.mixed p).X.toSchPseudofunctor ⟶
            sliceExtension (stableMapSlicePseudofunctor Z.hom n)) ≅ Φ ≫ α) ∧
        rationalChowReindex (X := (a.mixed p).X)
          (show e + (r₀ : ℤ) - r₁ + s = e' + s₀ - s₁ by omega)
          (rationalChowFlatPullback hA hB τ flat s pure _
            (behrendFantechiVirtualClass hB smooth f₁ E₁ H₁)) =
          behrendFantechiVirtualClass hA smooth' f₂ E₂ H₂ := by
  intro M N p q hA hB base base' e e' smooth smooth' he he' degree f₁ f₂ E₁ E₂
    r₁ r₀ s₁ s₀ H₁ H₂ hd h₁ h₂
  obtain ⟨hZs, Ψ, hΨb, hΨ, p₁, mp₁, hBG, hBS, hCG, hCS, sq₁⟩ :=
    (isMixedStableMapObstructionArrow_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h₁
  let data := (isMixedStableMapObstructionArrow_iff X G hG σ n β a Y c hA base' smooth' f₂ E₂).mp h₂
  have hYs : Smooth Y.hom := data.choose
  intro Φ
  obtain ⟨hΦb, hΦ, p₂, mp₂, hBG', hBS', hCG', hCS', sq₂⟩ := data.choose_spec.choose_spec
  have hsm : Smooth b₀ := SmoothOfRelativeDimension.smooth s b₀
  obtain ⟨α, ⟨R, hR, k, hkn, hk⟩, hvir⟩ := stableMapVirtualClass_targetChange Z Y b₀ u hu n
    b.pair.quotient.hom a.pair.quotient.hom hb₀
  have hbase := sliceToBase_of_totalComparison b₀ (stableMapSlicePseudofunctor Y.hom n)
    (stableMapSlicePseudofunctor Z.hom n) α R hR
  obtain ⟨f, ⟨i⟩, t, ht⟩ := naturalMixedStableMap_cartesian X G H n β hG hH σ ρ hr a b Y Z c c'
    hassoc hsqA hsq l u b₀ hu hl hm hc hA hB Φ Ψ hΦb hΨb hΦ hΨ α (eqToIso hbase) R hR k hkn hk
  obtain ⟨τ, rfl, flat, pure⟩ := exists_mixedRoof_map a b p q b₀ hb₀ hs f t ht
  have hBs := goodPairQuotient_smoothStack b
  have hAs := goodPairQuotient_smoothStack a
  rw [← he] at hBs
  rw [← he'] at hAs
  refine ⟨Ψ, hΦb, hΨb, hΦ, hΨ, α, ⟨R, hR, k, hkn, hk⟩, τ, flat, pure, t, ht, ⟨i⟩, ?_⟩
  exact hvir ((n : ℤ) - 3 + e) ((n : ℤ) - 3 + e') hB hBs smooth hA hAs smooth'
    (StackOver.twoFibreProductSnd q b.classifying) f₁ E₁
    (StackOver.twoFibreProductSnd p a.classifying) f₂ E₂ H₁ H₂ Ψ p₁ mp₁ Φ p₂ mp₂
    hBG hBS hCG hCS hBG' hBS' hCG' hCS' τ flat pure i t ht degree hd sq₁ sq₂

/-- For a map of good pairs with smooth map of quotients, there are natural families on the two
mixed stable map spaces, a change of target between them that keeps curves and marked points, and a
flat map of the mixed spaces that is the base change of the map of quotients, carries one family to
the other, and pulls the virtual class back to the virtual class. -/
theorem mixedVirtualClass_roof_families
    (X : SmoothProjectiveComplexVariety) (G H : Grp (Over S))
    [ModObj G.X X.over] [ModObj H.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hG : IsSplitTorusOver G) (hH : IsSplitTorusOver H)
    {m r : ℕ} (σ : GT(m) ⟶ G) (ρ : GT(r) ⟶ H) (hm : m = 1 ∨ m = 2) (hr : r = 1 ∨ r = 2)
    {v d v' d' : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    (Y : Over a.pair.quotient.left) (Z : Over b.pair.quotient.left)
    (c : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (c' : b.pair.torsorObject.E ⊗ X.over ⟶ (Over.map b.pair.quotient.hom).obj Z)
    {K : Over S} {actU : K ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : K ⊗ X.over ⟶ X.over}
    (hassoc : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y c)
    (hsqA : IsPullback c.left (fst a.pair.torsorObject.E X.over).left Y.hom a.pair.torsorObject.π.left)
    (hsq : IsPullback c'.left (fst b.pair.torsorObject.E X.over).left Z.hom b.pair.torsorObject.π.left)
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E) (u : Y.left ⟶ Z.left)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hb₀ : b₀ ≫ b.pair.quotient.hom = a.pair.quotient.hom)
    (hu : IsPullback u Y.hom Z.hom b₀)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (hc : c.left ≫ u = (l ▷ X.over).left ≫ c'.left)
    {s : ℕ} (hs : SmoothOfRelativeDimension s b₀) :
    let M := stableMapEquivariantChowStack X G hG n β σ
    let N := stableMapEquivariantChowStack X H hH n β ρ
    let p := stackActionQuotientForget GT(m) M.stack M.action
    let q := stackActionQuotientForget GT(r) N.stack N.action
    ∀ (hA : IsSeparatedDMFiniteType (a.mixed p)) (hB : IsSeparatedDMFiniteType (b.mixed q))
      {base base' : StackOver S} {e e' : ℤ} (smooth : SmoothAlgebraicStackOfDimension base e)
      (smooth' : SmoothAlgebraicStackOfDimension base' e')
      (_ : e = ((b.pair.dimension - r : ℕ) : ℤ)) (_ : e' = ((a.pair.dimension - m : ℕ) : ℤ))
      (degree : e + s = e')
      (f₁ : StackOver.Hom (b.mixed q) base) (f₂ : StackOver.Hom (a.mixed p) base')
      (E₁ : RelativePerfectObstructionTheory f₁.left hB.1 smooth.1)
      (E₂ : RelativePerfectObstructionTheory f₂.left hA.1 smooth'.1)
      {r₁ r₀ s₁ s₀ : ℕ} (H₁ : BehrendFantechiConeWitness hB smooth f₁ E₁ r₁ r₀)
      (H₂ : BehrendFantechiConeWitness hA smooth' f₂ E₂ s₁ s₀)
      (hd : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁),
      IsMixedStableMapObstructionArrow X H hH ρ n β b Z c' hB base smooth f₁ E₁ →
      IsMixedStableMapObstructionArrow X G hG σ n β a Y c hA base' smooth' f₂ E₂ →
      ∃ (Φ : (a.mixed p).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
        (Ψ : (b.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n))
        (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
          (StackOver.twoFibreProductSnd p a.classifying).left))
        (_ : Nonempty ((Ψ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅
          (StackOver.twoFibreProductSnd q b.classifying).left))
        (_ : IsNaturalMixedStableMap X G hG σ n β a Y c Φ)
        (_ : IsNaturalMixedStableMap X H hH ρ n β b Z c' Ψ)
        (α : sliceExtension (stableMapSlicePseudofunctor Y.hom n) ⟶
          sliceExtension (stableMapSlicePseudofunctor Z.hom n)),
        (let T := sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)
        let L := Pseudofunctor.CoGrothendieck.map α ⋙
          sliceExtensionTotalComparison (stableMapSlicePseudofunctor Z.hom n)
        ∃ R : L ⋙ Pseudofunctor.CoGrothendieck.forget (stableMapSlicePseudofunctor Z.hom n) ≅
          T ⋙ Pseudofunctor.CoGrothendieck.forget (stableMapSlicePseudofunctor Y.hom n) ⋙ Over.map b₀,
        (∀ x, (R.hom.app x).left ≫
            (sliceExtensionTotalComparisonProjection (stableMapSlicePseudofunctor Y.hom n)).hom.app x =
          (sliceExtensionTotalComparisonProjection (stableMapSlicePseudofunctor Z.hom n)).hom.app
            ((Pseudofunctor.CoGrothendieck.map α).obj x)) ∧
        ∃ k : ∀ x, (L.obj x).fiber.obj.of.obj.curve.total ≅ (T.obj x).fiber.obj.of.obj.curve.total,
        (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap (stableMapObjectProperty Z.hom n) (L.map f) ≫ (k y).hom =
          (k x).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty Y.hom n) (T.map f)) ∧
        ∀ x, (k x).hom ≫ (T.obj x).fiber.obj.of.obj.curve.toBase =
            (L.obj x).fiber.obj.of.obj.curve.toBase ≫ (R.hom.app x).left ∧
          (∀ i, (L.obj x).fiber.obj.of.obj.curve.marking i ≫ (k x).hom =
            (R.hom.app x).left ≫ (T.obj x).fiber.obj.of.obj.curve.marking i) ∧
          (L.obj x).fiber.obj.of.obj.map ≫ pullback.fst Z.hom (L.obj x).base.hom =
            (k x).hom ≫ (T.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (T.obj x).base.hom ≫ u) ∧
        ∃ (τ : StackOver.Hom (a.mixed p) (b.mixed q)) (flat : IsFlatMorphismDMStacks τ.left)
          (pure : IsPureRelativeDimensionDMStacks τ.left s)
          (t : (τ.left ≫ (StackOver.twoFibreProductSnd q b.classifying).left :
              (a.mixed p).X.toSchPseudofunctor ⟶ (schemeStack b.pair.quotient.left).toSchPseudofunctor) ≅
            (StackOver.twoFibreProductSnd p a.classifying).left ≫ schemeStackMap b₀),
          IsTwoCartesianWithCell (StackOver.twoFibreProductSnd q b.classifying).left
            (schemeStackMap b₀) τ.left (StackOver.twoFibreProductSnd p a.classifying).left t ∧
          Nonempty ((τ.left ≫ Ψ : (a.mixed p).X.toSchPseudofunctor ⟶
            sliceExtension (stableMapSlicePseudofunctor Z.hom n)) ≅ Φ ≫ α) ∧
        rationalChowReindex (X := (a.mixed p).X)
          (show e + (r₀ : ℤ) - r₁ + s = e' + s₀ - s₁ by omega)
          (rationalChowFlatPullback hA hB τ flat s pure _
            (behrendFantechiVirtualClass hB smooth f₁ E₁ H₁)) =
          behrendFantechiVirtualClass hA smooth' f₂ E₂ H₂ := by
  intro M N p q hA hB base base' e e' smooth smooth' he he' degree f₁ f₂ E₁ E₂
    r₁ r₀ s₁ s₀ H₁ H₂ hd h₁ h₂
  exact ⟨((isMixedStableMapObstructionArrow_iff X G hG σ n β a Y c hA base' smooth' f₂ E₂).mp h₂).choose_spec.choose,
    mixedVirtualClass_roof_fixed_source X G H n β hG hH σ ρ hm hr a b Y Z c c'
    hassoc hsqA hsq l u b₀ hb₀ hu hl hc hs hA hB smooth smooth' he he' degree f₁ f₂ E₁ E₂
    H₁ H₂ hd h₁ h₂⟩

end HodgeAtoms
