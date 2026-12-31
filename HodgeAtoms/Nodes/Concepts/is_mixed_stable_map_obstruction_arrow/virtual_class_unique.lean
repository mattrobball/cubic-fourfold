module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.rescaling
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.pullback_comparison.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.families.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- On a standard rank-one stage, two mixed obstruction theories of the stable-map stack that are
both given by the universal evaluation have the same virtual class, also when their structure maps
to the mixed base differ. -/
@[blueprint "mixed_stable_map_virtual_class_unique"]
theorem mixedStableMapVirtualClass_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ) :
    ∀ (s : ℕ)
        (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)),
        let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
        let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
        let M := X.toStackOver
        let q := stackActionQuotientForget T X.stack X.action
        let D := absoluteEdidinGrahamMixedSpaces q
        let j := M.chowDimension + 1
        let ap := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
        let hM := (X.comparisons j).mixedDM ap
        ∀ (Z : Over ap.pair.quotient.left)
          (cover : ap.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map ap.pair.quotient.hom).obj Z)
          (_ : letI := ap.pair.torsorObject.act
            IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := ap.pair.torsorObject.E))
              (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
              ap.pair.torsorObject.π Z cover)
          (smooth : SmoothAlgebraicStackOfDimension (ap.mixed D.baseAction) (s : ℤ))
          (f₁ f₂ : StackOver.Hom (ap.mixed q) (ap.mixed D.baseAction))
          (E₁ : RelativePerfectObstructionTheory f₁.left hM.1 smooth.1)
          (E₂ : RelativePerfectObstructionTheory f₂.left hM.1 smooth.1)
          (r₁₁ r₀₁ r₁₂ r₀₂ : ℕ)
          (H₁ : BehrendFantechiConeWitness hM smooth f₁ E₁ r₁₁ r₀₁)
          (H₂ : BehrendFantechiConeWitness hM smooth f₂ E₂ r₁₂ r₀₂)
          (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM
            (ap.mixed D.baseAction) smooth f₁ E₁)
          (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM
            (ap.mixed D.baseAction) smooth f₂ E₂)
          (hdeg : (s : ℤ) + (r₀₁ : ℤ) - r₁₁ = (s : ℤ) + (r₀₂ : ℤ) - r₁₂),
          behrendFantechiVirtualClass hM smooth f₁ E₁ H₁ =
            rationalChowReindex hdeg.symm (behrendFantechiVirtualClass hM smooth f₂ E₂ H₂) := by
  intro s β hT X M q D j ap hM Z cover hZ smooth f₁ f₂ E₁ E₂ r₁₁ r₀₁ r₁₂ r₀₂ H₁ H₂ ha₁ ha₂ hdeg
  obtain ⟨hY, Φ₁, hΦ₁, hn₁, p₀₁, mp₁, hBG, hBS, hCG, hCS, h₁⟩ :=
    (isMixedStableMapObstructionArrow_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ha₁
  obtain ⟨_, Φ₂, hΦ₂, hn₂, p₀₂, mp₂, _, _, _, _, h₂⟩ :=
    (isMixedStableMapObstructionArrow_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ha₂
  have hdim := pair_quotient_smoothOfRelativeDimension 1 ap
  let u := schemeStackMap ap.pair.quotient.hom
  have hs : ((ap.pair.dimension - 1 : ℕ) : ℤ) = s := by
    rw [show ap.pair.dimension = s + 1 from mkStandardStablePair_rankOne_dimension j M.chowDimension s _]
    simp
  have hB : SmoothAlgebraicStackOfDimension ⟨schemeStack ap.pair.quotient.left, u⟩ s := by
    rw [← hs]
    exact ⟨(schemeStack_isDeligneMumford _).isAlgebraicStack,
      schemeStack_smoothOver ap.pair.quotient.hom
        (SmoothOfRelativeDimension.smooth (ap.pair.dimension - 1) ap.pair.quotient.hom),
      smoothSchemeStack_hasDimensionAt ap.pair.quotient.hom hdim⟩
  let p : StackOver.Hom (ap.mixed q) ⟨schemeStack ap.pair.quotient.left, u⟩ :=
    StackOver.twoFibreProductSnd q ap.classifying
  obtain ⟨τ, hτ, flat, pure, hp, hid, ⟨e⟩⟩ :=
    exists_mixed_stable_map_rescaling Y n β hT ap Z cover hZ hM Φ₁ Φ₂ hΦ₁ hΦ₂ hn₁ hn₂
  have hc := IsStableMapSquareObstructionArrow.virtualClass_eq_of_pullback_comparison Z n
    ((n : ℤ) - 3 + s) u hM hB smooth p f₁ f₂ E₁ E₂ H₁ H₂ Φ₁ Φ₂ p₀₁ p₀₂ mp₁ mp₂
    hBG hBS hCG hCS τ hτ flat pure hp e.symm hdeg h₁ h₂
  rw [hc, hid]
  have cancel : ∀ {k l : ℤ} (h : k = l) (z : rationalChowGroup (ap.mixed q).X k),
      z = rationalChowReindex h.symm (rationalChowReindex h z) := by
    intro k l h z
    cases h
    rfl
  exact cancel hdeg _

end HodgeAtoms
