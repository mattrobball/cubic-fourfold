module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage.coefficient_eq_of_virtual_class.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_smul
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Heterogeneously equal `BehrendFantechiConeWitness`es over the same smooth base (with equal
dimension expressions `b₁ = b₂`) have equal `behrendFantechiVirtualClass` up to
`rationalChowReindex`. -/
theorem behrendFantechiVirtualClass_eq_of_heq_witness
    {X B : StackOver S} {b₁ b₂ : ℤ} (hb : b₁ = b₂)
    (hX : IsSeparatedDMFiniteType X)
    (hB₁ : SmoothAlgebraicStackOfDimension B b₁)
    (hB₂ : SmoothAlgebraicStackOfDimension B b₂)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB₁.1)
    {r₁ r₀ : ℕ}
    (H₁ : BehrendFantechiConeWitness hX hB₁ p E r₁ r₀)
    (H₂ : BehrendFantechiConeWitness hX hB₂ p E r₁ r₀)
    (hHEq : HEq H₁ H₂) :
    behrendFantechiVirtualClass hX hB₁ p E H₁ =
      rationalChowReindex (by omega : b₂ + (r₀ : ℤ) - r₁ = b₁ + (r₀ : ℤ) - r₁)
        (behrendFantechiVirtualClass hX hB₂ p E H₂) := by
  subst hb
  have hBeq : hB₁ = hB₂ := Subsingleton.elim _ _
  subst hBeq
  cases eq_of_heq hHEq
  exact (rationalChowReindex_rfl (X := X.X) _).symm

/-- Conditional same-stage uniqueness for a single class `β`: if any two
`IsMixedStableMapObstructionArrow`s on the standard stable pair over the same algebraic associated
bundle have equal `behrendFantechiVirtualClass`, then any two geometric Borel stages for
`(Y, n, β, s)` yield the same singleton finite Borel descendant coefficient. -/
theorem isGeometricStableMapBorelStage_coefficient_eq_of_mixed_virtualClass_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ)
    (stage₁ stage₂ : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s))
    (h₁ : IsGeometricStableMapBorelStage Y n β s stage₁)
    (h₂ : IsGeometricStableMapBorelStage Y n β s stage₂) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let j := M.chowDimension + 1
    let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
    let hM := (X.comparisons j).mixedDM a
    (∀ (Z : Over a.pair.quotient.left)
        (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z)
        (_ : letI := a.pair.torsorObject.act
          IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
            (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
            a.pair.torsorObject.π Z cover)
        (smooth : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (s : ℤ))
        (f₁ f₂ : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
        (E₁ : RelativePerfectObstructionTheory f₁.left hM.1 smooth.1)
        (E₂ : RelativePerfectObstructionTheory f₂.left hM.1 smooth.1)
        (r₁₁ r₀₁ r₁₂ r₀₂ : ℕ)
        (H₁ : BehrendFantechiConeWitness hM smooth f₁ E₁ r₁₁ r₀₁)
        (H₂ : BehrendFantechiConeWitness hM smooth f₂ E₂ r₁₂ r₀₂)
        (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) smooth f₁ E₁)
        (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) smooth f₂ E₂)
        (hdeg : (s : ℤ) + (r₀₁ : ℤ) - r₁₁ = (s : ℤ) + (r₀₂ : ℤ) - r₁₂),
        behrendFantechiVirtualClass hM smooth f₁ E₁ H₁ =
          rationalChowReindex hdeg.symm (behrendFantechiVirtualClass hM smooth f₂ E₂ H₂)) →
    ∀ {D₀ : Type*} [Zero D₀] (d₀ : D₀)
      (gamma : Fin n → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
      (k : Fin n → ℕ),
      finiteBorelDescendantCoefficient d₀ (Finset.univ : Finset PUnit.{1})
          (fun _ => d₀) (fun _ => True) (by intro _; simp)
          (stage₁.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1)) gamma k =
        finiteBorelDescendantCoefficient d₀ (Finset.univ : Finset PUnit.{1})
          (fun _ => d₀) (fun _ => True) (by intro _; simp)
          (stage₂.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1)) gamma k := by
  intro hT X M q D j a hM hMixedUnique D₀ _ d₀ gamma k
  obtain ⟨actS₁, hactS₁, m₁, E₁, r₁₁, r₀₁, A₁, H₁, hNat₁, hRanks₁, hVdim₁, hDesc₁, hDim₁,
    hB₁, H'₁, hHEq₁, hStage₁⟩ := IsGeometricStableMapBorelStage.unfold Y n β s stage₁ h₁
  obtain ⟨actS₂, hactS₂, m₂, E₂, r₁₂, r₀₂, A₂, H₂, hNat₂, hRanks₂, hVdim₂, hDesc₂, hDim₂,
    hB₂, H'₂, hHEq₂, hStage₂⟩ := IsGeometricStableMapBorelStage.unfold Y n β s stage₂ h₂
  obtain ⟨Z, cover, hAss⟩ := hNat₁.exists_associated_bundle hRanks₁ hDesc₁ a
  have hArr₁_raw := hNat₁.mixed_arrow hRanks₁ hDesc₁ a Z cover hAss
  have hArr₂_raw := hNat₂.mixed_arrow hRanks₂ hDesc₂ a Z cover hAss
  have hBeq : hB₁ = hB₂ := Subsingleton.elim _ _
  subst hBeq
  have hbdim : (0 : ℤ) + a.pair.dimension - 1 = (s : ℤ) := by
    have : (a.pair.dimension : ℤ) = (s : ℤ) + 1 := by exact_mod_cast hDim₁
    omega
  have hArr₁ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
      (a.mixed D.baseAction) hB₁ (A₁.diagram.stage a) (A₁.stage a) := by
    have hGen : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂)
        (sm₁ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d₁)
        (sm₂ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d₂)
        (f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
        (E : RelativePerfectObstructionTheory f.left hM.1 sm₁.1),
        IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) sm₁ f E →
        IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) sm₂ f E := by
      rintro d₁ _ rfl sm₁ sm₂ f E hA
      have : sm₁ = sm₂ := Subsingleton.elim _ _
      subst this
      exact hA
    exact hGen _ _ hbdim (A₁.stageBase a) hB₁ (A₁.diagram.stage a) (A₁.stage a) hArr₁_raw
  have hArr₂ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
      (a.mixed D.baseAction) hB₁ (A₂.diagram.stage a) (A₂.stage a) := by
    have hGen : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂)
        (sm₁ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d₁)
        (sm₂ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d₂)
        (f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
        (E : RelativePerfectObstructionTheory f.left hM.1 sm₁.1),
        IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) sm₁ f E →
        IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) sm₂ f E := by
      rintro d₁ _ rfl sm₁ sm₂ f E hA
      have : sm₁ = sm₂ := Subsingleton.elim _ _
      subst this
      exact hA
    exact hGen _ _ hbdim (A₂.stageBase a) hB₁ (A₂.diagram.stage a) (A₂.stage a) hArr₂_raw
  have hdeg : (s : ℤ) + (r₀₁ : ℤ) - r₁₁ = (s : ℤ) + (r₀₂ : ℤ) - r₁₂ := by omega
  have hvir : behrendFantechiVirtualClass hM hB₁ (A₁.diagram.stage a) (A₁.stage a) H'₁ =
      rationalChowReindex hdeg.symm
        (behrendFantechiVirtualClass hM hB₁ (A₂.diagram.stage a) (A₂.stage a) H'₂) :=
    hMixedUnique Z cover hAss hB₁ (A₁.diagram.stage a) (A₂.diagram.stage a)
      (A₁.stage a) (A₂.stage a) r₁₁ r₀₁ r₁₂ r₀₂ H'₁ H'₂ hArr₁ hArr₂ hdeg
  exact isStableMapAssociatedBorelStage_coefficient_eq_of_virtualClass_eq
    Y n β (v := j) (d := M.chowDimension) (s := s) (by dsimp [j]; omega)
    stage₁ stage₂ hM (a.mixed D.baseAction) (a.mixed D.baseAction) hB₁ hB₁
    (A₁.diagram.stage a) (A₂.diagram.stage a) (A₁.stage a) (A₂.stage a)
    r₁₁ r₀₁ r₁₂ r₀₂ H'₁ H'₂ hStage₁ hStage₂ hdeg hvir d₀ gamma k

/-- Fiberwise version of `isGeometricStableMapBorelStage_coefficient_eq_of_mixed_virtualClass_unique`
summed over `representedStableMapNumericalFiber Y d`. -/
theorem isGeometricStableMapBorelStage_fiber_coefficient_eq_of_mixed_virtualClass_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (s : ℕ)
    (stage₁ stage₂ : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s))
    (h₁ : ∀ c : representedStableMapNumericalFiber Y d,
      IsGeometricStableMapBorelStage Y n c.val.2 s (stage₁.reindex (fun _ : PUnit.{1} => c)))
    (h₂ : ∀ c : representedStableMapNumericalFiber Y d,
      IsGeometricStableMapBorelStage Y n c.val.2 s (stage₂.reindex (fun _ : PUnit.{1} => c)))
    (hMixedUnique : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)),
      let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
      let M := X.toStackOver
      let q := stackActionQuotientForget T X.stack X.action
      let D := absoluteEdidinGrahamMixedSpaces q
      let j := M.chowDimension + 1
      let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
      let hM := (X.comparisons j).mixedDM a
      ∀ (Z : Over a.pair.quotient.left)
        (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z)
        (_ : letI := a.pair.torsorObject.act
          IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
            (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
            a.pair.torsorObject.π Z cover)
        (smooth : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (s : ℤ))
        (f₁ f₂ : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
        (E₁ : RelativePerfectObstructionTheory f₁.left hM.1 smooth.1)
        (E₂ : RelativePerfectObstructionTheory f₂.left hM.1 smooth.1)
        (r₁₁ r₀₁ r₁₂ r₀₂ : ℕ)
        (H₁ : BehrendFantechiConeWitness hM smooth f₁ E₁ r₁₁ r₀₁)
        (H₂ : BehrendFantechiConeWitness hM smooth f₂ E₂ r₁₂ r₀₂)
        (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) smooth f₁ E₁)
        (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) smooth f₂ E₂)
        (hdeg : (s : ℤ) + (r₀₁ : ℤ) - r₁₁ = (s : ℤ) + (r₀₂ : ℤ) - r₁₂),
        behrendFantechiVirtualClass hM smooth f₁ E₁ H₁ =
          rationalChowReindex hdeg.symm (behrendFantechiVirtualClass hM smooth f₂ E₂ H₂))
    (gamma : Fin n → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
    (k : Fin n → ℕ) :
    finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) stage₁ gamma k =
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) stage₂ gamma k := by
  rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex,
    finiteBorelDescendantCoefficient_eq_sum_singleton_reindex]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := isGeometricStableMapBorelStage_coefficient_eq_of_mixed_virtualClass_unique
    Y n c.val.2 s
    (stage₁.reindex (fun _ : PUnit.{1} => c))
    (stage₂.reindex (fun _ : PUnit.{1} => c))
    (h₁ c) (h₂ c) (hMixedUnique c.val.2) d gamma k
  simpa only [FiniteBorelDescendantStage.reindex_reindex] using hc

/-- Conditional closure of `geometricBorelDescendantValue_smul` from virtual-class uniqueness for
`IsMixedStableMapObstructionArrow` on the standard rank-one stable pair. -/
theorem geometricBorelDescendantValue_smul_of_mixed_virtualClass_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (v : Fin n → H)
      (a : Fin n → ℕ) (i : Fin n) (r p : Polynomial ℂ),
      (∀ (s : ℕ)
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
            rationalChowReindex hdeg.symm (behrendFantechiVirtualClass hM smooth f₂ E₂ H₂)) →
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d (Function.update v i (r • v i)) a (r * p) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro n d v a i r p hMixedUnique hp
  exact geometricBorelDescendantValue_smul_of_stage_unique Y n d v a i r p
    (fun s stage₁ stage₂ h₁ h₂ gamma =>
      isGeometricStableMapBorelStage_fiber_coefficient_eq_of_mixed_virtualClass_unique
        Y n d s stage₁ stage₂ h₁ h₂ (hMixedUnique s) gamma a)
    hp

end HodgeAtoms
