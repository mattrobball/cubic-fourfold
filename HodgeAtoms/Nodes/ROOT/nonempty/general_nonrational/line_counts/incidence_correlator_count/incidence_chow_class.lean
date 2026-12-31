module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Chow.Localization
import HodgeAtoms.Nodes.def.chow.restrict_eq_tauCeti
import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.caps_eq_subscheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair.restrict_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.cut2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Data.Finsupp.Weight


public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On `ℙ⁵_ℂ × ℙ⁵_ℂ`, open restriction to `(ℙ⁵ × ℙ⁵) ∖ Δ` is injective on `CH_6(ℙ⁵ × ℙ⁵)_ℚ`,
the open restriction of the fourfold bidegree intersection class
`c₁(𝒪(3,0)) ∩ c₁(𝒪(2,1)) ∩ c₁(𝒪(1,2)) ∩ c₁(𝒪(0,3)) ∩ [ℙ⁵ × ℙ⁵]` equals `[I]_6`, and consequently
any rational 6-cycle class restricting to `1 ⊗ [I]_6` equals `1 ⊗ α_CI`. -/
@[blueprint "incidence_correlator_count_incidence_chow_class"]
theorem incidence_correlator_count_incidence_chow_class
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let P5_std := (standardProjectiveO1 5).1
    let O1 := (standardProjectiveO1 5).2
    let W55 := pullback P5_std.hom P5_std.hom
    letI : W55.Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom⟩
    haveI : IsProper (W55 ↘ Spec (CommRingCat.of ℂ)) := standardProjectivePair_isProper 5 5
    haveI : IsLocallyNoetherian W55 :=
      LocallyOfFiniteType.isLocallyNoetherian (W55 ↘ Spec (CommRingCat.of ℂ))
    let bundle : ℕ → ℕ → InvertibleSheaf W55 :=
      fun i j => bidegreeLineBundle (Spec (CommRingCat.of ℂ)) P5_std P5_std O1 O1 i j
    let cap (i j : ℕ) {n : ℤ} : ChowGroup W55 (n + 1) →+ ChowGroup W55 n :=
      haveI := (bundle i j).property
      HodgeAtoms.Chow.ChowGroup.chernCap ℂ (bundle i j).obj
    let fund : ChowGroup W55 ((9 : ℤ) + 1) :=
      cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55) ((9 : ℤ) + 1))
    let αCI : ChowGroup W55 6 :=
      cap 3 0 (n := 6) (cap 2 1 (n := 7) (cap 1 2 (n := 8) (cap 0 3 (n := 9) fund)))
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    letI : Prod.Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5⟩
    haveI : LocallyOfFiniteType (Prod ↘ Spec (CommRingCat.of ℂ)) := by
      change LocallyOfFiniteType (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5); infer_instance
    haveI : IsLocallyNoetherian Prod :=
      LocallyOfFiniteType.isLocallyNoetherian (Prod ↘ Spec (CommRingCat.of ℂ))
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
    let structureInc : Inc ⟶ Spec (CommRingCat.of ℂ) :=
      openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
    letI : Inc.Over (Spec (CommRingCat.of ℂ)) := ⟨structureInc⟩
    letI : openImmP5.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
    haveI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := by
      change LocallyOfFiniteType (openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
      infer_instance
    haveI : IsLocallyNoetherian Inc :=
      LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    let cmp := standardProjectiveComparison 5
    have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
      have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
        IsPullback.isoPullback_hom_fst _
      have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    let cmpW55 : W55 ⟶ Prod :=
      pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
        (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
    haveI : IsIso cmpW55 := by
      -- Pullback of two isomorphisms `cmp.hom` and `cmp.hom` over `𝟙 (Spec ℂ)` is an isomorphism!
      let invW : Prod ⟶ W55 :=
        pullback.map toBaseP5 toBaseP5 P5_std.hom P5_std.hom cmp.inv cmp.inv (𝟙 _)
          (by rw [Category.comp_id, ← hcmp, ← Category.assoc, cmp.inv_hom_id, Category.id_comp])
          (by rw [Category.comp_id, ← hcmp, ← Category.assoc, cmp.inv_hom_id, Category.id_comp])
      exact ⟨⟨invW, by apply pullback.hom_ext <;> simp [cmpW55, invW],
        by apply pullback.hom_ext <;> simp [cmpW55, invW]⟩⟩
    haveI : cmpW55.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
      change cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 =
        pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, hcmp]⟩
    ∀ (I : Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      SmoothOfRelativeDimension 6 (I.subschemeι ≫ structureInc) →
      Function.Injective
          (LinearMap.lTensor ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ openImmP5 (n := (6 : ℤ))).toIntLinearMap) ∧
        TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ openImmP5 (n := (6 : ℤ))
            (HodgeAtoms.Chow.ChowGroup.map ℂ cmpW55 αCI) =
          cycleClass (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6) ∧
        ∀ α : ℚ ⊗[ℤ] ChowGroup Prod 6,
          LinearMap.lTensor ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ openImmP5 (n := (6 : ℤ))).toIntLinearMap α =
            (1 : ℚ) ⊗ₜ[ℤ] cycleClass (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6) →
          α = (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ cmpW55 αCI := by
  intro P5_std O1 W55 bundle cap fund αCI P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5
    structureInc coeff cmp hcmp cmpW55 I hI hSmoothI
  -- Part 1: Injectivity of open restriction on `CH_6(Prod)_ℚ` since `dim Δ = dim P⁵ = 5 < 6`.
  letI : P5.Over (Spec (CommRingCat.of ℂ)) := ⟨toBaseP5⟩
  letI : Prod.Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5⟩
  letI : Inc.Over (Spec (CommRingCat.of ℂ)) := ⟨structureInc⟩
  haveI : openImmP5.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
  haveI : diagP5.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
    change diagP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 = toBaseP5
    rw [← Category.assoc, pullback.diagonal_fst, Category.id_comp]⟩
  haveI : LocallyOfFiniteType (Prod ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
    infer_instance
  haveI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
    infer_instance
  haveI : IsLocallyNoetherian Prod :=
    LocallyOfFiniteType.isLocallyNoetherian (Prod ↘ Spec (CommRingCat.of ℂ))
  haveI : IsLocallyNoetherian Inc :=
    LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
  have hInj : Function.Injective
      (LinearMap.lTensor ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ openImmP5 (n := (6 : ℤ))).toIntLinearMap) := by
    exact HodgeAtoms.LineIncidence.p5OffDiagonal_restrict_injective
  -- Part 2: Open restriction of `cmpW55_* αCI` equals `[I]_6`.
  letI : W55.Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom⟩
  haveI : IsProper (W55 ↘ Spec (CommRingCat.of ℂ)) := standardProjectivePair_isProper 5 5
  haveI : IsLocallyNoetherian W55 :=
    LocallyOfFiniteType.isLocallyNoetherian (W55 ↘ Spec (CommRingCat.of ℂ))
  haveI : cmpW55.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
    change cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 =
      pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hcmp]⟩
  have hRestrCI : TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ openImmP5 (n := (6 : ℤ))
      (HodgeAtoms.Chow.ChowGroup.map ℂ cmpW55 αCI) =
      cycleClass (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6) := by
    classical
    -- Step A: Reduce `restrict ℂ openImmP5 (map ℂ cmpW55 αCI)` to 4 caps on `[genericPoint Inc]_10`.
    obtain ⟨hInt, hComp, hGen10, hStepA⟩ := restrict_alphaCI_eq_caps_on_Inc
    haveI : IsIntegral Inc := hInt
    haveI : CompactSpace Inc := hComp
    rw [hStepA]
    -- Step B: Cuts 1 & 2 give `[x₂]_8` with `W₂ = cycleComponent Inc x₂` cut out locally by `{f₃, f₂}`.
    obtain ⟨x₂, hx₂, hCap12, hW2Charts⟩ := cut2_on_Inc F hF hhom hSmooth hInt hGen10
    rw [hCap12]
    exact caps_eq_incidenceSubschemeCycle F hF hhom hSmooth I hI hSmoothI hInt hComp x₂ hx₂ hW2Charts
  refine ⟨hInj, hRestrCI, fun α hα => hInj ?_⟩
  rw [hα, LinearMap.lTensor_tmul]
  congr 1
  exact hRestrCI.symm

end HodgeAtoms
