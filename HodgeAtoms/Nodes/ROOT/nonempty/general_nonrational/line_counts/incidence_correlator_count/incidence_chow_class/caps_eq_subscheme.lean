module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.subcase1b
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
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
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.subcase1b
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps.poly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor_public.isOpenImmersion_away_chartInc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w2.build
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.cut2_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- After cuts 1 and 2 (`cut2_on_Inc`), the remaining two caps on `[x₂]_8` give the reduced
6-cycle of the incidence subscheme `I` on `(ℙ⁵ × ℙ⁵) ∖ Δ`: the last two steps (cuts 3 and 4) of
`incidence_correlator_count_incidence_chow_class`. -/
lemma caps_eq_incidenceSubschemeCycle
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
      ∀ (hInt : IsIntegral Inc) (hComp : CompactSpace Inc) (x₂ : Inc)
        (hx₂ : x₂ ∈ pointsOfDimension Inc 8),
      (∀ (r s a b : Fin 6) (hab : a ≠ b),
        let R := Localization.Away (chartMinor r s a b)
        let f₃ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 3))
        let f₂ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 2))
        let g : Fin 5 → R := fun i =>
          algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
            (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
        (∀ (q : Spec (CommRingCat.of R)),
          chartInc r s a b q ∈ closure ({x₂} : Set Inc) ↔ f₃ ∈ q.asIdeal ∧ f₂ ∈ q.asIdeal) ∧
        (∀ (i : Fin 5),
          let Ri := Localization.Away (g i)
          let φi : Spec (CommRingCat.of Ri) ⟶ Inc :=
            Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b
          letI : IsOpenImmersion φi := isOpenImmersion_away_chartInc (g i)
          ∀ (hAff : IsAffineOpen φi.opensRange),
            let eΓ : Γ(Inc, φi.opensRange) →+* Ri :=
              (φi.appLE φi.opensRange ⊤ (fun q _ => ⟨q, rfl⟩) ≫ (Scheme.ΓSpecIso (.of Ri)).hom).hom
            ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₂}, isClosed_closure⟩).ideal
              ⟨φi.opensRange, hAff⟩).map eΓ =
              Ideal.span {algebraMap R Ri f₃, algebraMap R Ri f₂}))
      →
    let j : Inc ⟶ W55 := openImmP5 ≫ inv cmpW55
    let p₁ : Inc ⟶ P5_std.left := j ≫ pullback.fst P5_std.hom P5_std.hom
    let p₂ : Inc ⟶ P5_std.left := j ≫ pullback.snd P5_std.hom P5_std.hom
    let L₁ : InvertibleSheaf Inc := (InvertibleSheaf.pullback p₁).obj O1
    let L₂ : InvertibleSheaf Inc := (InvertibleSheaf.pullback p₂).obj O1
    let capInc (a b : ℕ) {n : ℤ} (β : ChowGroup Inc (n + 1)) : ChowGroup Inc n :=
      haveI := L₁.property
      haveI := L₂.property
      a • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₁.obj (n := n) β +
        b • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₂.obj (n := n) β;
      capInc 3 0 (capInc 2 1 (cycleClass ⟨Function.locallyFinsuppWithin.single x₂ 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₂⟩)) =
        cycleClass (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6) := by
  intro P5_std O1 W55 bundle cap fund αCI P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5
    structureInc coeff cmp hcmp cmpW55 I hI hSmoothI hInt hComp x₂ hx₂ hW2Charts j p₁ p₂ L₁ L₂ capInc
  classical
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
  letI : W55.Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom⟩
  haveI : IsProper (W55 ↘ Spec (CommRingCat.of ℂ)) := standardProjectivePair_isProper 5 5
  haveI : IsLocallyNoetherian W55 :=
    LocallyOfFiniteType.isLocallyNoetherian (W55 ↘ Spec (CommRingCat.of ℂ))
  haveI : cmpW55.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
    change cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 =
      pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hcmp]⟩
  haveI : IsIntegral Inc := hInt
  haveI : CompactSpace Inc := hComp
  let W₂ := cycleComponent Inc x₂
  let ι₂ : W₂ ⟶ Inc := cycleComponentι Inc x₂
  letI : W₂.Over (Spec (CommRingCat.of ℂ)) := ⟨ι₂ ≫ structureInc⟩
  haveI : LocallyOfFiniteType (W₂ ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (ι₂ ≫ structureInc); infer_instance
  haveI : IsLocallyNoetherian W₂ := HodgeAtoms.Chow.isLocallyNoetherian_cycleComponent x₂
  haveI : CompactSpace W₂ := by
    haveI : NoetherianSpace Inc := by
      haveI : IsNoetherian Inc := {}
      exact inferInstance
    haveI : NoetherianSpace W₂ := ι₂.isClosedEmbedding.isInducing.noetherianSpace
    exact inferInstance
  have hDimW₂ : Order.krullDim W₂ = ((8 : ℕ) : WithBot ℕ∞) := by
    rw [orderKrullDim_cycleComponent]
    obtain ⟨n, hn, hn8⟩ := mem_pointsOfDimension.mp hx₂
    rw [hn]
    have hn' : n = 8 := by omega
    rw [hn']; rfl
  haveI : Smooth (I.subschemeι ≫ structureInc) :=
    SmoothOfRelativeDimension.smooth 6 (I.subschemeι ≫ structureInc)
  haveI : IsReduced I.subscheme := isReduced_of_smooth (I.subschemeι ≫ structureInc)
  have hc0 : coeff 0 = MvPolynomial.rename Sum.inl F := (coeff_formulas F hhom).2.1
  have hc3 : coeff 3 = MvPolynomial.rename Sum.inr F := (coeff_formulas F hhom).2.2.1
  have hc2 : coeff 2 = ∑ k : Fin 6, MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F) :=
    (coeff_formulas F hhom).2.2.2
  have hDimI : Order.krullDim I.subscheme ≤ (6 : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.orderKrullDim_le_complex (f := I.subschemeι ≫ structureInc) (d := 6)
  have hp₁ : p₁ ≫ P5_std.hom = structureInc := by
    dsimp only [p₁, j, structureInc]
    rw [Category.assoc, Category.assoc]; congr 1
    rw [← cancel_epi cmpW55, ← Category.assoc cmpW55, IsIso.hom_inv_id, Category.id_comp,
      ← Category.assoc cmpW55, pullback.lift_fst, Category.assoc, hcmp]
  have hp₂ : p₂ ≫ P5_std.hom = structureInc := by
    dsimp only [p₂, j, structureInc]
    rw [Category.assoc, Category.assoc]; congr 1
    rw [← cancel_epi cmpW55, ← Category.assoc cmpW55, IsIso.hom_inv_id, Category.id_comp,
      ← Category.assoc cmpW55, pullback.lift_fst, Category.assoc, hcmp]
    exact pullback.condition.symm
  -- Helper: for any `r s a b` (`a ≠ b`) and `i : Fin 5`, build the affine chart `φW2 : Spec S ⟶ W₂`!
  have hHeightOfMem : ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] {x : X} {d : ℕ},
      x ∈ pointsOfDimension X (d : ℤ) → (Order.height x : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
    intro X _ x d hx
    obtain ⟨n, hn, hnd⟩ := mem_pointsOfDimension.mp hx
    have : n = d := Int.ofNat.inj hnd
    subst this; rw [hn]; rfl
  have hChartW2 := chartW2_build F hF hhom hSmooth I
    (fun r s a b hAff => (chartInc_properties F).2.2.2.2.2 I hI r s a b hAff) x₂ hW2Charts
  have hW2Cov := w2_cov F hF hhom hSmooth x₂ (fun r s a b hab => (hW2Charts r s a b hab).1)
  -- Step C: Cut 3 (`coeff 1`, bidegree `(2, 1)`) on `W₂`!
  have hBihom1 : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u v : Fin 6 → A) (α β : A),
      MvPolynomial.aeval (Sum.elim (fun i => α * u i) (fun k => β * v k)) (coeff 1) =
        α ^ 2 * β ^ 1 * MvPolynomial.aeval (Sum.elim u v) (coeff 1) :=
    fun A _ _ u v α β => (coeff_formulas F hhom).1 1 A u v α β
  have hNonzero1 := hNonzero1_aux F hF hhom hSmooth I hI x₂ hDimW₂ hDimI hW2Charts
  obtain ⟨γ₁, hγ₁_ord, hγ₁_chow⟩ :=
    chernCap_bihomogeneous_poly p₁ p₂ hp₁ hp₂
      (show x₂ ∈ pointsOfDimension Inc ((7 : ℤ) + 1) from hx₂) 2 1 (coeff 1) hBihom1 hNonzero1
  -- Step D: Cut 4 (`coeff 0`, bidegree `(3, 0)`) on each component `w ∈ γ₁.val.support`!
  have hBihom0 : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u v : Fin 6 → A) (α β : A),
      MvPolynomial.aeval (Sum.elim (fun i => α * u i) (fun k => β * v k)) (coeff 0) =
        α ^ 3 * β ^ 0 * MvPolynomial.aeval (Sum.elim u v) (coeff 0) :=
    fun A _ _ u v α β => (coeff_formulas F hhom).1 0 A u v α β
  obtain ⟨s₁₀, hs₁₀_mem, hγ₁_sum₀⟩ := Chow.cyclesOfDimension_eq_sum_single γ₁
  let s₁ : Finset W₂ := s₁₀.filter (fun w => (γ₁ : AlgebraicCycle W₂ ℤ) w ≠ 0)
  have hs₁_mem : ∀ w ∈ s₁, w ∈ pointsOfDimension W₂ 7 :=
    fun w hw => hs₁₀_mem w (Finset.mem_filter.mp hw).1
  have hs₁_ne : ∀ w ∈ s₁, (γ₁ : AlgebraicCycle W₂ ℤ) w ≠ 0 :=
    fun w hw => (Finset.mem_filter.mp hw).2
  have hγ₁_sum : γ₁ = ∑ w ∈ s₁.attach, (γ₁ : AlgebraicCycle W₂ ℤ) w.1 •
      ⟨Function.locallyFinsuppWithin.single w.1 (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs₁_mem w.1 w.2)⟩ := by
    apply Subtype.ext; ext y
    let evalY : cyclesOfDimension W₂ 7 →+ ℤ :=
      { toFun := fun c => (c : AlgebraicCycle W₂ ℤ) y, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change evalY γ₁ = evalY _
    rw [map_sum]
    by_cases hy : y ∈ s₁
    · rw [Finset.sum_eq_single ⟨y, hy⟩]
      · rw [map_zsmul, zsmul_eq_mul]
        change (γ₁ : AlgebraicCycle W₂ ℤ) y = (γ₁ : AlgebraicCycle W₂ ℤ) y *
          (Function.locallyFinsuppWithin.single y (1 : ℤ)) y
        rw [Function.locallyFinsuppWithin.single_apply, if_pos rfl, mul_one]
      · intro x _ hne
        have hne' : x.1 ≠ y := fun h => hne (Subtype.ext h)
        rw [map_zsmul, zsmul_eq_mul]
        change (γ₁ : AlgebraicCycle W₂ ℤ) x.1 * (Function.locallyFinsuppWithin.single x.1 (1 : ℤ)) y = 0
        rw [Function.locallyFinsuppWithin.single_apply, if_neg hne'.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_attach s₁ ⟨y, hy⟩) h
    · have hy0 : (γ₁ : AlgebraicCycle W₂ ℤ) y = 0 := by
        by_contra hne
        have hy0' : y ∈ s₁₀ := by
          by_contra hy0'
          have hEq := congrArg (fun c : cyclesOfDimension W₂ 7 => (c : AlgebraicCycle W₂ ℤ) y) hγ₁_sum₀
          change (γ₁ : AlgebraicCycle W₂ ℤ) y = evalY _ at hEq
          rw [map_sum] at hEq
          have hSum0 : ∑ x ∈ s₁₀.attach, evalY ((γ₁ : AlgebraicCycle W₂ ℤ) x.1 •
              ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
                HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs₁₀_mem x.1 x.2)⟩) = 0 :=
            Finset.sum_eq_zero fun x _ => by
              have hne' : x.1 ≠ y := fun h => hy0' (h ▸ x.2)
              rw [map_zsmul, zsmul_eq_mul]
              change (γ₁ : AlgebraicCycle W₂ ℤ) x.1 * (Function.locallyFinsuppWithin.single x.1 (1 : ℤ)) y = 0
              rw [Function.locallyFinsuppWithin.single_apply, if_neg hne'.symm, mul_zero]
          exact hne (hEq.trans hSum0)
        exact hy (Finset.mem_filter.mpr ⟨hy0', hne⟩)
      rw [show evalY γ₁ = (γ₁ : AlgebraicCycle W₂ ℤ) y from rfl, hy0]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne' : x.1 ≠ y := fun h => hy (h ▸ x.2)
      rw [map_zsmul, zsmul_eq_mul]
      change (γ₁ : AlgebraicCycle W₂ ℤ) x.1 * (Function.locallyFinsuppWithin.single x.1 (1 : ℤ)) y = 0
      rw [Function.locallyFinsuppWithin.single_apply, if_neg hne'.symm, mul_zero]
  -- Helper: on any chart `φW2 : Spec S ⟶ W₂`, `(γ₁ : AlgebraicCycle W₂ ℤ) (φW2 q)` equals
  -- `(Spec S).ord ((Spec S).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of S)).inv f₁S)) q`, so `γ₁ (φW2 q) ≠ 0 → f₁S ∈ q.asIdeal`!
  have hγ₁_on_chart : ∀ (r s a b : Fin 6) (hab : a ≠ b) (i : Fin 5),
      let R := Localization.Away (chartMinor r s a b)
      let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
      let Ri := Localization.Away g
      let φi : Spec (CommRingCat.of Ri) ⟶ Inc :=
        Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b
      let fRi (k : Fin 4) : Ri :=
        algebraMap R Ri (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))
      let J2 : Ideal Ri := Ideal.span {fRi 3, fRi 2}
      let S := Ri ⧸ J2
      ∀ (φW2 : Spec (CommRingCat.of S) ⟶ W₂) (hOpen : IsOpenImmersion φW2)
        (_hComp : φW2 ≫ ι₂ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2)) ≫ φi)
        (_hDomS : IsDomain S) (_hNoethS : IsNoetherianRing S)
        (q : Spec (CommRingCat.of S)),
        haveI := _hDomS
        haveI := _hNoethS
        (γ₁ : AlgebraicCycle W₂ ℤ) (φW2 q) =
          (Spec (CommRingCat.of S)).ord
            ((Spec (CommRingCat.of S)).germToFunctionField ⊤
              ((Scheme.ΓSpecIso (.of S)).inv (Ideal.Quotient.mk J2 (fRi 1)))) q := by
    intro r s a b hab i R g Ri φi fRi J2 S φW2 hOpen hComp hDomS hNoethS q
    haveI : IsOpenImmersion φW2 := hOpen
    haveI := hDomS
    haveI := hNoethS
    have hLeChart : ⊤ ≤ φW2 ⁻¹ᵁ ((ι₂ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
        (ι₂ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) := by
      intro q' _
      have hMem : ι₂ (φW2 q') ∈ (chartInc r s a b).opensRange := by
        rw [← Scheme.Hom.comp_apply, hComp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact Set.mem_range_self _
      have hmem := (chartInc_properties F).2.2.1 r s a b hMem
      exact ⟨by show (ι₂ ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ r; rw [Scheme.Hom.comp_apply]; exact hmem.1,
        by show (ι₂ ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ s; rw [Scheme.Hom.comp_apply]; exact hmem.2⟩
    have hEv1 := evalQ_pullback_chart F ι₂ r s a b
      ((Ideal.Quotient.mk J2).comp (algebraMap R Ri)) φW2
      (by rw [hComp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) (coeff 1) hLeChart
    haveI : Nonempty (((ι₂ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
        (ι₂ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s : W₂.Opens)) := ⟨⟨φW2 q, hLeChart (show q ∈ ⊤ from trivial)⟩⟩
    rw [hγ₁_ord r s (φW2 q) (hLeChart (show q ∈ ⊤ from trivial))]
    exact ord_germToFunctionField_eq_spec_ord φW2 hLeChart _ _ hEv1 q
  have hF1_mem_of_ne : ∀ (r s a b : Fin 6) (hab : a ≠ b) (i : Fin 5),
      let R := Localization.Away (chartMinor r s a b)
      let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
      let Ri := Localization.Away g
      let φi : Spec (CommRingCat.of Ri) ⟶ Inc :=
        Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b
      let fRi (k : Fin 4) : Ri :=
        algebraMap R Ri (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))
      let J2 : Ideal Ri := Ideal.span {fRi 3, fRi 2}
      let S := Ri ⧸ J2
      ∀ (φW2 : Spec (CommRingCat.of S) ⟶ W₂) (hOpen : IsOpenImmersion φW2)
        (_hComp : φW2 ≫ ι₂ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2)) ≫ φi)
        (_hDomS : IsDomain S) (_hNoethS : IsNoetherianRing S)
        (q : Spec (CommRingCat.of S)),
        (γ₁ : AlgebraicCycle W₂ ℤ) (φW2 q) ≠ 0 →
        Ideal.Quotient.mk J2 (fRi 1) ∈ q.asIdeal := by
    intro r s a b hab i R g Ri φi fRi J2 S φW2 hOpen hComp hDomS hNoethS q hne
    haveI := hDomS; haveI := hNoethS
    rw [hγ₁_on_chart r s a b hab i φW2 hOpen hComp hDomS hNoethS q] at hne
    by_contra hnot
    exact hne (spec_ord_eq_zero_of_notMem q (Ideal.Quotient.mk J2 (fRi 1)) hnot)
  -- Helper: build affine chart `φZ : Spec (S ⧸ qw.asIdeal) ⟶ cycleComponent Inc (ι₂ (φW2 qw))`!
  have hChartZ : ∀ (r s a b : Fin 6) (hab : a ≠ b) (i : Fin 5),
      let R := Localization.Away (chartMinor r s a b)
      let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
      let Ri := Localization.Away g
      let φi : Spec (CommRingCat.of Ri) ⟶ Inc :=
        Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b
      let fRi (k : Fin 4) : Ri :=
        algebraMap R Ri (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))
      let J2 : Ideal Ri := Ideal.span {fRi 3, fRi 2}
      let S := Ri ⧸ J2
      ∀ (φW2 : Spec (CommRingCat.of S) ⟶ W₂) (hOpen : IsOpenImmersion φW2)
        (_hComp : φW2 ≫ ι₂ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2)) ≫ φi)
        (qw : Spec (CommRingCat.of S)),
        ∃ (φZ : Spec (CommRingCat.of (S ⧸ qw.asIdeal)) ⟶ cycleComponent Inc (ι₂ (φW2 qw)))
          (hOpenZ : IsOpenImmersion φZ),
          φZ ≫ cycleComponentι Inc (ι₂ (φW2 qw)) =
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk qw.asIdeal)) ≫ φW2 ≫ ι₂ ∧
          (haveI : IsOpenImmersion φZ := hOpenZ
           φZ.opensRange = (cycleComponentι Inc (ι₂ (φW2 qw))) ⁻¹ᵁ φi.opensRange) := by
    intro r s a b hab i R g Ri φi fRi J2 S φW2 hOpen hComp qw
    haveI : IsOpenImmersion (chartInc r s a b) := (chartInc_properties F).1 r s a b
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R Ri))) :=
      IsOpenImmersion.of_isLocalization g
    haveI : IsOpenImmersion φi := inferInstance
    exact chartZ_build φi J2 x₂ φW2 hComp qw
  have hSuppI : ∀ (w : W₂) (hw : w ∈ s₁),
      ∃ (γ₀ : cyclesOfDimension (cycleComponent Inc (ι₂ w)) 6),
        (∀ (r s : Fin 6) (z : cycleComponent Inc (ι₂ w))
          (hz : z ∈ (cycleComponentι Inc (ι₂ w) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
            (cycleComponentι Inc (ι₂ w) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s),
          haveI : Nonempty (((cycleComponentι Inc (ι₂ w) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
            (cycleComponentι Inc (ι₂ w) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s :
            (cycleComponent Inc (ι₂ w)).Opens)) := ⟨⟨z, hz⟩⟩
          letI : Algebra ℂ Γ(cycleComponent Inc (ι₂ w),
            (cycleComponentι Inc (ι₂ w) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
            (cycleComponentι Inc (ι₂ w) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) :=
            (((cycleComponent Inc (ι₂ w)).presheaf.map (homOfLE le_top).op).hom.comp
              (((cycleComponentι Inc (ι₂ w) ≫ (Inc ↘ Spec (CommRingCat.of ℂ))).app ⊤).hom.comp
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
          (γ₀ : AlgebraicCycle (cycleComponent Inc (ι₂ w)) ℤ) z =
            (cycleComponent Inc (ι₂ w)).ord
              ((cycleComponent Inc (ι₂ w)).germToFunctionField _
                (MvPolynomial.aeval (Sum.elim
                  (fun i => (cycleComponent Inc (ι₂ w)).presheaf.map (homOfLE inf_le_left).op
                    ((cycleComponentι Inc (ι₂ w) ≫ p₁).app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
                  (fun k => (cycleComponent Inc (ι₂ w)).presheaf.map (homOfLE inf_le_right).op
                    ((cycleComponentι Inc (ι₂ w) ≫ p₂).app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k))))
                  (coeff 0))) z) ∧
        (haveI := L₁.property
         haveI := L₂.property
         3 • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₁.obj (n := 6)
               (cycleClass ⟨Function.locallyFinsuppWithin.single (ι₂ w) 1,
                 HodgeAtoms.Chow.single_mem_cyclesOfDimension (by
                   rw [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height ι₂]
                   exact mem_pointsOfDimension.mp (hs₁_mem w hw))⟩) +
           0 • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₂.obj (n := 6)
                 (cycleClass ⟨Function.locallyFinsuppWithin.single (ι₂ w) 1,
                   HodgeAtoms.Chow.single_mem_cyclesOfDimension (by
                     rw [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height ι₂]
                     exact mem_pointsOfDimension.mp (hs₁_mem w hw))⟩) =
           cycleClass (cyclesPushforward (cycleComponentι Inc (ι₂ w)) γ₀)) := by
    intro w hw
    have hw7 : ι₂ w ∈ pointsOfDimension Inc ((6 : ℤ) + 1) := by
      rw [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height ι₂]
      exact mem_pointsOfDimension.mp (hs₁_mem w hw)
    have hNonzero0 : ∃ (r₀ s₀ : Fin 6), Nonempty (((cycleComponentι Inc (ι₂ w) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ ⊓
        (cycleComponentι Inc (ι₂ w) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀ : (cycleComponent Inc (ι₂ w)).Opens)) ∧
        (letI : Algebra ℂ Γ(cycleComponent Inc (ι₂ w),
            (cycleComponentι Inc (ι₂ w) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ ⊓
            (cycleComponentι Inc (ι₂ w) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀) :=
          (((cycleComponent Inc (ι₂ w)).presheaf.map (homOfLE le_top).op).hom.comp
            (((cycleComponentι Inc (ι₂ w) ≫ (Inc ↘ Spec (CommRingCat.of ℂ))).app ⊤).hom.comp
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
         MvPolynomial.aeval (Sum.elim
            (fun i => (cycleComponent Inc (ι₂ w)).presheaf.map (homOfLE inf_le_left).op
              ((cycleComponentι Inc (ι₂ w) ≫ p₁).app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ i)))
            (fun k => (cycleComponent Inc (ι₂ w)).presheaf.map (homOfLE inf_le_right).op
              ((cycleComponentι Inc (ι₂ w) ≫ p₂).app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ k))))
            (coeff 0) ≠ 0) := by
      obtain ⟨r, s, a, b, hab, i, hmem⟩ := hW2Cov w
      obtain ⟨φW2, hOpen, hComp, hRange, hDomS, hNoethS, hISet, -⟩ := hChartW2 r s a b hab i
      haveI : IsOpenImmersion φW2 := hOpen
      have hwChart : w ∈ φW2.opensRange := hRange.symm ▸ hmem
      obtain ⟨qw, rfl⟩ := hwChart
      refine ⟨r, s, ⟨⟨genericPoint (cycleComponent Inc (ι₂ (φW2 qw))), ?_⟩⟩, ?_⟩
      · have hgen : cycleComponentι Inc (ι₂ (φW2 qw)) (genericPoint (cycleComponent Inc (ι₂ (φW2 qw)))) =
            ι₂ (φW2 qw) := Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _
        have hIncMem : ι₂ (φW2 qw) ∈ (chartInc r s a b).opensRange := by
          rw [← Scheme.Hom.comp_apply, hComp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
          exact Set.mem_range_self _
        have hU := (chartInc_properties F).2.2.1 r s a b hIncMem
        exact ⟨by show (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ r; rw [Scheme.Hom.comp_apply, hgen]; exact hU.1,
          by show (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ s; rw [Scheme.Hom.comp_apply, hgen]; exact hU.2⟩
      · intro h0
        let R := Localization.Away (chartMinor r s a b)
        let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
          (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
        let Ri := Localization.Away g
        let fRi (k : Fin 4) : Ri :=
          algebraMap R Ri (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))
        let J2 : Ideal Ri := Ideal.span {fRi 3, fRi 2}
        let S := Ri ⧸ J2
        obtain ⟨φZ, hOpenZ, hCompZ, -⟩ := hChartZ r s a b hab i φW2 hOpen hComp qw
        have hLeZ : ⊤ ≤ φZ ⁻¹ᵁ ((cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
            (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) := by
          intro q' _
          have hMem : cycleComponentι Inc (ι₂ (φW2 qw)) (φZ q') ∈ (chartInc r s a b).opensRange := by
            rw [← Scheme.Hom.comp_apply, hCompZ, ← Category.assoc, Category.assoc (Spec.map _),
              hComp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
            exact Set.mem_range_self _
          have hmem := (chartInc_properties F).2.2.1 r s a b hMem
          exact ⟨by show (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ r; rw [Scheme.Hom.comp_apply]; exact hmem.1,
            by show (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ s; rw [Scheme.Hom.comp_apply]; exact hmem.2⟩
        have hEv0 := evalQ_pullback_chart F (cycleComponentι Inc (ι₂ (φW2 qw))) r s a b
          (((Ideal.Quotient.mk qw.asIdeal).comp (Ideal.Quotient.mk J2)).comp (algebraMap R Ri)) φZ
          (by rw [hCompZ, hComp, ← Category.assoc, ← Category.assoc,
            ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp])
          (coeff 0) hLeZ
        have hEv0' : (Scheme.ΓSpecIso (.of (S ⧸ qw.asIdeal))).hom (φZ.appLE _ ⊤ hLeZ 0) =
            Ideal.Quotient.mk qw.asIdeal (Ideal.Quotient.mk J2 (fRi 0)) :=
          (congrArg (fun v => (Scheme.ΓSpecIso (.of (S ⧸ qw.asIdeal))).hom (φZ.appLE _ ⊤ hLeZ v)) h0.symm).trans hEv0
        rw [map_zero, map_zero] at hEv0'
        have hf0_mem : Ideal.Quotient.mk J2 (fRi 0) ∈ qw.asIdeal :=
          Ideal.Quotient.eq_zero_iff_mem.mp hEv0'.symm
        have hf1_mem := hF1_mem_of_ne r s a b hab i φW2 hOpen hComp hDomS hNoethS qw (hs₁_ne _ hw)
        obtain ⟨ξI, hξI⟩ := (hISet qw).mpr ⟨hf1_mem, hf0_mem⟩
        have hHt7 : (Order.height ξI : WithBot ℕ∞) = (7 : WithBot ℕ∞) := by
          rw [← Scheme.Hom.height_apply_eq_height I.subschemeι, hξI]
          exact hHeightOfMem hw7
        have hLe := Order.height_le_krullDim ξI
        exact not_le_of_gt (by decide : (6 : WithBot ℕ∞) < 7) (hHt7 ▸ hLe.trans hDimI)
    exact chernCap_bihomogeneous_poly p₁ p₂ hp₁ hp₂ hw7 3 0 (coeff 0) hBihom0 hNonzero0
  choose γ₀ hγ₀_ord hγ₀_chow using hSuppI
  let γ_final : cyclesOfDimension Inc 6 :=
    ∑ w ∈ s₁.attach, (γ₁ : AlgebraicCycle W₂ ℤ) w.1 •
      cyclesPushforward (cycleComponentι Inc (ι₂ w.1)) (γ₀ w.1 w.2)
  have hCapFinal : capInc 3 0 (capInc 2 1
      (cycleClass ⟨Function.locallyFinsuppWithin.single x₂ 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₂⟩)) = cycleClass γ_final := by
    have hStep1 : capInc 2 1
        (cycleClass ⟨Function.locallyFinsuppWithin.single x₂ 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₂⟩) =
        cycleClass (cyclesPushforward ι₂ γ₁) := hγ₁_chow
    have hCapSum : ∀ {ι : Type} (s : Finset ι) (f : ι → ChowGroup Inc ((6 : ℤ) + 1)),
        capInc 3 0 (n := 6) (∑ x ∈ s, f x) = ∑ x ∈ s, capInc 3 0 (n := 6) (f x) := fun s f => by
      dsimp only [capInc]; rw [map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    have hCapZsmul : ∀ (c : ℤ) (β : ChowGroup Inc ((6 : ℤ) + 1)),
        capInc 3 0 (n := 6) (c • β) = c • capInc 3 0 (n := 6) β := fun c β => by
      dsimp only [capInc]; rw [map_zsmul, map_zsmul, smul_add]; congr 1 <;> exact smul_comm _ _ _
    rw [hStep1, hγ₁_sum, map_sum, map_sum]
    exact (hCapSum s₁.attach _).trans (by
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_zsmul, map_zsmul, hCapZsmul, map_zsmul]
      congr 1
      have hPushSingle : cyclesPushforward ι₂ ⟨Function.locallyFinsuppWithin.single w.1 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs₁_mem w.1 w.2)⟩ =
          ⟨Function.locallyFinsuppWithin.single (ι₂ w.1) 1,
            HodgeAtoms.Chow.single_mem_cyclesOfDimension (by
              rw [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height ι₂]
              exact mem_pointsOfDimension.mp (hs₁_mem w.1 w.2))⟩ := by
        apply Subtype.ext; ext y
        by_cases hy : y ∈ Set.range ι₂
        · obtain ⟨u, rfl⟩ := hy
          rw [cyclesPushforward_apply]
          simp [Function.locallyFinsuppWithin.single_apply, ι₂.isClosedEmbedding.injective.eq_iff]
        · rw [cyclesPushforward_apply_of_notMem_range _ hy]
          have hne : ι₂ w.1 ≠ y := fun h => hy ⟨w.1, h⟩
          simp [Function.locallyFinsuppWithin.single_apply, hne.symm]
      rw [hPushSingle]
      exact hγ₀_chow w.1 w.2)
  change capInc 3 0 (capInc 2 1 (cycleClass ⟨Function.locallyFinsuppWithin.single x₂ 1,
    HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₂⟩)) = _
  rw [hCapFinal]
  congr 1
  -- Pointwise equality `γ_final = closedSubschemeCycle I.subschemeι 6`!
  apply Subtype.ext; ext ξ
  let evalξ : cyclesOfDimension Inc 6 →+ ℤ :=
    { toFun := fun c => (c : AlgebraicCycle Inc ℤ) ξ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hEvalFinal : (γ_final : AlgebraicCycle Inc ℤ) ξ =
      ∑ w ∈ s₁.attach, (γ₁ : AlgebraicCycle W₂ ℤ) w.1 *
        (cyclesPushforward (cycleComponentι Inc (ι₂ w.1)) (γ₀ w.1 w.2) : AlgebraicCycle Inc ℤ) ξ := by
    change evalξ γ_final = _
    dsimp only [γ_final]
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => by rw [map_zsmul]; rfl
  by_cases hξ6 : ξ ∈ pointsOfDimension Inc 6
  · by_cases hξW2 : ξ ∈ Set.range ι₂
    · obtain ⟨z, rfl⟩ := hξW2
      obtain ⟨r, s, a, b, hab, i, hmem⟩ := hW2Cov z
      obtain ⟨φW2, hOpen, hComp, hRange, hDomS, hNoethS, hISet, hStalkI⟩ := hChartW2 r s a b hab i
      haveI : IsOpenImmersion φW2 := hOpen
      haveI := hDomS
      haveI := hNoethS
      have hzChart : z ∈ φW2.opensRange := hRange.symm ▸ hmem
      obtain ⟨q, rfl⟩ := hzChart
      let R := Localization.Away (chartMinor r s a b)
      let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
      let Ri := Localization.Away g
      let fRi (k : Fin 4) : Ri :=
        algebraMap R Ri (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))
      let J2 : Ideal Ri := Ideal.span {fRi 3, fRi 2}
      let S := Ri ⧸ J2
      let f₁S : S := Ideal.Quotient.mk J2 (fRi 1)
      let f₀S : S := Ideal.Quotient.mk J2 (fRi 0)
      have hRedI : (∀ z : I.subscheme,
            (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6 : AlgebraicCycle Inc ℤ) (I.subschemeι z) =
              if z ∈ pointsOfDimension I.subscheme 6 then 1 else 0) ∧
          (∀ x : Inc, x ∉ Set.range I.subschemeι →
            (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6 : AlgebraicCycle Inc ℤ) x = 0) :=
        reduced_closedSubschemeCycle_apply I.subschemeι 6 hDimI
      by_cases hξI : ι₂ (φW2 q) ∈ Set.range I.subschemeι
      · -- Subcase 1b: `ι₂ (φW2 q) = I.subschemeι ξI`!
        obtain ⟨ξI, hξI_eq⟩ := hξI
        have hξI6 : ξI ∈ pointsOfDimension I.subscheme 6 := by
          rw [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height I.subschemeι, hξI_eq]
          exact mem_pointsOfDimension.mp hξ6
        have hRHS : (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6 : AlgebraicCycle Inc ℤ) (ι₂ (φW2 q)) = 1 := by
          rw [← hξI_eq, hRedI.1 ξI, if_pos hξI6]
        rw [hRHS, hEvalFinal]
        -- Local algebra at `q`: obtain height-1 prime `P_a ≤ q.asIdeal` with stalk generators & uniqueness!
        have hCohQ : Order.coheight q = 2 := by
          have hHtQ : (Order.height (φW2 q) : WithBot ℕ∞) = (6 : WithBot ℕ∞) := by
            rw [← Scheme.Hom.height_apply_eq_height ι₂]; exact hHeightOfMem hξ6
          have hSum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ (φW2 q)
          rw [Scheme.topologicalKrullDim_eq_orderKrullDim, hDimW₂, hHtQ,
            coheight_eq_of_isOpenImmersion φW2] at hSum
          exact enat_eq_of_withBot_add (by omega : 6 ≤ 8) hSum
        obtain ⟨eStalkI0⟩ := hStalkI q ξI hξI_eq.symm
        have hMaxI_bot : IsLocalRing.maximalIdeal (I.subscheme.presheaf.stalk ξI) = ⊥ := by
          have hξIMax : IsMax ξI := by
            rw [isMax_iff_forall_not_lt]; intro y hy
            have h6 : Order.height ξI = (6 : ℕ∞) := by
              obtain ⟨k, hk, hk6⟩ := mem_pointsOfDimension.mp hξI6
              have : k = 6 := Int.ofNat.inj hk6
              subst this; exact hk
            have hlt : Order.height ξI < Order.height y :=
              Order.height_strictMono hy (by rw [h6]; exact WithTop.coe_lt_top 6)
            have hle : (Order.height y : WithBot ℕ∞) ≤ Order.krullDim I.subscheme := Order.height_le_krullDim y
            exact not_lt_of_ge (hle.trans hDimI)
              (by change ((6 : ℕ∞) : WithBot ℕ∞) < (Order.height y : WithBot ℕ∞); rw [← h6]; exact WithBot.coe_lt_coe.mpr hlt)
          have hDim0 : ringKrullDim (I.subscheme.presheaf.stalk ξI) = 0 := by
            rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hξIMax]; rfl
          have hMin : IsLocalRing.maximalIdeal (I.subscheme.presheaf.stalk ξI) ∈
              minimalPrimes (I.subscheme.presheaf.stalk ξI) := by
            refine ⟨⟨inferInstance, bot_le⟩, fun p hp hple => ?_⟩
            by_contra hne
            have hlt : p < IsLocalRing.maximalIdeal (I.subscheme.presheaf.stalk ξI) :=
              lt_of_le_of_ne hple (fun h => hne (h ▸ le_rfl))
            have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (I.subscheme.presheaf.stalk ξI) := by
              let c : LTSeries (PrimeSpectrum (I.subscheme.presheaf.stalk ξI)) :=
                { length := 1
                  toFun := Fin.cases ⟨p, hp.1⟩ (fun _ => ⟨IsLocalRing.maximalIdeal _, inferInstance⟩)
                  step := fun k => by fin_cases k; exact hlt }
              exact le_iSup (fun s : LTSeries (PrimeSpectrum (I.subscheme.presheaf.stalk ξI)) =>
                (s.length : WithBot ℕ∞)) c
            rw [hDim0] at h1
            exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h1
          rw [eq_bot_iff]; intro x hx
          have hNil : IsNilpotent x := by
            change x ∈ nilradical (I.subscheme.presheaf.stalk ξI)
            rw [nilradical_eq_sInf]
            refine Ideal.mem_sInf.mpr fun J hJ => ?_
            have hle : J ≤ IsLocalRing.maximalIdeal (I.subscheme.presheaf.stalk ξI) :=
              IsLocalRing.le_maximalIdeal hJ.ne_top
            rwa [le_antisymm hle (hMin.2 ⟨hJ, bot_le⟩ hle)]
          exact hNil.eq_zero
        haveI : q.asIdeal.IsPrime := q.isPrime
        obtain ⟨qPa, hPa_le_q, hOrd1, hOrd0, hUniqS⟩ :=
          subcase1b_local_algebra hCohQ hMaxI_bot eStalkI0
        haveI : qPa.asIdeal.IsPrime := qPa.isPrime
        let w₀ : W₂ := φW2 qPa
        -- Prove `(γ₁ : AlgebraicCycle W₂ ℤ) w₀ = 1`!
        have hγ₁_w₀ : (γ₁ : AlgebraicCycle W₂ ℤ) w₀ = 1 := by
          rw [hγ₁_on_chart r s a b hab i φW2 hOpen hComp hDomS hNoethS qPa]
          exact hOrd1
        have hw₀_mem : w₀ ∈ s₁ := by
          by_contra hnot
          have hEq := congrArg (fun c : cyclesOfDimension W₂ 7 => (c : AlgebraicCycle W₂ ℤ) w₀) hγ₁_sum
          let evalW0 : cyclesOfDimension W₂ 7 →+ ℤ :=
            { toFun := fun c => (c : AlgebraicCycle W₂ ℤ) w₀, map_zero' := rfl, map_add' := fun _ _ => rfl }
          change (γ₁ : AlgebraicCycle W₂ ℤ) w₀ = evalW0 _ at hEq
          rw [map_sum, Finset.sum_eq_zero] at hEq
          · rw [hγ₁_w₀] at hEq; exact one_ne_zero hEq
          · intro x _
            have hne' : x.1 ≠ w₀ := fun h => hnot (h ▸ x.2)
            rw [map_zsmul]
            refine smul_eq_zero_of_right _ ?_
            change (Function.locallyFinsuppWithin.single x.1 (1 : ℤ)) w₀ = 0
            rw [Function.locallyFinsuppWithin.single_apply, if_neg hne'.symm]
        -- Every `w ∈ s₁` with `w ≠ w₀` gives `0` at `ι₂ (φW2 q)`!
        rw [Finset.sum_eq_single ⟨w₀, hw₀_mem⟩]
        · rw [hγ₁_w₀, one_mul]
          -- Compute `(cyclesPushforward (cycleComponentι Inc (ι₂ w₀)) (γ₀ w₀ hw₀_mem)) (ι₂ (φW2 q)) = 1`!
          obtain ⟨φZ, hOpenZ, hCompZ, hRangeZ⟩ := hChartZ r s a b hab i φW2 hOpen hComp qPa
          haveI : IsOpenImmersion φZ := hOpenZ
          haveI : IsDomain (_ ⧸ qPa.asIdeal) := Ideal.Quotient.isDomain qPa.asIdeal
          let qZ₀ : Spec (CommRingCat.of (_ ⧸ qPa.asIdeal)) :=
            ⟨q.asIdeal.map (Ideal.Quotient.mk qPa.asIdeal), Ideal.map_isPrime_of_surjective (H := q.isPrime) Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPa_le_q)⟩
          have hPtZ₀ : cycleComponentι Inc (ι₂ w₀) (φZ qZ₀) = ι₂ (φW2 q) := by
            rw [← Scheme.Hom.comp_apply, hCompZ, ← Category.assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
            congr 2; apply PrimeSpectrum.ext
            change (q.asIdeal.map (Ideal.Quotient.mk qPa.asIdeal)).comap (Ideal.Quotient.mk qPa.asIdeal) = q.asIdeal
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
            exact sup_eq_left.mpr hPa_le_q
          rw [← hPtZ₀, cyclesPushforward_apply]
          have hLeZ : ⊤ ≤ φZ ⁻¹ᵁ ((cycleComponentι Inc (ι₂ w₀) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
              (cycleComponentι Inc (ι₂ w₀) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) := by
            intro q' _
            have hMem : cycleComponentι Inc (ι₂ w₀) (φZ q') ∈ (chartInc r s a b).opensRange := by
              rw [← Scheme.Hom.comp_apply, hCompZ, ← Category.assoc, Category.assoc (Spec.map _),
                hComp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
              exact Set.mem_range_self _
            have hmem := (chartInc_properties F).2.2.1 r s a b hMem
            exact ⟨by show (cycleComponentι Inc (ι₂ w₀) ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ r; rw [Scheme.Hom.comp_apply]; exact hmem.1,
              by show (cycleComponentι Inc (ι₂ w₀) ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ s; rw [Scheme.Hom.comp_apply]; exact hmem.2⟩
          have hEv0 := evalQ_pullback_chart F (cycleComponentι Inc (ι₂ w₀)) r s a b
            (((Ideal.Quotient.mk qPa.asIdeal).comp (Ideal.Quotient.mk J2)).comp (algebraMap R Ri)) φZ
            (by rw [hCompZ, hComp, ← Category.assoc, ← Category.assoc,
              ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp])
            (coeff 0) hLeZ
          haveI : Nonempty (((cycleComponentι Inc (ι₂ w₀) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
              (cycleComponentι Inc (ι₂ w₀) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s :
              (cycleComponent Inc (ι₂ w₀)).Opens)) := ⟨⟨φZ qZ₀, hLeZ (show qZ₀ ∈ ⊤ from trivial)⟩⟩
          have hCohZ₀ : Order.coheight qZ₀ = 1 := by
            have hDimZ : Order.krullDim (cycleComponent Inc (ι₂ w₀)) = (7 : WithBot ℕ∞) := by
              rw [orderKrullDim_cycleComponent]
              rw [Scheme.Hom.height_apply_eq_height ι₂]
              exact hHeightOfMem (hs₁_mem w₀ hw₀_mem)
            have hHtZ₀ : (Order.height (φZ qZ₀) : WithBot ℕ∞) = (6 : WithBot ℕ∞) := by
              rw [← Scheme.Hom.height_apply_eq_height (cycleComponentι Inc (ι₂ w₀)), hPtZ₀]
              exact hHeightOfMem hξ6
            letI : (cycleComponent Inc (ι₂ (φW2 qPa))).Over (Spec (CommRingCat.of ℂ)) :=
              ⟨cycleComponentι Inc (ι₂ (φW2 qPa)) ≫ (Inc ↘ Spec (CommRingCat.of ℂ))⟩
            haveI : LocallyOfFiniteType (cycleComponent Inc (ι₂ (φW2 qPa)) ↘ Spec (CommRingCat.of ℂ)) :=
              MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
            have hSum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ (φZ qZ₀)
            rw [Scheme.topologicalKrullDim_eq_orderKrullDim, hDimZ, hHtZ₀,
              coheight_eq_of_isOpenImmersion φZ] at hSum
            exact enat_eq_of_withBot_add (by omega : 6 ≤ 7) hSum
          rw [hγ₀_ord w₀ hw₀_mem r s (φZ qZ₀) (hLeZ (show qZ₀ ∈ ⊤ from trivial))]
          exact (ord_germToFunctionField_eq_spec_ord φZ hLeZ _ _ hEv0 qZ₀).trans (hOrd0 qZ₀ rfl hCohZ₀)
        · intro w _ hwne
          have hwne' : w.1 ≠ w₀ := fun h => hwne (Subtype.ext h)
          by_cases hMem : ι₂ (φW2 q) ∈ Set.range (cycleComponentι Inc (ι₂ w.1))
          · exfalso
            obtain ⟨z', hz'⟩ := hMem
            have hspInc : ι₂ w.1 ⤳ ι₂ (φW2 q) :=
              specializes_iff_mem_closure.mpr (hz' ▸ (mem_cycleComponent_support_iff Inc (ι₂ w.1) _).mp z'.2)
            have hspW2 : w.1 ⤳ φW2 q := ι₂.isClosedEmbedding.isInducing.specializes_iff.mp hspInc
            have hwOpen : w.1 ∈ φW2.opensRange :=
              hspW2.mem_open φW2.opensRange.isOpen (Set.mem_range_self q)
            obtain ⟨qw, hqw⟩ := hwOpen
            have hqw_le : qw.asIdeal ≤ q.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr
              (φW2.isOpenEmbedding.isInducing.specializes_iff.mp (hqw ▸ hspW2))
            have hf1_qw : f₁S ∈ qw.asIdeal :=
              hF1_mem_of_ne r s a b hab i φW2 hOpen hComp hDomS hNoethS qw (hqw ▸ hs₁_ne w.1 w.2)
            have hCohQw : Order.coheight qw = 1 := by
              have hHtW : (Order.height w.1 : WithBot ℕ∞) = (7 : WithBot ℕ∞) :=
                hHeightOfMem (hs₁_mem w.1 w.2)
              have hSum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ w.1
              rw [Scheme.topologicalKrullDim_eq_orderKrullDim, hDimW₂, hHtW, ← hqw,
                coheight_eq_of_isOpenImmersion φW2] at hSum
              exact enat_eq_of_withBot_add (by omega : 7 ≤ 8) hSum
            have hEqQw : qw = qPa := hUniqS qw hqw_le hCohQw hf1_qw
            exact hwne' (by rw [← hqw, hEqQw])
          · rw [cyclesPushforward_apply_of_notMem_range _ hMem, mul_zero]
        · intro h; exact absurd (Finset.mem_attach s₁ ⟨w₀, hw₀_mem⟩) h
      · -- Subcase 1a: `ι₂ (φW2 q) ∉ Set.range I.subschemeι`!
        rw [hRedI.2 _ hξI, hEvalFinal]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hMem : ι₂ (φW2 q) ∈ Set.range (cycleComponentι Inc (ι₂ w.1))
        · obtain ⟨z', hz'⟩ := hMem
          have hspInc : ι₂ w.1 ⤳ ι₂ (φW2 q) :=
            specializes_iff_mem_closure.mpr (hz' ▸ (mem_cycleComponent_support_iff Inc (ι₂ w.1) _).mp z'.2)
          have hspW2 : w.1 ⤳ φW2 q := ι₂.isClosedEmbedding.isInducing.specializes_iff.mp hspInc
          have hwOpen : w.1 ∈ φW2.opensRange :=
            hspW2.mem_open φW2.opensRange.isOpen (Set.mem_range_self q)
          obtain ⟨qw, hqw⟩ := hwOpen
          have hqw_le : qw.asIdeal ≤ q.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr
            (φW2.isOpenEmbedding.isInducing.specializes_iff.mp (hqw ▸ hspW2))
          have hf1_q : f₁S ∈ q.asIdeal :=
            hqw_le (hF1_mem_of_ne r s a b hab i φW2 hOpen hComp hDomS hNoethS qw (hqw ▸ hs₁_ne w.1 w.2))
          have hf0_notQ : f₀S ∉ q.asIdeal := fun hf0 => hξI ((hISet q).mpr ⟨hf1_q, hf0⟩)
          -- Evaluate `(γ₀ w.1 w.2)` at the unique preimage of `ι₂ (φW2 q)` in `Spec (S ⧸ qw.asIdeal)` -> `0`!
          obtain ⟨φZ, hOpenZ, hCompZ, -⟩ := hChartZ r s a b hab i φW2 hOpen hComp qw
          haveI : IsOpenImmersion φZ := hOpenZ
          haveI : qw.asIdeal.IsPrime := qw.isPrime
          haveI : IsDomain (S ⧸ qw.asIdeal) := Ideal.Quotient.isDomain qw.asIdeal
          haveI : IsNoetherianRing (S ⧸ qw.asIdeal) := Ideal.Quotient.isNoetherianRing qw.asIdeal
          let qZ : Spec (CommRingCat.of (S ⧸ qw.asIdeal)) :=
            ⟨q.asIdeal.map (Ideal.Quotient.mk qw.asIdeal), Ideal.map_isPrime_of_surjective (H := q.isPrime) Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hqw_le)⟩
          have hPtZ : cycleComponentι Inc (ι₂ (φW2 qw)) (φZ qZ) = ι₂ (φW2 q) := by
            rw [← Scheme.Hom.comp_apply, hCompZ, ← Category.assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
            congr 2; apply PrimeSpectrum.ext
            change (q.asIdeal.map (Ideal.Quotient.mk qw.asIdeal)).comap (Ideal.Quotient.mk qw.asIdeal) = q.asIdeal
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
            exact sup_eq_left.mpr hqw_le
          have hVal0 : (cyclesPushforward (cycleComponentι Inc (ι₂ w.1)) (γ₀ w.1 w.2) : AlgebraicCycle Inc ℤ)
              (ι₂ (φW2 q)) = 0 := by
            rcases w with ⟨w1, hw1⟩
            dsimp only at hqw ⊢
            subst hqw
            rw [← hPtZ, cyclesPushforward_apply]
            have hLeZ : ⊤ ≤ φZ ⁻¹ᵁ ((cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
                (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) := by
              intro q' _
              have hMem' : cycleComponentι Inc (ι₂ (φW2 qw)) (φZ q') ∈ (chartInc r s a b).opensRange := by
                rw [← Scheme.Hom.comp_apply, hCompZ, ← Category.assoc, Category.assoc (Spec.map _),
                  hComp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
                exact Set.mem_range_self _
              have hmem := (chartInc_properties F).2.2.1 r s a b hMem'
              exact ⟨by show (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ r; rw [Scheme.Hom.comp_apply]; exact hmem.1,
                by show (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ s; rw [Scheme.Hom.comp_apply]; exact hmem.2⟩
            have hEv0 := evalQ_pullback_chart F (cycleComponentι Inc (ι₂ (φW2 qw))) r s a b
              (((Ideal.Quotient.mk qw.asIdeal).comp (Ideal.Quotient.mk J2)).comp (algebraMap R Ri)) φZ
              (by rw [hCompZ, hComp, ← Category.assoc, ← Category.assoc,
                ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp])
              (coeff 0) hLeZ
            haveI : Nonempty (((cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
                (cycleComponentι Inc (ι₂ (φW2 qw)) ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s :
                (cycleComponent Inc (ι₂ (φW2 qw))).Opens)) := ⟨⟨φZ qZ, hLeZ (show qZ ∈ ⊤ from trivial)⟩⟩
            have hf0_notQZ : Ideal.Quotient.mk qw.asIdeal f₀S ∉ qZ.asIdeal := by
              intro hmem'
              have hcom : f₀S ∈ (q.asIdeal.map (Ideal.Quotient.mk qw.asIdeal)).comap (Ideal.Quotient.mk qw.asIdeal) := hmem'
              rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
                ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
                sup_eq_left.mpr hqw_le] at hcom
              exact hf0_notQ hcom
            exact (hγ₀_ord (φW2 qw) hw1 r s (φZ qZ) (hLeZ (show qZ ∈ ⊤ from trivial))).trans
              ((ord_germToFunctionField_eq_spec_ord φZ hLeZ _ _ hEv0 qZ).trans
                (spec_ord_eq_zero_of_notMem qZ (Ideal.Quotient.mk qw.asIdeal f₀S) hf0_notQZ))
          rw [hVal0, mul_zero]
        · rw [cyclesPushforward_apply_of_notMem_range _ hMem, mul_zero]
    · -- `ξ ∉ Set.range ι₂`: both cycles vanish at `ξ`!
      have hLHS0 : (γ_final : AlgebraicCycle Inc ℤ) ξ = 0 := by
        rw [hEvalFinal]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hNotMem : ξ ∉ Set.range (cycleComponentι Inc (ι₂ w.1)) := by
          rintro ⟨z', rfl⟩
          have hcl : cycleComponentι Inc (ι₂ w.1) z' ∈ closure {ι₂ w.1} :=
            (mem_cycleComponent_support_iff Inc (ι₂ w.1) _).mp z'.2
          have hsub : closure {ι₂ w.1} ⊆ Set.range ι₂ :=
            closure_minimal (Set.singleton_subset_iff.mpr ⟨w.1, rfl⟩) ι₂.isClosedEmbedding.isClosed_range
          exact hξW2 (hsub hcl)
        rw [cyclesPushforward_apply_of_notMem_range _ hNotMem, mul_zero]
      have hNotI : ξ ∉ Set.range I.subschemeι := by
        rintro ⟨ξI, rfl⟩
        -- `I.subschemeι ξI ∈ closure {x₂} = Set.range ι₂` because `f₃, f₂ ∈ I` on every chart!
        obtain ⟨r, s, a, b, hmem⟩ := (chartInc_properties F).2.2.2.1 (I.subschemeι ξI)
        have hab : a ≠ b := by
          rintro rfl; obtain ⟨q, -⟩ := hmem
          have h0 : chartMinor r s a a = 0 := by simp [chartMinor]
          have hUnit : IsUnit (0 : Localization.Away (chartMinor r s a a)) := by
            have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (chartMinor r s a a)) (chartMinor r s a a)
            have h2 : algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a a)) (chartMinor r s a a) = 0 := by
              rw [h0, map_zero]
            exact h2 ▸ h1
          exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (zero_mem _) hUnit)
        obtain ⟨q, hq⟩ := hmem
        haveI : IsOpenImmersion (chartInc r s a b) := (chartInc_properties F).1 r s a b
        have hAffR := isAffineOpen_opensRange (chartInc r s a b)
        have hIR := (chartInc_properties F).2.2.2.2.2 I hI r s a b hAffR
        obtain ⟨φI, hφI_open, hφI_comp, hφI_range⟩ :=
          subscheme_chart_of_ideal_eq I (chartInc r s a b) hAffR _ hIR
        have hMemI : ξI ∈ φI.opensRange := by
          rw [hφI_range]; change I.subschemeι ξI ∈ (chartInc r s a b).opensRange
          rw [← hq]; exact Set.mem_range_self q
        obtain ⟨qI, hqI⟩ := hMemI
        have hqEq : q = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) qI := by
          apply (chartInc r s a b).isOpenEmbedding.injective
          rw [hq, ← hqI, ← Scheme.Hom.comp_apply, hφI_comp, Scheme.Hom.comp_apply]
        have hMem32 : algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b))
            (dehomog2 r s (coeff 3)) ∈ q.asIdeal ∧
          algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b))
            (dehomog2 r s (coeff 2)) ∈ q.asIdeal := by
          rw [hqEq]
          constructor
          · change Ideal.Quotient.mk _ _ ∈ qI.asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self (3 : Fin 4)))]; exact zero_mem _
          · change Ideal.Quotient.mk _ _ ∈ qI.asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self (2 : Fin 4)))]; exact zero_mem _
        have hClos : chartInc r s a b q ∈ closure {x₂} := ((hW2Charts r s a b hab).1 q).mpr hMem32
        rw [hq] at hClos
        exact hξW2 ⟨⟨I.subschemeι ξI, (mem_cycleComponent_support_iff Inc x₂ _).mpr hClos⟩, rfl⟩
      have hRedI2 : (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6 : AlgebraicCycle Inc ℤ) ξ = 0 :=
        (reduced_closedSubschemeCycle_apply I.subschemeι 6 hDimI).2 ξ hNotI
      rw [hLHS0, hRedI2]
  · -- `ξ ∉ pointsOfDimension Inc 6`: both cycles are in `cyclesOfDimension Inc 6`, so both are `0`!
    have h1 : (γ_final : AlgebraicCycle Inc ℤ) ξ = 0 := by
      by_contra hne; exact hξ6 (mem_cyclesOfDimension_iff.mp γ_final.2 hne)
    have h2 : (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6 : AlgebraicCycle Inc ℤ) ξ = 0 := by
      by_contra hne
      exact hξ6 (mem_cyclesOfDimension_iff.mp (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6).2 hne)
    rw [h1, h2]

end HodgeAtoms.IncidenceChowClass

end
