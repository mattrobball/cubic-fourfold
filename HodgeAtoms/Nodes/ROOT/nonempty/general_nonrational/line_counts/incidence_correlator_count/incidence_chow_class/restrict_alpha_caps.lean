module

public import TauCeti.AlgebraicGeometry.Chow.Localization
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.tensor_pow
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.tensor_product
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import HodgeAtoms.Nodes.def.chow.restrict_eq_tauCeti
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.«def».chow.proper_pushforward
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Step A of `hRestrCI`: transporting `restrict ℂ openImmP5 (map ℂ cmpW55 αCI)` to `Inc`,
expanding the bidegree line bundles into `a • c₁(L₁) + b • c₁(L₂)`, and commuting `restrict`
past the four first-Chern caps reduces `restrict ℂ openImmP5 (map ℂ cmpW55 αCI)` to the fourfold
cap on `[genericPoint Inc]_10`. -/
lemma restrict_alphaCI_eq_caps_on_Inc :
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
    let j : Inc ⟶ W55 := openImmP5 ≫ inv cmpW55
    let p₁ : Inc ⟶ P5_std.left := j ≫ pullback.fst P5_std.hom P5_std.hom
    let p₂ : Inc ⟶ P5_std.left := j ≫ pullback.snd P5_std.hom P5_std.hom
    let L₁ : InvertibleSheaf Inc := (InvertibleSheaf.pullback p₁).obj O1
    let L₂ : InvertibleSheaf Inc := (InvertibleSheaf.pullback p₂).obj O1
    let capInc (a b : ℕ) {n : ℤ} (β : ChowGroup Inc (n + 1)) : ChowGroup Inc n :=
      haveI := L₁.property
      haveI := L₂.property
      a • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₁.obj (n := n) β +
        b • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₂.obj (n := n) β
    ∃ (hInt : IsIntegral Inc) (hComp : CompactSpace Inc)
      (hGen10 : haveI := hInt; genericPoint Inc ∈ pointsOfDimension Inc ((9 : ℤ) + 1)),
      haveI := hInt
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ openImmP5 (n := (6 : ℤ))
          (HodgeAtoms.Chow.ChowGroup.map ℂ cmpW55 αCI) =
        capInc 3 0 (n := 6) (capInc 2 1 (n := 7) (capInc 1 2 (n := 8) (capInc 0 3 (n := 9)
          (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Inc) 1,
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hGen10⟩)))) := by
  classical
  intro P5_std O1 W55 bundle cap fund αCI P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5
    structureInc cmp hcmp cmpW55 j p₁ p₂ L₁ L₂ capInc
  letI : W55.Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom⟩
  haveI : IsProper (W55 ↘ Spec (CommRingCat.of ℂ)) := standardProjectivePair_isProper 5 5
  haveI : IsLocallyNoetherian W55 :=
    LocallyOfFiniteType.isLocallyNoetherian (W55 ↘ Spec (CommRingCat.of ℂ))
  letI : Prod.Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5⟩
  haveI : LocallyOfFiniteType (Prod ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5); infer_instance
  haveI : IsLocallyNoetherian Prod :=
    LocallyOfFiniteType.isLocallyNoetherian (Prod ↘ Spec (CommRingCat.of ℂ))
  letI : Inc.Over (Spec (CommRingCat.of ℂ)) := ⟨structureInc⟩
  haveI : openImmP5.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
  haveI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
    infer_instance
  haveI : IsLocallyNoetherian Inc :=
    LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
  -- Smoothness, integrality, and compactness of `P5_std`, `W55`, `Prod`, and `Inc`.
  haveI : SmoothOfRelativeDimension 5 toBaseP5 := projective_space_smooth_relative_dimension 5
  haveI : SmoothOfRelativeDimension 5 P5_std.hom := by
    rw [← hcmp]
    simpa only [Nat.zero_add] using
      smoothOfRelativeDimension_comp (n := 0) (m := 5) cmp.hom toBaseP5
  haveI : Smooth P5_std.hom := SmoothOfRelativeDimension.smooth 5 P5_std.hom
  haveI : SmoothOfRelativeDimension 5 (pullback.fst P5_std.hom P5_std.hom) := inferInstance
  haveI : SmoothOfRelativeDimension 10 (W55 ↘ Spec (CommRingCat.of ℂ)) := by
    change SmoothOfRelativeDimension 10 (pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom)
    exact smoothOfRelativeDimension_comp (n := 5) (m := 5) (pullback.fst P5_std.hom P5_std.hom) P5_std.hom
  haveI : Smooth (W55 ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.smooth 10 (W55 ↘ Spec (CommRingCat.of ℂ))
  haveI : IsReduced W55 := isReduced_of_smooth (W55 ↘ Spec (CommRingCat.of ℂ))
  haveI : IsIntegral P5_std.left := by
    haveI : IsReduced P5_std.left := isReduced_of_smooth P5_std.hom
    haveI : IrreducibleSpace P5_std.left := by
      haveI := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 5).1
      exact (inferInstance : IrreducibleSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) ℂ)))
    exact isIntegral_of_irreducibleSpace_of_isReduced P5_std.left
  haveI : GeometricallyReduced P5_std.hom :=
    TauCeti.AlgebraicGeometry.Smooth.geometricallyReduced P5_std.hom
  haveI : GeometricallyIrreducible P5_std.hom := by
    obtain ⟨y⟩ := (inferInstance : Nonempty P5_std.left)
    let k := P5_std.left.affineCover.idx y
    let V : Scheme.{0} := P5_std.left.affineCover.X k
    let fV : V ⟶ P5_std.left := P5_std.left.affineCover.f k
    obtain ⟨v, _⟩ := P5_std.left.affineCover.covers y
    haveI : Nonempty V := ⟨v⟩
    haveI : PreirreducibleSpace V := ⟨fun s t hs ht hsn htn => by
      obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩⟩ :=
        (PreirreducibleSpace.isPreirreducible_univ (X := P5_std.left)) _ _
          (fV.isOpenEmbedding.isOpenMap s hs) (fV.isOpenEmbedding.isOpenMap t ht)
          (by simpa using hsn.image fV) (by simpa using htn.image fV)
      exact ⟨a, trivial, ha, (fV.isOpenEmbedding.injective hab) ▸ hb⟩⟩
    haveI : IrreducibleSpace V :=
      { isPreirreducible_univ := PreirreducibleSpace.isPreirreducible_univ
        toNonempty := inferInstance }
    let fU : Spec (.of Γ(V, ⊤)) ⟶ P5_std.left := V.isoSpec.inv ≫ fV
    haveI : IrreducibleSpace (PrimeSpectrum Γ(V, ⊤)) :=
      V.isoSpec.hom.homeomorph.irreducibleSpace_iff.mp inferInstance
    haveI : IsDominant fU :=
      ⟨fU.isOpenEmbedding.isOpen_range.dense ⟨fU (V.isoSpec.hom v), ⟨_, rfl⟩⟩⟩
    haveI : GeometricallyIrreducible (fU ≫ P5_std.hom) :=
      TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed (g := fU ≫ P5_std.hom)
    exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant fU P5_std.hom
  haveI : GeometricallyIntegral P5_std.hom :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible P5_std.hom
  haveI : LocallyOfFiniteType P5_std.hom := inferInstance
  haveI : IsLocallyNoetherian P5_std.left := LocallyOfFiniteType.isLocallyNoetherian P5_std.hom
  haveI : IsIntegral W55 :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.fst P5_std.hom P5_std.hom)
  haveI : CompactSpace W55 := ⟨by
    simpa only [Set.preimage_univ] using
      QuasiCompact.isCompact_preimage (f := W55 ↘ Spec (CommRingCat.of ℂ))
        Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsNoetherian W55 := {}
  haveI : NoetherianSpace W55 := inferInstance
  haveI : IsIntegral Prod :=
    TauCeti.AlgebraicGeometry.isClosedUnderIsomorphisms_isIntegral.of_iso (asIso cmpW55) inferInstance
  haveI : NoetherianSpace Prod :=
    (asIso cmpW55).inv.homeomorph.isInducing.noetherianSpace
  haveI : cmpW55.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
    change cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 =
      pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hcmp]⟩
  -- `Inc` is nonempty (e.g. `([1:0:...:0], [0:1:0:...:0]) ∉ Δ`)!
  have hIncNonempty : Nonempty Inc := by
    let e0 : Fin 6 → ℂ := Pi.single 0 1
    let e1 : Fin 6 → ℂ := Pi.single 1 1
    have he0 : Ideal.span (Set.range e0) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, by simp [e0]⟩) isUnit_one
    have he1 : Ideal.span (Set.range e1) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, by simp [e1]⟩) isUnit_one
    let pt0 : Spec (.of ℂ) ⟶ P5 := projectiveCoordinatePoint (R := ℂ) e0 he0
    let pt1 : Spec (.of ℂ) ⟶ P5 := projectiveCoordinatePoint (R := ℂ) e1 he1
    let pt : Spec (.of ℂ) ⟶ Prod := pullback.lift pt0 pt1 (by
      dsimp only [pt0, pt1, projectiveCoordinatePoint]; erw [pullback.lift_fst, pullback.lift_fst])
    let z0 : Spec (.of ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
    have hzNotDiag : pt z0 ∉ Set.range diagP5 := by
      rintro ⟨y, hy⟩
      have h0 : pullback.fst toBaseP5 toBaseP5 (pt z0) = y := by
        rw [← hy, ← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl
      have h1 : pullback.snd toBaseP5 toBaseP5 (pt z0) = y := by
        rw [← hy, ← Scheme.Hom.comp_apply, pullback.diagonal_snd]; rfl
      have heq : pt0 z0 = pt1 z0 := by
        have hfst : pullback.fst toBaseP5 toBaseP5 (pt z0) = pt0 z0 := by
          rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
        have hsnd : pullback.snd toBaseP5 toBaseP5 (pt z0) = pt1 z0 := by
          rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
        rw [← hfst, ← hsnd, h0, h1]
      -- Distinguish `pt0 z0` and `pt1 z0` via `U_0 = D₊(X_0)`!
      have hmem : (pullback.snd (terminal.from (Spec (.of ℂ)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0} ℤ))))) (pt0 z0) ∈
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0} ℤ)) (MvPolynomial.X 0) := by
        change (pt0 ≫ pullback.snd (terminal.from (Spec (.of ℂ)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0} ℤ))))) z0 ∈ _
        dsimp only [pt0, projectiveCoordinatePoint]
        erw [pullback.lift_snd]
        change z0 ∈ (Proj.fromOfGlobalSections _ _ _) ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X 0)
        erw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.one_pos (MvPolynomial.isHomogeneous_X _ 0)]
        have h1 : ((Scheme.ΓSpecIso (.of ℂ)).inv.hom.comp
            (MvPolynomial.eval₂Hom ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom) e0))
            (MvPolynomial.X 0) = 1 := by
          simp [e0]
        rw [h1, Scheme.basicOpen_of_isUnit _ isUnit_one]
        trivial
      have hnot : (pullback.snd (terminal.from (Spec (.of ℂ)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0} ℤ))))) (pt1 z0) ∉
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0} ℤ)) (MvPolynomial.X 0) := by
        change (pt1 ≫ pullback.snd (terminal.from (Spec (.of ℂ)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0} ℤ))))) z0 ∉ _
        dsimp only [pt1, projectiveCoordinatePoint]
        erw [pullback.lift_snd]
        change z0 ∉ (Proj.fromOfGlobalSections _ _ _) ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X 0)
        erw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.one_pos (MvPolynomial.isHomogeneous_X _ 0)]
        have h0 : ((Scheme.ΓSpecIso (.of ℂ)).inv.hom.comp
            (MvPolynomial.eval₂Hom ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom) e1))
            (MvPolynomial.X 0) = 0 := by
          simp [e1]
        rw [h0, Scheme.basicOpen_zero]
        exact id
      exact absurd (heq ▸ hmem) hnot
    exact ⟨⟨pt z0, hzNotDiag⟩⟩
  have hIncIrred : IrreducibleSpace Inc := by
    haveI : Nonempty Inc := hIncNonempty
    haveI : PreirreducibleSpace Inc := ⟨fun s t hs ht hsn htn => by
      obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩⟩ :=
        (PreirreducibleSpace.isPreirreducible_univ (X := Prod)) _ _
          (openImmP5.isOpenEmbedding.isOpenMap s hs) (openImmP5.isOpenEmbedding.isOpenMap t ht)
          (by simpa using hsn.image openImmP5) (by simpa using htn.image openImmP5)
      exact ⟨a, trivial, ha, (openImmP5.isOpenEmbedding.injective hab) ▸ hb⟩⟩
    exact { toNonempty := inferInstance, isPreirreducible_univ := PreirreducibleSpace.isPreirreducible_univ }
  have hIncReduced : IsReduced Inc := by
    haveI : IsReduced Prod := inferInstance
    exact isReduced_of_isOpenImmersion openImmP5
  have hIncInt : IsIntegral Inc := isIntegral_of_irreducibleSpace_of_isReduced Inc
  have hIncCompact : CompactSpace Inc := by
    haveI : NoetherianSpace Inc :=
      (openImmP5.isOpenEmbedding.isInducing).noetherianSpace
    exact inferInstance
  haveI : IsOpenImmersion j := inferInstance
  haveI : j.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
    change (openImmP5 ≫ inv cmpW55) ≫ (W55 ↘ Spec (CommRingCat.of ℂ)) = structureInc
    have hinv : inv cmpW55 ≫ (W55 ↘ Spec (CommRingCat.of ℂ)) = (Prod ↘ Spec (CommRingCat.of ℂ)) := by
      rw [IsIso.inv_comp_eq]
      change pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom =
        cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, hcmp]
    rw [Category.assoc, hinv]; rfl⟩
  -- `j` is dominant, so `j (genericPoint Inc) = genericPoint W55` and `height (genericPoint Inc) = 10`!
  have hjGen : j (genericPoint Inc) = genericPoint W55 := by
    have hDense : Dense (Set.range j) :=
      j.isOpenEmbedding.isOpen_range.dense ⟨j (genericPoint Inc), ⟨_, rfl⟩⟩
    have hClos : closure {j (genericPoint Inc)} = Set.univ := by
      rw [← Set.image_singleton, ← closure_image_closure j.continuous,
        genericPoint_spec Inc, Set.image_univ]
      exact hDense.closure_eq
    have hGenW : IsGenericPoint (j (genericPoint Inc)) Set.univ := hClos
    exact hGenW.eq (genericPoint_spec W55)
  have hDimW55 : Order.krullDim W55 = (10 : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.orderKrullDim_eq_complex (X := W55) (f := W55 ↘ Spec (CommRingCat.of ℂ)) (d := 10)
  have hGenW55_10 : genericPoint W55 ∈ pointsOfDimension W55 ((9 : ℤ) + 1) := by
    rw [mem_pointsOfDimension]
    have h := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ (genericPoint W55)
    have hCoh : Order.coheight (genericPoint W55) = 0 := by
      rw [Order.coheight_eq_zero, isMax_iff_forall_not_lt]
      intro y hy
      have h1 : genericPoint W55 ⤳ y := genericPoint_specializes y
      have h2 : y ⤳ genericPoint W55 := Scheme.le_iff_specializes.mp hy.le
      exact hy.ne (h1.antisymm h2).eq
    rw [hCoh, Scheme.topologicalKrullDim_eq_orderKrullDim, hDimW55] at h
    have h10 : (Order.height (genericPoint W55) : WithBot ℕ∞) = (10 : WithBot ℕ∞) := by
      simpa using h
    have h10' : Order.height (genericPoint W55) = (10 : ℕ∞) := WithBot.coe_injective h10
    exact ⟨10, h10', by norm_num⟩
  have hGen10 : genericPoint Inc ∈ pointsOfDimension Inc ((9 : ℤ) + 1) := by
    rw [mem_pointsOfDimension, ← TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion ℂ j,
      hjGen]
    exact mem_pointsOfDimension.mp hGenW55_10
  refine ⟨hIncInt, hIncCompact, hGen10, ?_⟩
  -- Step 1: `restrict ℂ openImmP5 (map ℂ cmpW55 β) = restrict ℂ j β` for any `β : ChowGroup W55 k`.
  have hRestrCmp : ∀ {k : ℤ} (β : ChowGroup W55 k),
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ openImmP5 (n := k)
        (HodgeAtoms.Chow.ChowGroup.map ℂ cmpW55 β) =
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ j (n := k) β := by
    intro k β
    obtain ⟨γ, rfl⟩ := cycleClass_surjective β
    rw [HodgeAtoms.Chow.ChowGroup.map_eq_pushforward, ChowGroup.pushforward_cycleClass,
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict_cycleClass,
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict_cycleClass]
    congr 1
    apply Subtype.ext
    ext x
    rw [cyclesRestrict_apply, cyclesRestrict_apply]
    have hx : openImmP5 x = cmpW55 (j x) := by
      dsimp only [j]
      rw [← Scheme.Hom.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hx, cyclesPushforward_apply]
  -- Step 2: Expand `cap a b` on `W55` as `a • c₁(pr₁^* O1) + b • c₁(pr₂^* O1)`.
  let M1 : InvertibleSheaf W55 := (InvertibleSheaf.pullback (pullback.fst P5_std.hom P5_std.hom)).obj O1
  let M2 : InvertibleSheaf W55 := (InvertibleSheaf.pullback (pullback.snd P5_std.hom P5_std.hom)).obj O1
  have hCapExpand : ∀ (a b : ℕ) {n : ℤ} (β : ChowGroup W55 (n + 1)),
      haveI := M1.property
      haveI := M2.property
      cap a b (n := n) β =
        a • HodgeAtoms.Chow.ChowGroup.chernCap ℂ M1.obj (n := n) β +
          b • HodgeAtoms.Chow.ChowGroup.chernCap ℂ M2.obj (n := n) β := by
    intro a b n β
    haveI := M1.property
    haveI := M2.property
    dsimp only [cap, bundle]
    simp only [bidegreeLineBundle_def]
    rw [HodgeAtoms.Chow.ChowGroup.chernCap_tensorProduct ℂ (TauCeti.tensorPow M1 a) (TauCeti.tensorPow M2 b) β,
      HodgeAtoms.Chow.ChowGroup.chernCap_tensorPow ℂ M1 a β, HodgeAtoms.Chow.ChowGroup.chernCap_tensorPow ℂ M2 b β]
  -- Step 3: Commute `restrict ℂ j` past `cap a b` into `capInc a b`.
  have hRestrCap : ∀ (a b : ℕ) {n : ℤ} (β : ChowGroup W55 (n + 1)),
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ j (n := n) (cap a b (n := n) β) =
        capInc a b (n := n) (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ j (n := n + 1) β) := by
    intro a b n β
    haveI := M1.property
    haveI := M2.property
    haveI := L₁.property
    haveI := L₂.property
    rw [hCapExpand a b β, map_add, map_nsmul, map_nsmul,
      Chow.ChowGroup.restrict_chernCap ℂ j M1.obj β, Chow.ChowGroup.restrict_chernCap ℂ j M2.obj β]
    dsimp only [capInc]
    congr 2
    · exact HodgeAtoms.Chow.ChowGroup.chernCap_iso ℂ ((Scheme.Modules.pullback j).obj M1.obj) L₁.obj
        ((Scheme.Modules.pullbackComp j (pullback.fst P5_std.hom P5_std.hom)).app O1.obj) _
    · exact HodgeAtoms.Chow.ChowGroup.chernCap_iso ℂ ((Scheme.Modules.pullback j).obj M2.obj) L₂.obj
        ((Scheme.Modules.pullbackComp j (pullback.snd P5_std.hom P5_std.hom)).app O1.obj) _
  -- Step 4: `restrict ℂ j fund = cycleClass ⟨single (genericPoint Inc) 1, _⟩`!
  have hRestrFund : TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ j (n := (9 : ℤ) + 1) fund =
      cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Inc) 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hGen10⟩ := by
    dsimp only [fund]
    rw [TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict_cycleClass]
    congr 1
    apply Subtype.ext
    ext x
    rw [cyclesRestrict_apply, Function.locallyFinsuppWithin.single_apply]
    have hW := (reduced_closedSubschemeCycle_apply (𝟙 W55) 10 hDimW55.le).1 (j x)
    have h10Eq : ((10 : ℕ) : ℤ) = (9 : ℤ) + 1 := by norm_num
    rw [h10Eq] at hW
    change (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55) ((9 : ℤ) + 1) : AlgebraicCycle W55 ℤ) (j x) = _ at hW
    change (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55) ((9 : ℤ) + 1) : AlgebraicCycle W55 ℤ) (j x) = _
    rw [hW]
    by_cases hx : x = genericPoint Inc
    · subst hx
      rw [hjGen, if_pos hGenW55_10, if_pos rfl]
    · rw [if_neg hx]
      have hne : j x ≠ genericPoint W55 := fun h => hx (j.isOpenEmbedding.injective (h.trans hjGen.symm))
      have hnot : j x ∉ pointsOfDimension W55 ((9 : ℤ) + 1) := by
        intro hmem
        have hH : Order.height (j x) = (10 : ℕ∞) := by
          obtain ⟨n, hn, hn10⟩ := mem_pointsOfDimension.mp hmem
          have : n = 10 := by omega
          subst this; exact hn
        have hlt : j x < genericPoint W55 :=
          lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes (j x)),
            fun hge => hne ((Scheme.le_iff_specializes.mp hge).antisymm (genericPoint_specializes (j x))).eq⟩
        have hHlt : Order.height (j x) < Order.height (genericPoint W55) :=
          Order.height_strictMono hlt (by rw [hH]; exact ENat.coe_lt_top 10)
        have hGenH : Order.height (genericPoint W55) = (10 : ℕ∞) := by
          obtain ⟨n, hn, hn10⟩ := mem_pointsOfDimension.mp hGenW55_10
          have : n = 10 := by omega
          subst this; exact hn
        rw [hH, hGenH] at hHlt
        exact lt_irrefl _ hHlt
      rw [if_neg hnot]
  rw [hRestrCmp αCI]
  dsimp only [αCI]
  rw [hRestrCap 3 0, hRestrCap 2 1, hRestrCap 1 2, hRestrCap 0 3, hRestrFund]

end HodgeAtoms.IncidenceChowClass

end
