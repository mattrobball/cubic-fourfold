module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import TauCeti.AlgebraicGeometry.Chow.Localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.degree_one_support
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.Algebra.Module.Equiv.Length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.evaluation_cycle_restriction.closed
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.evaluation_cycle_restriction.base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.evaluation_cycle_restriction.eval_term
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Homology.CochainComplexMinus
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MvPolynomial.Invertible
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Data.Sum.Interval
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

open EvalCycleRestr LineIncidence

/-- The open restriction to `(ℙ⁵ × ℙ⁵) ∖ Δ` of the pushed-forward degree-one evaluation cycle
equals `1 ⊗ [I]_6`, where `I` is the two-pointed line incidence scheme of the smooth cubic
fourfold `X`. -/
@[blueprint "incidence_correlator_count_evaluation_cycle_restriction"]
theorem incidence_correlator_count_evaluation_cycle_restriction
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.cubic_fourfold» F hF hhom hSmooth).2.1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    letI : IsProjective V.over.hom := V.projective
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let iP5 : V.over.left ⟶ P5 := i.left ≫ (standardProjectiveComparison 5).hom
    let hiP5 : iP5 ≫ P5.toBase = V.over.hom :=
      (Category.assoc i.left (standardProjectiveComparison 5).hom P5.toBase).trans
        ((congrArg (i.left ≫ ·) standardProjectiveComparison_hom_toBase).trans (Over.w i))
    let X2 : Over (Spec (CommRingCat.of ℂ)) := schemePower V.over 2
    let i2 : X2.left ⟶ p5Pair :=
      pullback.lift
        (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ iP5)
        (WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ iP5)
        ((Category.assoc (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) iP5 P5.toBase).trans
          ((congrArg (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ ·) hiP5).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0).trans
              ((WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 1).symm.trans
                ((congrArg (WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ ·) hiP5.symm).trans
                  (Category.assoc (WidePullback.π (fun _ : Fin 2 => V.over.hom) 1) iP5
                    P5.toBase).symm)))))
    let hi2 : i2 ≫ pullback.fst P5.toBase P5.toBase ≫ P5.toBase = X2.hom :=
      (Category.assoc i2 (pullback.fst P5.toBase P5.toBase) P5.toBase).symm.trans
        ((congrArg (· ≫ P5.toBase) (pullback.lift_fst _ _ _)).trans
          ((Category.assoc (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) iP5 P5.toBase).trans
            ((congrArg (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ ·) hiP5).trans
              (WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0))))
    letI : X2.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X2.hom⟩
    letI : i2.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hi2⟩
    let hX2Props := schemePower_projective_integral V 2
    letI : IsLocallyNoetherian X2.left := hX2Props.2.1
    letI : LocallyOfFiniteType X2.hom := hX2Props.2.2.2.1
    letI : LocallyOfFiniteType (X2.left ↘ Spec (CommRingCat.of ℂ)) := hX2Props.2.2.2.1
    letI : IsSeparated X2.hom := hX2Props.2.2.2.2.1
    letI : QuasiCompact X2.hom := hX2Props.2.2.2.2.2
    letI : IsProper i2 := by
      have : IsProjective X2.hom := hX2Props.2.2.1
      have : IsProper X2.hom := inferInstance
      have : IsSeparated (p5Pair ↘ Spec (CommRingCat.of ℂ)) := by
        change IsSeparated (pullback.fst P5.toBase P5.toBase ≫ P5.toBase)
        infer_instance
      exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) i2
        (p5Pair ↘ Spec (CommRingCat.of ℂ)) inferInstance (by
          change IsProper (i2 ≫ pullback.fst P5.toBase P5.toBase ≫ P5.toBase)
          rw [hi2]
          exact inferInstance)
    ∀ (e : effectiveNumericalCurveClasses Y.hom ≃+ ℕ)
      (I : p5Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ p5Inc),
        g ≫ p5OffDiagonal.ι ≫ pullback.fst P5.toBase P5.toBase =
          projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ p5OffDiagonal.ι ≫ pullback.snd P5.toBase P5.toBase =
          projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (lineCoeff F k) = 0)) →
      let S := (representedStableMapHomologyClasses_finite V (e.symm 1)).toFinset
      let hX2 := schemeStackOver_dm_ft X2
      let eX2 := (exists_addEquiv_chowGroup_schemeStack ℂ X2.left 6).choose
      let αX2 : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X2.left 6 :=
        ∑ β ∈ S,
          let Mβ := stableMapDMRealization V 2 β
          let hMprop := stableMapDMRealization_properties.{0} V 2 β
          let hM : IsDeligneMumford Mβ.X ∧
              dmFiniteTypeProperStacks.IsSeparatedStack Mβ ∧
              dmFiniteTypeProperStacks.IsFiniteTypeStack Mβ :=
            ⟨hMprop.2.2.2.1, hMprop.2.2.2.2.1, hMprop.2.2.1⟩
          let hEvProper :=
            properDMStack_hom_isProper hM hX2 hMprop.2.2.2.2.2 (evaluationProductMorphism V 2 β)
          LinearMap.lTensor ℚ eX2.toAddMonoidHom.toIntLinearMap
            (chowProperPushforward ℂ 6 hM hX2 (evaluationProductMorphism V 2 β) hEvProper
              (virtualFundamentalClass V 2 β 6))
      LinearMap.lTensor ℚ
          (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ p5OffDiagonal.ι).toIntLinearMap
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ i2).toIntLinearMap αX2) =
        (1 : ℚ) ⊗ₜ[ℤ]
          TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle I.subschemeι 6) := by
  classical
  intro Y V i iP5 hiP5 X2 i2 hi2 hX2Props e I hI S hX2 eX2 αX2
  replace hI := by simpa only [lineCoeff_def] using hI
  have : Smooth Y.hom := hSmooth
  have : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hSmooth
  have : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
  have : IsProjective V.over.hom := V.projective
  have : SmoothOfRelativeDimension 4 V.over.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : AlgebraicGeometry.IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let : X2.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X2.hom⟩
  let : i2.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hi2⟩
  have : IsLocallyNoetherian X2.left := hX2Props.2.1
  have : LocallyOfFiniteType X2.hom := hX2Props.2.2.2.1
  have : LocallyOfFiniteType (X2.left ↘ Spec (CommRingCat.of ℂ)) := hX2Props.2.2.2.1
  have : IsSeparated X2.hom := hX2Props.2.2.2.2.1
  have : QuasiCompact X2.hom := hX2Props.2.2.2.2.2
  -- Step 1: `i2 : X2.left ⟶ p5Pair` is a closed immersion (hence proper), and its restriction
  -- `i2U : UXX.toScheme ⟶ p5Inc` is a closed immersion (hence proper).
  have hiP5_closed : AlgebraicGeometry.IsClosedImmersion iP5 := by
    change AlgebraicGeometry.IsClosedImmersion (i.left ≫ (standardProjectiveComparison 5).hom)
    infer_instance
  have hi2_closed : AlgebraicGeometry.IsClosedImmersion i2 :=
    schemePower2_lift_isClosedImmersion V.over.hom P5.toBase iP5 hiP5 _
  have : IsProper i2 := inferInstance
  -- Define `UXX`, `i2U`, and the stack versions matching `degree_one_map_comparison`.
  let UXX : X2.left.Opens := i2 ⁻¹ᵁ p5OffDiagonal
  let i2U : UXX.toScheme ⟶ p5Inc :=
    IsOpenImmersion.lift p5OffDiagonal.ι (UXX.ι ≫ i2) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨i2 (UXX.ι x), x.2⟩, rfl⟩)
  have hi2U_fac : i2U ≫ p5OffDiagonal.ι = UXX.ι ≫ i2 := IsOpenImmersion.lift_fac _ _ _
  have hi2U_closed : AlgebraicGeometry.IsClosedImmersion i2U := closedImmersion_restrict_open i2 p5OffDiagonal
  have : IsProper i2U := inferInstance
  have : LocallyOfFiniteType (UXX.ι ≫ X2.hom) := inferInstance
  have : IsLocallyNoetherian UXX.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (UXX.ι ≫ X2.hom)
  have : IsSeparated (UXX.ι ≫ X2.hom) := inferInstance
  have : QuasiCompact (UXX.ι ≫ X2.hom) := by
    have : AlgebraicGeometry.IsNoetherian X2.left := by
      have : CompactSpace X2.left := ⟨by
        simpa only [Set.preimage_univ] using
          QuasiCompact.isCompact_preimage (f := X2.hom) Set.univ isOpen_univ isCompact_univ⟩
      exact {}
    have : CompactSpace UXX.toScheme :=
      isCompact_iff_compactSpace.mp
        (TopologicalSpace.NoetherianSpace.isCompact (UXX : Set X2.left))
    exact quasiCompact_of_compactSpace _
  -- Step 2: Set up `degree_one_map_comparison` and `degree_one_support`.
  let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
  let HQ : ℕ → Type _ := fun k ↦
    ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
  let HC : ℕ → Type _ := fun k ↦
    ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
  let _ : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
  let P : HC 2 :=
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
      (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
      (hyperplaneClass Y i : HQ 2)
  let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
      Prop :=
    (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
      (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
  have : SmoothOfRelativeDimension 6 (I.subschemeι ≫ p5Inc.toBase) :=
    (degreeOneLineIncidenceComponents F hF hhom hSmooth I hI).1
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ p5Inc.toBase)
  obtain ⟨Iβ', Φ', _, hB', hC', _⟩ := degree_one_map_comparison F hF hhom hSmooth I hI
  have hSupp0 := incidence_correlator_count_degree_one_support F hF hhom hSmooth e
  have hSupp : (∀ β ∈ S, degOne β) ∧
      (∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
        (hβ : degOne β), Nonempty (Iβ' β hβ).toScheme → β ∈ S) :=
    ⟨hSupp0.1, hSupp0.2 I Iβ' Φ'⟩
  -- Stack setup for `UXX` and `openMapXX`.
  let UXXStack : StackOver (Spec (CommRingCat.of ℂ)) :=
    ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
  let hUXX : IsDeligneMumford UXXStack.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack UXXStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack UXXStack := by
    have : IsSeparated (Over.mk (UXX.ι ≫ X2.hom)).hom :=
      inferInstanceAs (IsSeparated (UXX.ι ≫ X2.hom))
    have : QuasiCompact (Over.mk (UXX.ι ≫ X2.hom)).hom :=
      inferInstanceAs (QuasiCompact (UXX.ι ≫ X2.hom))
    have : LocallyOfFiniteType (Over.mk (UXX.ι ≫ X2.hom)).hom :=
      inferInstanceAs (LocallyOfFiniteType (UXX.ι ≫ X2.hom))
    exact schemeStackOver_dm_ft (Over.mk (UXX.ι ≫ X2.hom))
  have hOpenFlatAndPure := openImm_flat_and_pure X2 UXX
  -- Step 3: Compute the contribution of each `β ∈ S` via `eval_term_abstract`.
  have hTerm : ∀ β (hβS : β ∈ S),
      let Mβ := stableMapDMRealization V 2 β
      let hMprop := stableMapDMRealization_properties.{0} V 2 β
      let hM : IsDeligneMumford Mβ.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack Mβ ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack Mβ :=
        ⟨hMprop.2.2.2.1, hMprop.2.2.2.2.1, hMprop.2.2.1⟩
      let hEvProper :=
        properDMStack_hom_isProper hM hX2 hMprop.2.2.2.2.2 (evaluationProductMorphism V 2 β)
      have hβ : degOne β := hSupp.1 β hβS
      have hClosedIβ : AlgebraicGeometry.IsClosedImmersion (Iβ' β hβ).ι :=
        IsClosedImmersion.of_isPreimmersion (Iβ' β hβ).ι (by
          rw [Scheme.Opens.range_ι]
          exact (hB'.1 β hβ).1)
      LinearMap.lTensor ℚ
          (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ p5OffDiagonal.ι).toIntLinearMap
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ i2).toIntLinearMap
            (LinearMap.lTensor ℚ eX2.toAddMonoidHom.toIntLinearMap
              (chowProperPushforward ℂ 6 hM hX2 (evaluationProductMorphism V 2 β) hEvProper
                (virtualFundamentalClass V 2 β 6)))) =
        (1 : ℚ) ⊗ₜ[ℤ]
          TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle ((Iβ' β hβ).ι ≫ I.subschemeι) 6) := by
    intro β hβS Mβ hMprop hM hEvProper hβ hClosedIβ
    obtain ⟨_, hDim, _, hU, _, hFlat, hPure, hSmoothU, hIβ, _, _, _, hSmoothI, hVirtU, _⟩ :=
      hC' β hβ
    exact eval_term_abstract (pullback.fst P5.toBase P5.toBase ≫ P5.toBase) p5OffDiagonal X2 i2 hi2
      UXX rfl i2U hi2U_fac I (Iβ' β hβ) hX2 hUXX hOpenFlatAndPure.1 hOpenFlatAndPure.2
      Mβ hM (evaluationProductMorphism V 2 β) hEvProper (virtualFundamentalClass V 2 β)
      _ hDim hU hFlat hPure hSmoothU hIβ hSmoothI hVirtU (Φ' β hβ) (hB'.1 β hβ).2.1 (hB'.1 β hβ).2.2
  -- Step 4: Sum `hTerm` over `β ∈ S` and combine the clopen disjoint cover of `I.subscheme`.
  dsimp only [αX2]
  rw [map_sum, map_sum, ← clopen_cover_cycle_sum I.subschemeι S degOne Iβ'
    (fun β hβ => (hB'.1 β hβ).1) hB'.2.1 hB'.2.2 hSupp.1 hSupp.2 6,
    map_sum, TensorProduct.tmul_sum, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun β _ => hTerm β.1 β.2

end HodgeAtoms
