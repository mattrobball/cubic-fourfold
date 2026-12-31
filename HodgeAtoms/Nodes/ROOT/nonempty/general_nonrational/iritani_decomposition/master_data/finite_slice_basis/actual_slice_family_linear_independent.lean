module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.cup_power
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import Hironaka.Algebra.Util.JacobsonCover
import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import Hironaka.Scheme.Smooth.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The combined family of actual slice classes `c_i` and `c_(ℓ,m)` in `⨁_k H_T^k(W(ℂ); ℂ)`
is `ℂ`-linearly independent. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family_linear_independent"]
theorem actualSliceFamilyLinearIndependent
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    let H := fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) q)
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    let vec : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q) → ⨁ k, H k :=
      Sum.elim
        (fun i => DirectSum.lof ℂ ℕ H i.1 (c.1 i.1 i.2))
        (fun i => DirectSum.lof ℂ ℕ H (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2))
    LinearIndependent ℂ vec := by
  extract_lets H c vec
  let κ := DirectSum.lmap (fun k => (kirwanMapXTilde h k).hom)
  apply LinearIndependent.of_comp κ
  let _ : AlgebraicGeometry.IsIntegral X.left := hX.1
  let _ : IsProjective X.hom := hX.2
  let _ : IsGrothendieckProjective X.hom := projectiveToGrothendieckProjective X.hom
  let dX : ℕ := TopologicalSpace.dim X.left
  let dZ : ℕ := TopologicalSpace.dim I.subscheme
  let _ : SmoothOfRelativeDimension dX X.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.hom
  let _ : SmoothOfRelativeDimension dZ (I.subschemeι ≫ X.hom) :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  have hdX_eq : dX = dZ + r := by
    have : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
    obtain ⟨z0⟩ := (inferInstance : Nonempty I.subscheme)
    obtain ⟨z, hzClosed, -, -⟩ :=
      exists_isClosed_singleton_mem_specializes isClosed_univ (Set.mem_univ z0)
    have hzXClosed : IsClosed ({I.subschemeι z} : Set X.left) := by
      have hcm := I.subschemeι.isClosedMap _ hzClosed
      simpa [Set.image_singleton] using hcm
    have hcz : Order.coheight z = (dZ : ℕ∞) :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.hom) (d := dZ) z hzClosed
    have hcX : Order.coheight (I.subschemeι z) = (dX : ℕ∞) :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.hom) (d := dX) (I.subschemeι z) hzXClosed
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hmdZ : m = dZ := by exact_mod_cast hm.trans hcz
    have hmdX : m + r = dX := by exact_mod_cast hmr.trans hcX
    omega
  have hrn : r ≤ dX := by omega
  have hZdim : dZ = dX - r := by omega
  let _ : SmoothOfRelativeDimension (dX - r) (I.subschemeι ≫ X.hom) :=
    hZdim ▸ (inferInstance : SmoothOfRelativeDimension dZ (I.subschemeι ≫ X.hom))
  let _ : SmoothOfRelativeDimension dX (I.blowUpπ ≫ X.hom) :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.hom dX I
  let _ : SmoothOfRelativeDimension (dX - 1)
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom) :=
    smoothOfRelativeDimension_exceptional X.hom dX r I hrn
  have hI : I ≠ ⊥ := by
    intro hbot
    have : IsIso I.subschemeι := by
      rw [hbot]
      infer_instance
    have hdim : topologicalKrullDim I.subscheme = topologicalKrullDim X.left :=
      IsHomeomorph.topologicalKrullDim_eq I.subschemeι
        I.subschemeι.homeomorph.isHomeomorph
    have hXt : topologicalKrullDim X.left = (dX : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (n := dX) X.hom
    have hZt : topologicalKrullDim I.subscheme = ((dX - r : ℕ) : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (n := dX - r) (I.subschemeι ≫ X.hom)
    rw [hXt, hZt] at hdim
    have : dX - r = dX := by exact_mod_cast hdim
    omega
  have hBlNonempty : Nonempty I.blowUp := by
    have hnotall : ∃ x : X.left, x ∉ I.support := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective I.subschemeι := by
        intro x
        have hx : x ∈ Set.range I.subschemeι := by
          rw [I.range_subschemeι]
          exact hall x
        exact hx
      have hhomeo : IsHomeomorph I.subschemeι := by
        rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
        exact ⟨I.subschemeι.continuous, I.subschemeι.isClosedMap,
          (IsClosedImmersion.isClosedEmbedding (f := I.subschemeι)).injective, hsurj⟩
      have hdim : topologicalKrullDim I.subscheme = topologicalKrullDim X.left :=
        IsHomeomorph.topologicalKrullDim_eq I.subschemeι hhomeo
      have hXt : topologicalKrullDim X.left = (dX : WithBot ℕ∞) :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (n := dX) X.hom
      have hZt : topologicalKrullDim I.subscheme = ((dX - r : ℕ) : WithBot ℕ∞) :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (n := dX - r) (I.subschemeι ≫ X.hom)
      rw [hXt, hZt] at hdim
      have : dX - r = dX := by exact_mod_cast hdim
      omega
    obtain ⟨x, hx⟩ := hnotall
    have : IsIso (I.blowUpπ ∣_ I.support.compl) :=
      Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
    let y : (I.blowUpπ ⁻¹ᵁ I.support.compl).toScheme :=
      inv (I.blowUpπ ∣_ I.support.compl) ⟨x, hx⟩
    exact ⟨(I.blowUpπ ⁻¹ᵁ I.support.compl).ι y⟩
  have hKirwan := kirwanBasisImages X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
  rcases hKirwan with ⟨hKirwanX, hDim, hKirwanZ⟩
  have hAmbDim : h.ordinaryAmbientDimension = dX :=
    @SmoothOfRelativeDimension.eq_of_nonempty _ _ (I.blowUpπ ≫ X.hom) hBlNonempty
      h.ordinaryAmbientDimension dX h.ordinaryAmbientSmooth inferInstance
  have hDivDim : h.ordinaryDivisorDimension = dX - 1 := by omega
  have hAmbDim' : h.ordinaryAmbientDimension = dX - 1 + 1 := by omega
  have hDirectSumBasis :
      ∀ {V : ℕ → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
        {J : ℕ → Type} (b : ∀ q, Module.Basis (J q) ℂ (V q)),
        LinearIndependent ℂ (fun i : Σ q, J q => DirectSum.lof ℂ ℕ V i.1 (b i.1 i.2)) ∧
        Submodule.span ℂ (Set.range (fun i : Σ q, J q =>
          DirectSum.lof ℂ ℕ V i.1 (b i.1 i.2))) = ⊤ := by
    intro V _ _ J b
    constructor
    · rw [linearIndependent_iff']
      intro s c hc ⟨q, i⟩ hi
      have hq : DirectSum.component ℂ ℕ V q
          (∑ x ∈ s, c x • DirectSum.lof ℂ ℕ V x.1 (b x.1 x.2)) = 0 := by
        rw [hc, map_zero]
      rw [map_sum] at hq
      let sq : Finset (J q) :=
        s.preimage (Sigma.mk q) (Set.injOn_of_injective sigma_mk_injective)
      have hsum : ∑ j ∈ sq, c ⟨q, j⟩ • b q j = 0 := by
        rw [← hq]
        symm
        calc ∑ x ∈ s, DirectSum.component ℂ ℕ V q (c x • DirectSum.lof ℂ ℕ V x.1 (b x.1 x.2))
            = ∑ x ∈ s.filter (fun x => x.1 = q),
                DirectSum.component ℂ ℕ V q (c x • DirectSum.lof ℂ ℕ V x.1 (b x.1 x.2)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs with hxq
              · rfl
              · rw [map_smul, DirectSum.component.of]
                simp [hxq]
          _ = ∑ j ∈ sq, c ⟨q, j⟩ • b q j := by
              symm
              refine Finset.sum_nbij (Sigma.mk q) ?_ ?_ ?_ ?_
              · intro j hj
                exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hj, rfl⟩
              · intro j₁ _ j₂ _ heq
                exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
              · intro ⟨q', j⟩ hx
                rcases Finset.mem_filter.mp hx with ⟨hxs, rfl⟩
                exact ⟨j, Finset.mem_preimage.mpr hxs, rfl⟩
              · intro j _
                simp [DirectSum.component.lof_self]
      have hli := (linearIndependent_iff'.mp (b q).linearIndependent) sq (fun j => c ⟨q, j⟩) hsum
      exact hli i (Finset.mem_preimage.mpr hi)
    · rw [eq_top_iff]
      intro x _
      refine DirectSum.induction_on x (Submodule.zero_mem _) (fun q v => ?_)
        (fun a b ha hb => Submodule.add_mem _ ha hb)
      have hv : v ∈ Submodule.span ℂ (Set.range (b q)) := by
        rw [(b q).span_eq]
        trivial
      have hmap : DirectSum.lof ℂ ℕ V q v ∈
          Submodule.map (DirectSum.lof ℂ ℕ V q) (Submodule.span ℂ (Set.range (b q))) :=
        Submodule.mem_map_of_mem hv
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨⟨q, i⟩, rfl⟩
  have hXind : LinearIndependent ℂ (fun i : Σ q, ιX q =>
      DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint (Over.mk X.hom))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) i.1 (bX i.1 i.2)) :=
    (hDirectSumBasis bX).1
  have hXspan : Submodule.span ℂ (Set.range (fun i : Σ q, ιX q =>
      DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint (Over.mk X.hom))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) i.1 (bX i.1 i.2))) = ⊤ :=
    (hDirectSumBasis bX).2
  have hZind : LinearIndependent ℂ (fun m : Σ q, ιZ q =>
      DirectSum.lof ℂ ℕ (fun k =>
        (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) m.1 (bZ m.1 m.2)) :=
    (hDirectSumBasis bZ).1
  have hZspan : Submodule.span ℂ (Set.range (fun m : Σ q, ιZ q =>
      DirectSum.lof ℂ ℕ (fun k =>
        (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) m.1 (bZ m.1 m.2))) = ⊤ :=
    (hDirectSumBasis bZ).2
  let BlO : Over S := Over.mk (I.blowUpπ ≫ X.hom)
  let DO : Over S := Over.mk (I.exceptionalDivisor.subschemeι ≫ BlO.hom)
  have : SmoothOfRelativeDimension dX BlO.hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.hom dX I
  have : SmoothOfRelativeDimension (dX - 1) DO.hom :=
    smoothOfRelativeDimension_exceptional X.hom dX r I hrn
  let _ : IsProjective BlO.hom := (blowup_projectivity I).2
  let jO : DO ⟶ BlO := Over.homMk I.exceptionalDivisor.subschemeι rfl
  let _ : IsClosedImmersion jO.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  let hCompactB : CompactSpace (ComplexPoint BlO) :=
    IsProjective.complexPoint_compactSpace (X := BlO)
  let hCompactD : CompactSpace (ComplexPoint DO) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jO).compactSpace
  let _ := h.ordinaryDivisorHausdorff
  let _ := h.ordinaryAmbientHausdorff
  let _ := h.ordinaryDivisorSecondCountable
  let _ := h.ordinaryAmbientSecondCountable
  have hp_eq : h.p = ordinaryExceptionalHyperplaneClass X.hom dX r I hrn
      h.ordinaryDivisorHausdorff h.ordinaryDivisorSecondCountable := by
    have hp_chern :
        h.p = complexIntegralClass (TopCat.of (ComplexPoint DO)) 2
          (algebraicLineBundleFirstChernClass DO (dX - 1)
            ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
              g.ordinaryCartier.toInvertibleSheaf)) := by
      have hgen : ∀ (d : ℕ) (hd : d = dX - 1)
          [SmoothOfRelativeDimension d DO.hom],
          h.p = complexIntegralClass (TopCat.of (ComplexPoint DO)) 2
            (algebraicLineBundleFirstChernClass DO d
              ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
                g.ordinaryCartier.toInvertibleSheaf)) →
          h.p = complexIntegralClass (TopCat.of (ComplexPoint DO)) 2
            (algebraicLineBundleFirstChernClass DO (dX - 1)
              ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
                g.ordinaryCartier.toInvertibleSheaf)) := by
        intro d hd _ heq
        subst hd
        exact heq
      exact @hgen h.ordinaryDivisorDimension hDivDim h.ordinaryDivisorSmooth h.p_firstChern
    rw [hp_chern]
    simp only [ordinaryExceptionalHyperplaneClass, exceptionalHyperplaneIntegralClass,
      cartierDivisorRestrictedBundle_def]
    congr 1
    have hpull_dual :
        algebraicLineBundleFirstChernClass DO (dX - 1)
          (InvertibleSheaf.dual
            ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
              (InvertibleSheaf.dual g.ordinaryCartier.toInvertibleSheaf))) =
        algebraicLineBundleFirstChernClass DO (dX - 1)
          ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
            g.ordinaryCartier.toInvertibleSheaf) := by
      rw [algebraicLineBundleFirstChernClass_dual]
      change -algebraicLineBundleFirstChernClass DO (dX - 1)
          ((InvertibleSheaf.pullback jO.left).obj (InvertibleSheaf.dual g.ordinaryCartier.toInvertibleSheaf)) =
        algebraicLineBundleFirstChernClass DO (dX - 1)
          ((InvertibleSheaf.pullback jO.left).obj g.ordinaryCartier.toInvertibleSheaf)
      rw [← algebraicLineBundleFirstChernClass_pullback DO BlO (dX - 1) dX jO]
      rw [algebraicLineBundleFirstChernClass_dual]
      rw [map_neg, neg_neg]
      rw [algebraicLineBundleFirstChernClass_pullback DO BlO (dX - 1) dX jO]
    exact hpull_dual.symm
  let _ := h.ordinaryDivisorSmooth
  let _ := h.ordinaryAmbientSmooth
  let orientedD := complexChartTauOrientation h.ordinaryDivisorDimension (ComplexPoint DO)
  let orientedB := complexChartTauOrientation h.ordinaryAmbientDimension (ComplexPoint BlO)
  have h_main : ∀ (d n : ℕ) (hd : d = dX - 1) (hn : n = dX - 1 + 1)
      (hDim' : n = d + 1)
      (chartD : ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint DO))
      (oD : @TauCeti.HomologicalOrientation (ComplexPoint DO) (Fin (2 * d) → ℝ)
        inferInstance h.ordinaryDivisorHausdorff inferInstance inferInstance inferInstance
        chartD (2 * d))
      (chartB : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint BlO))
      (oB : @TauCeti.HomologicalOrientation (ComplexPoint BlO) (Fin (2 * n) → ℝ)
        inferInstance h.ordinaryAmbientHausdorff inferInstance inferInstance inferInstance
        chartB (2 * n)),
      (∀ q (l : Fin (r - 1)) i,
        let k := 2 * l.val + q
        let pPower := (singularCohomologyCupPower (TopCat.of (ComplexPoint DO)) h.p).val l.val
        let πScheme := (I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι
        let πO : DO ⟶ Z[X,I] := Over.homMk πScheme (by
          change πScheme ≫ (I.subschemeι ≫ X.hom) =
            I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom)
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          simp [πScheme, Scheme.IdealSheafData.exceptionalDivisor])
        (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i) =
          (@bettiOrientedGysinPushforward ℂ _ (2 * d) (2 * n)
            (ComplexPoint DO) (ComplexPoint BlO)
            inferInstance h.ordinaryDivisorHausdorff chartD hCompactD
            inferInstance h.ordinaryAmbientHausdorff chartB hCompactB
            oD oB (TopCat.ofHom (Point.continuousMap jO)) k (k + 2) (by omega))
          ((TopCat.of (ComplexPoint DO)).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
            pPower
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap πO)) q).hom (bZ q i)))) →
      LinearIndependent ℂ (κ ∘ vec) := by
    intro d n hd hn hDim' chartD oD chartB oB hKZ
    subst hd
    subst hn
    have hCand := candidate_classes_independent X.hom dX r I hr hrn hI
      (ιX := Σ q, ιX q) (ιZ := Σ q, ιZ q) Sigma.fst Sigma.fst
      (fun i => bX i.1 i.2) (fun m => bZ m.1 m.2)
      hXind hXspan hZind hZspan
      h.ordinaryDivisorHausdorff h.ordinaryDivisorSecondCountable hCompactD chartD oD
      h.ordinaryAmbientHausdorff hCompactB chartB oB
    let e : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q) ≃
        (Σ q, ιX q) ⊕ (Fin (r - 1) × Σ q, ιZ q) :=
      Equiv.sumCongr (Equiv.refl _)
        { toFun := fun ⟨q, l, i⟩ => ⟨l, ⟨q, i⟩⟩
          invFun := fun ⟨l, ⟨q, i⟩⟩ => ⟨q, l, i⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    convert hCand.comp e e.injective using 1
    funext x
    rcases x with ⟨q, i⟩ | ⟨q, l, i⟩
    · dsimp only [Function.comp_apply, κ, vec, e, H,
        Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply, Sum.elim_inl]
      rw [DirectSum.lmap_lof, hKirwanX q i]
      rfl
    · dsimp only [Function.comp_apply, κ, vec, e, H,
        Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.coe_fn_mk, Sum.elim_inr]
      have hpPow : ∀ t : ℕ,
          (singularCohomologyCupPower (TopCat.of (ComplexPoint DO)) h.p).val t =
            Nat.rec
              (motive := fun t => (TopCat.of (ComplexPoint DO)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * t))
              (((TopCat.of (ComplexPoint DO)).singularCochainComplex
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
                ((TopCat.of (ComplexPoint DO)).constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))))
              (fun s prev =>
                (TopCat.of (ComplexPoint DO)).singularCup ℂ
                  ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
                  (2 * s) 2 (2 * (s + 1)) (by rw [Nat.mul_succ]) prev
                  (ordinaryExceptionalHyperplaneClass X.hom dX r I hrn
                    h.ordinaryDivisorHausdorff h.ordinaryDivisorSecondCountable))
              t := by
        intro t
        induction t with
        | zero => exact (singularCohomologyCupPower (TopCat.of (ComplexPoint DO)) h.p).property.1
        | succ s ih =>
          rw [(singularCohomologyCupPower (TopCat.of (ComplexPoint DO)) h.p).property.2.1 s,
            ih, hp_eq]
      rw [DirectSum.lmap_lof, hKZ q l i, hpPow l.val]
      rfl
  exact h_main h.ordinaryDivisorDimension h.ordinaryAmbientDimension hDivDim hAmbDim' hDim
    orientedD.choose orientedD.choose_spec.choose
    orientedB.choose orientedB.choose_spec.choose hKirwanZ

end HodgeAtoms
