module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_initial_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.def.iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "E[" X "," I "]" => Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- Cohomology pullback along a continuous map acts on a single degree summand. -/
theorem ordinaryCohomologyPullback_of {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (q : ℕ)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    ordinaryCohomologyPullback ℂ f (DirectSum.of _ q a) =
      DirectSum.of _ q ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) q).hom a) := by
  have h := ordinaryCohomologyPullback_toLinearMap (K := ℂ) (X := TopCat.of A) (Z := TopCat.of B)
    (f := TopCat.ofHom f)
  refine (LinearMap.congr_fun h (DirectSum.of _ q a)).trans ?_
  exact DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) n).hom) q a

/-- Existence of the blowup initial classes pinned by `IritaniBlowupInitialClasses`:
the blowup Kirwan images of the finite-slice classes form a homogeneous basis and the
class of the smooth center is the complex-oriented Gysin pushforward of the unit. -/
theorem iritaniBlowupInitialClasses_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I]))) :
    ∃ zClass : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ,
      IritaniBlowupInitialClasses X I r hr codimension g h bX bZ hUnitX hUnitZ zClass := by
  classical
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let F := ComplexPoint W[X.over,I]
  let H := BorelCohomologyRing F ℂ
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let cn := masterCenterNormalData X I r hr codimension
  let Z := Z[X.over,I]
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
  let HZ := OrdinaryCohomologyRing (ComplexPoint Z) ℂ
  let HCenter := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z) := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ hUnitX hUnitZ
  let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
  let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
    DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
  let φX (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
  let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
  let inclZ : Z ⟶ X.over := Over.homMk I.subschemeι rfl
  let restrictZ : HX →ₐ[ℂ] HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap inclZ)
  let toCenter : HZ →ₐ[ℂ] HCenter :=
    ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
  let κT : H →ₗ[ℂ] HT := masterKirwanMapTotal X.over I g h
  let Index := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
  let cSlice : Index → H := Sum.elim cX cZ
  let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ hUnitX hUnitZ
  -- structure data for the four manifolds
  let nE := h.ordinaryDivisorDimension
  let nT := h.ordinaryAmbientDimension
  let nZ := cn.2.2.1
  let nX := nZ + r
  let Xtilde := Bl[X.over,I]
  let E := E[X.over,I]
  let φ : Xtilde ⟶ X.over := Over.homMk I.blowUpπ rfl
  let inclE : E ⟶ Xtilde := Over.homMk I.exceptionalDivisor.subschemeι rfl
  let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
    (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
  let π : E ⟶ Z := Over.homMk πSch (by
    change πSch ≫ (I.subschemeι ≫ X.over.hom) =
      I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.over.hom)
    have hπ : πSch ≫ I.subschemeι = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
      change ((I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι) ≫ I.subschemeι = _
      rw [Category.assoc, ← pullback.condition, ← Category.assoc,
        Scheme.IdealSheafData.comapIso_hom_fst]
      rfl
    rw [← Category.assoc, hπ, Category.assoc])
  let pClass : OrdinaryCohomologyRing (ComplexPoint E) ℂ := DirectSum.of _ 2 h.p
  have hSmoothX : SmoothOfRelativeDimension nX X.over.hom := by
    have hPure : TauCeti.IsPureDimensional (nZ + r) X.over.left := cn.2.2.2.2.1
    have hdim : TopologicalSpace.dim X.over.left = nX := by
      show TopologicalSpace.dim X.over.left = nZ + r
      change ((topologicalKrullDim X.over.left).unbotD 0).toNat = nZ + r
      rw [TauCeti.isPureDimensional_iff_topologicalKrullDim_eq.mp hPure]
      rfl
    rw [← hdim]
    exact inferInstance
  have hZproj : IsProjective Z.hom := by
    obtain ⟨P⟩ := X.projective.nonempty_presentation
    have : IsClosedImmersion P.immersion := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := I.subschemeι ≫ P.immersion
              isClosedImmersion := inferInstance
              immersion_toBase := by
                change (I.subschemeι ≫ P.immersion) ≫ _ = I.subschemeι ≫ X.over.hom
                rw [Category.assoc, P.immersion_toBase]
                rfl }⟩⟩
  haveI : SmoothOfRelativeDimension nX X.over.hom := hSmoothX
  haveI : SmoothOfRelativeDimension nZ Z.hom := cn.2.2.2.1
  haveI : SmoothOfRelativeDimension nE E.hom := h.ordinaryDivisorSmooth
  haveI : SmoothOfRelativeDimension nT Xtilde.hom := h.ordinaryAmbientSmooth
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProjective Z.hom := hZproj
  haveI : IsProjective Xtilde.hom := (blowup_projectivity (X := X.over) I).2
  haveI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space (X := X.over)
  haveI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace (X := X.over)
  haveI : T2Space (ComplexPoint Z) := cn.2.2.2.2.2.2.2.2.1
  haveI : IsClosedImmersion inclZ.left := by
    change IsClosedImmersion I.subschemeι
    infer_instance
  haveI : CompactSpace (ComplexPoint Z) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion inclZ).compactSpace
  haveI : T2Space (ComplexPoint E) := h.ordinaryDivisorHausdorff
  haveI : IsClosedImmersion inclE.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  haveI : CompactSpace (ComplexPoint E) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion inclE).compactSpace
  haveI : T2Space (ComplexPoint Xtilde) := IsProjective.complexPoint_t2Space (X := Xtilde)
  haveI : CompactSpace (ComplexPoint Xtilde) := IsProjective.complexPoint_compactSpace (X := Xtilde)
  let chartsX := (complexChartTauOrientation nX (ComplexPoint X.over)).choose
  let oX := (complexChartTauOrientation nX (ComplexPoint X.over)).choose_spec.choose
  have hoX := (complexChartTauOrientation nX (ComplexPoint X.over)).choose_spec.choose_spec
  let chartsZ := (complexChartTauOrientation nZ (ComplexPoint Z)).choose
  let oZ := (complexChartTauOrientation nZ (ComplexPoint Z)).choose_spec.choose
  have hoZ := (complexChartTauOrientation nZ (ComplexPoint Z)).choose_spec.choose_spec
  let chartsE := (complexChartTauOrientation nE (ComplexPoint E)).choose
  let oE := (complexChartTauOrientation nE (ComplexPoint E)).choose_spec.choose
  have hoE := (complexChartTauOrientation nE (ComplexPoint E)).choose_spec.choose_spec
  let chartsT := (complexChartTauOrientation nT (ComplexPoint Xtilde)).choose
  let oT := (complexChartTauOrientation nT (ComplexPoint Xtilde)).choose_spec.choose
  have hoT := (complexChartTauOrientation nT (ComplexPoint Xtilde)).choose_spec.choose_spec
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint X.over) := chartsX
  letI : ChartedSpace (Fin (2 * nZ) → ℝ) (ComplexPoint Z) := chartsZ
  letI : ChartedSpace (Fin (2 * nE) → ℝ) (ComplexPoint E) := chartsE
  letI : ChartedSpace (Fin (2 * nT) → ℝ) (ComplexPoint Xtilde) := chartsT
  let zClass : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
    DirectSum.of _ (2 * r)
      (bettiOrientedGysinPushforward ℂ (2 * nZ) (2 * nX) (ComplexPoint Z)
        (ComplexPoint X.over) oZ oX (TopCat.ofHom (Point.continuousMap inclZ))
        0 (2 * r) (by dsimp [nX]; omega) (unitClass (TopCat.of (ComplexPoint Z))))
  have hBM0 := blowup_cohomology_basis X.over ⟨X.isIntegral, X.projective⟩ I r hr
      codimension g h bX bZ hUnitX hUnitZ
  obtain ⟨hDimBM, hBM⟩ := hBM0
  have hbase := hBM.1
  have hexc := hBM.2.1
  obtain ⟨bbasis, hbasis⟩ := hBM.2.2
  have h6 : ∀ i : Σ d, ιX d,
      κT (cX i) = ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (φX i) := by
    intro i
    refine (masterKirwanMapTotal_apply_of X.over I g h i.1 (c.1 i.1 i.2)).trans ?_
    rw [hbase i.1 i.2]
    exact (ordinaryCohomologyPullback_of (Point.continuousMap φ) i.1 (bX i.1 i.2)).symm
  have hmul_all : ∀ i : Σ d, Fin (r - 1) × ιZ d,
      (pClass ^ i.2.1.val *
          ordinaryCohomologyPullback ℂ (Point.continuousMap π) (φZ ⟨i.1, i.2.2⟩))
            (2 * i.2.1.val + i.1) =
        (TopCat.of (ComplexPoint E[X.over,I])).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * i.2.1.val) i.1 (2 * i.2.1.val + i.1) rfl
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint E[X.over,I])) h.p).val i.2.1.val)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap (masterExceptionalProj X.over I))) i.1).hom
              (bZ i.1 i.2.2)) := by
    intro i
    have hpow : (pClass ^ i.2.1.val) =
        DirectSum.of (fun n : ℕ => (Hℂ (TopCat.of (ComplexPoint E)) n : Type))
          (2 * i.2.1.val)
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint E)) h.p).val i.2.1.val) := by
      have hp := (singularCohomologyCupPower (TopCat.of (ComplexPoint E)) h.p).2.2.2.1 i.2.1.val
      exact hp.symm
    have hpull : ordinaryCohomologyPullback ℂ (Point.continuousMap π) (φZ ⟨i.1, i.2.2⟩) =
        DirectSum.of (fun n : ℕ => (Hℂ (TopCat.of (ComplexPoint E)) n : Type)) i.1
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap π)) i.1).hom
              (bZ i.1 i.2.2)) :=
      ordinaryCohomologyPullback_of (Point.continuousMap π) i.1 (bZ i.1 i.2.2)
    rw [hpow, hpull]
    rw [ordinaryCohomologyRing_of_mul_of (ComplexPoint E)
      (p := 2 * i.2.1.val) (q := i.1) (n := 2 * i.2.1.val + i.1) rfl]
    exact DirectSum.of_eq_same (2 * i.2.1.val + i.1) _
  have h7 : ∀ i : Σ d, Fin (r - 1) × ιZ d,
      κT (cZ i) = DirectSum.of _ (2 * i.2.1.val + i.1 + 2)
        (bettiOrientedGysinPushforward ℂ (2 * nE) (2 * nT) (ComplexPoint E)
          (ComplexPoint Xtilde) oE oT (TopCat.ofHom (Point.continuousMap inclE))
          (2 * i.2.1.val + i.1) (2 * i.2.1.val + i.1 + 2) (by omega)
          ((pClass ^ i.2.1.val *
            ordinaryCohomologyPullback ℂ (Point.continuousMap π) (φZ ⟨i.1, i.2.2⟩))
              (2 * i.2.1.val + i.1))) := by
    intro i
    refine (masterKirwanMapTotal_apply_of X.over I g h (2 * i.2.1.val + i.1 + 2)
      (c.2.1 i.1 i.2.1 i.2.2)).trans ?_
    rw [hexc i.1 i.2.1 i.2.2]
    rw [hmul_all i]
    rfl
  have h8 : ∃ β : Module.Basis Index ℂ HT,
      ∀ a, β a = κT (cSlice a) ∧ ∀ d, d ≠ slice.2.2.1 a → (β a) d = 0 := by
    refine ⟨bbasis, ?_⟩
    intro a
    constructor
    · refine (hbasis a).trans ?_
      cases a with
      | inl i =>
        simp only [Sum.elim_inl]
        rw [DirectSum.lof_eq_of]
        exact ((ordinaryCohomologyPullback_of (Point.continuousMap φ) i.1 (bX i.1 i.2)).symm).trans
          (h6 i).symm
      | inr i =>
        simp only [Sum.elim_inr]
        rw [DirectSum.lof_eq_of]
        simp only [LinearMap.comp_apply]
        rw [← hmul_all i]
        exact (h7 i).symm
    · intro d hd
      refine (congrArg (fun x => x d) (hbasis a)).trans ?_
      cases a with
      | inl i =>
        simp only [Sum.elim_inl]
        rw [DirectSum.lof_eq_of]
        have hdeg : slice.2.2.1 (Sum.inl i) = i.1 := rfl
        rw [hdeg] at hd
        exact DirectSum.of_eq_of_ne i.1 d _ hd
      | inr i =>
        simp only [Sum.elim_inr]
        rw [DirectSum.lof_eq_of]
        have hdeg : slice.2.2.1 (Sum.inr i) = 2 * i.2.1.val + i.1 + 2 := by
          show i.1 + 2 * i.2.1.val + 2 = 2 * i.2.1.val + i.1 + 2
          omega
        rw [hdeg] at hd
        exact DirectSum.of_eq_of_ne (2 * i.2.1.val + i.1 + 2) d _ hd
  refine ⟨zClass, ⟨?_⟩⟩
  refine ⟨(kirwanBasisImagesDimension X.over I r hr codimension g h).2, hSmoothX, ?_⟩
  refine ⟨chartsX, chartsZ, chartsE, chartsT, ?_⟩
  refine ⟨oX, oZ, oE, oT, ?_⟩
  exact ⟨hoX, hoZ, hoE, hoT, rfl, h6, h7, h8⟩

end HodgeAtoms
