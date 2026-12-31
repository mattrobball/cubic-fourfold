module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_center_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_center_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_hyperplane_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.center_gysin_compare

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" => Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)

/-- The exceptional Kirwan column corresponds to the complexified rational center summand. -/
theorem finiteSliceKirwanClasses_inr_eq_embedZ
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (hB : h.ordinaryAmbientDimension = n) (hD : h.ordinaryDivisorDimension = n - 1)
    (q : ℕ) (l : Fin (r - 1)) (a : ιZ q) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    letI : IsProjective X.over.hom := X.projective
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let cn := masterCenterNormalData X I r hr codimension
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    (eulerBettiComparison Xt).symm ((complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm
      (finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ (.inr ⟨q, l, a⟩))) =
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of _ q (bZ q a))))) := by
  intro Xt dec cn YZ TC TZ VC VZ isoZ pullZ decZ
  have hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1 := by omega
  let j : D[X.over,I] ⟶ Bl[X.over,I] :=
    Over.homMk I.exceptionalDivisor.subschemeι rfl
  let D := ComplexPoint D[X.over,I]
  let B := ComplexPoint Bl[X.over,I]
  let d := h.ordinaryDivisorDimension
  let m := h.ordinaryAmbientDimension
  let : IsProjective X.over.hom := X.projective
  let : IsProjective Bl[X.over,I].hom := (blowup_projectivity (X := X.over) I).2
  let : IsClosedImmersion j.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  let : CompactSpace B := IsProjective.complexPoint_compactSpace (X := Bl[X.over,I])
  let : CompactSpace D :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion j).compactSpace
  let := h.ordinaryDivisorSmooth
  let := h.ordinaryAmbientSmooth
  let := h.ordinaryDivisorHausdorff
  let := h.ordinaryAmbientHausdorff
  let := h.ordinaryDivisorSecondCountable
  let := h.ordinaryAmbientSecondCountable
  let orientedD := complexChartTauOrientation d D
  let orientedB := complexChartTauOrientation m B
  let := orientedD.choose
  let := orientedB.choose
  let oD := orientedD.choose_spec.choose
  let oB := orientedB.choose_spec.choose
  let k := 2 * l.val + q
  let pPower := (singularCohomologyCupPower (TopCat.of D) h.p).val l.val
  let πScheme := (I.comapIso I.blowUpπ).hom ≫
    Limits.pullback.snd I.blowUpπ I.subschemeι
  let π : D[X.over,I] ⟶ Z[X.over,I] := Over.homMk πScheme (by
    change πScheme ≫ I.subschemeι ≫ X.over.hom =
      I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.over.hom
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    simp [πScheme, Scheme.IdealSheafData.exceptionalDivisor])
  let push := bettiOrientedGysinPushforward ℂ (2 * d) (2 * m) D B oD oB
    (TopCat.ofHom (Point.continuousMap j)) k (k + 2) (by omega)
  let : SmoothOfRelativeDimension n Bl[X.over,I].hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : SmoothOfRelativeDimension (n - 1) D[X.over,I].hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional X.over.hom n r I hrn
  let cup := (TopCat.of D).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
    (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * l.val) q k rfl pPower
  let pull := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap π)) q).hom
  let G := push ∘ₗ cup ∘ₗ pull
  let e : TC ≅ TZ := TopCat.isoOfHomeo (Point.isoMapHomeomorph cn.2.1)
  let x := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) e.hom q).hom (bZ q a)
  have cancel : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) isoZ q).hom x = bZ q a := by
    have hc := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) e.inv e.hom q
    rw [e.inv_hom_id, TopCat.singularCohomologyMap_id] at hc
    exact (congrArg (fun φ => ModuleCat.Hom.hom φ (bZ q a)) hc).symm
  let : SmoothOfRelativeDimension (n - 1)
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.over.hom) :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional X.over.hom n r I hrn
  let decD := complexChartTauOrientation (n - 1) D
  let decB := complexChartTauOrientation n B
  have hp := degenerationHyperplane_eq_rationalToComplexComparison h (n - 1) hD
  have comp := blowupDecompositionMapComponents_snd_baseChange_lof X I n r hr hrn
    codimension cn.1 l q (k + 2) rfl isoZ G (by
      intro β
      refine (rationalToComplexComparison_blowupDecompositionExceptional X I n r hr hrn
        l q β h.p hp).trans ?_
      exact bettiOrientedGysinPushforward_cast_dim ℂ
        (instD₁ := decD.choose) (instD₂ := orientedD.choose)
        (instB₁ := decB.choose) (instB₂ := orientedB.choose)
        decD.choose_spec.choose oD decB.choose_spec.choose oB
        (congrArg (2 * ·) hD.symm) hB.symm
        (heq_complexChartTauOrientation_choose_of_dim_eq D[X.over,I] hD.symm)
        (heq_complexChartTauOrientation_orientation_of_dim_eq D[X.over,I] hD.symm)
        (heq_complexChartTauOrientation_choose_of_dim_eq Bl[X.over,I] hB.symm)
        (heq_complexChartTauOrientation_orientation_of_dim_eq Bl[X.over,I] hB.symm)
        (TopCat.ofHom (Point.continuousMap j)) (m := k) (t := k + 2)
        (by omega) (by omega) (cup (pull (rationalToComplexComparison TZ q β)))) x
  dsimp only at comp
  rw [cancel, blowupDecompositionMapComponents_snd] at comp
  apply (eulerBettiComparison Xt).symm_apply_eq.mpr
  apply (complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm_apply_eq.mpr
  rw [ordinaryCohomologyPullback_of]
  exact (finiteSliceKirwanClasses_inr_kirwan X I r hr codimension g h bX bZ
    hUnitX hUnitZ hDim q l a).trans comp.symm

end HodgeAtoms
