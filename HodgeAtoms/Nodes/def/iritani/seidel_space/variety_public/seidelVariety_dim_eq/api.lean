module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.chart
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.LocalHomologyVanishing
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativePairExcision
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import Other.AlgebraicGeometry.Cycle.Component.PointPurity
import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClass
import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

/-- The second divided by the first coordinate on the zero chart of the Seidel space. -/
noncomputable def seidelChartZeroCoord (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (e : ↥(seidelChartZero k Y)) : ℂ :=
  (Classical.choose (seidelChartZero_exists_mk k Y e)).val 1 /
    (Classical.choose (seidelChartZero_exists_mk k Y e)).val 0

/-- On a class with a representative having nonzero first coordinate, the zero-chart
coordinate is the quotient of its two coordinates. -/
theorem seidelChartZeroCoord_mk (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] {v : SeidelVector} {y : Y} (hv : v.val 0 ≠ 0) :
    seidelChartZeroCoord k Y ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv⟩ =
      v.val 1 / v.val 0 := by
  classical
  set e0 : ↥(seidelChartZero k Y) :=
    ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv⟩
  let v' : SeidelVector := Classical.choose (seidelChartZero_exists_mk k Y e0)
  obtain ⟨y', hv', heq⟩ := Classical.choose_spec (seidelChartZero_exists_mk k Y e0)
  have hvv : seidelMk k v y = seidelMk k v' y' := heq
  obtain ⟨s, hs, -⟩ := (seidelMk_eq_seidelMk_iff (k := k) (Y := Y)).mp hvv
  have h1 : v.val 1 = (s : ℂ) * v'.val 1 := by
    rw [← hs]
    exact seidelVector_smul_val s v' 1
  have h0 : v.val 0 = (s : ℂ) * v'.val 0 := by
    rw [← hs]
    exact seidelVector_smul_val s v' 0
  change v'.val 1 / v'.val 0 = v.val 1 / v.val 0
  rw [h1, h0, mul_div_mul_left _ _ s.ne_zero]

/-- The zero chart of the Seidel space is homeomorphic to `ℂ × Y`, via the affine coordinate
`v₁ / v₀` and the projection `v₀^{-k} • y`. -/
noncomputable def seidelChartZeroHomeomorph (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    ↥(seidelChartZero k Y) ≃ₜ ℂ × Y := by
  classical
  have hW_cont : Continuous (seidelChartZeroCoord k Y) := by
    apply continuous_subtype_quotient_of_isQuotientMap
      (q := fun p : SeidelVector × Y => seidelMk k p.1 p.2)
      (F := fun p : SeidelVector × Y => p.1.val 1 / p.1.val 0)
      isQuotientMap_quotient_mk'
    · exact isOpen_ne_fun (f := fun p : SeidelVector × Y => p.1.val 0)
        ((continuous_apply (0 : Fin 2)).comp
          (continuous_subtypeVal.comp continuous_fst)) continuous_const
    · intro a x ha hqx
      have hmem : seidelMk k x.1 x.2 ∈ seidelChartZero k Y := by
        rw [show seidelMk k x.1 x.2 = seidelMk k a.1 a.2 from hqx]
        exact (seidelChartZero_mk_iff k Y).mpr ha
      exact (seidelChartZero_mk_iff k Y).mp hmem
    · rw [continuousOn_iff_continuous_domRestrict]
      have hnum : Continuous fun p : ↥{p : SeidelVector × Y | p.1.val 0 ≠ 0} =>
          p.1.1.val 1 :=
        (continuous_apply (1 : Fin 2)).comp
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))
      have hden : Continuous fun p : ↥{p : SeidelVector × Y | p.1.val 0 ≠ 0} =>
          p.1.1.val 0 :=
        (continuous_apply (0 : Fin 2)).comp
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))
      exact hnum.div hden (fun p => p.2)
    · intro a ha
      exact seidelChartZeroCoord_mk k Y ha
  let toFun : ↥(seidelChartZero k Y) → ℂ × Y := fun e =>
    (seidelChartZeroCoord k Y e, seidelChartProjZero k Y e)
  let mkVec : ℂ → SeidelVector := fun w =>
    ⟨fun i : Fin 2 => if i = 0 then (1 : ℂ) else w, by
      intro h
      have h0 : (1 : ℂ) = 0 := by
        have := congrFun h 0
        simpa using this
      exact one_ne_zero h0⟩
  let invFun : ℂ × Y → ↥(seidelChartZero k Y) := fun p =>
    ⟨seidelMk k (mkVec p.1) p.2, by
      rw [seidelChartZero_mk_iff]
      change (mkVec p.1).val 0 ≠ 0
      simp [mkVec]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro e
    obtain ⟨v, y, hv0, hv⟩ := seidelChartZero_exists_mk k Y e
    have he : e = ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩ :=
      Subtype.ext hv
    rw [he]
    apply Subtype.ext
    show seidelMk k (mkVec (seidelChartZeroCoord k Y
        ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩))
        (seidelChartProjZero k Y ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩) =
      seidelMk k v y
    rw [seidelChartZeroCoord_mk k Y hv0, seidelChartProjZero_mk k Y hv0]
    rw [seidelMk_eq_seidelMk_iff]
    refine ⟨(Units.mk0 (v.val 0) hv0)⁻¹, ?_, ?_⟩
    · apply Subtype.ext
      funext i
      fin_cases i
      · rw [seidelVector_smul_val]
        change (((Units.mk0 (v.val 0) hv0)⁻¹ : ℂˣ) : ℂ) * v.val 0 = 1
        rw [Units.val_inv_eq_inv_val, Units.val_mk0]
        exact inv_mul_cancel₀ hv0
      · rw [seidelVector_smul_val]
        simp only [mkVec]
        rw [if_neg]
        · rw [Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv, mul_comm]
          congr 1
        · decide
    · have hpow : (((Units.mk0 (v.val 0) hv0)⁻¹ : ℂˣ) ^ k : ℂˣ) =
          (Units.mk0 (v.val 0) hv0) ^ (-k) := by
        rw [inv_zpow, zpow_neg]
      rw [hpow]
  have hright : Function.RightInverse invFun toFun := by
    intro p
    obtain ⟨w, y⟩ := p
    have hv0 : (mkVec w).val 0 ≠ 0 := by simp [mkVec]
    apply Prod.ext
    · change seidelChartZeroCoord k Y
          ⟨seidelMk k (mkVec w) y, (seidelChartZero_mk_iff k Y).mpr hv0⟩ = w
      rw [seidelChartZeroCoord_mk k Y hv0]
      simp [mkVec]
    · change seidelChartProjZero k Y
          ⟨seidelMk k (mkVec w) y, (seidelChartZero_mk_iff k Y).mpr hv0⟩ = y
      rw [seidelChartProjZero_mk k Y hv0]
      have h1 : Units.mk0 ((mkVec w).val 0) hv0 = 1 := by
        apply Units.ext
        simp [mkVec]
      rw [h1]
      simp
  have hcont_to : Continuous toFun := by
    exact Continuous.prodMk hW_cont (seidelChartProjZero_continuous k Y)
  have hcont_inv : Continuous invFun := by
    apply Continuous.subtype_mk
    have hvec : Continuous fun p : ℂ × Y => mkVec p.1 := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_fst
    have hmk : Continuous fun q : SeidelVector × Y => seidelMk k q.1 q.2 :=
      continuous_quotient_mk'
    exact hmk.comp (hvec.prodMk continuous_snd)
  exact
    { toEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := hleft
          right_inv := hright }
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

/-- The zero-chart homeomorphism applies as the pair of the affine coordinate and projection. -/
theorem seidelChartZeroHomeomorph_apply (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (e : ↥(seidelChartZero k Y)) :
    seidelChartZeroHomeomorph k Y e =
      (seidelChartZeroCoord k Y e, seidelChartProjZero k Y e) := by
  rfl

/-- The Seidel variety of `Y` has dimension one more than `Y`. -/
theorem SeidelVariety.dim_eq {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) :
    TopologicalSpace.dim E.variety.over.left =
      TopologicalSpace.dim Y.over.left + 1 := by
  classical
  let F := ComplexPoint Y.over
  let d := TopologicalSpace.dim Y.over.left
  let dE := TopologicalSpace.dim E.variety.over.left
  haveI hYsm : SmoothOfRelativeDimension d Y.over.hom := inferInstance
  haveI hEsm : SmoothOfRelativeDimension dE E.variety.over.hom := inferInstance
  haveI hYproj : IsProjective Y.over.hom := Y.projective
  haveI hEproj : IsProjective E.variety.over.hom := E.variety.projective
  haveI hFcompact : CompactSpace F := inferInstance
  haveI hFt2 : T2Space F := inferInstance
  haveI hEt2 : T2Space (ComplexPoint E.variety.over) := inferInstance
  haveI hST2 : T2Space (SeidelSpace k F) := E.points.symm.t2Space
  haveI hcontF : ContinuousSMul ℂˣ F := by
    have hembed : Topology.IsClosedEmbedding (seidelFibreZero k F) :=
      (seidelFibreZero k F).continuous.isClosedEmbedding
        (seidelFibreZero_injective (k := k) (Y := F))
    let T₂ := TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
    let T₁ := TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
    let eL : (ULift Bool → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) :=
      { toFun := fun c => Pi.single (0 : Fin 1) (c ⟨true⟩)
        map_add' := by
          intro a b
          ext j
          fin_cases j
          simp
        map_smul' := by
          intro n a
          ext j
          fin_cases j
          simp }
    let tr : T₁ ⟶ T₂ := TauCeti.SplitTorus.ofLinearMap (R := ℂ) eL
    letI hEact : ModObj (T₂).X E.variety.over := E.action
    letI hHomAct₂ : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T₂).X)
        (ComplexPoint E.variety.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    letI hErestrict : ModObj (T₁).X E.variety.over :=
      Mod.scalarRestriction tr.hom.hom E.variety.over
    letI hHomAct : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T₁).X)
        (ComplexPoint E.variety.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    letI hScalAct : MulAction ℂˣ (ComplexPoint E.variety.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    have hEcont : ContinuousSMul ℂˣ (ComplexPoint E.variety.over) :=
      HodgeAtoms.complexPoint_continuousSMul E.variety.over
    have hcoord : ∀ (b : ℂˣ) (i : ULift Bool),
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift Bool)
          (ClosedPointAction.baseIso.hom ≫
            (ClosedPointAction.pointsEquiv.symm b ≫ tr.hom.hom)) i =
        (if i = ⟨true⟩ then b else 1) := by
      intro b i
      have hbase := ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm (R := ℂ) b
      rw [← Category.assoc]
      rw [TauCeti.SplitTorus.schemePointsMulEquiv_ofLinearMap (R := ℂ) (A := ℂ) eL]
      rw [Finsupp.linearEquivFunOnFinite_single]
      have heL : eL (Pi.single i (1 : ℤ)) =
          Pi.single (0 : Fin 1) (if i = ⟨true⟩ then 1 else 0) := by
        ext j
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp only [eL, Pi.single_eq_same]
        by_cases hi : i = ⟨true⟩
        · subst hi
          simp
        · have hne : (⟨true⟩ : ULift Bool) ≠ i := Ne.symm hi
          simp [hi, hne]
      rw [heL, Finsupp.linearEquivFunOnFinite_symm_single]
      rw [Finsupp.prod_single_index]
      · by_cases hi : i = ⟨true⟩
        · subst hi
          simp [hbase]
        · simp [hi]
      · simp
    let actE : ℂˣ × ComplexPoint E.variety.over → ComplexPoint E.variety.over := fun p =>
      lift (ClosedPointAction.pointsEquiv.symm p.1 ≫ tr.hom.hom) p.2 ≫
        ModObj.smul (M := (T₂).X) (X := E.variety.over)
    have hsmul_eq : ∀ (b : ℂˣ) (x : ComplexPoint E.variety.over),
        ((ClosedPointAction.pointsEquiv.symm b) • x : ComplexPoint E.variety.over) =
          actE (b, x) := by
      intro b x
      change ((ClosedPointAction.pointsEquiv.symm b) • x : ComplexPoint E.variety.over) =
        ((ClosedPointAction.pointsEquiv.symm b ≫ tr.hom.hom) • x :
          ComplexPoint E.variety.over)
      rw [CategoryTheory.Hom.smul_def, CategoryTheory.Hom.smul_def]
      change lift (ClosedPointAction.pointsEquiv.symm b) x ≫
          (CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomLeft
            tr.hom.hom E.variety.over ≫
            ModObj.smul (M := (T₂).X) (X := E.variety.over)) =
        lift (ClosedPointAction.pointsEquiv.symm b ≫ tr.hom.hom) x ≫
          ModObj.smul (M := (T₂).X) (X := E.variety.over)
      rw [← Category.assoc]
      congr 1
      rw [show CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomLeft
          tr.hom.hom E.variety.over =
          (tr.hom.hom ▷ E.variety.over) from
        CategoryTheory.MonoidalCategory.selfLeftAction_actionHomLeft _ _ _]
      exact CartesianMonoidalCategory.lift_whiskerRight
        (ClosedPointAction.pointsEquiv.symm b) x tr.hom.hom
    have hcontE : Continuous actE := by
      have hfun : actE =
          (fun p : ℂˣ × ComplexPoint E.variety.over =>
            ((ClosedPointAction.pointsEquiv.symm p.1) • p.2 :
              ComplexPoint E.variety.over)) := by
        funext p
        exact (hsmul_eq p.1 p.2).symm
      rw [hfun]
      exact hEcont.continuous_smul
    let actF : ℂˣ × F → ComplexPoint E.variety.over := fun p =>
      actE (p.1, E.points (seidelFibreZero k F p.2))
    have hcontOnE : Continuous actF := by
      have hmap : Continuous fun p : ℂˣ × F =>
          (p.1, E.points (seidelFibreZero k F p.2)) :=
        continuous_fst.prodMk
          (E.points.continuous.comp ((seidelFibreZero k F).continuous.comp continuous_snd))
      exact hcontE.comp hmap
    have hactEq : ∀ (b : ℂˣ) (y : F),
        E.points (seidelFibreZero k F (b • y)) =
          actE (b, E.points (seidelFibreZero k F y)) := by
      intro b y
      let t : Bool → ℂˣ := fun i => if i then b else 1
      have ht : (fun i : Bool =>
          TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift Bool)
            (ClosedPointAction.baseIso.hom ≫
              (ClosedPointAction.pointsEquiv.symm b ≫ tr.hom.hom)) ⟨i⟩) = t := by
        funext i
        have hi := hcoord b ⟨i⟩
        simpa [t] using hi
      have hap := E.action_points
        (ClosedPointAction.pointsEquiv.symm b ≫ tr.hom.hom) (seidelFibreZero k F y)
      rw [ht] at hap
      rw [CategoryTheory.Hom.smul_def] at hap
      have ht_char : seidelFibreCharacter 0 t = b := by
        change t true * t false ^ (-(0 : ℤ)) = b
        simp [t]
      have hleft : seidelFibreZero k F (b • y) = t • seidelFibreZero k F y := by
        rw [← ht_char]
        exact seidelFibreZero_equivariant (k := k) (Y := F) t y
      rw [hleft]
      simpa [actE] using hap
    have hcontFibre : Continuous fun p : ℂˣ × F =>
        seidelFibreZero k F (p.1 • p.2) := by
      have hcontE2 : Continuous fun p : ℂˣ × F =>
          E.points (seidelFibreZero k F (p.1 • p.2)) := by
        have hfun : (fun p : ℂˣ × F =>
            E.points (seidelFibreZero k F (p.1 • p.2))) = actF := by
          funext p
          exact hactEq p.1 p.2
        rw [hfun]
        exact hcontOnE
      have hcomp : Continuous fun p : ℂˣ × F =>
          E.points.symm (E.points (seidelFibreZero k F (p.1 • p.2))) := by
        exact E.points.symm.continuous.comp hcontE2
      have hrew : (fun p : ℂˣ × F =>
          E.points.symm (E.points (seidelFibreZero k F (p.1 • p.2)))) =
          (fun p : ℂˣ × F => seidelFibreZero k F (p.1 • p.2)) := by
        funext p
        simp
      rw [hrew] at hcomp
      exact hcomp
    have hcomp : Continuous ((seidelFibreZero k F) ∘
        (fun p : ℂˣ × F => p.1 • p.2)) := by
      simpa only [Function.comp_def] using hcontFibre
    exact ⟨(hembed.isInducing.continuous_iff
      (f := fun p : ℂˣ × F => p.1 • p.2)).mpr hcomp⟩
  obtain ⟨y⟩ : Nonempty F := inferInstance
  let z : ComplexPoint E.variety.over := E.points (seidelFibreZero k F y)
  let hzero : ↥(seidelChartZero k F) ≃ₜ ℂ × F := seidelChartZeroHomeomorph k F
  let chartZeroPartial : OpenPartialHomeomorph (SeidelSpace k F) (ℂ × F) :=
    hzero.toOpenPartialHomeomorph.lift_openEmbedding
      (seidelChartZero_open k F).isOpenEmbedding_subtypeVal
  let eProd0 : OpenPartialHomeomorph (ℂ × F) (ℂ × (Fin d → ℂ)) :=
    (Homeomorph.refl ℂ).toOpenPartialHomeomorph.prod
      (ComplexPoint.localChart Y.over d y)
  let hCons : ℂ × (Fin d → ℂ) ≃ₜ (Fin (d + 1) → ℂ) :=
    { toEquiv :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := by
            intro p
            ext <;> simp
          right_inv := by
            intro f
            funext i
            refine Fin.cases ?_ ?_ i <;> simp }
      continuous_toFun := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using (continuous_fst : Continuous fun p : ℂ × (Fin d → ℂ) => p.1)
        · intro j
          change Continuous fun p : ℂ × (Fin d → ℂ) => p.2 j
          exact (continuous_apply j).comp continuous_snd
      continuous_invFun := by
        refine Continuous.prodMk ?_ ?_
        · simpa using (continuous_apply (0 : Fin (d + 1)))
        · apply continuous_pi
          intro i
          change Continuous fun f : Fin (d + 1) → ℂ => f i.succ
          exact continuous_apply i.succ }
  let eRight : OpenPartialHomeomorph (ℂ × F) (Fin (d + 1) → ℂ) :=
    eProd0.trans hCons.toOpenPartialHomeomorph
  let eCombined : OpenPartialHomeomorph (SeidelSpace k F) (Fin (d + 1) → ℂ) :=
    chartZeroPartial.trans eRight
  let pFront : OpenPartialHomeomorph (ComplexPoint E.variety.over) (SeidelSpace k F) :=
    E.points.symm.toOpenPartialHomeomorph
  let eFinal : OpenPartialHomeomorph (ComplexPoint E.variety.over) (Fin (d + 1) → ℂ) :=
    pFront.trans eCombined
  have hmk0 : seidelZeroVector.val 0 ≠ 0 := by
    rw [seidelZeroVector_val_zero]
    exact one_ne_zero
  have hmemZero : seidelFibreZero k F y ∈ seidelChartZero k F := by
    rw [seidelFibreZero_apply]
    exact (seidelChartZero_mk_iff k F).mpr hmk0
  have hsubZero : (⟨seidelFibreZero k F y, hmemZero⟩ : ↥(seidelChartZero k F)) =
      ⟨seidelMk k seidelZeroVector y, (seidelChartZero_mk_iff k F).mpr hmk0⟩ := by
    apply Subtype.ext
    exact seidelFibreZero_apply k F y
  have hzero_zero : hzero ⟨seidelFibreZero k F y, hmemZero⟩ = (0, y) := by
    change seidelChartZeroHomeomorph k F ⟨seidelFibreZero k F y, hmemZero⟩ = (0, y)
    rw [hsubZero, seidelChartZeroHomeomorph_apply]
    apply Prod.ext
    · rw [seidelChartZeroCoord_mk k F hmk0]
      simp [seidelZeroVector_val_one, seidelZeroVector_val_zero]
    · rw [seidelChartProjZero_mk k F hmk0]
      have h1 : Units.mk0 (seidelZeroVector.val 0) hmk0 = 1 := by
        apply Units.ext
        simp [seidelZeroVector_val_zero]
      rw [h1]
      simp
  have hvalChart : chartZeroPartial (seidelFibreZero k F y) = (0, y) := by
    have hlift := OpenPartialHomeomorph.lift_openEmbedding_apply
      (hzero.toOpenPartialHomeomorph)
      (seidelChartZero_open k F).isOpenEmbedding_subtypeVal
      (x := (⟨seidelFibreZero k F y, hmemZero⟩ : ↥(seidelChartZero k F)))
    have hcomp := hlift.trans hzero_zero
    simpa [chartZeroPartial, hzero] using hcomp
  have hsourceChart : ∀ x ∈ seidelChartZero k F, x ∈ chartZeroPartial.source := by
    intro x hx
    have hsrc := OpenPartialHomeomorph.lift_openEmbedding_source
      (hzero.toOpenPartialHomeomorph)
      (seidelChartZero_open k F).isOpenEmbedding_subtypeVal
    change x ∈ (hzero.toOpenPartialHomeomorph.lift_openEmbedding
      (seidelChartZero_open k F).isOpenEmbedding_subtypeVal).source
    rw [hsrc]
    exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
  have hsourceRight : ∀ p : ℂ × F,
      p.2 ∈ (ComplexPoint.localChart Y.over d y).source → p ∈ eRight.source := by
    intro p hp
    change p ∈ (eProd0.trans hCons.toOpenPartialHomeomorph).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · change p ∈ ((Homeomorph.refl ℂ).toOpenPartialHomeomorph.prod
        (ComplexPoint.localChart Y.over d y)).source
      rw [OpenPartialHomeomorph.prod_source]
      exact ⟨Set.mem_univ _, hp⟩
    · simp [Homeomorph.toOpenPartialHomeomorph_source]
  have hpz : pFront z = seidelFibreZero k F y := by
    simp [pFront, z]
  have hz : z ∈ eFinal.source := by
    change z ∈ (pFront.trans eCombined).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · simp [pFront]
    · change pFront z ∈ eCombined.source
      rw [hpz]
      change seidelFibreZero k F y ∈ (chartZeroPartial.trans eRight).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hsourceChart _ hmemZero, ?_⟩
      change chartZeroPartial (seidelFibreZero k F y) ∈ eRight.source
      rw [hvalChart]
      exact hsourceRight (0, y) (ComplexPoint.mem_localChart_source Y.over d y)
  have hc : AlgebraicGeometry.ComplexPoint.analyticPointLocalHomologyClass
      E.variety.over dE z ≠ 0 :=
    AlgebraicGeometry.ComplexPoint.analyticPointLocalHomologyClass_ne_zero
      E.variety.over dE z
  have hbij : Function.Bijective (relativeHomologyMap ℚ (2 * dE)
      (chartModelEmbeddingPair (d + 1) eFinal z hz)) := by
    have htarget : Function.Bijective (relativeHomologyMap ℚ (2 * dE)
        (standardComplexChartTargetPairIso (d + 1) eFinal z hz).hom) := by
      exact (ConcreteCategory.isIso_iff_bijective ((relativeHomologyFunctor ℚ (2 * dE)).map
        (standardComplexChartTargetPairIso (d + 1) eFinal z hz).hom)).mp inferInstance
    have hexcision := neighborhoodPointComplement_relativeHomologyMap_bijective
      (chartModelEmbedding (d + 1) eFinal z hz).target z
      (chartModelEmbedding (d + 1) eFinal z hz).open_target
      (chartModelEmbedding_mem_target (d + 1) eFinal z hz) (2 * dE)
    rw [← standardComplexChartTargetPairIso_hom_comp_neighborhoodMap (d + 1) eFinal z hz,
      relativeHomologyMap_comp]
    exact hexcision.comp htarget
  by_contra hne
  have hne2 : 2 * dE ≠ 2 * (d + 1) := by omega
  have hzeroI : IsZero (RelativeHomology ℚ (puncturedPair ℂ (d + 1)) (2 * dE)) :=
    standardComplexLocalHomology_isZero_of_ne (d + 1) (2 * dE) hne2
  haveI : Subsingleton (RelativeHomology ℚ (puncturedPair ℂ (d + 1)) (2 * dE)) :=
    ModuleCat.subsingleton_of_isZero hzeroI
  obtain ⟨w, hw⟩ := hbij.2
    (AlgebraicGeometry.ComplexPoint.analyticPointLocalHomologyClass E.variety.over dE z)
  have hw0 : w = 0 := Subsingleton.elim _ _
  exact hc (by rw [← hw, hw0, map_zero])

end HodgeAtoms
