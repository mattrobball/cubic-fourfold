module

import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component_public.MasterGeometricSectionData
import all HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component_public.MasterGeometricSectionData

@[expose] public section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicTopology
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option quotPrecheck false

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "Tℂ" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I












/-- In `masterCurveCoordinates`, the geometric section classes of the three `T`-fixed
components and of the maximal component satisfy Iritani's displayed tuple formulas
`σ_X(t) = MasterCurveCoordinate.mk 0 (-t) 0 t`, `σ_Z(t) = MasterCurveCoordinate.mk 0 0 (-t) t`, `σ_X̃(t) = MasterCurveCoordinate.mk 0 0 0 t`, and
`σ_max(t) = MasterCurveCoordinate.mk 0 (min (-t) 0) 0 t`, with cocharacter projection `t` on the three fixed
components. -/
theorem masterSectionAndMaximalComponent_formulas
    (X : Over Sℂ) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Tℂ, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (t : ℤ) :
    let data := masterSectionAndMaximalComponent X I r hr hcodim g t
    data.sigmaX = MasterCurveCoordinate.mk 0 (-t) 0 t ∧
      data.sigmaZ = MasterCurveCoordinate.mk 0 0 (-t) t ∧
      data.sigmaXt = MasterCurveCoordinate.mk 0 0 0 t ∧
      data.sigmaMax = MasterCurveCoordinate.mk 0 (min (-t) 0) 0 t ∧
      masterCocharacter data.sigmaX = t ∧
      masterCocharacter data.sigmaZ = t ∧
      masterCocharacter data.sigmaXt = t := by
  let _ : ModObj (Grp.X Tℂ) W[X,I] := g.action
  let _ : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
  let _ : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let _ : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  let e := masterCurveCoordinates X I r hr hcodim g
  let eProd := Classical.choose (master_curve_coordinate_equiv X I r hr hcodim g)
  have he := Classical.choose_spec (master_curve_coordinate_equiv X I r hr hcodim g)
  obtain ⟨he_wt, _, he_sec, _⟩ := he
  let σ₁ := Classical.choose borel_point_cocharacter_generator
  have hσ₁ := Classical.choose_spec borel_point_cocharacter_generator
  have hMonoFixed : Mono (coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent) := by
    have : IsClosedImmersion
        (coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent).left :=
      g.fixed_closed
    constructor
    intro Q f₁ f₂ hf
    apply Over.OverMorphism.ext
    exact (cancel_mono _).mp (congrArg CommaMorphism.left hf)
  have hCoprodDisj : ∀ {A B : Over Sℂ} (a : 𝟙_ (Over Sℂ) ⟶ A) (b : 𝟙_ (Over Sℂ) ⟶ B),
      a ≫ coprod.inl ≠ b ≫ coprod.inr := by
    intro A B a b hab
    let A1 : Over Sℂ := Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))
    let pt0 : 𝟙_ (Over Sℂ) ⟶ A1 :=
      Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ)))) (by
        change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ))) ≫
          Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) = 𝟙 _
        rw [← Spec.map_comp]
        have hev : (Polynomial.evalRingHom (0 : ℂ)).comp Polynomial.C = RingHom.id ℂ := by
          ext; simp
        change Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom (0 : ℂ)).comp Polynomial.C)) = 𝟙 _
        rw [hev]
        exact Spec.map_id _)
    let pt1 : 𝟙_ (Over Sℂ) ⟶ A1 :=
      Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℂ)))) (by
        change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℂ))) ≫
          Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) = 𝟙 _
        rw [← Spec.map_comp]
        have hev : (Polynomial.evalRingHom (1 : ℂ)).comp Polynomial.C = RingHom.id ℂ := by
          ext; simp
        change Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom (1 : ℂ)).comp Polynomial.C)) = 𝟙 _
        rw [hev]
        exact Spec.map_id _)
    let sep : A ⨿ B ⟶ A1 := coprod.desc (toUnit A ≫ pt0) (toUnit B ≫ pt1)
    have h01 : pt0 = pt1 := by
      have h := congrArg (· ≫ sep) hab
      simp only [Category.assoc, sep, coprod.inl_desc, coprod.inr_desc] at h
      have ha : a ≫ toUnit A = 𝟙 (𝟙_ (Over Sℂ)) := Subsingleton.elim _ _
      have hb : b ≫ toUnit B = 𝟙 (𝟙_ (Over Sℂ)) := Subsingleton.elim _ _
      rw [← Category.assoc, ha, Category.id_comp, ← Category.assoc, hb, Category.id_comp] at h
      exact h
    have h01' : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ))) =
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℂ))) :=
      congrArg CommaMorphism.left h01
    have hring := Spec.map_injective h01'
    have hx := congrArg (fun f => f (Polynomial.X : Polynomial ℂ)) hring
    simp at hx
  have hSecCoord : ∀ (p : ComplexPoint W[X,I]) (hp : ∀ u : ℂˣ, u • p = p),
      let coords := e (masterFixedPointSectionClass W[X,I] p hp (t • σ₁))
      let atInf := p ∈ Set.range (Point.map g.infinityComponent)
      let atCen := p ∈ Set.range (Point.map g.centerComponent)
      coords = MasterCurveCoordinate.mk 0
        (@ite ℤ atInf (Classical.propDecidable atInf) (-t) 0)
        (@ite ℤ atCen (Classical.propDecidable atCen) (-t) 0) t := by
    intro p hp
    let β := masterFixedPointSectionClass W[X,I] p hp (t • σ₁)
    have hprod := congrFun (masterCurveCoordinates_prod X I r hr hcodim g) β
    have hprod : ((e β).curveDegree, (e β).infinityDegree, (e β).exceptionalDegree,
        (e β).cocharacter) = eProd β := by
      simpa only [Function.comp_apply, MasterCurveCoordinate.prodAddEquiv_apply] using hprod
    obtain ⟨hβ, h1, h2, h3⟩ := he_sec p hp (t • σ₁)
    have hm : (e β).cocharacter = t := by
      have hwt_eq : ((e β).cocharacter : ℂ) = weightOnePairing g β := by
        have hwt := he_wt β
        change ((eProd β).2.2.2 : ℂ) = _ at hwt
        simpa only [← hprod] using hwt
      have hsmul : masterFixedPointSectionClass W[X,I] p hp (t • σ₁) =
          t • masterFixedPointSectionClass W[X,I] p hp σ₁ := by
        unfold masterFixedPointSectionClass
        dsimp only
        rw [← QuotientAddGroup.mk_zsmul]
        apply congrArg QuotientAddGroup.mk
        apply Subtype.ext
        exact map_zsmul _ t σ₁
      have hone : weightOnePairing g (masterFixedPointSectionClass W[X,I] p hp σ₁) = 1 :=
        hσ₁ (ComplexPoint W[X,I]) p hp _ _ _
      change ((e β).cocharacter : ℂ) =
        weightOnePairing g (masterFixedPointSectionClass W[X,I] p hp (t • σ₁)) at hwt_eq
      rw [hsmul, map_zsmul, hone, zsmul_eq_mul, mul_one] at hwt_eq
      exact Int.cast_injective hwt_eq
    have h1' : (e β).curveDegree = 0 := by
      change (eProd β).1 = 0 at h1
      simpa only [← hprod] using h1
    have h2' : (e β).infinityDegree =
        @ite ℤ (p ∈ Set.range (Point.map g.infinityComponent))
          (Classical.propDecidable _) (-t) 0 := by
      change (eProd β).2.1 =
        @ite ℤ (p ∈ Set.range (Point.map g.infinityComponent)) (Classical.propDecidable _)
          (-(eProd β).2.2.2) 0 at h2
      simpa only [← hprod, hm] using h2
    have h3' : (e β).exceptionalDegree =
        @ite ℤ (p ∈ Set.range (Point.map g.centerComponent))
          (Classical.propDecidable _) (-t) 0 := by
      change (eProd β).2.2.1 =
        @ite ℤ (p ∈ Set.range (Point.map g.centerComponent)) (Classical.propDecidable _)
          (-(eProd β).2.2.2) 0 at h3
      simpa only [← hprod, hm] using h3
    exact MasterCurveCoordinate.ext h1' h2' h3' hm
  have hXinf : ∀ x : ComplexPoint X,
      Point.map g.infinityComponent x ∈ Set.range (Point.map g.infinityComponent) := fun x => ⟨x, rfl⟩
  have hXcen : ∀ x : ComplexPoint X,
      Point.map g.infinityComponent x ∉ Set.range (Point.map g.centerComponent) := by
    intro x ⟨z, hz⟩
    have hlift : (x ≫ (coprod.inl : X ⟶ X ⨿ Bl[X,I]) ≫
        (coprod.inl : X ⨿ Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I])) = z ≫ coprod.inr := by
      apply (cancel_mono (coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent)).mp
      simpa [Point.map] using hz.symm
    exact hCoprodDisj (x ≫ (coprod.inl : X ⟶ X ⨿ Bl[X,I])) z (by simpa [Category.assoc] using hlift)
  have hZinf : ∀ z : ComplexPoint Z[X,I],
      Point.map g.centerComponent z ∉ Set.range (Point.map g.infinityComponent) := by
    intro z ⟨x, hx⟩
    have hlift : (x ≫ (coprod.inl : X ⟶ X ⨿ Bl[X,I]) ≫
        (coprod.inl : X ⨿ Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I])) = z ≫ coprod.inr := by
      apply (cancel_mono (coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent)).mp
      simpa [Point.map] using hx
    exact hCoprodDisj (x ≫ (coprod.inl : X ⟶ X ⨿ Bl[X,I])) z (by simpa [Category.assoc] using hlift)
  have hZcen : ∀ z : ComplexPoint Z[X,I],
      Point.map g.centerComponent z ∈ Set.range (Point.map g.centerComponent) := fun z => ⟨z, rfl⟩
  have hXtinf : ∀ xt : ComplexPoint Bl[X,I],
      Point.map g.special xt ∉ Set.range (Point.map g.infinityComponent) := by
    intro xt ⟨x, hx⟩
    have hlift : (x ≫ (coprod.inl : X ⟶ X ⨿ Bl[X,I]) ≫
        (coprod.inl : X ⨿ Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I])) =
        (xt ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I]) ≫
        (coprod.inl : X ⨿ Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I])) := by
      apply (cancel_mono (coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent)).mp
      simpa [Point.map] using hx
    have hlift' : (x ≫ (coprod.inl : X ⟶ X ⨿ Bl[X,I])) ≫
        (coprod.inl : X ⨿ Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I]) =
        (xt ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I])) ≫
        (coprod.inl : X ⨿ Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I]) := by
      simpa [Category.assoc] using hlift
    have hinner : x ≫ (coprod.inl : X ⟶ X ⨿ Bl[X,I]) = xt ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I]) := by
      have hproj := congrArg
        (· ≫ coprod.desc (𝟙 (X ⨿ Bl[X,I])) (toUnit Z[X,I] ≫ x ≫ (coprod.inl : X ⟶ X ⨿ Bl[X,I])))
        hlift'
      simpa [Category.assoc] using hproj
    exact hCoprodDisj x xt hinner
  have hXtcen : ∀ xt : ComplexPoint Bl[X,I],
      Point.map g.special xt ∉ Set.range (Point.map g.centerComponent) := by
    intro xt ⟨z, hz⟩
    have hlift : (xt ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I]) ≫
        (coprod.inl : X ⨿ Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I])) = z ≫ coprod.inr := by
      apply (cancel_mono (coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent)).mp
      simpa [Point.map] using hz.symm
    exact hCoprodDisj (xt ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I])) z (by simpa [Category.assoc] using hlift)
  have hsigmaX : (masterSectionAndMaximalComponent X I r hr hcodim g t).sigmaX = MasterCurveCoordinate.mk 0 (-t) 0 t := by
    unfold masterSectionAndMaximalComponent
    dsimp only
    rw [hSecCoord]
    simp [hXinf, hXcen]
  have hsigmaZ : (masterSectionAndMaximalComponent X I r hr hcodim g t).sigmaZ = MasterCurveCoordinate.mk 0 0 (-t) t := by
    unfold masterSectionAndMaximalComponent
    dsimp only
    rw [hSecCoord]
    simp [hZinf, hZcen]
  have hsigmaXt : (masterSectionAndMaximalComponent X I r hr hcodim g t).sigmaXt = MasterCurveCoordinate.mk 0 0 0 t := by
    unfold masterSectionAndMaximalComponent
    dsimp only
    rw [hSecCoord]
    simp [hXtinf, hXtcen]
  have hsigmaMax : (masterSectionAndMaximalComponent X I r hr hcodim g t).sigmaMax =
      MasterCurveCoordinate.mk 0 (min (-t) 0) 0 t := by
    by_cases hpos : 0 < t
    · have hmin : min (-t) 0 = -t := by omega
      have hEq : (masterSectionAndMaximalComponent X I r hr hcodim g t).sigmaMax =
          (masterSectionAndMaximalComponent X I r hr hcodim g t).sigmaX := by
        unfold masterSectionAndMaximalComponent
        simp [hpos]
      rw [hEq, hsigmaX, hmin]
    · by_cases hzero : t = 0
      · subst hzero
        have hEq : (masterSectionAndMaximalComponent X I r hr hcodim g 0).sigmaMax = e 0 := by
          unfold masterSectionAndMaximalComponent
          simp [e]
        rw [hEq, map_zero]
        exact MasterCurveCoordinate.zero_eq_mk
      · have hmin : min (-t) 0 = 0 := by omega
        have hEq : (masterSectionAndMaximalComponent X I r hr hcodim g t).sigmaMax =
            (masterSectionAndMaximalComponent X I r hr hcodim g t).sigmaXt := by
          unfold masterSectionAndMaximalComponent
          simp [hpos, hzero]
        rw [hEq, hsigmaXt, hmin]
  refine ⟨hsigmaX, hsigmaZ, hsigmaXt, hsigmaMax, ?_, ?_, ?_⟩
  · simp only [hsigmaX, masterCocharacter_mk]
  · simp only [hsigmaZ, masterCocharacter_mk]
  · simp only [hsigmaXt, masterCocharacter_mk]




end HodgeAtoms
