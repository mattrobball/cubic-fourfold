module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.linear
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
public import Mathlib.Data.Fin.VecNotation

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- There is an effective numerical curve class of the master blowup whose lattice coordinate is
`(0, ![1, -1, 0])`, the strict transform of a fibre of `X × ℙ¹` through `Z`. -/
theorem masterBlowup_fiber_coordinate_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∃ d : effectiveNumericalCurveClasses (W[X.over,I]).hom,
      lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) = (0, ![1, -1, 0]) := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  haveI : IsProjective X.over.hom := X.projective
  have hQW := (BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) (R := ℂ)
    X.over I r hr codimension
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  rw [(equivariantCurveLattice_coordinates
    ℂ X.over I r hr codimension
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2] at hQW
  obtain ⟨δ, hδeff, hδ⟩ := AddSubmonoid.mem_map.mp hQW
  have hsymm : (masterBlowupCurveEquiv X.over I).symm δ ∈
      effectiveNumericalCurveClasses (W[X.over,I]).hom :=
    masterBlowupCurveEquiv_symm_mem_effective X.over I hδeff
  refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ, hsymm⟩, ?_⟩
  dsimp only
  rw [AddEquiv.apply_symm_apply]
  exact hδ

/-- The `(0, ![0, -1, 1])` coefficient of the X-chart Fourier image at the empty bulk monomial
is the loop coefficient of the unique mode at the strict fibre class `(0, ![1, -1, 0])` and
translation `k = 1`, represented by a regular fixed-divisor Kirwan value. -/
theorem masterFourierImages_bx_q_mode
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M : Type) [Zero M] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let F := ComplexPoint W[X.over,I]
    let FX := ComplexPoint X.over
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    ∀ (f : D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing FX ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      ∃ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ)
        (mode : D → M → ℤ → LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)),
        (∀ c, (units c).val.val = masterNormalFactorX X.over c) ∧
        (∀ d m k, RegularFixedDivisorKirwanValue FX 0
          ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ))
              units (-k)).1.1 *
            localizedBorelTranslate FX (fun _ _ => rfl) (-k)
              ((masterBorelRestrictionHom X.over I g (f d m)).1)) (mode d m k)) ∧
        ∀ (d₀ : D) (hd₀ : coord d₀ = (0, ![1, -1, 0])) (n : ℤ),
          bx ((0, ![0, -1, 1]) : Λ) 0 n = (mode d₀ 0 1).coeff n := by
  dsimp only
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro f bx bt cz hImg
  classical
  let FX := ComplexPoint X.over
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  rw [masterFourierImages_def X I r hr codimension g M] at hImg
  obtain ⟨-, -, hX, -, -⟩ := hImg
  obtain ⟨units, mode, hunits, hmode, hout⟩ :=
    (fixedDivisorFourierImage_def FX coord (0, ![-1, 0, 1]) true 0
      (masterNormalFactorX X.over)
      (fun d m => (masterBorelRestrictionHom X.over I g (f d m)).1) bx).mp hX
  refine ⟨units, mode, hunits, fun d m k => ?_, fun d₀ hd₀ n => ?_⟩
  · simpa using hmode d m k
  · let l0 : Λ := (0, ![0, -1, 1])
    let step : Λ := (0, ![-1, 0, 1])
    let target : Λ := (0, ![1, -1, 0])
    have hcoord2 : ∀ d : D, (coord d).2 2 = 0 := by
      intro d
      have hmem : coord d ∈ lat.2.1.1 := by
        exact AddSubmonoid.mem_map.mpr
          ⟨masterBlowupCurveEquiv X.over I d.val,
            masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩
      exact masterFourierBaseOrder_qw_snd_two X I r hr codimension g (coord d) hmem
    have hstep2 : step.2 2 = 1 := by simp [step]
    have hl02 : l0.2 2 = 1 := by simp [l0]
    have huniq : ∀ u : D × ℤ,
        coord u.1 + u.2 • step = l0 → u = (d₀, 1) := by
      rintro ⟨d, k⟩ hu
      have hk : k = 1 := by
        have h := congrArg (fun x : Λ => x.2 2) hu
        change (coord d).2 2 + k * step.2 2 = l0.2 2 at h
        rw [hcoord2 d, hstep2, hl02] at h
        simpa using h
      have hsum : coord d + step = l0 := by
        have h := hu
        rw [show k = 1 from hk, one_zsmul] at h
        exact h
      have hcoord_eq : coord d = coord d₀ := by
        apply Prod.ext
        · have h := congrArg Prod.fst hsum
          change (coord d).1 + step.1 = l0.1 at h
          have hd1 : (coord d₀).1 = 0 := by
            have hd := congrArg Prod.fst hd₀
            simpa [target] using hd
          have h0 : (coord d).1 = 0 := by
            rw [show step.1 = 0 from rfl, add_zero] at h
            exact h
          exact h0.trans hd1.symm
        · funext i
          have h := congrFun (congrArg Prod.snd hsum) i
          change (coord d).2 i + step.2 i = l0.2 i at h
          have hd := congrFun (congrArg Prod.snd hd₀) i
          change (coord d₀).2 i = target.2 i at hd
          fin_cases i <;> simp [l0, step, target] at h hd ⊢ <;> omega
      have hinj := BlowupCoefficientRings.blowupCurveCoordinate_injective
        (K := ℂ) (R := ℂ) X.over I r hr codimension
        ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
      have hval1 : masterBlowupCurveEquiv X.over I d.val =
          masterBlowupCurveEquiv X.over I d₀.val := by
        apply hinj
        exact hcoord_eq
      have hval := (masterBlowupCurveEquiv X.over I).injective hval1
      have hd_eq : d = d₀ := Subtype.ext hval
      exact Prod.ext hd_eq hk
    have hcond₀ : coord d₀ + (1 : ℤ) • step = l0 := by
      refine Prod.ext ?_ (funext fun i => ?_)
      · have hd1 : (coord d₀).1 = 0 := by
          have h := congrArg Prod.fst hd₀
          simpa [target] using h
        change (coord d₀).1 + (1 : ℤ) • step.1 = l0.1
        simp [step, l0, hd1]
      · have hd := congrFun (congrArg Prod.snd hd₀) i
        change (coord d₀).2 i = target.2 i at hd
        change (coord d₀).2 i + (1 : ℤ) • step.2 i = l0.2 i
        fin_cases i <;> simp [step, l0, target] at hd ⊢ <;> omega
    have hsum := hout l0 0 n
    rw [hsum.2]
    refine (finsum_eq_single (f := fun u : D × ℤ =>
        @ite (OrdinaryCohomologyRing FX ℂ)
          (coord u.1 + u.2 • (0, ![-1, 0, 1]) = l0)
          (Classical.propDecidable _) ((mode u.1 0 u.2).coeff n) 0)
        (d₀, 1) ?_).trans ?_
    · intro u hu
      by_cases h : coord u.1 + u.2 • (0, ![-1, 0, 1]) = l0
      · have h' : coord u.1 + u.2 • step = l0 := by simpa [step] using h
        exact absurd (huniq u h') hu
      · exact if_neg h
    · exact if_pos (by simpa [step] using hcond₀)

/-- If any fixed-divisor unit family with the prescribed normal values gives a regular Kirwan
value `w` at the strict fibre class and translation one, then the X-chart Fourier image at
`(0, ![0, -1, 1])` has the coefficients of `w`. -/
theorem masterFourierImages_bx_q_eq_of_regularValue
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M : Type) [Zero M] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let F := ComplexPoint W[X.over,I]
    let FX := ComplexPoint X.over
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let BX := LocalizedBorelLoopCohomology FX ℂ
    ∀ (f : D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing FX ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      ∀ (units : ℤ → (Subring.center BX)ˣ)
        (_hunits : ∀ c, (units c).val.val = masterNormalFactorX X.over c)
        (d₀ : D) (_hd₀ : coord d₀ = (0, ![1, -1, 0]))
        (w : LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)),
        RegularFixedDivisorKirwanValue FX 0
          ((iritaniChernMultiplier (R := Subring.center BX) units (-1)).1.1 *
            localizedBorelTranslate FX (fun _ _ => rfl) (-1)
              ((masterBorelRestrictionHom X.over I g (f d₀ 0)).1)) w →
        ∀ n : ℤ, bx ((0, ![0, -1, 1]) : Λ) 0 n = w.coeff n := by
  dsimp only
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro f bx bt cz hImg units hunits d₀ hd₀ w hw
  obtain ⟨units', mode, hunits', hmode', hmodeq⟩ :=
    masterFourierImages_bx_q_mode X I r hr codimension g M
      (f := f) (bx := bx) (bt := bt) (cz := cz) hImg
  have hunit_fun : units' = units := funext fun c =>
    Units.ext (Subtype.ext ((hunits' c).trans (hunits c).symm))
  have helem :
      ((iritaniChernMultiplier (R := Subring.center
          (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)) units' (-1)).1.1) =
      ((iritaniChernMultiplier (R := Subring.center
          (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)) units (-1)).1.1) := by
    rw [hunit_fun]
  have hm : RegularFixedDivisorKirwanValue (ComplexPoint X.over) 0
      ((iritaniChernMultiplier (R := Subring.center
          (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)) units (-1)).1.1 *
        localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) (-1)
          ((masterBorelRestrictionHom X.over I g (f d₀ 0)).1)) (mode d₀ 0 1) := by
    have h := hmode' d₀ 0 1
    simpa only [helem] using h
  have hval : mode d₀ 0 1 = w := regularFixedDivisorKirwanValue_unique
    (ComplexPoint X.over) 0 hm hw
  intro n
  rw [hmodeq d₀ hd₀ n, hval]

end HodgeAtoms
