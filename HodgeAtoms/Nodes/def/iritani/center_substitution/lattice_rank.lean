module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.restricted_ample_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass ampleCurveEnergy)
open TauCeti.AlgebraicGeometry.Chow (pointsOfDimension mem_pointsOfDimension)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

universe u

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The absolute value of the degree of an invertible sheaf on effective numerical curve
classes is bounded by a fixed multiple of the degree of an ample invertible sheaf,
given a bound on the one-point cycles of height one. -/
theorem abs_degreeOnNumericalQuotient_le_of_ample_bound
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] [CompactSpace Y]
    (A M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (n : ℕ)
    (hn : ∀ x : {x : Y // Order.height x = 1},
      |oneCyclePairing f M ((curveEquivalence Y).symm (Finsupp.single x 1))| ≤
        (n : ℤ) * oneCyclePairing f A ((curveEquivalence Y).symm (Finsupp.single x 1)))
    (β : effectiveNumericalCurveClasses f) :
    |degreeOnNumericalQuotient f M β.1| ≤ (n : ℤ) * degreeOnNumericalQuotient f A β.1 := by
  classical
  have hkey : ∀ x, x ∈ effectiveNumericalCurveClasses f →
      |degreeOnNumericalQuotient f M x| ≤ (n : ℤ) * degreeOnNumericalQuotient f A x := by
    intro x hx
    rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def] at hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy_eq⟩ := hx
      dsimp only at hy_eq
      have hy : Order.height y.val = 1 := by
        obtain ⟨m, hheight, hm⟩ := mem_pointsOfDimension.mp y.property
        have hm' : m = 1 := Int.ofNat.inj hm
        simpa [hm'] using hheight
      subst hy_eq
      rw [degreeOnNumericalQuotient_mk, degreeOnNumericalQuotient_mk]
      exact hn ⟨y.val, hy⟩
    | zero =>
      simp
    | add x y _ _ ihx ihy =>
      rw [map_add, map_add]
      calc |degreeOnNumericalQuotient f M x + degreeOnNumericalQuotient f M y|
          ≤ |degreeOnNumericalQuotient f M x| + |degreeOnNumericalQuotient f M y| :=
            abs_add_le _ _
        _ ≤ (n : ℤ) * degreeOnNumericalQuotient f A x +
            (n : ℤ) * degreeOnNumericalQuotient f A y := add_le_add ihx ihy
        _ = (n : ℤ) * (degreeOnNumericalQuotient f A x + degreeOnNumericalQuotient f A y) := by
          rw [mul_add]
  exact hkey β.1 β.2

/-- The curve lattice of the master space has an integral rank which is positive on nonzero
effective classes and has finite sublevel sets there. It controls the pole order of the
center Novikov monomials linearly. -/
theorem exists_center_integral_rank
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let QW := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let ex := (masterFourierNovikovExponents X I r hr codimension g).2.2
    ∃ (rk : _ →+ ℤ) (C : ℕ), (∀ l ∈ QW, l ≠ 0 → 0 < rk l) ∧
      (∀ n : ℤ, {l | l ∈ QW ∧ rk l ≤ n}.Finite) ∧
      (∀ d, (ex d).1 ∈ QW) ∧ (∀ l, {d | (ex d).1 = l}.Finite) ∧
      ∀ d, -((C : ℤ) * rk (ex d).1) ≤ (ex d).2 := by
  intro QW ex
  classical
  -- the model of the degeneration, an ample line bundle on the blowup, and its ample class
  let model : Σ G : Grp (Over S), ModObj G.X Pline :=
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩
  obtain ⟨-, hampleW⟩ := masterBlowup_exists_ample X.over I
  obtain ⟨ω₀⟩ := hampleW
  let A_W : TauCeti.AlgebraicGeometry.InvertibleSheaf (masterBlowupCentre X.over I).blowUp :=
    ω₀.lineBundle ⟨0, ω₀.count_pos⟩
  have hA_W : HodgeAtoms.IsAmple (masterBlowupCentre X.over I).blowUp A_W :=
    ω₀.lineBundle_ample ⟨0, ω₀.count_pos⟩
  let ω₁ : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp :=
    { count := 1
      count_pos := by decide
      lineBundle := fun _ => A_W
      lineBundle_ample := fun _ => hA_W
      coefficient := fun _ => 1
      coefficient_pos := fun _ => one_pos }
  -- the structure maps of the blowup geometry
  let XP1 : Over S := X.over ⊗ Pline
  let pr1 := (fst X.over Pline).left
  have hpr1 : IsProper pr1 := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  let phiHat := (masterBlowupCentre X.over I).blowUpπ
  have hphiHat : IsProper phiHat := by
    haveI : IsLocallyNoetherian XP1.left := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let NW := oneCycleGroup (masterBlowupCentre X.over I).blowUp ⧸
    (⨅ L : InvertibleSheaf (masterBlowupCentre X.over I).blowUp, (oneCyclePairing w L).ker)
  -- the coordinate map of the blowup and its restriction to the ordinary subgroup
  let coord : NW →+ (N₁[X.over] × (Fin 3 → ℤ)) :=
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
  have hcoord_inj : Function.Injective coord :=
    HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective (K := ℂ) ℝ X.over I r hr codimension model g
  have hcoord_surj : ∀ v : N₁[X.over] × (Fin 3 → ℤ), v.2 2 = 0 → ∃ δ, coord δ = v :=
    masterOrdinaryCurveCoord_surjective X.over I r hr codimension model g
  let proj : (N₁[X.over] × (Fin 3 → ℤ)) →+ masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    { toFun := fun v => ⟨(v.1, ![v.2 0, v.2 1, 0]), by
        show ((v.1, ![v.2 0, v.2 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)).2 2 = 0
        rfl⟩
      map_zero' := by
        apply Subtype.ext
        show ((0, ![0, 0, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = 0
        refine Prod.ext rfl ?_
        funext k; fin_cases k <;> simp
      map_add' := by
        intro u v
        apply Subtype.ext
        show ((u.1 + v.1, ![(u + v).2 0, (u + v).2 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) =
          (u.1, ![u.2 0, u.2 1, 0]) + (v.1, ![v.2 0, v.2 1, 0])
        refine Prod.ext rfl ?_
        funext k; fin_cases k <;> rfl }
  let coordL0 : NW →+ masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    coord.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X.over]) (fun _ => rfl)
  have hbij : Function.Bijective coordL0 := by
    refine ⟨fun a b hab => hcoord_inj (congrArg Subtype.val hab), fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨δ, hδ⟩ := hcoord_surj v hv
    exact ⟨δ, Subtype.ext hδ⟩
  let e : NW ≃+ masterOrdinaryCoordinateSubgroup N₁[X.over] := AddEquiv.ofBijective coordL0 hbij
  -- the integral rank on the lattice, transported from the degree on `W`
  let rk : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℤ :=
    (degreeOnNumericalQuotient w A_W).comp (e.symm.toAddMonoidHom.comp proj)
  -- the effective energy of the singleton ample class at a point of `QW`
  have hEar : ∀ y : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
      masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω₁ y =
        ((rk y.val : ℤ) : ℝ) := by
    intro y
    have hy0 : y.val.2 2 = 0 := by
      obtain ⟨δ, -, hδ⟩ := y.2
      rw [← hδ]
      rfl
    have hq : masterEffectiveToOrdinary X.over I r hr codimension g y = proj y.val := by
      apply Subtype.ext
      rw [masterEffectiveToOrdinary_val]
      show (↑y : N₁[X.over] × (Fin 3 → ℤ)) = (y.val.1, ![y.val.2 0, y.val.2 1, 0])
      refine Prod.ext rfl ?_
      funext k; fin_cases k
      · rfl
      · rfl
      · exact hy0
    calc masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω₁ y
        = masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω₁
            (masterEffectiveToOrdinary X.over I r hr codimension g y) :=
          masterEffectiveEnergy_apply X.over I r hr codimension model g hcoord_surj ω₁ y
      _ = masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω₁ (proj y.val) := by
          rw [hq]
      _ = (ampleCurveEnergy w ω₁) (e.symm (proj y.val)) := by
          exact masterOrdinaryEnergy_apply X.over I r hr codimension g hcoord_surj ω₁
            (proj y.val) (e.symm (proj y.val)) (by
              have h1 := AddEquiv.apply_symm_apply e (proj y.val)
              exact congrArg Subtype.val h1)
      _ = ((degreeOnNumericalQuotient w A_W (e.symm (proj y.val)) : ℤ) : ℝ) := by
          show (∑ i : Fin 1, (1 : ℝ) *
              ((degreeOnNumericalQuotient w A_W (e.symm (proj y.val)) : ℤ) : ℝ)) = _
          rw [Fin.sum_univ_one, one_mul]
      _ = ((rk y.val : ℤ) : ℝ) := rfl
  -- the rank is positive on nonzero elements of `QW`
  have hpos : ∀ l ∈ QW, l ≠ 0 → 0 < rk l := by
    intro l hl hl0
    have hne : (⟨l, hl⟩ :
        (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1) ≠ 0 := by
      intro hzero
      exact hl0 (congrArg Subtype.val hzero)
    have hEpos :=
      (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension model g ω₁).1 ⟨l, hl⟩ hne
    rw [hEar ⟨l, hl⟩] at hEpos
    exact_mod_cast hEpos
  -- the sublevel sets of the rank on `QW` are finite
  have hfin : ∀ n : ℤ, {l | l ∈ QW ∧ rk l ≤ n}.Finite := by
    intro n
    have hfinE :=
      (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension model g ω₁).2
        ((n : ℝ) + 1)
    have hsub : {y : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 |
        masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω₁ y ≤ (n : ℝ)} ⊆
        {y | masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω₁ y <
          (n : ℝ) + 1} := by
      intro y hy
      have hy' : masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω₁ y ≤
          (n : ℝ) := hy
      exact lt_of_le_of_lt hy' (lt_add_one _)
    have hfin' := hfinE.subset hsub
    have hset : {l : N₁[X.over] × (Fin 3 → ℤ) | l ∈ QW ∧ rk l ≤ n} =
        Subtype.val '' {y : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 |
          masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω₁ y ≤
            (n : ℝ)} := by
      ext l
      constructor
      · rintro ⟨hl, hrk⟩
        refine ⟨⟨l, hl⟩, ?_, rfl⟩
        show masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω₁ ⟨l, hl⟩ ≤
          (n : ℝ)
        rw [hEar ⟨l, hl⟩]
        exact_mod_cast hrk
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.property, ?_⟩
        have hy' : masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω₁ y ≤
            (n : ℝ) := hy
        rw [hEar y] at hy'
        exact_mod_cast hy'
    rw [hset]
    exact hfin'.image _
  -- the exponents land in `QW`
  have hmem : ∀ d, (ex d).1 ∈ QW := fun d =>
    (masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.2 d
  -- the center data and an ample line bundle pulled back to the center
  let data := masterCenterNormalData X I r hr codimension
  let Z := data.1
  let incl : Z.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
  let : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
  let commutes : incl ≫ X.structureMap = Z.structureMap := by
    rw [Category.assoc]
    exact Over.w data.2.1.hom
  let detN : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme :=
    (FiniteLocallyFreeSheaf.determinant Z.scheme r).obj data.2.2.2.2.2.2.1
  let _ : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
  let : IsGrothendieckProjective (X.scheme ↘ Spec (.of ℂ)) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective X
  obtain ⟨H_X, hH_X⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ X.scheme
  let HZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback incl).obj H_X
  have hZamp : HodgeAtoms.IsAmple Z.scheme HZ :=
    (restrictedAmpleProjectionFormula incl commutes H_X hH_X).1
  let _ : CompactSpace Z.scheme := QuasiCompact.compactSpace_of_compactSpace Z.structureMap
  let _ : CompactSpace (masterBlowupCentre X.over I).blowUp :=
    QuasiCompact.compactSpace_of_compactSpace w
  -- every fibre of the first centre exponent is finite
  have hfib : ∀ l, {d | (ex d).1 = l}.Finite := by
    intro l
    by_cases h : ∃ d : effectiveNumericalCurveClasses Z.structureMap, (ex d).1 = l
    · obtain ⟨d0, hd0⟩ := h
      let β : effectiveNumericalCurveClasses X.structureMap :=
        numericalInclusionPushforward incl commutes d0
      refine (finitePushforwardFibers incl commutes β).subset ?_
      intro d hd
      have hd1 :=
        (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d).symm.trans hd
      have hd01 :=
        (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d0).symm.trans hd0
      have hfst := congrArg (fun x : N₁[X.over] × (Fin 3 → ℤ) => x.1) (hd1.trans hd01.symm)
      exact Subtype.ext hfst
    · exact Set.finite_empty.subset fun d hd => h ⟨d, hd⟩
  -- the degree bounds, one on `Z` and one on `W`
  obtain ⟨n₁, hn₁⟩ := exists_abs_degree_le_ample_degree Z.structureMap HZ detN hZamp
  let M1 : TauCeti.AlgebraicGeometry.InvertibleSheaf XP1.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback pr1).obj H_X
  let M0 : TauCeti.AlgebraicGeometry.InvertibleSheaf (masterBlowupCentre X.over I).blowUp :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback phiHat).obj M1
  obtain ⟨n₂, hn₂⟩ := exists_abs_degree_le_ample_degree w A_W M0 hA_W
  refine ⟨rk, n₁ * n₂, hpos, hfin, hmem, hfib, ?_⟩
  intro d
  -- the pushforward chain and the coordinate of `d` in the lattice
  have hsnd := masterFourierNovikovExponents_center_snd X I r hr codimension g d
  have hfst := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
  have hfst1 : (ex d).1.1 = (numericalInclusionPushforward incl commutes d).val :=
    congrArg Prod.fst hfst
  have hQW : (ex d).1 ∈ QW := hmem d
  obtain ⟨s, hs, hcoord⟩ := hQW
  have hc0 : (ex d).1.2 2 = 0 := by
    rw [← hcoord]
    rfl
  let δ₀ := e.symm (proj (ex d).1)
  have he : e s = proj (ex d).1 := by
    apply Subtype.ext
    show coord s = ((ex d).1.1, ![(ex d).1.2 0, (ex d).1.2 1, 0])
    have hcoord' : coord s = (ex d).1 := hcoord
    rw [hcoord']
    refine Prod.ext rfl ?_
    funext k; fin_cases k
    · rfl
    · rfl
    · exact hc0
  have hδ0Eq : δ₀ = s := by
    show e.symm (proj (ex d).1) = s
    rw [← he]
    exact AddEquiv.symm_apply_apply e s
  have hs' : δ₀ ∈ effectiveNumericalCurveClasses w := by
    rw [hδ0Eq]
    exact hs
  -- the pushforward of `δ₀` to `X` is the first exponent component of `d`
  let pushφ := properNumericalCurvePushforward (v := w) (w := XP1.hom) phiHat rfl
  let push₀ := (properNumericalCurvePushforward (v := XP1.hom) (w := X.over.hom) pr1
    (Over.w (fst X.over Pline))).comp pushφ
  have hpush : push₀ δ₀ = (ex d).1.1 := by
    have h1 : push₀ δ₀ = (coord δ₀).1 := rfl
    have h2 : coord δ₀ = (ex d).1 := by
      rw [hδ0Eq]
      exact hcoord
    rw [h1, h2]
  -- projection formulas along `W → X × ℙ¹ → X`
  have hQ1 : degreeOnNumericalQuotient w M0 δ₀ =
      degreeOnNumericalQuotient XP1.hom M1 (pushφ δ₀) :=
    quotientProjectionFormula (v := w) (w := XP1.hom) (f := phiHat) (hbase := rfl) M1 δ₀
  have hQ2 : degreeOnNumericalQuotient XP1.hom M1 (pushφ δ₀) =
      degreeOnNumericalQuotient X.over.hom H_X (push₀ δ₀) :=
    quotientProjectionFormula (v := XP1.hom) (w := X.over.hom) (f := pr1)
      (hbase := Over.w (fst X.over Pline)) H_X (pushφ δ₀)
  have hdegW : degreeOnNumericalQuotient w M0 δ₀ =
      degreeOnNumericalQuotient X.over.hom H_X (push₀ δ₀) := hQ1.trans hQ2
  -- the ample degree of the determinant of the normal bundle is bounded on `Z`
  have hAdet : |degreeOnNumericalQuotient Z.over.hom detN d.val| ≤
      (n₁ : ℤ) * degreeOnNumericalQuotient Z.over.hom HZ d.val :=
    abs_degreeOnNumericalQuotient_le_of_ample_bound Z.structureMap HZ detN n₁ hn₁ d
  -- the ample degree of `HZ` on `Z` equals the ample degree of `A_W` on `W` up to the rank
  have hBint : degreeOnNumericalQuotient Z.structureMap HZ d.val =
      degreeOnNumericalQuotient X.structureMap H_X
        ((numericalInclusionPushforward incl commutes d).val) := by
    have h := (restrictedAmpleProjectionFormula incl commutes H_X hH_X).2 d
    change ((degreeOnNumericalQuotient Z.structureMap HZ d.val : ℤ) : ℝ) =
      ((degreeOnNumericalQuotient X.structureMap H_X
        ((numericalInclusionPushforward incl commutes d).val) : ℤ) : ℝ) at h
    exact Int.cast_inj.mp h
  rw [← hfst1, ← hpush] at hBint
  have hD : degreeOnNumericalQuotient w M0 δ₀ ≤
      (n₂ : ℤ) * degreeOnNumericalQuotient w A_W δ₀ :=
    le_trans (le_abs_self _)
      (abs_degreeOnNumericalQuotient_le_of_ample_bound w A_W M0 n₂ hn₂ ⟨δ₀, hs'⟩)
  have hrk : degreeOnNumericalQuotient w A_W δ₀ = rk (ex d).1 := rfl
  have hD' : degreeOnNumericalQuotient Z.over.hom HZ d.val ≤ (n₂ : ℤ) * rk (ex d).1 := by
    calc degreeOnNumericalQuotient Z.over.hom HZ d.val
        = degreeOnNumericalQuotient X.over.hom H_X (push₀ δ₀) := hBint
      _ = degreeOnNumericalQuotient w M0 δ₀ := hdegW.symm
      _ ≤ (n₂ : ℤ) * degreeOnNumericalQuotient w A_W δ₀ := hD
      _ = (n₂ : ℤ) * rk (ex d).1 := by rw [hrk]
  rw [hsnd]
  have hcast : ((n₁ * n₂ : ℕ) : ℤ) = (n₁ : ℤ) * (n₂ : ℤ) := by push_cast; ring
  have h1 : -(((n₁ : ℤ) * (n₂ : ℤ)) * rk (ex d).1) =
      -((n₁ : ℤ) * ((n₂ : ℤ) * rk (ex d).1)) := by ring
  have h2 : (n₁ : ℤ) * ((n₂ : ℤ) * rk (ex d).1) ≥
      (n₁ : ℤ) * degreeOnNumericalQuotient Z.over.hom HZ d.val :=
    mul_le_mul_of_nonneg_left hD' (Nat.cast_nonneg n₁)
  have h3 : -((n₁ : ℤ) * degreeOnNumericalQuotient Z.over.hom HZ d.val) ≤
      degreeOnNumericalQuotient Z.over.hom detN d.val := by
    have hle := neg_le_neg hAdet
    calc -((n₁ : ℤ) * degreeOnNumericalQuotient Z.over.hom HZ d.val)
        ≤ -|degreeOnNumericalQuotient Z.over.hom detN d.val| := hle
      _ ≤ degreeOnNumericalQuotient Z.over.hom detN d.val := neg_abs_le _
  rw [hcast, h1]
  linarith

end HodgeAtoms
