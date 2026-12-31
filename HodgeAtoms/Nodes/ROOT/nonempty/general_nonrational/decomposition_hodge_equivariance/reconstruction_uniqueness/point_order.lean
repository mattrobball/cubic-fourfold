module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.initial_values
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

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
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The bulk points at which the descendant matrices of the base and of the center branches are taken
have only positive powers of the Laurent variable at the origin: for the center, the terms removed
in the definition of the reconstruction input are exactly the ones of nonpositive order. -/
theorem translatedSlice_point_order
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let emb (v : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) v)
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (curve : DX → Wdeg) (coords : K → S₀), (∀ d, (curve d).val = (d.val, 0)) →
    IsTranslatedSliceCoordinateFamily p e eW curve stride maps.1 target coords
      (fun i => coords i - emb (((coords i).coeff 0).coeff 0)) →
    let c (i : K) := ((coords i).coeff 0).coeff 0
    (∀ (i : Σ d, ιX d) (k : ℤ), k ≤ 0 → (c (.inl i)).coeff k = 0) ∧
    ∀ (center : Module.Basis (Σ d, ιZ d) ℂ (OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ)),
      (∀ i, center i = ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2))) →
      ∀ (j : Fin (r - 1)) (i : Σ d, ιZ d) (k : ℤ), k ≤ 0 →
        (c (.inr ⟨i.1, j, i.2⟩) +
          HahnSeries.single (-(stride : ℤ))
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) * (center.repr 1 i)) -
          HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
            (Point.continuousMap cn.2.1.hom)
            (masterCenterBranchShift X I r hr codimension j)) i)).coeff k = 0 := by
  intro K DX e p S₀ ux uz cn maps target Wdeg eW stride emb hbasis curve coords hcurve hfam c
  have hcn : cn = masterCenterNormalData X I r hr codimension := rfl
  have hmaps : maps = finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW := rfl
  have htarget : target = Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩) := rfl
  rw [hcn, hmaps, htarget] at *
  have hc : curve 0 = 0 := Subtype.ext (hcurve 0)
  obtain ⟨V, U, hV, hSub, hcoords, -⟩ :=
    (isTranslatedSliceCoordinateFamily_iff _ _ _ _ _ _ _ _ _).mp hfam
  obtain ⟨zClass, hz, hIV⟩ := finiteSliceInitialValues X I r hr codimension g h bX bZ ux uz N
  obtain ⟨V', hVcond, -⟩ :=
    hIV frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  obtain ⟨hsubst, -, -, hBase, hCenter⟩ := hVcond
  obtain ⟨-, V₀, -, huniqV, -, -, -⟩ := finiteSliceNormalizedSeries_blowup_inverse X I r hr
    codimension g h bX bZ ux uz N frame.basis one frame.degree hOne frame.homogeneous P hP bXt
    hbasis ampleW
  have hiv : V' = V₀ := huniqV V' fun α => (hsubst α).2
  have his : V = V₀ :=
    huniqV V fun α => ((isAdmissibleCoordinateInverse_iff _ _ _ _).mp hV α).2.2
  subst hiv
  subst his
  have hstride12 : stride = 1 ∨ stride = 2 := by
    have hs : stride = if Even r then 1 else 2 := rfl
    show (if Even r then 1 else 2 : ℕ) = 1 ∨ (if Even r then 1 else 2 : ℕ) = 2
    split <;> simp
  have hr1 : (1 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.sub_pos_of_lt (by omega : 1 < r)
  have hz : (0 : ℤ) < (stride : ℤ) := by
    rcases hstride12 with h | h <;> simp only [h] <;> omega
  have hstrideZ : (stride : ℤ) = 1 ∨ (stride : ℤ) = 2 := by
    rcases hstride12 with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  have div_nonpos : ∀ (s : ℕ), s = 1 ∨ s = 2 → ∀ k : ℤ, k ≤ 0 → k / (s : ℤ) ≤ 0 := by
    intro s hs k hk
    rcases hs with rfl | rfl
    · simp only [show ((1 : ℕ) : ℤ) = 1 from rfl, Int.ediv_one]
      exact hk
    · simp only [show ((2 : ℕ) : ℤ) = 2 from rfl] at *
      omega
  have div_le_neg2 : ∀ (s : ℕ), s = 1 ∨ s = 2 → ∀ k : ℤ, k ≤ 0 → k ≠ 0 →
      k ≠ -(s : ℤ) → (s : ℤ) ∣ k → k / (s : ℤ) ≤ -2 := by
    intro s hs k hk h0 h1 hdiv
    rcases hs with rfl | rfl
    · simp only [show ((1 : ℕ) : ℤ) = 1 from rfl, Int.ediv_one] at *
      omega
    · simp only [show ((2 : ℕ) : ℤ) = 2 from rfl] at *
      obtain ⟨c, hc⟩ := hdiv
      rw [hc, Int.mul_ediv_cancel_left c (by decide : (2 : ℤ) ≠ 0)]
      omega
  have neg_div_self : ∀ (s : ℕ), s = 1 ∨ s = 2 → (-(s : ℤ)) / (s : ℤ) = -1 := by
    intro s hs
    rcases hs with rfl | rfl
    · simp only [show ((1 : ℕ) : ℤ) = 1 from rfl]
      decide
    · simp only [show ((2 : ℕ) : ℤ) = 2 from rfl]
      decide
  -- the inverse isomorphism on points, as continuous maps
  have hcu : (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom).comp
      (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv) =
      ContinuousMap.id (ComplexPoint Z[X.over,I]) := by
    apply ContinuousMap.ext
    intro z
    show (z ≫ (masterCenterNormalData X I r hr codimension).2.1.inv) ≫
        (masterCenterNormalData X I r hr codimension).2.1.hom = z
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcv : (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv).comp
      (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom) =
      ContinuousMap.id (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) := by
    apply ContinuousMap.ext
    intro z
    show (z ≫ (masterCenterNormalData X I r hr codimension).2.1.hom) ≫
        (masterCenterNormalData X I r hr codimension).2.1.inv = z
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hLuLg : ∀ y : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ,
      ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv)
        (ordinaryCohomologyPullback ℂ
          (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom) y) = y := by
    intro y
    rw [← ordinaryCohomologyPullback_comp (Point.continuousMap
        (masterCenterNormalData X I r hr codimension).2.1.inv)
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom) y,
      hcu, ordinaryCohomologyPullback_id]
  have hLgLu : ∀ x : OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ,
      ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (ordinaryCohomologyPullback ℂ
          (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv) x) = x := by
    intro x
    rw [← ordinaryCohomologyPullback_comp (Point.continuousMap
        (masterCenterNormalData X I r hr codimension).2.1.hom)
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv) x,
      hcv, ordinaryCohomologyPullback_id]
  -- components of a pullback
  have hpull : ∀ (x : OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) (d : ℕ),
      (ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv) x) d =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap
          (masterCenterNormalData X I r hr codimension).2.1.inv)) d).hom (x d) := by
    intro x d
    have h := HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ
      (TopCat.ofHom (Point.continuousMap
        (masterCenterNormalData X I r hr codimension).2.1.inv)) x d
    rwa [TopCat.hom_ofHom] at h
  -- the core identity: a coordinate of a center-basis element is a coordinate of the
  -- inverse-isomorphism pullback in the bZ basis, in the same degree
  have claimA : ∀ (center : Module.Basis (Σ d, ιZ d) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)),
      (∀ i, center i = ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2))) →
      ∀ (x : OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) (i : Σ d, ιZ d),
      center.repr x i = (bZ i.1).repr
        ((ordinaryCohomologyPullback ℂ
          (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv) x) i.1)
        i.2 := by
    intro center hcenter x ⟨d, i2⟩
    let Lu : OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ →ₗ[ℂ]
        OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ :=
      (ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv)).toLinearMap
    have hLu : ∀ y, Lu y = ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv) y :=
      fun y => rfl
    have hΦΨ : (Finsupp.lapply (⟨d, i2⟩ : Σ d, ιZ d) ∘ₗ center.repr) =
        (Finsupp.lapply (i2 : ιZ d) ∘ₗ (bZ d).repr.toLinearMap ∘ₗ
          (DirectSum.component ℂ ℕ (fun n => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) d) ∘ₗ Lu) := by
      apply Module.Basis.ext center
      rintro ⟨q1, q2⟩
      by_cases hq : q1 = d
      · subst hq
        simp only [LinearMap.comp_apply, hLu, LinearEquiv.coe_toLinearMap]
        rw [Module.Basis.repr_self]
        rw [hcenter ⟨q1, q2⟩, hLuLg (DirectSum.of _ q1 (bZ q1 q2))]
        have hcomp : (DirectSum.component ℂ ℕ (fun n => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) q1)
            ((DirectSum.of _ q1 (bZ q1 q2)) : OrdinaryCohomologyRing
              (ComplexPoint Z[X.over,I]) ℂ) = (bZ q1) q2 :=
          (DirectSum.apply_eq_component ℂ _ q1).symm.trans (DirectSum.of_eq_same q1 _)
        rw [hcomp]
        rw [Module.Basis.repr_self]
        by_cases h2 : i2 = q2
        · subst h2
          simp only [Finsupp.lapply_apply, Finsupp.single_eq_same]
        · rw [Finsupp.lapply_apply, Finsupp.lapply_apply,
            Finsupp.single_eq_of_ne (fun heq : (⟨q1, i2⟩ : Σ d, ιZ d) = ⟨q1, q2⟩ =>
              h2 (by cases heq; rfl)),
            Finsupp.single_eq_of_ne h2]
      · simp only [LinearMap.comp_apply, hLu, LinearEquiv.coe_toLinearMap]
        rw [Module.Basis.repr_self]
        rw [hcenter ⟨q1, q2⟩, hLuLg (DirectSum.of _ q1 (bZ q1 q2))]
        have hcomp : (DirectSum.component ℂ ℕ (fun n => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) d)
            ((DirectSum.of _ q1 (bZ q1 q2)) : OrdinaryCohomologyRing
              (ComplexPoint Z[X.over,I]) ℂ) = 0 :=
          (DirectSum.apply_eq_component ℂ _ d).symm.trans
            (DirectSum.of_eq_of_ne q1 d _ (Ne.symm hq))
        rw [hcomp]
        rw [map_zero]
        rw [Finsupp.lapply_apply,
          Finsupp.single_eq_of_ne (fun heq : (⟨d, i2⟩ : Σ d', ιZ d') = ⟨q1, q2⟩ =>
            hq (by cases heq; rfl))]
        simp only [Finsupp.lapply_apply, Finsupp.zero_apply]
    have h := congrArg (fun L => L x) hΦΨ
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply] at h
    rw [← DirectSum.apply_eq_component] at h
    exact h
  -- the two subtracted terms eat the k = -stride and k = 0 parts of the center coefficients
  have center_coeff_eq :
      (center : Module.Basis (Σ d, ιZ d) ℂ (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)) →
      (∀ i, center i = ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2))) →
      (j : Fin (r - 1)) → (i : Σ d, ιZ d) → (k : ℤ) → k ≤ 0 →
        (c (.inr ⟨i.1, j, i.2⟩) +
          HahnSeries.single (-(stride : ℤ))
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) * (center.repr 1 i)) -
          HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
            (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
            (masterCenterBranchShift X I r hr codimension j)) i)).coeff k = 0 := by
    intro center hcenter j i k hk
    letI : SmoothOfRelativeDimension (masterCenterNormalData X I r hr codimension).2.2.1
        (Z[X.over,I]).hom := (masterCenterNormalData X I r hr codimension).2.2.2.1
    letI : T2Space (ComplexPoint Z[X.over,I]) :=
      (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.1
    letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) :=
      (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.1
    have hshift : masterCenterBranchShift X I r hr codimension j =
        DirectSum.of _ 2 (fourierInitialConstants X.over I
          (masterCenterNormalData X I r hr codimension).2.2.1 r j.val hr
          (masterCenterNormalData X I r hr codimension).2.2.2.2.1
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.1).2.2 :=
      masterCenterBranchShift_def X I r hr codimension j
    set x₂ := ordinaryCohomologyPullback ℂ
      (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
      (masterCenterBranchShift X I r hr codimension j) with hx₂
    have hx₂lof : x₂ = DirectSum.lof ℂ ℕ
        (fun q => Hℂ (TopCat.of (ComplexPoint
          (masterCenterNormalData X I r hr codimension).1.over)) q)
        2 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
            (masterCenterNormalData X I r hr codimension).2.1.hom)) 2).hom
          (fourierInitialConstants X.over I
            (masterCenterNormalData X I r hr codimension).2.2.1 r j.val hr
            (masterCenterNormalData X I r hr codimension).2.2.2.2.1
            (masterCenterNormalData X I r hr codimension).2.2.2.2.2.1).2.2) := by
      rw [hx₂, hshift, masterBorelSupportGysin_ordinaryCohomologyPullback_of]
      rfl
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single]
    obtain ⟨outC, hOutC, hCm1, hC0, hCneg⟩ := hCenter j i
    have hsubstC : NovikovSuperSubstitution p eW V (maps.2.2 j i)
        (U (.inr ⟨i.1, j, i.2⟩)) := hSub (.inr ⟨i.1, j, i.2⟩)
    have heqC : outC = U (.inr ⟨i.1, j, i.2⟩) :=
      NovikovSuperSubstitution_unique_output _ _ _ _ _ _ hOutC hsubstC
    have hc_exp : (c (.inr ⟨i.1, j, i.2⟩)).coeff k =
        if (stride : ℤ) ∣ k then
          (((U (.inr ⟨i.1, j, i.2⟩)).coeff (curve 0)).coeff 0).coeff (k / (stride : ℤ))
        else 0 := by
      show ((((coords (.inr ⟨i.1, j, i.2⟩)).coeff 0).coeff 0).coeff k) = _
      exact hcoords (.inr ⟨i.1, j, i.2⟩) 0 0 k
    rw [hc_exp, hc, ← heqC]
    have hCm1' : ((outC.coeff 0).coeff 0).coeff (-1) =
        -(((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) *
          (bZ i.1).repr ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
              (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
            ((1 : OrdinaryCohomologyRing
              (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) i.1)) i.2 :=
      hCm1
    have hC0' : ((outC.coeff 0).coeff 0).coeff 0 =
        (bZ i.1).repr ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
            (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
          ((DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint
            (masterCenterNormalData X I r hr codimension).1.over)) q) 2
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
                (masterCenterNormalData X I r hr codimension).2.1.hom)) 2).hom
              (fourierInitialConstants X.over I
                (masterCenterNormalData X I r hr codimension).2.2.1 r j.val hr
                (masterCenterNormalData X I r hr codimension).2.2.2.2.1
                (masterCenterNormalData X I r hr codimension).2.2.2.2.2.1).2.2) i.1))) i.2 :=
      hC0
    have hA1 : center.repr 1 i = (bZ i.1).repr
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
            (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
          ((1 : OrdinaryCohomologyRing
            (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) i.1)) i.2 := by
      have h := claimA center hcenter (1 : OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) i
      rw [h]
      exact congrArg (fun t => (bZ i.1).repr t i.2) (hpull 1 i.1)
    have hA2x : center.repr x₂ i = ((outC.coeff 0).coeff 0).coeff 0 := by
      rw [hC0']
      have h := claimA center hcenter x₂ i
      rw [h, hpull x₂ i.1, hx₂lof]
    by_cases h0 : k = 0
    · subst h0
      have hd : (↑stride : ℤ) ∣ 0 := ⟨0, by rcases hstrideZ with h | h <;> rw [h] <;> ring⟩
      have h1 : ¬ ((0 : ℤ) = -↑stride) := by
        rcases hstrideZ with h | h <;> simp only [h] <;> decide
      rw [Int.zero_ediv]
      simp only [hd, h1, ite_true, ite_false]
      rw [← hA2x]
      ring
    · by_cases h1 : k = -(stride : ℤ)
      · subst h1
        have hd : (↑stride : ℤ) ∣ -↑stride := ⟨-1, by ring⟩
        have hz : ¬ ((-↑stride : ℤ) = 0) := by
          rcases hstrideZ with h | h <;> simp only [h] <;> decide
        rw [neg_div_self stride hstride12]
        simp only [hd, hz, ite_true, ite_false]
        rw [hCm1', hA1]
        ring
      · by_cases hdiv : (stride : ℤ) ∣ k
        · have hk0 : k / (stride : ℤ) ≤ -2 :=
            div_le_neg2 stride hstride12 k hk h0 h1 hdiv
          simp only [hdiv, h1, h0, ite_true, ite_false]
          rw [hCneg _ hk0]
          ring
        · simp only [hdiv, h1, h0, ite_false]
          ring

  refine ⟨?_, ?_⟩
  · -- base points have only positive powers of the Laurent variable at the origin
    intro i k hk
    show (((coords (.inl i)).coeff 0).coeff 0).coeff k = 0
    rw [hcoords (.inl i) 0 0 k, hc]
    by_cases hdiv : (stride : ℤ) ∣ k
    · rw [ite_eq_left hdiv]
      obtain ⟨outB, hOutB, hBr1, hBvanish⟩ := hBase i
      have hSub_inl : NovikovSuperSubstitution p eW V (maps.2.1 i)
          (U (.inl i)) := hSub (.inl i)
      have heqB : outB = U (.inl i) :=
        NovikovSuperSubstitution_unique_output _ _ _ _ _ _ hOutB hSub_inl
      rw [← heqB]
      have hk0 : k / (stride : ℤ) ≤ 0 := div_nonpos stride hstride12 k hk
      have hne : k / (stride : ℤ) ≠ ((r - 1 : ℕ) : ℤ) := by
        have h2 := hk0
        omega
      have hlt : k / (stride : ℤ) < 2 * ((r - 1 : ℕ) : ℤ) := by
        have h2 := hk0
        omega
      exact hBvanish _ hlt hne
    · rw [ite_eq_right hdiv]
  · -- center points: the two subtracted terms eat the k = -stride and k = 0 parts
    intro center hcenter j i k hk
    exact center_coeff_eq center hcenter j i k hk

end HodgeAtoms
