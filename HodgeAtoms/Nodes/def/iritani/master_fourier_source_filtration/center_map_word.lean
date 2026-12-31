module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.int_shift
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.linear
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.by_curves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.smul

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The center Gaussian of the zero series is zero. -/
theorem masterCenterChernGaussian_zero (a : Fin (r - 1)) :
    masterCenterChernGaussian X I r hr codimension a 0 = 0 := by
  rw [masterCenterChernGaussian_def]
  have h0 := (cohomologicalCenterChernGaussian_linear
    (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) r hr a
    (fun i => ⟨LaurentPolynomial.C
      (algebraicBundleChernClass (masterCenterNormalData X I r hr codimension).1.over r
        (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
        (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral (masterCenterNormalData X I r hr codimension).1.over r
        (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 i⟩)).1 0 0
  simp only [add_zero] at h0
  haveI : IsLeftCancelAdd (LaurentSeries (LaurentPolynomial
      (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ))) :=
    ⟨fun a b c h => by
      refine HahnSeries.ext ?_
      funext n
      have hn := congrArg (fun s : LaurentSeries (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ)) =>
        s.coeff n) h
      simp only [HahnSeries.coeff_add] at hn
      exact add_left_cancel hn⟩
  exact add_eq_left.mp h0.symm

open scoped Classical in
/-- Center word images are unique: the expansion of each component is unique, so the
coefficient family computed from the expansions is determined by the word. -/
theorem masterFourierCenterWordImage_unique :
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ
        (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)))
    letI : ContinuousSMul ℂˣ (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) :=
      trivialTorusAction_continuousSMul _
    ∀ {M : Type} (a : Fin (r - 1))
      {v : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
        LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ}
      {cz cz' : ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → M → ℤ →
        OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ},
      (∃ series : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
          LaurentSeries (LaurentPolynomial
            (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ)),
        (∀ l m, CenterInverseLambdaExpansion
            (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over))
            ((masterBorelRestrictionHom X.over I g (v l m)).2.1) (series l m)) ∧
        ∀ (l' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : M) (z : ℤ),
          (Function.support (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0)).Finite ∧
          cz l' m z = ∑ᶠ l : masterOrdinaryCoordinateSubgroup N₁[X.over],
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0) →
      (∃ series : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
          LaurentSeries (LaurentPolynomial
            (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ)),
        (∀ l m, CenterInverseLambdaExpansion
            (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over))
            ((masterBorelRestrictionHom X.over I g (v l m)).2.1) (series l m)) ∧
        ∀ (l' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : M) (z : ℤ),
          (Function.support (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0)).Finite ∧
          cz' l' m z = ∑ᶠ l : masterOrdinaryCoordinateSubgroup N₁[X.over],
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0) →
      cz = cz' := by
  intro M a v cz cz' h h'
  obtain ⟨series, hexp, hcz⟩ := h
  obtain ⟨series', hexp', hcz'⟩ := h'
  have hseries : series = series' :=
    funext fun l => funext fun m =>
      centerInverseLambdaExpansion_unique _ _ _ _ (hexp l m) (hexp' l m)
  funext l' m z
  rw [(hcz l' m z).2, (hcz' l' m z).2, hseries]

open scoped Classical in
/-- Center word images add: expansions and Gaussians are additive. -/
theorem masterFourierCenterWordImage_add :
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ
        (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)))
    letI : ContinuousSMul ℂˣ (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) :=
      trivialTorusAction_continuousSMul _
    ∀ {M : Type} (a : Fin (r - 1))
      {v v' : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
        LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ}
      {cz cz' : ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → M → ℤ →
        OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ},
      (∃ series : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
          LaurentSeries (LaurentPolynomial
            (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ)),
        (∀ l m, CenterInverseLambdaExpansion
            (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over))
            ((masterBorelRestrictionHom X.over I g (v l m)).2.1) (series l m)) ∧
        ∀ (l' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : M) (z : ℤ),
          (Function.support (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0)).Finite ∧
          cz l' m z = ∑ᶠ l : masterOrdinaryCoordinateSubgroup N₁[X.over],
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0) →
      (∃ series : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
          LaurentSeries (LaurentPolynomial
            (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ)),
        (∀ l m, CenterInverseLambdaExpansion
            (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over))
            ((masterBorelRestrictionHom X.over I g (v' l m)).2.1) (series l m)) ∧
        ∀ (l' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : M) (z : ℤ),
          (Function.support (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0)).Finite ∧
          cz' l' m z = ∑ᶠ l : masterOrdinaryCoordinateSubgroup N₁[X.over],
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0) →
      (∃ series : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
          LaurentSeries (LaurentPolynomial
            (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ)),
        (∀ l m, CenterInverseLambdaExpansion
            (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over))
            ((masterBorelRestrictionHom X.over I g ((v + v') l m)).2.1) (series l m)) ∧
        ∀ (l' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : M) (z : ℤ),
          (Function.support (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0)).Finite ∧
          (cz + cz') l' m z = ∑ᶠ l : masterOrdinaryCoordinateSubgroup N₁[X.over],
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0) := by
  intro M a v v' cz cz' h h'
  obtain ⟨series, hexp, hcz⟩ := h
  obtain ⟨series', hexp', hcz'⟩ := h'
  refine ⟨fun l m => series l m + series' l m, ?_, ?_⟩
  · intro l m
    have hadd := centerInverseLambdaExpansion_add_smul
      (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over))
      ((masterBorelRestrictionHom X.over I g (v l m)).2.1)
      ((masterBorelRestrictionHom X.over I g (v' l m)).2.1) (series l m) (series' l m) One.one
      (hexp l m) (hexp' l m)
    refine Eq.mp (congrArg₂ (CenterInverseLambdaExpansion _) ?_ ?_) hadd
    · exact (congrArg _ (one_smul ℂ _)).trans (by rw [Pi.add_apply, Pi.add_apply, map_add, Prod.snd_add, Prod.fst_add]; rfl)
    · exact congrArg _ (one_smul ℂ _)
  · intro l' m z
    obtain ⟨hfin1, hcz1⟩ := hcz l' m z
    obtain ⟨hfin2, hcz2⟩ := hcz' l' m z
    have hgauss : ∀ l, (masterCenterChernGaussian X I r hr codimension a
          (series l m + series' l m)).coeff l'.2 =
        (masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2 +
        (masterCenterChernGaussian X I r hr codimension a (series' l m)).coeff l'.2 := by
      intro l
      rw [masterCenterChernGaussian_def, masterCenterChernGaussian_def,
        masterCenterChernGaussian_def]
      dsimp only []
      rw [(cohomologicalCenterChernGaussian_linear _ r hr a _).1]
      simp [HahnSeries.coeff_add]
    have hterm : ∀ l, (if l.val = l'.1 then
          ((masterCenterChernGaussian X I r hr codimension a
            (series l m + series' l m)).coeff l'.2).coeff z else 0) =
        (if l.val = l'.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
          else 0) +
        (if l.val = l'.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series' l m)).coeff l'.2).coeff z
          else 0) := by
      intro l
      by_cases hl : l.val = l'.1 <;> simp [hl, hgauss l]
    refine ⟨?_, ?_⟩
    · have hfun : (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
          if l.val = l'.1 then
            ((masterCenterChernGaussian X I r hr codimension a
              (series l m + series' l m)).coeff l'.2).coeff z else 0) =
          (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
            (if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
              else 0) +
            (if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series' l m)).coeff l'.2).coeff z
              else 0)) :=
        funext hterm
      rw [hfun]
      exact (hfin1.union hfin2).subset (Function.support_add _ _)
    · simp only [Pi.add_apply]
      rw [hcz1, hcz2, ← finsum_add_distrib hfin1 hfin2]
      exact finsum_congr fun l => (hterm l).symm


open scoped Classical in
/-- Center word images are compatible with complex scalars. -/
theorem masterFourierCenterWordImage_smul :
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ
        (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)))
    letI : ContinuousSMul ℂˣ (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) :=
      trivialTorusAction_continuousSMul _
    ∀ {M : Type} (a : Fin (r - 1)) (c : ℂ)
      {v : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
        LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ}
      {cz : ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → M → ℤ →
        OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ},
      (∃ series : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
          LaurentSeries (LaurentPolynomial
            (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ)),
        (∀ l m, CenterInverseLambdaExpansion
            (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over))
            ((masterBorelRestrictionHom X.over I g (v l m)).2.1) (series l m)) ∧
        ∀ (l' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : M) (z : ℤ),
          (Function.support (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0)).Finite ∧
          cz l' m z = ∑ᶠ l : masterOrdinaryCoordinateSubgroup N₁[X.over],
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0) →
      (∃ series : masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
          LaurentSeries (LaurentPolynomial
            (OrdinaryCohomologyRing (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) ℂ)),
        (∀ l m, CenterInverseLambdaExpansion
            (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over))
            ((masterBorelRestrictionHom X.over I g ((c • v) l m)).2.1) (series l m)) ∧
        ∀ (l' : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : M) (z : ℤ),
          (Function.support (fun l : masterOrdinaryCoordinateSubgroup N₁[X.over] =>
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0)).Finite ∧
          (c • cz) l' m z = ∑ᶠ l : masterOrdinaryCoordinateSubgroup N₁[X.over],
            if l.val = l'.1 then
              ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
            else 0) := by
  intro M a c v cz h
  obtain ⟨series, hexp, hcz⟩ := h
  refine ⟨fun l m => c • series l m, ?_, ?_⟩
  · intro l m
    have hadd := centerInverseLambdaExpansion_add_smul
      (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) 0
      ((masterBorelRestrictionHom X.over I g (v l m)).2.1) 0 (series l m) c
      (centerInverseLambdaExpansion_zero _) (hexp l m)
    let : MulAction ℂˣ (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ
        (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)))
    let : ContinuousSMul ℂˣ (ComplexPoint ((masterCenterNormalData X I r hr codimension).1.over)) :=
      trivialTorusAction_continuousSMul _
    refine Eq.mp (congrArg₂ (CenterInverseLambdaExpansion _) ?_ ?_) hadd
    · rw [Pi.smul_apply, Pi.smul_apply, masterBorelRestrictionHom_apply,
        masterBorelRestrictionHom_apply, zero_add]
      exact (localizedBorelPullback_smul _ _ c (v l m)).symm
    · exact zero_add _
  · intro l' m z
    obtain ⟨hfin1, hcz1⟩ := hcz l' m z
    have hgauss : ∀ l, (masterCenterChernGaussian X I r hr codimension a
          (c • series l m)).coeff l'.2 =
        c • (masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2 := by
      intro l
      rw [masterCenterChernGaussian_def, masterCenterChernGaussian_def]
      dsimp only []
      rw [(cohomologicalCenterChernGaussian_linear _ r hr a _).2]
      simp [HahnSeries.coeff_smul]
    have hterm : ∀ l, (if l.val = l'.1 then
          ((masterCenterChernGaussian X I r hr codimension a
            (c • series l m)).coeff l'.2).coeff z else 0) =
        c • (if l.val = l'.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series l m)).coeff l'.2).coeff z
          else 0) := by
      intro l
      by_cases hl : l.val = l'.1 <;> simp [hl, hgauss l]
    refine ⟨?_, ?_⟩
    · rw [funext hterm]
      exact hfin1.subset (Function.support_const_smul_subset c _)
    · simp only [Pi.smul_apply]
      rw [hcz1, smul_finsum' c hfin1]
      exact finsum_congr fun l => (hterm l).symm


end HodgeAtoms
