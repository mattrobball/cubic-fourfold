module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.curve_degree_bounded_by_point_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension pointsOfDimension)

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- Arithmetic step: in a submonoid of `N × ℤ³` containing `(β,0,0,0)`, `(0,1,-1,0)` and
`(0,0,1,0)`, the element `(β, a, -m, 0)` minus `(0,1,-1,0)` lies in the submonoid when
`0 < a` and `0 ≤ m ≤ a`. -/
private theorem sub_strictFiber_mem {N : Type*} [AddCommGroup N] (Q : AddSubmonoid (N × (Fin 3 → ℤ)))
    (β : N) (hβ : ((β, 0) : N × (Fin 3 → ℤ)) ∈ Q) (h₁ : ((0, ![1, -1, 0]) : N × (Fin 3 → ℤ)) ∈ Q)
    (h₂ : ((0, ![0, 1, 0]) : N × (Fin 3 → ℤ)) ∈ Q) (a m : ℤ) (ha : 0 < a) (hm : 0 ≤ m)
    (hma : m ≤ a) :
    ((β, ![a, -m, 0]) : N × (Fin 3 → ℤ)) - (0, ![1, -1, 0]) ∈ Q := by
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - 1 by omega)
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - m by omega)
  obtain rfl : a = u + 1 := by omega
  obtain rfl : m = u + 1 - v := by omega
  have h : ((β, ![(u : ℤ) + 1, -((u : ℤ) + 1 - v), 0]) : N × (Fin 3 → ℤ)) - (0, ![1, -1, 0]) =
      (β, 0) + (u • (0, ![1, -1, 0]) + v • (0, ![0, 1, 0])) := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    fin_cases i
    · simp
    · simp; ring
    · simp
  rw [h]
  exact Q.add_mem hβ (Q.add_mem (Q.nsmul_mem h₁ _) (Q.nsmul_mem h₂ _))

/-- The point at infinity of the projective line is an effective Cartier divisor. -/
private theorem pointInfinity_cartier :
    ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).IsEffectiveCartier := by
  have hprP : IsProper (Pline).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  have hsm1 : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
    projective_space_smooth_relative_dimension 1
  have hsep : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := hprP.toIsSeparated
  have hsepP' : IsSeparated (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
    hprP.toIsSeparated
  have hSec : (scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
      ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := Over.w (scalingActionEndpoint (B := S) (1 : Fin 2))
  have : IsClosedImmersion (scalingActionEndpoint (B := S) (1 : Fin 2)).left :=
    _root_.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hSec
  have htop : SmoothOfRelativeDimension 1 ((⊤ : (Pline).left.Opens).ι ≫
      ProjectiveSpace.toBase (Fin 2) S) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      ((⊤ : (Pline).left.Opens).ι ≫ ProjectiveSpace.toBase (Fin 2) S))
  exact _root_.AlgebraicGeometry.Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ hSec ⊤
    (Set.subset_univ _)

/-- On the master blowup, the divisor at infinity is the pullback of the point at infinity of the
projective line, so both have the same degree on every curve. -/
private theorem infinityDivisor_pairing (X : Over S) (I : X.left.IdealSheafData)
    (model : Σ T : Grp (Over S), ModObj T.X Pline) (g : degenerationGeometry X I model)
    (f : C[X,I].blowUp ⟶ (Pline).left) (hfd : f = C[X,I].blowUpπ ≫ (snd X Pline).left)
    (w : C[X,I].blowUp ⟶ S) [IsProper w] :
    oneCyclePairing w
        (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g).toInvertibleSheaf.dual =
      oneCyclePairing w
        ((InvertibleSheaf.pullback f).obj pointInfinity_cartier.toInvertibleSheaf.dual) := by
  subst hfd
  let f : C[X,I].blowUp ⟶ (Pline).left := C[X,I].blowUpπ ≫ (snd X Pline).left
  let Linf := (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g).toInvertibleSheaf.dual
  have hInf := pointInfinity_cartier
  have hclass : LineBundleClass.mk Linf = LineBundleClass.mk
      ((InvertibleSheaf.pullback f).obj hInf.toInvertibleSheaf.dual) := by
    have hcomap : (scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker.comap f =
        (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker :=
      (blowupInfinityDivisor_eq_comap_snd X I model g).symm
    have hcomapCartier : ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker.comap
        f).IsEffectiveCartier := by
      rw [hcomap]
      exact HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g
    have hgen : ∀ (K₁ K₂ : C[X,I].blowUp.IdealSheafData), K₁ = K₂ →
        ∀ (h₁ : K₁.IsEffectiveCartier) (h₂ : K₂.IsEffectiveCartier),
        LineBundleClass.mk h₁.toInvertibleSheaf = LineBundleClass.mk h₂.toInvertibleSheaf := by
      rintro K₁ _ rfl _ _
      rfl
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_inv, hInf.pullback_mk_toInvertibleSheaf hcomapCartier]
    exact congrArg (·⁻¹) (hgen _ _ hcomap.symm _ _)
  obtain ⟨φ, hφ⟩ := oneCyclePairing_picardHom w
  have hLinf : oneCyclePairing w Linf =
      oneCyclePairing w ((InvertibleSheaf.pullback f).obj hInf.toInvertibleSheaf.dual) := by
    rw [← hφ, ← hφ, hclass]
  exact hLinf

/-- In the master blowup `W = Bl_{Z × 0}(X × ℙ¹)` over the complex numbers, an effective curve
class of positive degree along `X × ∞` stays effective after subtracting the class of the
strict transform of a fibre `{z} × ℙ¹`, `z ∈ Z`. -/
@[blueprint "blowup_curve_meeting_infinity"]
theorem blowupCurveMeetingInfinity_sub_mem_qW
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X I model) :
    let QW := (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1
    ∀ q ∈ QW, 0 < q.2 0 → q - (0, ![1, -1, 0]) ∈ QW := by
  classical
  intro QW q hq
  have hprP : IsProper (Pline).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  have hXproper : IsProper X.hom := IsProjective.isProper
  have hfst : IsProper (fst X Pline).left := by
    change IsProper (Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have hsnd : IsProper (snd X Pline).left := by
    change IsProper (Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have hXP1 : IsProper (X ⊗ Pline).hom := by
    rw [← Over.w (fst X Pline)]
    infer_instance
  have hπ : IsProper C[X,I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ Pline).hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C[X,I].blowUpπ ≫ (X ⊗ Pline).hom
  have hw : IsProper w := inferInstance
  let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
  have hmap : QW = (effectiveNumericalCurveClasses w).map lat.1.2.1 :=
    (equivariantCurveLattice_coordinates ℂ X I r hr hcodim model g).2
  have hfib := blowupFiberClasses_mem_qW (K := ℂ) ℂ X I r hr hcodim model g
  let f : C[X,I].blowUp ⟶ (Pline).left := C[X,I].blowUpπ ≫ (snd X Pline).left
  have hf : f ≫ (Pline).hom = w := (Category.assoc _ _ _).trans
    (congrArg (C[X,I].blowUpπ ≫ ·) (Over.w (snd X Pline)))
  have hfp : IsProper f := inferInstanceAs (IsProper (C[X,I].blowUpπ ≫ (snd X Pline).left))
  -- the coordinates of a class
  let push := (properNumericalCurvePushforward (v := (X ⊗ Pline).hom) (w := X.hom) (fst X Pline).left
      (Over.w (fst X Pline))).comp
    (properNumericalCurvePushforward (v := w) (w := (X ⊗ Pline).hom) C[X,I].blowUpπ rfl)
  let Linf := (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g).toInvertibleSheaf.dual
  let LE := g.deformationCartier.toInvertibleSheaf.dual
  have hcoord : ∀ δ, lat.1.2.1 δ = (push δ,
      ![degreeOnNumericalQuotient w Linf δ, -degreeOnNumericalQuotient w LE δ, 0]) := fun δ => by
    rw [(equivariantCurveLattice_coordinates ℂ X I r hr hcodim model g).1]
    exact coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply ℂ X I r hr hcodim model g δ
  -- horizontal classes are effective
  have hhor : ∀ δ ∈ effectiveNumericalCurveClasses w, (push δ, 0) ∈ QW := by
    intro δ hδ
    have h1 : push δ ∈ effectiveNumericalCurveClasses X.hom :=
      SourceMapInjective.properPushforward_mem_effective (v := (X ⊗ Pline).hom) (w := X.hom)
        (fst X Pline).left (Over.w (fst X Pline))
        (SourceMapInjective.properPushforward_mem_effective (v := w) (w := (X ⊗ Pline).hom)
          C[X,I].blowUpπ rfl hδ)
    let inf : X.left ⟶ C[X,I].blowUp := g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
    have hinf : inf ≫ w = X.hom := by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
        C[X,I].blowUpπ ≫ (X ⊗ Pline).hom = X.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
        ← masterBlowup_hom]
      exact Over.w g.infinityComponent
    have : IsProper inf := by
      have : IsProper (inf ≫ w) := by rw [hinf]; infer_instance
      exact IsProper.of_comp inf w
    have h2 := SourceMapInjective.properPushforward_mem_effective inf hinf h1
    rw [hmap]
    exact ⟨_, h2, (kirwanFixedComponentCoordinates X I r hr hcodim model g).1 (push δ)⟩
  -- the ideal of the point `0` pulls back into the ideal of the exceptional divisor
  have hle : (scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.comap f ≤
      C[X,I].exceptionalDivisor := by
    change _ ≤ C[X,I].comap C[X,I].blowUpπ
    rw [Scheme.IdealSheafData.comap_comp]
    refine (Scheme.IdealSheafData.map_gc C[X,I].blowUpπ).monotone_l ?_
    refine (Scheme.IdealSheafData.map_gc (snd X Pline).left).l_le ?_
    have h1 : C[X,I].subschemeι ≫ (snd X Pline).left =
        (g.centerIso.hom ≫ I.subschemeι ≫ (toUnit X).left) ≫
          (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      rw [← g.centerIso_over]
      simp only [Category.assoc, ← Over.comp_left, lift_snd]
    change _ ≤ (C[X,I].subschemeι ≫ (snd X Pline).left).ker
    rw [h1]
    exact Scheme.Hom.le_ker_comp _ _
  have hInf := pointInfinity_cartier
  have hLinf := infinityDivisor_pairing X I model g f rfl w
  -- induction on effective classes
  suffices H : ∀ δ ∈ effectiveNumericalCurveClasses w, 0 < degreeOnNumericalQuotient w Linf δ →
      lat.1.2.1 δ - (0, ![1, -1, 0]) ∈ QW by
    intro hpos
    rw [hmap] at hq
    obtain ⟨δ, hδ, rfl⟩ := AddSubmonoid.mem_map.mp hq
    refine H δ hδ ?_
    have h := congrArg (fun p => p.2 0) (hcoord δ)
    exact hpos.trans_eq h
  have hmem : ∀ δ ∈ effectiveNumericalCurveClasses w, lat.1.2.1 δ ∈ QW := fun δ hδ => by
    rw [hmap]; exact AddSubmonoid.mem_map_of_mem _ hδ
  have : CompactSpace C[X,I].blowUp := QuasiCompact.compactSpace_of_compactSpace w
  intro δ hδ
  have heff : effectiveNumericalCurveClasses w = _ := (effectiveNumericalCurveClasses_eq w).trans
    (effectiveNumericalCurveClassesOverField_def _ _)
  rw [heff] at hδ
  induction hδ using AddSubmonoid.closure_induction with
  | zero => intro h; rw [map_zero] at h; exact absurd h (lt_irrefl _)
  | add x y hx hy ihx ihy =>
    intro h
    rw [map_add] at h
    rcases lt_or_ge 0 (degreeOnNumericalQuotient w Linf x) with hx0 | hx0
    · rw [map_add, add_sub_right_comm]
      exact QW.add_mem (ihx hx0) (hmem y (heff.ge hy))
    · rw [map_add, add_sub_assoc]
      exact QW.add_mem (hmem x (heff.ge hx)) (ihy (by omega))
  | mem x hx =>
    intro hpos
    have hxmem : x ∈ effectiveNumericalCurveClasses w :=
      heff.ge (AddSubmonoid.subset_closure hx)
    obtain ⟨p, rfl⟩ := hx
    have hp : Order.height p.val = 1 := by
      obtain ⟨n, hheight, hn⟩ := mem_pointsOfDimension.mp p.property
      have hn' : n = 1 := Int.ofNat.inj hn
      simpa [hn'] using hheight
    have hbound := curveDegree_nonneg_and_le_pointDegree w f hf hInf g.deformationCartier hle p.val hp
    dsimp only at hbound
    rw [← hLinf] at hbound
    obtain ⟨hm, hma⟩ := hbound hpos
    rw [hcoord]
    exact sub_strictFiber_mem QW _ (hhor _ hxmem) hfib.1 hfib.2 _ _ hpos hm hma

/-- A class of one-cycles on the master blowup of degree zero against the divisor at infinity is
contracted by the projection to the projective line. -/
@[blueprint "master_blowup_class_contracted_by_line"]
theorem blowupCurve_pushforward_line_eq_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X I model)
    [IsProper (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)] [IsProper (Pline).hom]
    [IsProper (C[X,I].blowUpπ ≫ (snd X Pline).left)]
    (hf : (C[X,I].blowUpπ ≫ (snd X Pline).left) ≫ (Pline).hom =
      C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)
    (δ : oneCycleGroup C[X,I].blowUp ⧸ ⨅ L : InvertibleSheaf C[X,I].blowUp,
      (oneCyclePairing (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) L).ker)
    (hδ : ((equivariantCurveLattice ℂ X I r hr hcodim model g).1.2.1 δ).2 0 = 0) :
    properNumericalCurvePushforward (v := C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) (w := (Pline).hom)
      (C[X,I].blowUpπ ≫ (snd X Pline).left) hf δ = 0 := by
  classical
  refine projectiveLine_numericalClass_eq_zero pointInfinity_cartier _ ?_
  rw [(equivariantCurveLattice_coordinates ℂ X I r hr hcodim model g).1,
    coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply ℂ X I r hr hcodim model g δ]
    at hδ
  have hδ' : degreeOnNumericalQuotient (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)
      (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g).toInvertibleSheaf.dual δ =
        0 := hδ
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ δ
  rw [degreeOnNumericalQuotient_mk, infinityDivisor_pairing X I model g _ rfl,
    ← properCyclePairing_projection_formula _ hf] at hδ'
  refine Eq.trans (congrArg _ (HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk
    (C[X,I].blowUpπ ≫ (snd X Pline).left) hf z)) ?_
  exact (degreeOnNumericalQuotient_mk _ _ _).trans hδ'

end HodgeAtoms.BlowupCoefficientRings
