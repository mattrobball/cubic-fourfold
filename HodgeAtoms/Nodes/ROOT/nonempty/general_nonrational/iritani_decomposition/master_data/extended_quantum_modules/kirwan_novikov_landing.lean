module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.pushforward_exceptional_pair_determines_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_components_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.cone_embedding_novikov_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.cone_embedding_bulk_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.cone_energy_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.exceptional_cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy
public import Hironaka.Scheme.BlowUpSequence.SmoothCenter
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import TauCeti.RingTheory.NovikovSeries.Topology
public import Mathlib.RingTheory.MvPolynomial
import Oka.AlgebraicGeometry.Modules.Tilde

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The Kirwan embeddings for the two fixed components, with their exceptional-divisor
formulas and tangent grading. The induced maps push Novikov coefficients forward along
the embeddings. On the joint curve and bulk completions they preserve each homogeneous
summand, factor through finite filtration levels there, and act identically on the
polynomial variable `z` and the matching bulk coordinates. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing"]
theorem kirwanNovikovLanding
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I) :
    let XP1 : Over S := X ⊗ Pline
    let hpr1 : IsProper (fst X Pline).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline)]
      infer_instance
    let hphiHat : IsProper C[X,I].blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let W : Over S := Over.mk (C[X,I].blowUpπ ≫ XP1.hom)
    let hW : IsProper W.hom := inferInstanceAs (IsProper (C[X,I].blowUpπ ≫ XP1.hom))
    let hphi : IsProper I.blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian X.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let Xt : Over S := Over.mk (I.blowUpπ ≫ X.hom)
    let hXt : IsProper Xt.hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.hom))
    let hdim : ∃ n, SmoothOfRelativeDimension n X.hom :=
      Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace X.hom
    let n := hdim.choose
    let hXdim : SmoothOfRelativeDimension n X.hom := hdim.choose_spec
    let hXtdim : SmoothOfRelativeDimension n Xt.hom :=
      smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.hom n I
    let infW : X ⟶ W :=
      Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) (by
        change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
          C[X,I].blowUpπ ≫ XP1.hom = X.hom
        rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
          ← masterBlowup_hom]
        exact Over.w g.infinityComponent)
    let spW : Xt ⟶ W :=
      Over.homMk (g.special.left ≫ eqToHom (masterBlowup_left X I)) (by
        change (g.special.left ≫ eqToHom (masterBlowup_left X I)) ≫
          C[X,I].blowUpπ ≫ XP1.hom = Xt.hom
        rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
          ← masterBlowup_hom]
        exact Over.w g.special)
    let hiX : IsProper infW.left := by
      let : IsProper (infW.left ≫ W.hom) := by
        rw [show infW.left ≫ W.hom = X.hom from Over.w infW]
        infer_instance
      exact IsProper.of_comp infW.left W.hom
    let hiXt : IsProper spW.left := by
      let : IsProper (spW.left ≫ W.hom) := by
        rw [show spW.left ≫ W.hom = Xt.hom from Over.w spW]
        infer_instance
      exact IsProper.of_comp spW.left W.hom
    let phiPush := properNumericalCurvePushforward I.blowUpπ
      (rfl : I.blowUpπ ≫ X.hom = Xt.hom)
    let iXPush := properNumericalCurvePushforward infW.left (Over.w infW)
    let iXtPush := properNumericalCurvePushforward spW.left (Over.w spW)
    let excDegree := degreeOnNumericalQuotient Xt.hom g.ordinaryCartier.toInvertibleSheaf.dual
    let lat := equivariantCurveLattice ℂ X I r hr hcodim (standardProjectiveLineScalingAction S) g
    let coord := lat.1.2.1
    let CX := lat.2.1.2.1
    let CXt := lat.2.1.2.2
    let MX := effectiveNumericalCurveClasses X.hom
    let MXt := effectiveNumericalCurveClasses Xt.hom
    let degree := lat.1.2.2.2
    -- The functionals on the numerical lattice carry the topology of pointwise convergence.
    let inInteriorDual := fun (CY : AddSubmonoid _) (ℓ : _ →+ ℝ) =>
      ℓ ∈ @interior (_ →+ ℝ)
        (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
        {f | ∀ c : CY, 0 ≤ f c.val}
    let zGrading : ℤ → Submodule ℂ (Polynomial ℂ) :=
      AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)
    let bulk := fun (M : Type) [AddCommMonoid M] (deg : M →+ ℤ) (wt : M →+ ℝ)
        (hwt : ∀ a, 0 ≤ wt a) (d : {a : ℕ // 0 < a} → ℕ) =>
      BlowupCoefficientRings.coneBulkGradedCompletion ℂ (Polynomial ℂ) zGrading
        (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
        (SetLike.one_mem_graded zGrading) (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
        M deg wt hwt d
    -- The homogeneous maps determine the algebra homomorphism on the direct sums.
    let continuousExtension := fun {R : Type} [CommRing R] {P Q : Type} [Ring P] [Ring Q]
        [Algebra R P] [Algebra R Q]
        {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
        {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)}
        {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
        {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
        {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
        {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
        {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
        {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
        (polyMap : P →ₐ[R] Q)
        (srcQ : QuotientComponentProductData GP KP JP algP mulP)
        (tgtQ : QuotientComponentProductData GQ KQ JQ algQ mulQ) =>
      ∃ G : ∀ w : ℤ, (srcQ.quotientTower w).lim →ₗ[R] (tgtQ.quotientTower w).lim,
        (∀ a : R, G 0 (srcQ.scalarSequence a) = tgtQ.scalarSequence a) ∧
        (∀ (u v : ℤ) x y,
          G (u + v) (srcQ.coordinatewiseProduct u v x y) =
            tgtQ.coordinatewiseProduct u v (G u x) (G v y)) ∧
        (∀ (w : ℤ) (N : ℕ), ∃ K : ℕ,
          (srcQ.quotientTower w).limFiltration K ≤
            ((tgtQ.quotientTower w).limFiltration N).comap (G w)) ∧
        (∀ (w : ℤ) (p : GP w), ∃ q : GQ w,
          q.val = polyMap p.val ∧
          G w (TauCeti.ModuleTower.toLimQuotients (KP w) (srcQ.kernel_antitone w) p) =
            TauCeti.ModuleTower.toLimQuotients (KQ w) (tgtQ.kernel_antitone w) q)
    let extendsBulk := fun {R : Type} [CommRing R] (GS : ℤ → Submodule R (Polynomial R))
        {M C : Type} [AddCommMonoid M] [AddCommMonoid C]
        {degY : M →+ ℤ} {degC : C →+ ℤ} {energy : M →+ ℝ} {wt : C →+ ℝ}
        (d : {a : ℕ // 0 < a} → ℕ) (κ : M →+ C)
        (srcData : BlowupCoefficientRings.ConeBulkCompletionData
          R (Polynomial R) GS M degY energy d)
        (tgtData : BlowupCoefficientRings.ConeBulkCompletionData
          R (Polynomial R) GS C degC wt d) =>
      let srcQ := srcData.quotData
      let tgtQ := tgtData.quotData
      let E := {a : {n : ℕ // 0 < n} // Even (d a)}
      let O := {a : {n : ℕ // 0 < n} // Odd (d a)}
      let B := MvPolynomial E R ⊗[R] ExteriorAlgebra R (O →₀ R)
      let polyMap :=
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.map (AlgHom.id R (Polynomial R))
            (AddMonoidAlgebra.mapDomainAlgHom R R κ)) (AlgHom.id R B)
      continuousExtension polyMap srcQ tgtQ
    let lands := fun (Y : Over S) [IsProper Y.hom] (n : ℕ)
        [SmoothOfRelativeDimension n Y.hom] (CY : AddSubmonoid _)
        (κ : effectiveNumericalCurveClasses Y.hom →+ CY)
        (ℓ : _ →+ ℝ) =>
      let wt := ℓ.comp CY.subtype
      let degY := actualNovikovGrading Y n
      let degC := degree.comp CY.subtype
      (∀ B : ℝ, {a | wt (κ a) ≤ B}.Finite) ∧
      ∀ (A : InvertibleSheaf Y.left) (hA : IsAmple Y.left A),
        let source := novikovRing ℂ Y n A hA
        let target := ESeries.finiteDegreeSubalgebra (R := ℂ) degC wt
        ∃ F : source →ₐ[ℂ] target,
          Continuous F ∧
          (∀ (f : source) a, (F f).val.coeff (κ a) = f.val.coeff a) ∧
          (∀ (f : source) c, c ∉ Set.range κ → (F f).val.coeff c = 0) ∧
          (∀ (w : ℤ) (f : source), (∀ a, f.val.coeff a ≠ 0 → degY a = w) →
            ∀ c, (F f).val.coeff c ≠ 0 → degC c = w) ∧
          let energy := energyOnEffectiveNumericalClasses Y.hom A
          ∃ he : ∀ a, 0 ≤ energy a,
            ∀ (hwt : ∀ c, 0 ≤ wt c) (d : {a : ℕ // 0 < a} → ℕ),
              let srcData := bulk _ degY energy he d
              let tgtData := bulk _ degC wt hwt d
              @extendsBulk ℂ _ zGrading _ _ _ _ degY degC energy wt d κ srcData tgtData
    ∃ (κX : MX →+ CX) (κXt : MXt →+ CXt),
      Function.Injective κX ∧ Function.Injective κXt ∧
      (∀ d : MX, (κX d).val = (d.val, 0)) ∧
      (∀ d : MXt, (κXt d).val = (phiPush d.val, ![0, -excDegree d.val, excDegree d.val])) ∧
      (∀ d : MXt, 0 ≤ excDegree d.val →
        (κXt d).val = coord (iXtPush d.val) + (0, ![0, 0, excDegree d.val])) ∧
      (∀ d : MXt, excDegree d.val < 0 →
        (κXt d).val = coord (iXPush (phiPush d.val)) +
          (0, ![0, -excDegree d.val, excDegree d.val])) ∧
      (∀ d : MX, degree (κX d).val = actualNovikovGrading X n d) ∧
      (∀ d : MXt, degree (κXt d).val = actualNovikovGrading Xt n d) ∧
      (∀ ℓ, inInteriorDual CX ℓ → lands X n CX κX ℓ) ∧
      (∀ ℓ, inInteriorDual CXt ℓ → lands Xt n CXt κXt ℓ) ∧
      (∀ (ω : AmpleRealDivisorClass W.left)
          (ℓX : _ →+ ℝ) (hℓX : ∀ x ∈ CX, x ≠ 0 → 0 < ℓX x)
          (ℓXt : _ →+ ℝ) (hℓXt : ∀ x ∈ CXt, x ≠ 0 → 0 < ℓXt x)
          (d : {a : ℕ // 0 < a} → ℕ)
          (hX : ∀ x : CX, 0 ≤ ℓX x.val) (hXt : ∀ x : CXt, 0 ≤ ℓXt x.val),
        let rings := BlowupCoefficientRings.blowupCoefficientRings ℂ X I r hr hcodim
          (standardProjectiveLineScalingAction S) g ω ℓX hℓX ℓXt hℓXt d
        (bulk CX (degree.comp CX.subtype) (ℓX.comp CX.subtype) hX d).algebra = rings.2.1 ∧
        (bulk CXt (degree.comp CXt.subtype) (ℓXt.comp CXt.subtype) hXt d).algebra =
          rings.2.2.1) := by
  intro XP1 hpr1 hXP1 hphiHat W hW hphi Xt hXt hdim n hXdim hXtdim infW spW hiX hiXt phiPush iXPush iXtPush
    excDegree lat coord CX CXt MX MXt degree inInteriorDual zGrading bulk continuousExtension
    extendsBulk lands
  obtain ⟨hcX, hcXt⟩ : (∀ x, coord (iXPush x) = (x, 0)) ∧
      ∀ x, coord (iXtPush x) = (phiPush x, ![0, -excDegree x, 0]) :=
    kirwanFixedComponentCoordinates X I r hr hcodim (standardProjectiveLineScalingAction S) g
  have hQW : ∀ δ ∈ effectiveNumericalCurveClasses W.hom, coord δ ∈ lat.2.1.1 :=
    fun δ hδ => ⟨δ, hδ, rfl⟩
  have hQX : lat.2.1.1 ≤ CX := le_sup_left.trans le_sup_left
  have hMemX : ∀ d : MX, ((d.val, 0) : _ × (Fin 3 → ℤ)) ∈ CX := by
    intro d
    rw [← hcX d.val]
    exact hQX (hQW _ (SourceMapInjective.properPushforward_mem_effective _ _ d.property))
  obtain ⟨jXt, hj, hjinj, hj0, hj1, hjmem⟩ := exceptionalConeCoordinates lat.2.1.1 phiPush excDegree
  have hMemXt : ∀ d : MXt, jXt d.val ∈ CXt := fun d => hjmem d.val
    ⟨fun _ => by
      rw [← hcXt]
      exact hQW _ (SourceMapInjective.properPushforward_mem_effective _ _ d.property),
     fun _ => by
      rw [← hcX]
      exact hQW _ (SourceMapInjective.properPushforward_mem_effective _ _
        (SourceMapInjective.properPushforward_mem_effective _ _ d.property))⟩
  let κX : MX →+ CX :=
    { toFun := fun d => ⟨(d.val, 0), hMemX d⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun a b => Subtype.ext (Prod.ext rfl (add_zero _).symm) }
  let κXt : MXt →+ CXt :=
    { toFun := fun d => ⟨jXt d.val, hMemXt d⟩
      map_zero' := Subtype.ext (map_zero jXt)
      map_add' := fun a b => Subtype.ext (map_add jXt _ _) }
  -- Prove the bulk step for abstract monoids, where the terms stay small.
  have hExt : ∀ {M C : Type} [AddCommMonoid M] [AddCommMonoid C]
      {degM : M →+ ℤ} {degC' : C →+ ℤ} {e : M →+ ℝ} {w : C →+ ℝ}
      (d : {a : ℕ // 0 < a} → ℕ)
      (src : BlowupCoefficientRings.ConeBulkCompletionData ℂ (Polynomial ℂ) zGrading M degM e d)
      (tgt : BlowupCoefficientRings.ConeBulkCompletionData ℂ (Polynomial ℂ) zGrading C degC' w d)
      (κ' : M →+ C),
      (∀ a, degC' (κ' a) = degM a) → ∀ t : ℝ, 0 < t → (∀ a, t * e a ≤ w (κ' a)) →
        @extendsBulk ℂ _ zGrading M C _ _ degM degC' e w d κ' src tgt := by
    intro M C _ _ degM degC' e w d src tgt κ' hdeg' t ht hb
    exact coneEmbeddingBulkExtension (R := ℂ) zGrading degM degC' κ' hdeg' e w t ht hb d src tgt
  -- Match the landing lemma for abstract `Y`, `C`, `κ`, `ℓ`, where the terms stay small.
  have landsOf : ∀ (Y : Over S) [IsProper Y.hom] (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
      (CY : AddSubmonoid ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.left ⧸
        (⨅ L : InvertibleSheaf X.left, (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ))) (κ : effectiveNumericalCurveClasses Y.hom →+ CY)
      (ℓ : ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.left ⧸
        (⨅ L : InvertibleSheaf X.left, (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
      (j : (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup Y.left ⧸
        (⨅ L : InvertibleSheaf Y.left, (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.hom L).ker)) →+ ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.left ⧸
        (⨅ L : InvertibleSheaf X.left, (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ))),
      Function.Injective j → (∀ a, (κ a).val = j a.val) →
      (∀ a, degree (κ a).val = actualNovikovGrading Y m a) →
      (∃ A : InvertibleSheaf Y.left, IsAmple Y.left A) →
      inInteriorDual CY ℓ → lands Y m CY κ ℓ := by
    intro Y _ m _ CY κ ℓ j hj hκj hdeg hamp hℓ
    obtain ⟨hκ, hfin, hbound⟩ := coneEnergyBound Y CY κ ℓ j hj hκj hamp hℓ
    refine ⟨hfin, fun A hA => ?_⟩
    · intro source target
      obtain ⟨hn, t, ht, hb⟩ := hbound A hA
      obtain ⟨F, hc, h1, h2, h3⟩ := coneEmbeddingNovikovMap (R := ℂ)
        (actualNovikovGrading Y m) (degree.comp CY.subtype) κ hκ hdeg
        (energyOnEffectiveNumericalClasses Y.hom A) (ℓ.comp CY.subtype) t ht hb
      refine ⟨F, hc, h1, h2, h3, ?_⟩
      intro energy
      refine ⟨hn, fun hwt d => ?_⟩
      intro srcData tgtData
      clear_value srcData tgtData
      exact hExt d srcData tgtData κ hdeg t ht hb
  obtain ⟨hampX, hampXt⟩ := kirwanFixedComponentsAmple X I r hr hcodim
  have hpair : Function.Injective (fun x => (phiPush x, excDegree x)) := by
    let Y : SmoothProjectiveComplexVariety := ⟨X.left, X.hom⟩
    have hclosed_dim : ∀ z : I.subscheme, IsClosed ({z} : Set I.subscheme) →
        ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧ m + r = n := by
      intro z hz
      obtain ⟨m, hm, hmr⟩ := hcodim z
      have hzX : IsClosed ({I.subschemeι z} : Set X.left) := by
        have := I.subschemeι.isClosedEmbedding.isClosedMap {z} hz
        simpa using this
      have hcoX : Order.coheight (I.subschemeι z) = (n : ℕ∞) :=
        coheight_eq_of_isClosed_of_smoothOfRelativeDimension (f := X.hom) hzX
      have hEq : ((m + r : ℕ) : ℕ∞) = (n : ℕ∞) := hmr.trans hcoX
      exact ⟨m, hm, Nat.cast_injective hEq⟩
    have hrn : r ≤ n := by
      have : JacobsonSpace I.subscheme :=
        LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
      obtain ⟨z, _, hz⟩ :=
        (jacobsonSpace_iff_locallyClosed.mp ‹JacobsonSpace I.subscheme›)
          Set.univ Set.univ_nonempty isClosed_univ.isLocallyClosed
      obtain ⟨m, _, hmr⟩ := hclosed_dim z hz
      omega
    have hZdim : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.hom) := by
      rw [smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
      refine ⟨inferInstance, fun z hz => ?_⟩
      obtain ⟨m, hm, hmr⟩ := hclosed_dim z hz
      have hmn : m = n - r := by omega
      rw [ringKrullDim_stalk_eq_coheight, ← hm, hmn]
      rfl
    have hZ : SmoothConnectedClosedSubvariety Y.structureMap I.subschemeι
        (I.subschemeι ≫ Y.structureMap) :=
      ⟨inferInstance, inferInstance, ⟨⟩, inferInstance, inferInstance,
       ⟨⟩, inferInstance, rfl, inferInstance, inferInstance⟩
    have hbase := pushforwardExceptionalPairDeterminesClass Y n r I hZ hr hrn
    let D := I.exceptionalDivisor
    let L₁ : InvertibleSheaf Xt.left := g.ordinaryCartier.toInvertibleSheaf.dual
    let L₂ : InvertibleSheaf Xt.left :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        D ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mpr
          (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))
    have hdeg : excDegree = degreeOnNumericalQuotient Xt.hom L₂ := by
      let homIdeal : D.sheaf ⟶ D.toModules :=
        { val :=
            { app := fun U => ModuleCat.ofHom
                { toFun := fun s =>
                    ⟨Scheme.Modules.Hom.app D.sheafι U.unop s,
                      fun V hV => D.map_mem_ideal (D.sheafι_app_mem U.unop s) V (homOfLE hV)⟩
                  map_add' := fun x y => Subtype.ext (map_add (D.sheafι.val.app U).hom x y)
                  map_smul' := fun c x => Subtype.ext (map_smul (D.sheafι.val.app U).hom c x) }
              naturality := fun f => ConcreteCategory.hom_ext _ _ fun s =>
                Subtype.ext (D.sheafι_app_map f.unop s) } }
      let invIdeal : D.toModules ⟶ D.sheaf :=
        D.sheafLift ⟨D.toSubmodule.ι⟩
          (fun _ s => D.mem_sections_of_forall_affineOpens (fun V i => s.2 V i.le))
      let eIdeal : D.sheaf ≅ D.toModules :=
        { hom := homIdeal
          inv := invIdeal
          hom_inv_id := by
            refine (cancel_mono D.sheafι).mp ?_
            calc (homIdeal ≫ invIdeal) ≫ D.sheafι
                = homIdeal ≫ (invIdeal ≫ D.sheafι) := Category.assoc homIdeal invIdeal D.sheafι
              _ = homIdeal ≫ ⟨D.toSubmodule.ι⟩ :=
                  congrArg (homIdeal ≫ ·)
                    (D.sheafLift_ι (φ := (⟨D.toSubmodule.ι⟩ : D.toModules ⟶ _))
                      (fun _ t => D.mem_sections_of_forall_affineOpens (fun V i => t.2 V i.le)))
              _ = D.sheafι :=
                  Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s => rfl
              _ = 𝟙 D.sheaf ≫ D.sheafι := (Category.id_comp D.sheafι).symm
          inv_hom_id := by
            refine Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s =>
              Subtype.ext ?_
            have h := congrArg (fun φ => Scheme.Modules.Hom.app φ U s)
              (D.sheafLift_ι (φ := (⟨D.toSubmodule.ι⟩ : D.toModules ⟶ _))
                (fun _ t => D.mem_sections_of_forall_affineOpens (fun V i => t.2 V i.le)))
            exact h }
      let eObj : L₁.obj ≅ L₂.obj :=
        eqToIso (by
          rw [InvertibleSheaf.dual_obj,
            Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
          rfl) ≪≫
          SheafOfModules.dualIso (R := Xt.left.sheaf) eIdeal
      let eIso : L₁ ≅ L₂ := ObjectProperty.isoMk _ eObj
      have hpairEq :
          Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Xt.hom L₁ =
          Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Xt.hom L₂ := by
        rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq, HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq]
        dsimp only
        congr 1
        congr 1
        funext x
        exact @InvertibleSheaf.eulerDegree_congr ℂ _ _
          (Classical.choose (Classical.choose_spec
            (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative Xt.hom x.1 x.2)))
          _ _
          ((SheafOfModules.isInvertible _).ι.mapIso ((InvertibleSheaf.pullback _).mapIso eIso))
      ext x
      exact congrArg (fun f => f x) hpairEq
    rw [hdeg]
    exact hbase
  have hgrade := kirwanTangentGrading X I r hr hcodim g n
  have hjXt : Function.Injective jXt := hjinj hpair
  have hgradeXt : ∀ d : MXt, degree (κXt d).val = actualNovikovGrading Xt n d := by
    intro d
    change degree (jXt d.val) = _
    rw [hj]
    exact hgrade.2 d
  refine ⟨κX, κXt, ?injX, ?injXt, fun _ => rfl, fun d => hj d.val,
    fun d _ => ?f0, fun d _ => ?f1, ?gradeX, hgradeXt, ?landX, ?landXt, ?rings⟩
  case f0 =>
    change jXt d.val = _
    rw [hcXt]
    exact hj0 d.val
  case f1 =>
    change jXt d.val = _
    rw [hcX]
    exact hj1 d.val
  case injX =>
    intro a b h
    exact Subtype.ext (congrArg (fun c : CX => c.val.1) h)
  case injXt =>
    intro a b h
    exact Subtype.ext (hjXt (congrArg (fun c : CXt => c.val) h))
  case gradeX => exact hgrade.1
  case landX =>
    intro ℓ hℓ
    exact landsOf X n CX κX ℓ (AddMonoidHom.inl _ _)
      (fun a b h => congrArg Prod.fst h) (fun _ => rfl) hgrade.1 hampX hℓ
  case landXt =>
    intro ℓ hℓ
    exact landsOf Xt n CXt κXt ℓ jXt hjXt (fun _ => rfl) hgradeXt hampXt hℓ
  case rings =>
    intro ω ℓX hℓX ℓXt hℓXt d hX hXt
    exact ⟨rfl, rfl⟩

end HodgeAtoms
