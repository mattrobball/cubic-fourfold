module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.infinity_degree_nonneg
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_meeting_infinity

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The pushforward of a curve class of the master blowup can be computed on the blowup along its
centre. -/
private theorem pushforward_masterBlowupCurveEquiv (X : Over S) (I : X.left.IdealSheafData)
    [hW : IsProper W[X,I].hom] [hBl : IsProper (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)]
    {U : Scheme.{0}} (u : U ⟶ S) [IsProper u]
    (f : W[X,I].left ⟶ U) [IsProper f] (hf : f ≫ u = W[X,I].hom)
    (f' : C[X,I].blowUp ⟶ U) [IsProper f'] (hf' : f' ≫ u = C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)
    (hff' : f = eqToHom (masterBlowup_left X I) ≫ f') (q : N₁[W[X,I]]) :
    properNumericalCurvePushforward (v := W[X,I].hom) (w := u) f hf q =
      properNumericalCurvePushforward (v := C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) (w := u) f' hf'
        (masterBlowupCurveEquiv X I q) := by
  have hEq : ∀ {A B : Scheme.{0}} (hL : A = B) (fA : A ⟶ S) (fB : B ⟶ S)
      (hA : IsProper fA) (hB : IsProper fB) (_ : fA = eqToHom hL ≫ fB),
      (⟨A, fA, ⟨hA⟩⟩ : Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f)) =
        ⟨B, fB, ⟨hB⟩⟩ := by
    rintro A _ rfl fA fB hA hB hH
    rw [eqToHom_refl, Category.id_comp] at hH
    subst hH
    rfl
  have h : (⟨W[X,I].left, W[X,I].hom, ⟨hW⟩⟩ : Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f)) =
      ⟨C[X,I].blowUp, C[X,I].blowUpπ ≫ (X ⊗ Pline).hom, ⟨hBl⟩⟩ :=
    hEq (masterBlowup_left X I) _ _ hW hBl
      (by rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])
  have haux : ∀ (Y : Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f))
      (hY : (⟨W[X,I].left, W[X,I].hom, ⟨hW⟩⟩ : Σ (C : Scheme.{0}) (f : C ⟶ S),
        PLift (IsProper f)) = Y)
      (k : Y.1 ⟶ U) (hk : IsProper k) (hku : k ≫ u = Y.2.1)
      (_ : f = eqToHom (congrArg Sigma.fst hY) ≫ k)
      (c : oneCycleGroup Y.1 ⧸ (⨅ L : InvertibleSheaf Y.1,
        (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker)),
      properNumericalCurvePushforward (v := W[X,I].hom) (w := u) f hf
          (Eq.ndrec (motive := fun (Y : Σ (A : Scheme.{0}) (f : A ⟶ S), PLift (IsProper f)) =>
            oneCycleGroup Y.1 ⧸ (⨅ L : InvertibleSheaf Y.1,
              (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker)) c hY.symm) =
        @properNumericalCurvePushforward ℂ _ Y.1 U Y.2.1 u Y.2.2.down _ k hk hku c := by
    rintro Y rfl k hk hku hfk c
    obtain rfl : f = k := hfk.trans (Category.id_comp k)
    rfl
  have h1 := haux _ h f' inferInstance hf' hff' (masterBlowupCurveEquiv X I q)
  exact (congrArg (properNumericalCurvePushforward (v := W[X,I].hom) (w := u) f hf)
    (masterBlowupCurveEquiv_ndrec_symm X I hBl q h).symm).trans h1

/-- Let `W → ℙ¹` be the projection of the master blowup. An effective curve class of `W` whose
coordinate is not of the form `x - y` plus the coordinate of an effective class is contracted by
this projection. -/
@[blueprint "master_curve_class_contracted_by_line"]
theorem masterCurveClass_pushforward_line_eq_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    [IsProper (Pline).hom] (p : (masterEquivariantTarget X I).scheme ⟶ (Pline).left) [IsProper p]
    (hp : p = (masterBlowupBlowdown X.over I ≫ snd X.over Pline).left)
    (hbase : p ≫ (Pline).hom = (masterEquivariantTarget X I).structureMap)
    (q : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
    (hq : ∀ q' : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap,
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' +
          ((⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
            (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))) :
    properNumericalCurvePushforward (v := (masterEquivariantTarget X I).structureMap)
      (w := (Pline).hom) p hbase q.val = 0 := by
  haveI hW : IsProper W[X.over,I].hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  haveI hpW : @IsProper W[X.over,I].left (Pline).left p := ‹IsProper p›
  haveI hBl : IsProper (C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ g
  let δ := masterBlowupCurveEquiv X.over I q.val
  have hmap := (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).2
  have hδ : lat.1.2.1 δ ∈ lat.2.1.1 :=
    hmap.ge (AddSubmonoid.mem_map.mpr ⟨δ, masterBlowupCurveEquiv_mem_effective X.over I q.property,
      rfl⟩)
  have hnonneg : 0 ≤ (lat.1.2.1 δ).2 0 := by
    have h := masterQW_infinityDegree_nonneg X I r hr hcodim g ω 0
    exact h _ hδ
  have hzero : (lat.1.2.1 δ).2 0 = 0 := by
    by_contra hne
    have hpos : 0 < (lat.1.2.1 δ).2 0 := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hsub := BlowupCoefficientRings.blowupCurveMeetingInfinity_sub_mem_qW X.over I r hr hcodim
      _ g _ hδ hpos
    obtain ⟨δ', hδ', he⟩ := AddSubmonoid.mem_map.mp (hmap.le hsub)
    refine hq ⟨(masterBlowupCurveEquiv X.over I).symm δ',
      masterBlowupCurveEquiv_symm_mem_effective X.over I hδ'⟩ (Subtype.ext ?_)
    have h1 := masterEffectiveOrdinaryCoordinate_val X I r hr hcodim g q
    have h2 := masterEffectiveOrdinaryCoordinate_val X I r hr hcodim g
      ⟨(masterBlowupCurveEquiv X.over I).symm δ',
        masterBlowupCurveEquiv_symm_mem_effective X.over I hδ'⟩
    refine h1.trans ?_
    change lat.1.2.1 δ = (masterEffectiveOrdinaryCoordinate X I r hr hcodim g _).val +
      ((0, ![1, 0, 0]) - (0, ![0, 1, 0]))
    rw [h2, AddEquiv.apply_symm_apply]
    refine (sub_eq_iff_eq_add.mp he.symm).trans (congrArg _ ?_)
    refine Prod.ext (sub_zero _).symm (funext fun i => ?_)
    fin_cases i <;> simp
  let f' : C[X.over,I].blowUp ⟶ (Pline).left := C[X.over,I].blowUpπ ≫ (snd X.over Pline).left
  have hf' : f' ≫ (Pline).hom = C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom :=
    (Category.assoc _ _ _).trans
      (congrArg (C[X.over,I].blowUpπ ≫ ·) (Over.w (snd X.over Pline)))
  haveI : IsProper f' := by
    haveI : IsProper (f' ≫ (Pline).hom) := by rw [hf']; exact hBl
    exact IsProper.of_comp f' (Pline).hom
  haveI : IsProper (C[X.over,I].blowUpπ ≫ (snd X.over Pline).left) := ‹IsProper f'›
  have hff' : p = eqToHom (masterBlowup_left X.over I) ≫ f' := by
    refine hp.trans ?_
    rw [Over.comp_left, masterBlowupBlowdown_left, Category.assoc]
  exact (pushforward_masterBlowupCurveEquiv X.over I (Pline).hom p hbase f' hf' hff' q.val).trans
    (BlowupCoefficientRings.blowupCurve_pushforward_line_eq_zero X.over I r hr hcodim _ g hf' δ
      hzero)

end HodgeAtoms
