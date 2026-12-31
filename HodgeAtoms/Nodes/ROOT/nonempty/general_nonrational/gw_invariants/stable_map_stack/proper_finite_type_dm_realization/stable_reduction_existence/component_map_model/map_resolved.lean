module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.component_map_model.markings_separated

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Resolving the map of a component by point blowups gives a regular model with SNC special
fibre; this is the unmarked map-resolution step used in the marked statement. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.component_map_model.map_resolved"]
theorem componentMap_resolvedWithoutMarks {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {S Y : Scheme.{u}} (sY : Y ⟶ S) [IsProper sY] (sR : Spec (.of R) ⟶ S)
    (φ : projectiveLine K ⟶ Y)
    (hφ : φ ≫ sY = (projectiveLine K ↘ Spec (.of K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) :
    ∃ (M : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K)))
      (_ : M.IsProper),
      Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι R M.toBase)) ∧
      (∃ g : M.total ⟶ Y, g ≫ sY = M.toBase ≫ sR ∧ M.genericι ≫ g = φ) := by
  obtain ⟨M0, hM0, hreg⟩ : ∃ M0 : TauCeti.Model R K (projectiveLine K)
      (projectiveLine K ↘ Spec (.of K)), M0.IsProper ∧
      ∀ x : M0.total, IsRegularLocalRing (M0.total.presheaf.stalk x) := by
    refine ⟨TauCeti.Model.projectiveLine R K, TauCeti.Model.isProper_projectiveLine R K, ?_⟩
    rw [TauCeti.Model.projectiveLine_total R K]
    intro x
    infer_instance
  haveI : IsProper M0.toBase := hM0
  let sYR := pullback.snd sY sR
  let φR : projectiveLine K ⟶ pullback sY sR :=
    pullback.lift φ ((projectiveLine K ↘ Spec (.of K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R K))) (by rw [Category.assoc]; exact hφ)
  let p1 := pullback.fst M0.toBase sYR
  let toRP : pullback M0.toBase sYR ⟶ Spec (.of R) := p1 ≫ M0.toBase
  haveI : IsProper toRP := inferInstance
  let γ : projectiveLine K ⟶ pullback M0.toBase sYR :=
    pullback.lift M0.genericι φR (by
      rw [M0.genericι_toBase]; exact (pullback.lift_snd _ _ _).symm)
  have hγ1 : γ ≫ p1 = M0.genericι := pullback.lift_fst _ _ _
  have hγ2 : γ ≫ pullback.snd M0.toBase sYR = φR := pullback.lift_snd _ _ _
  let i : projectiveLine K ⟶ (TauCeti.genericFiber R K toRP).left :=
    pullback.lift γ (projectiveLine K ↘ Spec (.of K)) (by
      change γ ≫ p1 ≫ M0.toBase = _
      rw [← Category.assoc, hγ1, M0.genericι_toBase])
  have hi1 : i ≫ TauCeti.genericFiberι R K toRP = γ := pullback.lift_fst _ _ _
  have hi2 : i ≫ (TauCeti.genericFiber R K toRP).hom = (projectiveLine K ↘ Spec (.of K)) :=
    pullback.lift_snd _ _ _
  haveI : IsClosedImmersion i := by
    let r := TauCeti.genericFiberMapOfHom R K p1 (rfl : p1 ≫ M0.toBase = toRP)
    have hr : r ≫ TauCeti.genericFiberι R K M0.toBase = TauCeti.genericFiberι R K toRP ≫ p1 :=
      TauCeti.genericFiberMapOfHom_genericFiberι R K p1 _
    haveI := TauCeti.isOpenImmersion_genericFiberι R K M0.toBase
    haveI := TauCeti.isOpenImmersion_genericFiberι R K toRP
    haveI := M0.isOpenImmersion_genericι
    haveI : IsSeparated r := by
      haveI : IsSeparated (r ≫ TauCeti.genericFiberι R K M0.toBase) := by
        rw [hr]; infer_instance
      exact IsSeparated.of_comp r (TauCeti.genericFiberι R K M0.toBase)
    have hid : i ≫ r ≫ M0.genericFiberIso.hom.left = 𝟙 _ := by
      rw [← cancel_mono M0.genericι]
      simp only [Category.assoc, TauCeti.Model.genericFiberIso_hom_left_genericι, hr,
        Category.id_comp]
      rw [← Category.assoc, hi1, hγ1]
    haveI : IsClosedImmersion (i ≫ r ≫ M0.genericFiberIso.hom.left) := by
      rw [hid]; infer_instance
    exact IsClosedImmersion.of_comp i (r ≫ M0.genericFiberIso.hom.left)
  let P := TauCeti.Model.closure i hi2
  let c := TauCeti.Model.closureι i hi2
  have hcbase : c ≫ toRP = P.toBase := TauCeti.Model.closureι_toBase i hi2
  have hcgen : P.genericι ≫ c = γ := (TauCeti.Model.genericι_closureι i hi2).trans hi1
  have hP : P.IsProper := by
    show IsProper P.toBase
    rw [← hcbase]
    infer_instance
  have hfb : (c ≫ p1) ≫ M0.toBase = P.toBase := by rw [Category.assoc]; exact hcbase
  let f : P ⟶ M0 := ⟨c ≫ p1, hfb,
    TauCeti.Model.genericFiberMapOfHom_genericFiberIso_hom_left (c ≫ p1) hfb
      (by rw [← Category.assoc, hcgen, hγ1])⟩
  haveI : Scheme.IsCurveOver (X := projectiveLine K) K :=
    Scheme.IsCurveOver.of_smooth K (projectiveLine K)
  obtain ⟨N, hN, hsnc, ⟨h⟩⟩ := exists_sncModel_dominating M0 hM0 hreg P hP f
  refine ⟨N, hN, hsnc, h.hom ≫ c ≫ pullback.snd M0.toBase sYR ≫ pullback.fst sY sR, ?_, ?_⟩
  · have e1 : pullback.snd M0.toBase sYR ≫ pullback.fst sY sR ≫ sY = toRP ≫ sR := by
      rw [pullback.condition, ← Category.assoc, ← pullback.condition]
    simp only [Category.assoc]
    rw [e1, ← Category.assoc c, hcbase, ← Category.assoc, h.overBase]
  · rw [← Category.assoc, TauCeti.Model.genericι_hom, ← Category.assoc, hcgen, ← Category.assoc,
      hγ2]
    exact pullback.lift_fst _ _ _

end HodgeAtoms.Stack
