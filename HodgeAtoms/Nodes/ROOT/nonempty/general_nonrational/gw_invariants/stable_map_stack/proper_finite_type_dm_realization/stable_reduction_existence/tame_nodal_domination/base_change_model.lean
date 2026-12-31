module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model.base_change_transport

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- Step M of the tame nodal domination plan: for a proper model `M` over a discrete valuation
ring `R` and a finite DVR extension `E : R -> R'` with local ring `R'` and fraction field `K'`,
there is a proper model `M'` of `C ×_K K'` over `R'` with a projection `q : M'.total -> M.total`
which is cartesian over `R' -> R` and restricts on the generic fibre to the projection
`C ×_K K' -> C`. This strengthens `exists_model_baseChange` by adding properness of `M'`. -/
theorem exists_model_baseChange_proper {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
    (M : TauCeti.Model R K C toK) [M.IsProper] (E : TauCeti.FiniteDVRExtension R K) :
    ∃ (M' : TauCeti.Model E.localRing E.extensionField
        (pullback toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))))
        (pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))))
      (q : M'.total ⟶ M.total), M'.IsProper ∧
      IsPullback q M'.toBase M.toBase (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) ∧
      M'.genericι ≫ q = pullback.fst toK _ ≫ M.genericι := by
  classical
  let r : Spec (.of E.localRing) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
  let k : Spec (.of E.extensionField) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
  let s' : Spec (.of E.extensionField) ⟶ Spec (.of E.localRing) :=
    Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
  have hbase : k ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) = s' ≫ r := by
    calc k ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))
        = Spec.map (CommRingCat.ofHom (algebraMap R K) ≫
            CommRingCat.ofHom (algebraMap K E.extensionField)) := by
          rw [← Spec.map_comp]
      _ = Spec.map (CommRingCat.ofHom (algebraMap R E.extensionField)) := by
          rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R K E.extensionField]
      _ = Spec.map (CommRingCat.ofHom (algebraMap R E.localRing) ≫
            CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) := by
          rw [← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq R E.localRing E.extensionField]
      _ = s' ≫ r := by
          rw [Spec.map_comp]
  have hc : IsPullback (pullback.fst toK k) (pullback.snd toK k) toK k :=
    IsPullback.of_hasPullback toK k
  obtain ⟨M', q, hq, hgen⟩ := exists_model_baseChange
    (R := R) (K := K) (R' := E.localRing) (K' := E.extensionField)
    (C := C) (C' := pullback toK k) (toK := toK) (toK' := pullback.snd toK k)
    (M := M) (kR := r) (kK := k) (w := hbase)
    (c := pullback.fst toK k) (hc := hc)
  have hMproper : M'.IsProper :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsProper) hq
      (inferInstance : M.IsProper)
  exact ⟨M', q, hMproper, hq, hgen⟩

end HodgeAtoms.Stack
