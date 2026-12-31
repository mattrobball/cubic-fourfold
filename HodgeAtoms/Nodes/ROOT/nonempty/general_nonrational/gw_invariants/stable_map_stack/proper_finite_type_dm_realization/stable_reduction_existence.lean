module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.stabilize_from_prestable_model

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- A stable genus-zero marked map to a smooth connected projective complex variety over the
fraction field of a complex DVR extends to a stable map after a finite field extension and a
choice of dominating DVR. The two maps are isomorphic after restriction to the extended
fraction field. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence"]
theorem stableMap_stable_reduction (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℂ R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] :
    let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let sK := j ≫ sR
    let F := stableMapSlicePseudofunctor Y.structureMap n
    ∀ ξ : F.obj (.mk (op (Over.mk sK))),
      ∃ E : TauCeti.FiniteDVRExtension R K,
        let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
        let j' := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
        let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
        let sR' := r ≫ sR
        let sK' := k ≫ sK
        let a : Over.mk sK' ⟶ Over.mk sK := Over.homMk k rfl
        let b : Over.mk sK' ⟶ Over.mk sR' := Over.homMk j' (by
          dsimp [sK', sK, sR', k, j, j', r]
          simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq])
        ∃ ξ' : F.obj (.mk (op (Over.mk sR'))),
          Nonempty ((F.map b.op.toLoc).toFunctor.obj ξ' ≅
            (F.map a.op.toLoc).toFunctor.obj ξ) := by
  dsimp only
  intro ξ
  obtain ⟨E, ζ, hζ⟩ := stableMap_prestable_model Y n R K ξ
  obtain ⟨E', hE, ξ', hξ'⟩ :=
    stableMap_stabilize_from_prestable_model Y n R K ξ E ζ hζ
  exact ⟨E', ξ', hξ'⟩

end HodgeAtoms.Stack
