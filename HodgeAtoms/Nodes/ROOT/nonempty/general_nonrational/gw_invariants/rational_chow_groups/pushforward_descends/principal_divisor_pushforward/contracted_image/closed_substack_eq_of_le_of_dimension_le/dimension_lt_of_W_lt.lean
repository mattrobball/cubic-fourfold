module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A strictly smaller integral closed substack of a finite-dimensional integral closed substack
has strictly smaller dimension when its pulled-back support on an étale atlas is a closed subset
whose points all have generalizations outside that subset. -/
theorem integralClosedSubstack_dimension_lt_of_W_lt {B : Scheme.{u}} {Y : StackOver B}
    {A C : IntegralClosedSubstack Y} (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) C.W.toStack)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (Z : Set U) (hZ : IsClosed Z)
    (hZA : topologicalKrullDim (↑Z : Type u) = A.dimension)
    (hgen : ∀ z : Z, ∃ y : U, y ∉ Z ∧ (z.1 ∈ closure ({y} : Set U)))
    (hfinite : C.dimension < ⊤) :
    A.dimension < C.dimension := by
  have hneBot : C.dimension ≠ ⊥ := by
    obtain ⟨U, p, hEt, hSurj⟩ := C.etaleAtlas_exists
    have hpt : Nonempty (StackPoints C.W.toStack) := by
      let _ := dmFiniteTypeProperStacks.pointsTopology C.W.toStack
      exact C.irreducible.toNonempty
    have hgeo : Nonempty (GeometricPoint C.W.toStack) := by
      by_contra hNo
      exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hNo).false hpt.some
    obtain ⟨⟨K, t⟩⟩ := hgeo
    obtain ⟨R, π, hπ⟩ := hSurj.2.2 (Spec (CommRingCat.of K)) t
    have hK : Nonempty (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum K))
    obtain ⟨v, -⟩ := hπ.surj hK.some
    let r := (R.equiv (Opposite.op π.U)).obj
      ⟨⟨π.a.app (Opposite.op π.U) (CategoryTheory.CategoryStruct.id π.U)⟩⟩
    let g : π.U ⟶ U := r.fst.down.as
    have hU : Nonempty U := ⟨g v⟩
    rw [← C.dimension_eq_atlas U p hEt hSurj]
    intro h
    obtain ⟨x⟩ := hU
    exact (Order.krullDim_eq_bot_iff.mp h).false
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hdimAtlas : topologicalKrullDim U = C.dimension :=
    C.dimension_eq_atlas U p hEt hSurj
  rw [← hZA, ← hdimAtlas]
  have hfiniteU : topologicalKrullDim U < ⊤ := by rw [hdimAtlas]; exact hfinite
  have hfiniteZ : topologicalKrullDim (↑Z : Type u) ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (topologicalKrullDim_subspace_le U Z) hfiniteU
  have hsob : QuasiSober U := by infer_instance
  have hdimSupport_lt : topologicalKrullDim (↑Z : Type u) < topologicalKrullDim U := by
    have hle := topologicalKrullDim_subspace_le U Z
    have hneBotU : topologicalKrullDim U ≠ ⊥ := fun h =>
      hneBot (hdimAtlas.symm.trans h)
    by_contra hnot
    have heq : topologicalKrullDim (↑Z : Type u) = topologicalKrullDim U :=
      le_antisymm hle (le_of_not_gt hnot)
    cases hdimU : topologicalKrullDim U with
    | bot => exact False.elim (hneBotU hdimU)
    | coe d =>
      cases d with
      | top =>
        have : False := by simp [hdimU] at hfiniteU
        exact this.elim
      | coe n =>
        have hnZ : topologicalKrullDim (↑Z : Type u) = n := by
          simpa using heq.trans hdimU
        have hseries :
            ∃ s : LTSeries (TopologicalSpace.IrreducibleCloseds (↑Z : Type u)), s.length = n := by
          apply (Order.le_krullDim_iff).mp
          change (n : WithBot ℕ∞) ≤ topologicalKrullDim (↑Z : Type u)
          rw [hnZ]
        obtain ⟨s, hslen⟩ := hseries
        let φ := TopologicalSpace.IrreducibleCloseds.map
          (Subtype.val : (↑Z : Type u) → U) continuous_subtypeVal
        have hφ : StrictMono φ :=
          TopologicalSpace.IrreducibleCloseds.map_strictMono_of_isInducing
            Topology.IsInducing.subtypeVal
        let T := φ s.last
        let pU : LTSeries (TopologicalSpace.IrreducibleCloseds U) := s.map φ hφ
        have hlast : pU.last = T := by simp [pU, T]
        have hTsub : (T : Set U) ⊆ Z := by
          change closure (Subtype.val '' (s.last : Set (↑Z : Type u))) ⊆ Z
          refine closure_minimal ?_ hZ
          rintro x ⟨z, hz, rfl⟩
          exact z.2
        haveI : QuasiSober U := hsob
        let x : U := T.isIrreducible.genericPoint
        have hxT : closure ({x} : Set U) = (T : Set U) := by
          have hxT' : IsGenericPoint x (closure (T : Set U)) := by
            simpa [x] using T.isIrreducible.isGenericPoint_genericPoint_closure
          rw [hxT'.def, T.isClosed.closure_eq]
        have hx : x ∈ (T : Set U) := by
          rw [← hxT]
          exact subset_closure (by simp : x ∈ ({x} : Set U))
        obtain ⟨y, hyZ, hygen⟩ := hgen ⟨x, hTsub hx⟩
        have hTle : (T : Set U) ⊆ closure ({y} : Set U) := by
          rw [← hxT]
          exact closure_minimal (Set.singleton_subset_iff.mpr hygen) isClosed_closure
        let V : TopologicalSpace.IrreducibleCloseds U :=
          ⟨closure ({y} : Set U), isIrreducible_singleton.closure, isClosed_closure⟩
        have hTV : T < V := by
          refine lt_of_le_of_ne ?_ ?_
          · exact hTle
          · intro hEq
            have hsets : (T : Set U) = closure ({y} : Set U) :=
              congrArg (fun W : TopologicalSpace.IrreducibleCloseds U => (W : Set U)) hEq
            have hyT : y ∈ (T : Set U) := by
              rw [hsets]
              exact subset_closure (by simp : y ∈ ({y} : Set U))
            exact hyZ (hTsub hyT)
        let q := pU.snoc V (by simpa [hlast, T] using hTV)
        have hqLen : q.length = n + 1 := by simp [q, pU, hslen]
        have hqDim : (q.length : WithBot ℕ∞) ≤ topologicalKrullDim U := by
          change (q.length : WithBot ℕ∞) ≤
            Order.krullDim (TopologicalSpace.IrreducibleCloseds U)
          exact Order.LTSeries.length_le_krullDim q
        have hsucc : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim U := by
          simpa [hqLen] using hqDim
        have hcontra : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
          simpa [hdimU] using hsucc
        exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self n)) hcontra
  exact hdimSupport_lt

end HodgeAtoms.Stack
