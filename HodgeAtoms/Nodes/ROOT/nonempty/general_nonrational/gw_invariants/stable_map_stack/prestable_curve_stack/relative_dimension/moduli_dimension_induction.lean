module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.moduli_dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.three_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step.universal_family
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.Topology.KrullDimension.Local
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For every `r ≥ 3`, any universal stable genus-zero `r`-marked curve over an
algebraically closed field has base locally of Krull dimension `r - 3` at every point.
The proof is by induction on `r`: the three-marked case is the terminal case, and the
step uses the universal curve total space and the flat local dimension formula. -/
theorem universalStableMarkedCurve_topologicalKrullDimAt
    {K : Type u} [Field K] [IsAlgClosed K]
    (r : ℕ) (hr : 3 ≤ r) :
    ∀ (M : Over (Spec (CommRingCat.of K)))
      (U : universalStableMarkedCurve M r),
      ∀ x : M.left, TauCeti.topologicalKrullDimAt M.left x =
        (((r - 3 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  -- Any two universal families of the same number of marks have isomorphic bases.
  have hIso : ∀ (n : ℕ) {M N : Over S},
      universalStableMarkedCurve M n → universalStableMarkedCurve N n →
      Nonempty (M ≅ N) := by
    intro n M N U V
    obtain ⟨α, ⟨eα⟩, -⟩ := U.existsUnique_classifyingMap N V.family
    obtain ⟨β, ⟨eβ⟩, -⟩ := V.existsUnique_classifyingMap M U.family
    have hβα : β ≫ α = 𝟙 M := by
      obtain ⟨c, -, hc⟩ := U.existsUnique_classifyingMap M U.family
      have ecomp : Nonempty (U.family ≅
          ((stableMapSlicePseudofunctor (𝟙 S) n).map (β ≫ α).op.toLoc).toFunctor.obj
            U.family) :=
        ⟨eβ ≪≫
          ((stableMapSlicePseudofunctor (𝟙 S) n).map β.op.toLoc).toFunctor.mapIso eα ≪≫
          ((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) n).mapComp'
            α.op.toLoc β.op.toLoc (β ≫ α).op.toLoc)).app U.family).symm⟩
      have eid : Nonempty (U.family ≅
          ((stableMapSlicePseudofunctor (𝟙 S) n).map (𝟙 M).op.toLoc).toFunctor.obj
            U.family) :=
        ⟨((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) n).mapId
          (LocallyDiscrete.mk (op M)))).app U.family).symm⟩
      exact (hc _ ecomp).trans (hc _ eid).symm
    have hαβ : α ≫ β = 𝟙 N := by
      obtain ⟨c, -, hc⟩ := V.existsUnique_classifyingMap N V.family
      have ecomp : Nonempty (V.family ≅
          ((stableMapSlicePseudofunctor (𝟙 S) n).map (α ≫ β).op.toLoc).toFunctor.obj
            V.family) :=
        ⟨eα ≪≫
          ((stableMapSlicePseudofunctor (𝟙 S) n).map α.op.toLoc).toFunctor.mapIso eβ ≪≫
          ((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) n).mapComp'
            β.op.toLoc α.op.toLoc (α ≫ β).op.toLoc)).app V.family).symm⟩
      have eid : Nonempty (V.family ≅
          ((stableMapSlicePseudofunctor (𝟙 S) n).map (𝟙 N).op.toLoc).toFunctor.obj
            V.family) :=
        ⟨((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) n).mapId
          (LocallyDiscrete.mk (op N)))).app V.family).symm⟩
      exact (hc _ ecomp).trans (hc _ eid).symm
    exact ⟨⟨β, α, hβα, hαβ⟩⟩
  -- Existence, by induction on the number of marks, of one universal family of the
  -- expected local dimension at every point.
  have hExists : ∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ (M : Over S) (_ : LocallyOfFinitePresentation M.hom)
        (U : universalStableMarkedCurve M n),
        ∀ x : M.left, TauCeti.topologicalKrullDimAt M.left x =
          (((n - 3 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨MZ, hMZ, ⟨UZ⟩⟩ := exists_universalStableMarkedCurve_three_specZ.{u}
      letI : LocallyOfFinitePresentation MZ.hom := hMZ
      let c : S ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) := specULiftZIsTerminal.from S
      obtain ⟨M, hM, U, p, q, hp, hq, hmark⟩ :=
        universalStableMarkedCurve_baseChange c MZ UZ
      refine ⟨M, hM, U, ?_⟩
      intro x
      have hIsoM : IsIso M.hom := universalStableMarkedCurve_three_hom_isIso U
      haveI : IsIso M.hom := hIsoM
      have hsm : SmoothOfRelativeDimension 0 M.hom := inferInstance
      have hdimM :=
        topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField
          (K := K) M.hom hsm x
      simpa using hdimM
    | succ k hk ih =>
      obtain ⟨M, hM, U, hdim⟩ := ih
      letI : LocallyOfFinitePresentation M.hom := hM
      let C : PointedPrestableFamily M.left k := U.family.obj.of.obj.curve
      obtain ⟨hlfp, ⟨U'⟩⟩ := exists_universalStableMarkedCurve_succ_total hk M U
      haveI : LocallyOfFiniteType M.hom := inferInstance
      haveI : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
      haveI : IsLocallyNoetherian M.left := LocallyOfFiniteType.isLocallyNoetherian M.hom
      refine ⟨Over.mk (C.toBase ≫ M.hom), hlfp, U', ?_⟩
      intro x
      have hx := pointedPrestableFamily_topologicalKrullDimAt (X := M.left) C (k - 3) hdim x
      have hcast : k + 1 - 3 = (k - 3) + 1 := by omega
      simpa [hcast] using hx
  intro M U x
  obtain ⟨N, hN, V, hdim⟩ := hExists r hr
  obtain ⟨e⟩ := hIso r U V
  let eSch : M.left ≅ N.left := (Over.forget (Spec (CommRingCat.of K))).mapIso e
  calc TauCeti.topologicalKrullDimAt M.left x
      = TauCeti.topologicalKrullDimAt N.left (eSch.hom x) := by
        simpa [Scheme.homeoOfIso_apply] using
          TauCeti.topologicalKrullDimAt_of_isHomeomorph (Scheme.homeoOfIso eSch)
            (Scheme.homeoOfIso eSch).isHomeomorph x
    _ = TauCeti.topologicalKrullDimAt N.left (e.hom.left x) := rfl
    _ = (((r - 3 : ℕ) : ℕ∞) : WithBot ℕ∞) := hdim (e.hom.left x)

end HodgeAtoms.Stack
