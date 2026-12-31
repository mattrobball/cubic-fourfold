module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.curve_lift
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_map_pull_iso

/-! # Lifting marked maps over small extensions when maps to the target lift -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- If maps from genus-zero prestable curves to `Y` lift to the flat lifts of the curves along a
small extension, then genus-zero marked maps to `Y` lift along that small extension. -/
theorem exists_markedMap_lift_of_smallExtension {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {B' B : CommRingCat.{u}} (φ : B' ⟶ B) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    (b : Spec B' ⟶ S)
    (hmap : ∀ ⦃X X' : Scheme.{u}⦄ (f : X ⟶ Spec B) (f' : X' ⟶ Spec B') (p : X ⟶ X'),
      PrestableFamily f' → GenusZero f' → IsPullback p f f' (Spec.map φ) →
      ∀ μ : X ⟶ Y, μ ≫ sY = f ≫ Spec.map φ ≫ b →
        ∃ μ' : X' ⟶ Y, p ≫ μ' = μ ∧ μ' ≫ sY = f' ≫ b)
    (x : (markedMapSlicePseudofunctor sY n).obj ⟨op (Over.mk (Spec.map φ ≫ b))⟩) :
    ∃ y : (markedMapSlicePseudofunctor sY n).obj ⟨op (Over.mk b)⟩,
      Nonempty (((markedMapSlicePseudofunctor sY n).map (Over.homMk (Spec.map φ) :
        Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj y ≅ x) := by
  obtain ⟨P', p, hgen', hsq, hmark⟩ :=
    exists_pointedPrestableFamily_lift_of_smallExtension φ hφ x.of.obj.curve x.of.property
  have hμ : (x.of.obj.map ≫ pullback.fst sY (Spec.map φ ≫ b)) ≫ sY =
      x.of.obj.curve.toBase ≫ Spec.map φ ≫ b := by
    calc (x.of.obj.map ≫ pullback.fst sY (Spec.map φ ≫ b)) ≫ sY
        = x.of.obj.map ≫ (pullback.fst sY (Spec.map φ ≫ b) ≫ sY) :=
          Category.assoc _ _ _
      _ = x.of.obj.map ≫ (pullback.snd sY (Spec.map φ ≫ b) ≫ (Spec.map φ ≫ b)) := by
          rw [pullback.condition]
      _ = (x.of.obj.map ≫ pullback.snd sY (Spec.map φ ≫ b)) ≫ (Spec.map φ ≫ b) :=
          (Category.assoc _ _ _).symm
      _ = x.of.obj.curve.toBase ≫ Spec.map φ ≫ b :=
          congrArg (· ≫ (Spec.map φ ≫ b)) x.of.obj.w
  obtain ⟨μ', hpμ', hμ'sY⟩ := hmap x.of.obj.curve.toBase P'.toBase p inferInstance hgen' hsq
    (x.of.obj.map ≫ pullback.fst sY (Spec.map φ ≫ b)) hμ
  let yobj : PrestableMap (pullback.snd sY b) n :=
    { curve := P'
      map := pullback.lift μ' P'.toBase hμ'sY
      w := pullback.lift_snd μ' P'.toBase hμ'sY }
  let y : MarkedMapObject sY b n := ⟨⟨yobj, hgen'⟩⟩
  refine ⟨y, ?_⟩
  obtain ⟨e, _, _⟩ := HodgeAtoms.HilbertGraph.exists_markedMapPull_iso sY n
    (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b) y x p (by exact hsq)
    (fun i => hmark i) (by
      show p ≫ (pullback.lift μ' P'.toBase hμ'sY ≫ pullback.fst sY b) =
        x.of.obj.map ≫ pullback.fst sY (Spec.map φ ≫ b)
      rw [pullback.lift_fst]
      exact hpμ')
  exact ⟨e⟩

end HodgeAtoms.Stack
