module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {s : ℕ}

local notation "H" => TauCeti.SplitTorus.groupScheme k (ULift (Fin s))
local notation "S" => Spec (CommRingCat.of k)

/-- The equivariant product of a geometrically inhabited stack and a nonempty
represented scheme over a field has a geometric point. -/
theorem equivariantProduct_geometricPoint (Z U E : AffineEquivariantDMStack k s)
    (V : Over S) (hU : U.stack.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
    (f : E.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj H)
        (equivariantChowToPoint Z) (equivariantChowToPoint U))
    (hf : ∀ x, (f.app x).toFunctor.IsEquivalence)
    (hz : Nonempty (GeometricPoint Z.toStackOver.X)) (hv : Nonempty V.left) :
    Nonempty (GeometricPoint E.toStackOver.X) := by
  obtain ⟨z⟩ := hz
  letI := z.instField
  let T := Spec (CommRingCat.of z.K)
  let a : (totalProj Z.stack.val).Fiber T :=
    (z.point.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let b := SliceExtension.g a
  let x : Z.stack.val.obj ⟨op (Over.mk b)⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
  obtain ⟨v⟩ := hv
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := b) (g := V.hom) t v (Subsingleton.elim _ _)
  let R := (pullback b V.hom).residueField w
  let i := (pullback b V.hom).fromSpecResidueField w
  let W : Over S := Over.mk (i ≫ pullback.fst b V.hom ≫ b)
  let j : W ⟶ Over.mk b := Over.homMk (i ≫ pullback.fst b V.hom) (Category.assoc _ _ _)
  let l : W ⟶ V := Over.homMk (i ≫ pullback.snd b V.hom)
    (by rw [Category.assoc, ← pullback.condition]; rfl)
  let J := (yonedaGrp.obj H).singleObjSection.toFunctor.toPseudofunctor
  have hZ : Nonempty ((J.comp Z.action.action).obj ⟨op W⟩) := by
    unfold J
    rw [Z.action.restrict]
    exact ⟨(Z.stack.val.map j.op.toLoc).toFunctor.obj x⟩
  have hV : Nonempty ((J.comp U.action.action).obj ⟨op W⟩) := by
    unfold J
    rw [U.action.restrict, hU]
    exact ⟨⟨⟨l⟩⟩⟩
  let P := equivariantChowPoint (k := k) s
  have hP : Subsingleton ((J.comp P.action.action).obj ⟨op W⟩) := by
    have hpt : P.stack.val = Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (Over.mk (𝟙 S))) :=
      (Classical.choose_spec (equivariantChowPoint_exists (k := k) s)).1
    unfold J
    rw [P.action.restrict, hpt]
    refine ⟨fun a b => ?_⟩
    apply ULift.ext
    apply Discrete.ext
    exact Over.mkIdTerminal.hom_ext _ _
  have hL : Nonempty ((J.comp (coherentActionTwoFibreProduct.{_, _, u, u + 1}
      (yonedaGrp.obj H) (equivariantChowToPoint Z) (equivariantChowToPoint U))).obj ⟨op W⟩) := by
    unfold J
    rw [singleObjSection_comp_coherentActionTwoFibreProduct_slice]
    obtain ⟨xZ⟩ := hZ
    obtain ⟨xV⟩ := hV
    exact ⟨⟨xZ, xV, eqToIso (hP.elim _ _)⟩⟩
  have hE : Nonempty (E.stack.val.obj ⟨op W⟩) := by
    rw [← E.action.restrict]
    have := hf (J.obj ⟨op W⟩)
    exact hL.map (f.app (J.obj ⟨op W⟩)).toFunctor.objPreimage
  obtain ⟨xE⟩ := hE
  by_contra hn
  exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint E.toStackOver.X hn).false
    (StackPoints.mk (X := E.toStackOver.X)
      ⟨Spec R, ⟨R, Field.toIsField R, ⟨Iso.refl _⟩⟩, SliceExtension.mk (F := E.stack.val) W.hom xE⟩)

end HodgeAtoms.Stack
