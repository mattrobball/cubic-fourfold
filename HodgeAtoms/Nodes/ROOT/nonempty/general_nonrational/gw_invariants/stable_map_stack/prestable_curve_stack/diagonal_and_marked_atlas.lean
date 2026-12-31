module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_forgetful_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_smooth_cover_atlas
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import TauCeti.CategoryTheory.Sites.Descent.Over
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- The relative diagonal of the genus-zero prestable marked-curve stack is represented
by the presheaves of marking-preserving isomorphisms, with locally finitely presented
projections. The smooth atlas is the coproduct of the stable marked-curve schemes
with extra labels. Each chart retains the universal curve and its first `n` markings.
Its pullback to a test family is the open locus of smooth tuples extending the existing
markings to a stable family, including the stable open locus for an empty tuple. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas"]
theorem diagonalAndMarkedAtlas (S : Scheme.{u}) (n : ℕ) :
    let F := prestableCurveStack n S
    let I := {m : ℕ // 3 ≤ n + m}
    ∃ (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S)),
      let B := StackOver.ofSlice F hG hS
      IsAlgebraicStack B.X ∧
      (∀ (T : Over S) (x y : (markedCurveStack n).obj ⟨op T.left⟩),
        ∃ (X : SchemePresheaf.{u}) (p : X ⟶ yoneda.obj T.left),
          IsAlgebraicSpace X ∧ HoldsViaSome @LocallyOfFinitePresentation p ∧
          Nonempty
            ((((Over.forget T.left).toCostructuredArrow yoneda (yoneda.obj T.left)
                (fun V => yoneda.map V.hom) (fun g => by
                  rw [← yoneda.map_comp]
                  exact congrArg (fun f => yoneda.map f) (Over.w g))).op ⋙
              (overEquivPresheafCostructuredArrow (yoneda.obj T.left)).functor.obj (Over.mk p)) ≅
              (markedCurveStack n).presheafHom x y)) ∧
      ∃ (M : I → Over S)
        (q : ∀ m, StackInGroupoids.Hom (schemeStack (M m).left) B.X),
        (∀ m, LocallyOfFinitePresentation (M m).hom ∧
          homOfStrongTrans ((q m).vcomp B.toBase) = yoneda.map (M m).hom ∧
          ∃ U : universalStableMarkedCurve (M m) (n + m.val),
            let D := (markedCurveFamilies n).obj ⟨op (M m).left⟩
            let z := ((q m).app ⟨op (M m).left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((M m).left ⟶ (M m).left)) from ⟨⟨𝟙 _⟩⟩)
            let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
              (SliceExtension.base_eq z).symm ▸ z.1.fiber
            let C := ((ShrinkHoms.inverse D).obj z').obj.of
            ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
              e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
              ∀ i : Fin n,
                yoneda.map (U.family.obj.of.obj.curve.marking (Fin.castAdd m.val i)) ≫ e.hom =
                  (C.marking i).hom) ∧
        (∀ (m : I) (T : Over S) (x : (markedCurveStack n).obj ⟨op T.left⟩),
          let D := (markedCurveFamilies n).obj ⟨op T.left⟩
          let C := ((ShrinkHoms.inverse D).obj x).obj.of
          ∃ t : StackInGroupoids.Hom (schemeStack T.left) B.X,
            Nonempty ((t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅
              SliceExtension.mk (F := F) T.hom x) ∧
            ∃ R : SpaceRep (q m) t,
              HoldsViaSome (@SmoothOfRelativeDimension m.val) R.toBase ∧
              HoldsViaSome @LocallyOfFinitePresentation R.toBase ∧
              ∃ (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj),
                IsAlgebraicSpace H ∧ (@IsOpenImmersion).presheaf j ∧
                (∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T.left, ∀ i : 𝒰.I₀,
                  ∃ (P : PointedPrestableFamily (𝒰.X i) n)
                    (a : yoneda.obj P.total ⟶ C.space.left.obj)
                    (b : yoneda.obj (↑P.toBase.smoothLocus : Scheme.{u}) ⟶ H),
                    IsPullback a (yoneda.map P.toBase) C.space.hom.hom (yoneda.map (𝒰.f i)) ∧
                    IsPullback b (yoneda.map P.toBase.smoothLocus.ι) j a) ∧
                -- The empty product in the slice is the test scheme itself.
                let smoothCurve := Over.mk (j ≫ C.space.hom.hom)
                let factors := fun _ : Fin m.val => smoothCurve
                let power := ∏ᶜ factors
                ∃ k : R.space ⟶ power.left,
                  k ≫ power.hom = R.toBase ∧ (@IsOpenImmersion).presheaf k ∧
                  ∀ (V : Over T.left) (v : (Over.post yoneda).obj V ⟶ power),
                    (∃ z : yoneda.obj V.left ⟶ R.space, z ≫ k = v.left) ↔
                    -- A pointed prestable extension supplies disjoint smooth markings.
                    let C' := C.pullback V.hom
                    ∃ (E : MarkedCurveFamily V.left (n + m.val)) (e : E.space ≅ C'.space),
                      E.IsStable ∧
                      (∀ i : Fin n,
                        E.marking (Fin.castAdd m.val i) ≫ e.hom.left = C'.marking i) ∧
                      ∀ i : Fin m.val,
                        (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
                          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
                            v.left ≫ (Pi.π factors i).left ≫ j) ∧
        (∀ (T : Scheme.{u}) (x : B.X.toSchPseudofunctor.obj ⟨op T⟩),
          ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Smooth) T, ∀ i : 𝒰.I₀,
            ∃ (m : I) (a : 𝒰.X i ⟶ (M m).left),
              Nonempty (((q m).app ⟨op (𝒰.X i)⟩).toFunctor.obj ⟨⟨a⟩⟩ ≅
                (B.X.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.obj x)) ∧
        ∃ (A : SmoothAtlas B.X.toSchPseudofunctor) (e : (∐ fun m => (M m).left) ≅ A.U),
          (∀ m,
            let ι := Sigma.ι (fun j => (M j).left) m ≫ e.hom
            Nonempty
              ((A.map.app ⟨op (M m).left⟩).toFunctor.obj ⟨⟨ι⟩⟩ ≅
                ((q m).app ⟨op (M m).left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩)) ∧
          LocallyOfFinitePresentation (yoneda.preimage (homOfStrongTrans (A.map.vcomp B.toBase))) := by
  let F := prestableCurveStack n S
  have hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩) := by
    intro T
    let D := (markedCurveFamilies n).obj ⟨op T.unop.left⟩
    refine ⟨?_⟩
    intro X Y f
    have hi : IsIso ((ShrinkHoms.inverse D).map f) := by
      apply (ObjectProperty.isIso_hom_iff _).mp
      exact IsGroupoid.all_isIso (C := Core (MarkedCurveFamily T.unop.left n)) _
    have he : (ShrinkHoms.functor.{u} D).map ((ShrinkHoms.inverse D).map f) = f :=
      Equiv.apply_symm_apply _ f
    rw [← he]
    exact (ShrinkHoms.functor.{u} D).map_isIso _
  have hS : F.IsStack (Scheme.fppfTopology.over S) := by
    let := markedCurveStack_isStack.{u} n
    exact Pseudofunctor.isStack_over (F := markedCurveStack n) (J := Scheme.fppfTopology) (U := S)
  obtain ⟨M, q, hq⟩ := stableMarkingForgetfulCharts S n hG hS
  have hf := stableMarkingConfigurationFibres S n hG hS M q hq
  obtain ⟨hc, A, e, he⟩ := stableMarkingSmoothCoverAtlas S n hG hS M q hq hf
  exact ⟨hG, hS, SmoothAtlas.isAlgebraicStack _ A, prestableMarkedIsomLfp S n,
    M, q, hq, hf, hc, A, e, he⟩

end HodgeAtoms.Stack
