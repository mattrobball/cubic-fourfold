module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The first-marking prestabilization of a prestable family with an extra section.
The contraction from the resulting family is natural, and in étale-local scheme
models it is the extra-mark modification with the specified section. -/
@[blueprint "prestable_extra_mark_morphism"]
def IsPrestableExtraMarkMorphism {S : Scheme.{0}} {n : ℕ}
    (i : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n + 1) S) : Prop :=
  let C := (universalPrestableCurve.{0} n).over S
  let oldFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
    MarkedCurveSections.familyOf x.obj
  let newFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
    MarkedCurveSections.familyOf ((i.app ⟨op T⟩).toFunctor.obj x)
  ∃ r : ∀ (T : Over S) (x : C.obj ⟨op T⟩),
      (newFamily T x).space ⟶ (oldFamily T x).space,
    (∀ (T : Over S) (x y : C.obj ⟨op T⟩) (a : x ⟶ y),
      MarkedCurveSections.familyHom ((i.app ⟨op T⟩).toFunctor.map a) ≫ r T y =
        r T x ≫ MarkedCurveSections.familyHom a.hom) ∧
    (∀ (T U : Over S) (f : U ⟶ T) (x : C.obj ⟨op T⟩),
      let z := (C.map f.op.toLoc).toFunctor.obj x
      let a := (i.naturality f.op.toLoc).inv.toNatTrans.app x
      (MarkedCurveSections.familyHom a).left.hom ≫ (r U z).left.hom ≫
          pullback.fst (oldFamily T x).space.hom.hom (yoneda.map f.left) =
        pullback.fst (newFamily T x).space.hom.hom (yoneda.map f.left) ≫ (r T x).left.hom) ∧
    ∀ (T : Over S) (x : C.obj ⟨op T⟩),
      (newFamily T x).marking 0 ≫ (r T x).left = x.val.section_ ∧
      (∀ k, (newFamily T x).marking k.succ ≫ (r T x).left = (oldFamily T x).marking k) ∧
      ∃ cover : Scheme.Cover.{0} Scheme.etalePrecoverage T.left, ∀ j : cover.I₀,
        let U := cover.X j
        let f := cover.f j
        ∃ (P : PointedPrestableFamily U (n + 1)) (Q : PointedPrestableFamily U n)
          (a : (newFamily T x).pullback f ≅ MarkedCurveFamily.ofPointed P)
          (b : (oldFamily T x).pullback f ≅ MarkedCurveFamily.ofPointed Q)
          (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
          (δ : U ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 U),
          (InducedCategory.Hom.mk
              (SplitEpi.pullback (f := (oldFamily T x).space.hom.hom)
                ⟨x.val.section_.hom, congrArg (·.hom) x.val.id⟩
                (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f))).section_ :
              AlgSpace.ofScheme.obj U ⟶ ((oldFamily T x).pullback f).space.left) ≫ b.hom.1.left =
            AlgSpace.ofScheme.map δ ∧
          a.hom.1.left.hom ≫ yoneda.map c ≫ b.inv.1.left.hom ≫
              pullback.fst (oldFamily T x).space.hom.hom (yoneda.map f) =
            pullback.fst (newFamily T x).space.hom.hom (yoneda.map f) ≫ (r T x).left.hom ∧
          extraMarkFiberDescription (Nat.succ_pos n)
            (PrestableMap.const (q := 𝟙 U) P (𝟙 U) (by simp))
            (PrestableMap.const (q := 𝟙 U) Q (𝟙 U) (by simp)) (Iso.refl U) c hc δ hδ

end HodgeAtoms.Stack
