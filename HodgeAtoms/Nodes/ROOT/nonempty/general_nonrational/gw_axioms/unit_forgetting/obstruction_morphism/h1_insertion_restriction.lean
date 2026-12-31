module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of insertion after precomposition with a family of sections,
in the forward orientation of the restriction comparison. -/
theorem forgettingInsertionRestriction {n : ℕ} {S : Scheme.{0}}
    {M : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0,1}}
    (E : M ⟶ (universalPrestableCurve.{0} n).over S)
    (i : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n+1) S) :
    let C := (universalPrestableCurve.{0} n).over S
    let oldFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
      MarkedCurveSections.familyOf x.obj
    let newFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
      MarkedCurveSections.familyOf ((i.app ⟨op T⟩).toFunctor.obj x)
    ∀ r : ∀ (T : Over S) (x : C.obj ⟨op T⟩),
        (newFamily T x).space ⟶ (oldFamily T x).space,
      (∀ (T : Over S) (x y : C.obj ⟨op T⟩) (a : x ⟶ y),
        MarkedCurveSections.familyHom ((i.app ⟨op T⟩).toFunctor.map a) ≫ r T y =
          r T x ≫ MarkedCurveSections.familyHom a.hom) →
      (∀ (T U : Over S) (f : U ⟶ T) (x : C.obj ⟨op T⟩),
        let z := (C.map f.op.toLoc).toFunctor.obj x
        let a := (i.naturality f.op.toLoc).inv.toNatTrans.app x
        (MarkedCurveSections.familyHom a).left.hom ≫ (r U z).left.hom ≫
            pullback.fst (oldFamily T x).space.hom.hom (yoneda.map f.left) =
          pullback.fst (newFamily T x).space.hom.hom (yoneda.map f.left) ≫
            (r T x).left.hom) →
      ∀ (T U : Over S) (f : U ⟶ T) (a : M.obj ⟨op T⟩),
        let x := (E.app ⟨op T⟩).toFunctor.obj a
        let x' := (E.app ⟨op U⟩).toFunctor.obj ((M.map f.op.toLoc).toFunctor.obj a)
        let u := (E.naturality f.op.toLoc).hom.toNatTrans.app a
        let v := ((E ≫ i).naturality f.op.toLoc).hom.toNatTrans.app a
        (familyHom v).left.hom ≫
            pullback.fst (newFamily T x).space.hom.hom (yoneda.map f.left) ≫ (r T x).left.hom =
          (r U x').left.hom ≫ (familyHom u.hom).left.hom ≫
            pullback.fst (oldFamily T x).space.hom.hom (yoneda.map f.left) := by
  intro C oldFamily newFamily r hv hp T U f a x x' u v
  let j := (Cat.Hom.toNatIso (i.naturality f.op.toLoc)).app x
  let k := (i.app ⟨op U⟩).toFunctor.map u
  let z := (C.map f.op.toLoc).toFunctor.obj x
  have h₁ : (familyHom k).left.hom ≫ (r U z).left.hom =
      (r U x').left.hom ≫ (familyHom u.hom).left.hom :=
    congrArg (fun t => t.left.hom) (hv U x' z u)
  have h₂ : (familyHom j.inv).left.hom ≫ (r U z).left.hom ≫
      pullback.fst (oldFamily T x).space.hom.hom (yoneda.map f.left) =
      pullback.fst (newFamily T x).space.hom.hom (yoneda.map f.left) ≫ (r T x).left.hom :=
    hp T U f x
  have h₃ : (familyHom j.hom).left.hom ≫ (familyHom j.inv).left.hom = 𝟙 _ := by
    rw [← familyHom_comp_left_hom, j.hom_inv_id, familyHom_id_left_hom_aux]
  have he : v = k ≫ j.hom := by
    dsimp only [v]
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    rfl
  rw [he, familyHom_comp_left_hom, ← h₂, Category.assoc, ← Category.assoc
    (familyHom j.hom).left.hom, h₃, Category.id_comp, ← Category.assoc, h₁, Category.assoc]

end HodgeAtoms.Stack
