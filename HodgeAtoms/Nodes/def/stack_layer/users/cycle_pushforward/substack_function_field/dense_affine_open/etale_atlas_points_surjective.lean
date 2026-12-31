module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every point of an algebraic space is the image of a point of a scheme that is an étale
atlas for it (Stacks Project, Lemma 66.4.4). -/
@[blueprint "etale_atlas_points_surjective"]
theorem etale_atlas_points_surjective (M : AlgSpace.{u}) {U : Scheme.{u}}
    (a : yoneda.obj U ⟶ M.obj) (ha : EtaleAtlas a) :
    Function.Surjective (fun y : U => Points.map a (schemePoint U y)) := by
  classical
  intro x
  obtain ⟨a₀, ha₀⟩ := Points.exists_rep x
  let g : yoneda.obj a₀.S ⟶ M.obj := yonedaEquiv.symm a₀.x
  let W := ha.relativelyRepresentable.pullback g
  let p : W ⟶ a₀.S := ha.relativelyRepresentable.snd g
  let q : W ⟶ U := ha.relativelyRepresentable.fst' g
  have hPB : IsPullback (yoneda.map q) (yoneda.map p) a g :=
    ha.relativelyRepresentable.isPullback' g
  have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Subsingleton T ∧ Nonempty T := by
    intro T hT
    obtain ⟨L, hL, ⟨e⟩⟩ := hT
    letI : IsField L := hL
    letI : Field L := hL.toField
    let e : T ≅ Spec L := e
    have hSpec : Subsingleton (Spec L) := by
      change Subsingleton (PrimeSpectrum L)
      infer_instance
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv (Classical.choice inferInstance)⟩⟩
    have hab : e.hom a = e.hom b := hSpec.elim _ _
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b]
    exact congrArg e.inv hab
  obtain ⟨z₀⟩ := (hfield a₀.isSpecOfField).2
  haveI : Surjective p := ha.surjective_snd g
  obtain ⟨w, -⟩ := Scheme.Hom.surjective p z₀
  refine ⟨q w, ?_⟩
  rw [← ha₀]
  change Points.map a (schemePoint U (q w)) = Points.mk a₀
  rw [schemePoint_eq, Points.map_mk]
  refine Points.sound ⟨Spec (W.residueField w),
    ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    Spec.map (q.residueFieldMap w), W.fromSpecResidueField w ≫ p, ?_⟩
  have hfun : (yoneda.map q ≫ a).app (op (Spec (W.residueField w)))
      = (yoneda.map p ≫ g).app (op (Spec (W.residueField w))) :=
    congrArg (fun ν : yoneda.obj W ⟶ M.obj => ν.app (op (Spec (W.residueField w)))) hPB.w
  have hcc : (yoneda.map q ≫ a).app (op (Spec (W.residueField w))) (W.fromSpecResidueField w)
      = (yoneda.map p ≫ g).app (op (Spec (W.residueField w))) (W.fromSpecResidueField w) := by
    rw [hfun]
  calc
    M.obj.map (Spec.map (q.residueFieldMap w)).op (a.app _ (U.fromSpecResidueField (q w)))
        = a.app (op (Spec (W.residueField w)))
            (Spec.map (q.residueFieldMap w) ≫ U.fromSpecResidueField (q w)) := by
          simpa using (a.naturality_apply (Spec.map (q.residueFieldMap w)).op
            (U.fromSpecResidueField (q w))).symm
    _ = a.app (op (Spec (W.residueField w))) (W.fromSpecResidueField w ≫ q) := by
          rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    _ = g.app (op (Spec (W.residueField w))) (W.fromSpecResidueField w ≫ p) := by
          simpa [NatTrans.comp_app] using hcc
    _ = M.obj.map (W.fromSpecResidueField w ≫ p).op a₀.x := by
          show (yonedaEquiv.symm a₀.x).app (op (Spec (W.residueField w)))
            (W.fromSpecResidueField w ≫ p) = _
          exact yonedaEquiv_symm_app_apply a₀.x (op (Spec (W.residueField w)))
            (W.fromSpecResidueField w ≫ p)

end HodgeAtoms.Stack
