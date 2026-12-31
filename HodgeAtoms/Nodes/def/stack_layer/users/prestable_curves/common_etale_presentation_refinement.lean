module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Two étale presentations `a : h_U ⟶ X`, `b : h_V ⟶ X` of a presheaf of sets `X` on schemes,
and points `u ∈ U`, `v ∈ V` with the same image in `|X|`: some scheme `W` with étale maps
`p : W ⟶ U`, `q : W ⟶ V` has a point `w` with `p w = u` and `q w = v`. -/
@[blueprint "def.stack_layer.users.prestable_curves.common_etale_presentation_refinement"]
theorem commonEtalePresentationRefinement
    {X : SchemePresheaf.{u}} (a b : EtalePresentation X) (u : a.U) (v : b.U)
    (h_same : Points.map a.a (schemePoint a.U u) = Points.map b.a (schemePoint b.U v)) :
    ∃ (W : Scheme.{u}) (p : W ⟶ a.U) (q : W ⟶ b.U) (w : W),
      Etale p ∧ Etale q ∧ p w = u ∧ q w = v := by
  classical
  have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S →
      Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  have commonExtension : ∀ (s t : FieldPoint X),
      (Points.mk s : Points X) = Points.mk t →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ s.S) (j : L ⟶ t.S),
        X.map i.op s.x = X.map j.op t.x := by
    intro s t h
    have he := Points.eqvGen_of_mk_eq h
    clear h
    induction he with
    | rel s t h => exact h
    | refl s =>
      exact ⟨s.S, s.isSpecOfField, 𝟙 _, 𝟙 _, rfl⟩
    | symm s t _ ih =>
      obtain ⟨L, hL, i, j, hij⟩ := ih
      exact ⟨L, hL, j, i, hij.symm⟩
    | trans s t r _ _ ih₁ ih₂ =>
      obtain ⟨L, hL, i, j, hij⟩ := ih₁
      obtain ⟨M, hM, k, l, hkl⟩ := ih₂
      obtain ⟨x⟩ := (fieldPoints hL).2
      obtain ⟨y⟩ := (fieldPoints hM).2
      obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := j) (g := k) x y ((fieldPoints t.isSpecOfField).1.elim _ _)
      let P : Scheme.{u} := Limits.pullback j k
      let p : P ⟶ L := Limits.pullback.fst j k
      let q : P ⟶ M := Limits.pullback.snd j k
      have hpq : p ≫ j = q ≫ k := Limits.pullback.condition
      let n : Spec (P.residueField z) ⟶ P := P.fromSpecResidueField z
      refine ⟨Spec (P.residueField z), ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        n ≫ p ≫ i, n ≫ q ≫ l, ?_⟩
      calc
        X.map (n ≫ p ≫ i).op s.x = X.map (n ≫ p).op (X.map i.op s.x) := by
          simp only [op_comp, Functor.map_comp, types_comp_apply]
        _ = X.map (n ≫ p).op (X.map j.op t.x) := congrArg (X.map (n ≫ p).op) hij
        _ = X.map (n ≫ p ≫ j).op t.x := by
          simp only [op_comp, Functor.map_comp, types_comp_apply]
        _ = X.map (n ≫ q ≫ k).op t.x := by rw [hpq]
        _ = X.map (n ≫ q).op (X.map k.op t.x) := by
          simp only [op_comp, Functor.map_comp, types_comp_apply]
        _ = X.map (n ≫ q).op (X.map l.op r.x) := congrArg (X.map (n ≫ q).op) hkl
        _ = X.map (n ≫ q ≫ l).op r.x := by
          simp only [op_comp, Functor.map_comp, types_comp_apply]
  let rep := a.isEtaleAtlas.relativelyRepresentable
  let W : Scheme.{u} := rep.pullback b.a
  let p : W ⟶ a.U := rep.fst' b.a
  let q : W ⟶ b.U := rep.snd b.a
  have square : IsPullback (yoneda.map p) (yoneda.map q) a.a b.a :=
    rep.isPullback' b.a
  have hp : Etale p := b.isEtaleAtlas.etale.property a.a (yoneda.map q) p square.flip
  have hq : Etale q := a.isEtaleAtlas.etale.property b.a (yoneda.map p) q square
  let su : FieldPoint X :=
    ⟨Spec (a.U.residueField u), ⟨a.U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      a.a.app _ (a.U.fromSpecResidueField u)⟩
  let sv : FieldPoint X :=
    ⟨Spec (b.U.residueField v), ⟨b.U.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      b.a.app _ (b.U.fromSpecResidueField v)⟩
  obtain ⟨L, hL, i, j, hij⟩ := commonExtension su sv (by
    simpa only [su, sv, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk] using h_same)
  let iu : L ⟶ a.U := i ≫ a.U.fromSpecResidueField u
  let jv : L ⟶ b.U := j ≫ b.U.fromSpecResidueField v
  have huv : a.a.app (op L) iu = b.a.app (op L) jv := by
    simpa [su, sv, iu, jv, ← NatTrans.naturality_apply] using hij
  obtain ⟨k, hkp, hkq⟩ :=
    (Limits.Types.isPullback_iff _ _ _ _).mp (square.app (op L)) |>.2.2 iu jv huv
  obtain ⟨l⟩ := (fieldPoints hL).2
  let k' : L ⟶ W := k
  refine ⟨W, p, q, k' l, hp, hq, ?_, ?_⟩
  · change k' ≫ p = iu at hkp
    rw [← Scheme.Hom.comp_apply, hkp]
    exact Scheme.fromSpecResidueField_apply u (i l)
  · change k' ≫ q = jv at hkq
    rw [← Scheme.Hom.comp_apply, hkq]
    exact Scheme.fromSpecResidueField_apply v (j l)

end HodgeAtoms.Stack
