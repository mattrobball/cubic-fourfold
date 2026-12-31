module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- A map of schemes representing isomorphisms of torsors is equivariant if on
each fibre it acts by changing the source and target torsors. The identifications
may depend on the base point, but must be fixed throughout that fibre. -/
theorem isModHom_of_torsorIso_chart_change {S : Scheme.{u}}
    {G P U V W W' : Over S} [GrpObj G] [ModObj G P] [ModObj G W] [ModObj G W']
    (π : W ⟶ U) (π' : W' ⟶ V) [h : IsFppfGTorsor (G := G) π]
    [h' : IsFppfGTorsor (G := G) π'] (f : W ⟶ W') (k : U ⟶ V)
    (hf : f ≫ π' = π ≫ k)
    (charts : ∀ (T : Over S) (t : T ⟶ U),
      ∃ (A B A' B' : QuotientStackObj G P T)
        (a : QuotientStackHom A' A) (b : QuotientStackHom B B')
        (i : {x : T ⟶ W // x ≫ π = t} → QuotientStackHom A B)
        (j : {y : T ⟶ W' // y ≫ π' = t ≫ k} → QuotientStackHom A' B'),
        letI := B.act
        letI := B'.act
        Function.Injective j ∧
        (∀ (x : {x : T ⟶ W // x ≫ π = t}) (g : T ⟶ G), (i ⟨g • x.val, by
          rw [Hom.smul_def, Category.assoc, h.actOver, lift_snd_assoc, x.property]⟩).u =
            (A.π ≫ g) • (i x).u) ∧
        (∀ (y : {y : T ⟶ W' // y ≫ π' = t ≫ k}) (g : T ⟶ G), (j ⟨g • y.val, by
          rw [Hom.smul_def, Category.assoc, h'.actOver, lift_snd_assoc, y.property]⟩).u =
            (A'.π ≫ g) • (j y).u) ∧
        ∀ (x : {x : T ⟶ W // x ≫ π = t}), (j ⟨x.val ≫ f, by rw [Category.assoc, hf, ← Category.assoc, x.property]⟩).u =
          a.u ≫ (i x).u ≫ b.u) :
    IsModHom G f := by
  have point : ∀ (T : Over S) (g : T ⟶ G) (w : T ⟶ W),
      (g • w) ≫ f = g • (w ≫ f) := by
    intro T g w
    obtain ⟨A, B, A', B', a, b, i, j, hj, hi, hjg, hc⟩ := charts T (w ≫ π)
    letI := B.act
    letI := B'.act
    let x : {x : T ⟶ W // x ≫ π = w ≫ π} := ⟨w, rfl⟩
    let y : {y : T ⟶ W' // y ≫ π' = (w ≫ π) ≫ k} :=
      ⟨w ≫ f, by rw [Category.assoc, hf, Category.assoc]⟩
    let gx : {x : T ⟶ W // x ≫ π = w ≫ π} :=
      ⟨g • w, by rw [Hom.smul_def, Category.assoc, h.actOver, lift_snd_assoc]⟩
    have eq := hc gx
    have hi' : (i gx).u = (A.π ≫ g) • (i x).u := hi x g
    have hc' : (j y).u = a.u ≫ (i x).u ≫ b.u := hc x
    rw [hi', IsModHom.map_smul b.u, ModObj.comp_smul, ← Category.assoc a.u A.π,
      a.overT, ← hc', ← hjg y g] at eq
    exact congrArg Subtype.val (hj (QuotientStackHom.ext eq))
  refine ⟨?_⟩
  have eq := point (G ⊗ W) (fst G W) (snd G W)
  rw [Hom.smul_def, lift_fst_snd, Category.id_comp, Hom.smul_def] at eq
  exact eq

end HodgeAtoms.Stack
