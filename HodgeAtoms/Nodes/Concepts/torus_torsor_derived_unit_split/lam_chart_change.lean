module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_comp
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_injective
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_translation

public section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A fixed change of the two endpoints in the slice extension suffices for
equivariance, even with different iterated pullback comparisons at the source. -/
theorem isModHom_of_lam_chart_change {S : Scheme.{u}}
    {G P U V W W' : Over S} [GrpObj G] [ModObj G P] [ModObj G W] [ModObj G W']
    (π : W ⟶ U) (π' : W' ⟶ V) [h : IsFppfGTorsor (G := G) π]
    [h' : IsFppfGTorsor (G := G) π'] (f : W ⟶ W') (k : U ⟶ V)
    (hf : f ≫ π' = π ≫ k)
    (charts : ∀ (T : Over S) (t : T ⟶ U),
      let F := quotientSlice G P
      ∃ (a : QuotientStackObj G P (Over.mk (𝟙 S)))
        (b : QuotientStackObj G P (Over.mk U.hom))
        (b' : QuotientStackObj G P (Over.mk V.hom))
        (p : T ⟶ Over.mk (𝟙 S)) (q : T ⟶ Over.mk U.hom) (q' : T ⟶ Over.mk V.hom)
        (A A' : QuotientStackObj G P T)
        (c : (F.map p.op.toLoc).toFunctor.obj a ≅ A)
        (c' : (F.map p.op.toLoc).toFunctor.obj a ≅ A')
        (α : (SliceExtension.pull (F := F) p.left).obj (SliceExtension.mk (𝟙 S) a) ⟶
             (SliceExtension.pull (F := F) p.left).obj (SliceExtension.mk (𝟙 S) a))
        (β : (SliceExtension.pull (F := F) q.left).obj (SliceExtension.mk U.hom b) ⟶
             (SliceExtension.pull (F := F) q'.left).obj (SliceExtension.mk V.hom b')),
        let B : QuotientStackObj G P T := (F.map q.op.toLoc).toFunctor.obj b
        let B' : QuotientStackObj G P T := (F.map q'.op.toLoc).toFunctor.obj b'
        ∃ (i : {x : T ⟶ W // x ≫ π = t} → QuotientStackHom A B)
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
          ∀ x : {x : T ⟶ W // x ≫ π = t},
            lam (F := F) (x₁ := a) (x₂ := b') p q' (c'.hom ≫
              j ⟨x.val ≫ f, by rw [Category.assoc, hf, ← Category.assoc, x.property]⟩) =
              α ≫ lam (F := F) (x₁ := a) (x₂ := b) p q (c.hom ≫ i x) ≫ β) :
    IsModHom G f := by
  apply isModHom_of_torsorIso_chart_change (P := P) π π' f k hf
  intro T t
  obtain ⟨a, b, b', p, q, q', A, A', c, c', α, β, i, j, hj, hi, hjg, hc⟩ := charts T t
  let F := quotientSlice G P
  let l := unlam (F := F) (x₁ := a) (x₂ := a) p p α
  let r := unlam (F := F) (x₁ := b) (x₂ := b') q q' β
  let B : QuotientStackObj G P T := (F.map q.op.toLoc).toFunctor.obj b
  let B' : QuotientStackObj G P T := (F.map q'.op.toLoc).toFunctor.obj b'
  refine ⟨A, B, A', B', c'.inv ≫ l ≫ c.hom, r, i, j, hj, hi, hjg, ?_⟩
  intro x
  let y : {y : T ⟶ W' // y ≫ π' = t ≫ k} :=
    ⟨x.val ≫ f, by rw [Category.assoc, hf, ← Category.assoc, x.property]⟩
  have he : c'.hom ≫ j y = l ≫ (c.hom ≫ i x) ≫ r := by
    apply lamG_injective (F := F) (x₁ := a) (x₂ := b') p q'
    refine (hc x).trans ?_
    have hl : lam (F := F) p p l = α := lamG_unlam p p α
    have hr : lam (F := F) q q' r = β := lamG_unlam q q' β
    rw [← hl, ← hr, lamG_comp p q q', lamG_comp p p q']
  have he' : (j y : A' ⟶ B') = (c'.inv ≫ l ≫ c.hom) ≫ i x ≫ r := by
    refine (c'.inv_hom_id_assoc (j y)).symm.trans ?_
    rw [he]
    simp only [Category.assoc]
  exact congrArg (fun m : A' ⟶ B' => m.u) he'

end HodgeAtoms.Stack
