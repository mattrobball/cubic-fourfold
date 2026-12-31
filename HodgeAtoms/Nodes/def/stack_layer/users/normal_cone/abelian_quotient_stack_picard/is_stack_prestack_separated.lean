module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The presheaf of morphisms of `[B/A]` is separated along every covering sieve:
two morphisms over `U` agreeing after restriction to every member of a covering
sieve are equal. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack.prestack.separated"]
theorem abelianQuotientStack_presheafHom_isSeparated :
    ∀ {S : C} (M N : (abelianQuotientStack J A B d).obj (.mk (op S)))
      {U : Over S} (R : Sieve U), R ∈ (J.over S) U →
      Presieve.IsSeparatedFor ((abelianQuotientStack J A B d).presheafHom M N) R.arrows := by
  -- Follows TauCeti `Pseudofunctor.isSeparatedFor_presheafHom_of_hom_ext` (joint injectivity
  -- of restriction on morphisms), as in TauCeti's `torsorPseudofunctor.faithful_toDescentData`:
  -- a morphism of quotient objects is determined by its underlying sheaf map, and two sheaf
  -- maps agreeing after pullback along a covering sieve agree by separatedness of the target sheaf.
  intro S M N U R hRcover
  set R' := (Sieve.overEquiv U) R with hR'def
  have hR'cover : R' ∈ J U.left := (J.mem_over_iff R).1 hRcover
  have hsymm : ((Sieve.overEquiv U).symm R').arrows = R.arrows := by
    simp [hR'def]
  rw [← hsymm]
  refine Pseudofunctor.isSeparatedFor_presheafHom_of_hom_ext M N U R' (fun {φ ψ} h => ?_)
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.hom_ext
  ext W p
  have hQ := (isSheaf_iff_isSheaf_of_type (J.over U.left)
    (((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj N).torsor.sheaf.obj).1
    (((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj N).torsor.sheaf.property
  have hScover : ((Sieve.overEquiv W.unop).symm (R'.pullback W.unop.hom)) ∈ (J.over U.left) W.unop := by
    rw [J.mem_over_iff]
    simpa using J.pullback_stable W.unop.hom hR'cover
  have hsep := (hQ _ hScover).isSeparatedFor
  refine hsep.ext (fun {V t} ht => ?_)
  rw [Sieve.overEquiv_symm_iff] at ht
  have hr : R' (t.left ≫ W.unop.hom) := ht
  have hmap := congrArg (fun θ => θ.toIso.hom.hom) (h _ hr)
  obtain ⟨Vl, Vh, rfl⟩ := Over.mk_surjective V
  obtain ⟨tl, hw, rfl⟩ := Over.homMk_surjective t
  set r := tl ≫ W.unop.hom with hrdef
  set V' : Over U.left := Over.mk (𝟙 Vl ≫ r) with hV'def
  set a : V' ⟶ W.unop := Over.homMk tl (by
    show tl ≫ W.unop.hom = 𝟙 Vl ≫ r
    rw [Category.id_comp]) with hadef
  have happly := congrArg (fun θ => θ.hom.app (op (Over.mk (𝟙 Vl)))
      ((((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj M).torsor.sheaf.obj.map
        a.op p)) hmap
  have hV' : (((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj N).torsor.sheaf.obj.map
        a.op (φ.toIso.hom.hom.hom.app (op W.unop) p) =
      (((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj N).torsor.sheaf.obj.map
        a.op (ψ.toIso.hom.hom.hom.app (op W.unop) p) := by
    rw [← NatTrans.naturality_apply φ.toIso.hom.hom.hom a.op p,
      ← NatTrans.naturality_apply ψ.toIso.hom.hom.hom a.op p]
    exact happly
  set b : V' ⟶ Over.mk Vh := Over.homMk (𝟙 Vl) (by
    show 𝟙 Vl ≫ Vh = 𝟙 Vl ≫ r
    rw [Category.id_comp, Category.id_comp]
    exact hw.symm) with hbdef
  set c : Over.mk Vh ⟶ V' := Over.homMk (𝟙 Vl) (by
    show 𝟙 Vl ≫ (𝟙 Vl ≫ r) = Vh
    rw [Category.id_comp, Category.id_comp]
    exact hw) with hcdef
  have ha : a = b ≫ Over.homMk tl hw := by
    ext
    show tl = 𝟙 Vl ≫ tl
    rw [Category.id_comp]
  have hbc : c ≫ b = 𝟙 (Over.mk Vh) := by
    ext
    show 𝟙 Vl ≫ 𝟙 Vl = 𝟙 Vl
    rw [Category.id_comp]
  rw [ha] at hV'
  simp only [op_comp, Functor.map_comp, comp_apply] at hV'
  have hc : ∀ z : (((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj N).torsor.sheaf.obj.obj
        (op (Over.mk Vh)),
      (((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj N).torsor.sheaf.obj.map
        c.op ((((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj N).torsor.sheaf.obj.map
          b.op z) = z := by
    intro z
    rw [← comp_apply, ← Functor.map_comp, ← op_comp, hbc]
    simp
  have key2 := congrArg
    ((((abelianQuotientStack J A B d).map U.hom.op.toLoc).toFunctor.obj N).torsor.sheaf.obj.map
      c.op) hV'
  rw [hc, hc] at key2
  exact key2

end HodgeAtoms.Stack
