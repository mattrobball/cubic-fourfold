module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects

/-!
# The cokernel class of an object of the quotient stack `[B/A]`

For a morphism `d : A ⟶ B` of sheaves of abelian groups on a site `(C, J)` admitting abelian
sheafification, every object `x` of `[B/A](U)` determines a unique section
`quotientObjectClass U x ∈ (cokernel d)(U)` whose restriction to every `W : Over U` agrees with
the image under `cokernel.π d` of `x.toB W p` for any local section `p` of the torsor of `x`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- Every object `x` of `[B/A](U)` determines a unique section `c` of `cokernel d` over `U` such
that for every `W : Over U` and every section `p` of `x.torsor` over `W`, the image of `x.toB W p`
under `cokernel.π d` equals the restriction of `c` along `W.hom`. -/
theorem quotientObjectClass_existsUnique (U : C) (x : sliceQuotientObjects J A B d U) :
    ∃! c : (Limits.cokernel d).obj.obj (op U),
      ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
        (cokernel.π d).hom.app (op W.left) (x.toB W p) =
          (Limits.cokernel d).obj.map W.hom.op c := by
  classical
  let Q : Sheaf J AddCommGrpCat.{w} := Limits.cokernel d
  let π : B ⟶ Q := cokernel.π d
  -- Step 1: `π (x.toB W p)` is independent of the choice of section `p` of `x.torsor` over `W`.
  have indep : ∀ (W : Over U) (p q : x.torsor.sheaf.obj.obj (op W)),
      π.hom.app (op W.left) (x.toB W p) = π.hom.app (op W.left) (x.toB W q) := by
    intro W p q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)) q p
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).surjective g
    have heq := x.equivariant W a.toAdd q
    simp only [ofAdd_toAdd] at heq
    let a0 : A.obj.obj (op W.left) := a.toAdd
    let bp : B.obj.obj (op W.left) := x.toB W p
    let bq : B.obj.obj (op W.left) := x.toB W q
    have heq' : bp = d.hom.app (op W.left) a0 + bq := by
      dsimp only [a0, bp, bq]
      rw [← hg]
      exact heq
    change π.hom.app (op W.left) bp = π.hom.app (op W.left) bq
    rw [heq', map_add]
    have hzero : π.hom.app (op W.left) (d.hom.app (op W.left) a0) = 0 := by
      change (d ≫ π).hom.app (op W.left) a0 = 0
      rw [cokernel.condition d]
      exact AddCommGrpCat.zero_apply _ _ a0
    rw [hzero, zero_add]
  -- Step 2: Covering sieve `S ∈ J U` over which `x.torsor` has sections.
  let top : Over U := Over.mk (𝟙 U)
  let S₀ : Sieve top := Sieve.ofObjects
    (fun W : {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))} ↦ W.val) top
  have hS₀ : S₀ ∈ (J.over U) top := x.torsor.coversTop top
  let S : Sieve U := Sieve.overEquiv top S₀
  have hS : S ∈ J U := (GrothendieckTopology.mem_over_iff J S₀).mp hS₀
  have hasPt : ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      Nonempty (x.torsor.sheaf.obj.obj (op (Over.mk f))) := by
    intro V f hf
    have hf₀ : S₀ (Over.homMk f : Over.mk (f ≫ top.hom) ⟶ top) :=
      (Sieve.overEquiv_iff S₀ f).mp hf
    rcases hf₀ with ⟨⟨W, ⟨w⟩⟩, ⟨h⟩⟩
    let i : Over.mk f ⟶ Over.mk (f ≫ top.hom) := Over.homMk (𝟙 V) (by simp [top])
    exact ⟨x.torsor.sheaf.obj.map (i ≫ h).op w⟩
  let pt : ∀ (V : C) (f : V ⟶ U), S f → x.torsor.sheaf.obj.obj (op (Over.mk f)) :=
    fun V f hf => Classical.choice (hasPt f hf)
  -- Step 3: Glue the local sections `π (x.toB (Over.mk f) (pt V f hf))` in the sheaf `Q`.
  let F : Cᵒᵖ ⥤ Type w := Q.obj ⋙ forget AddCommGrpCat.{w}
  have hF : Presieve.IsSheaf J F := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj Q).property
  let fam : Presieve.FamilyOfElements F S.arrows :=
    fun V f hf => π.hom.app (op V) (x.toB (Over.mk f) (pt V f hf))
  have hcompat : fam.Compatible := (Presieve.compatible_iff_sieveCompatible fam).mpr (by
    intro V Z f g hf
    change π.hom.app (op Z) (x.toB (Over.mk (g ≫ f)) (pt Z (g ≫ f) (S.downward_closed hf g))) =
      Q.obj.map g.op (π.hom.app (op V) (x.toB (Over.mk f) (pt V f hf)))
    have hnat : Q.obj.map g.op (π.hom.app (op V) (x.toB (Over.mk f) (pt V f hf))) =
        π.hom.app (op Z) (B.obj.map g.op (x.toB (Over.mk f) (pt V f hf))) :=
      (NatTrans.naturality_apply π.hom g.op (x.toB (Over.mk f) (pt V f hf))).symm
    rw [hnat]
    have htoB : B.obj.map g.op (x.toB (Over.mk f) (pt V f hf)) =
        x.toB (Over.mk (g ≫ f))
          (x.torsor.sheaf.obj.map (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op
            (pt V f hf)) :=
      x.toB_natural (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f) (pt V f hf)
    rw [htoB]
    exact indep (Over.mk (g ≫ f)) _ _)
  obtain ⟨c, hc, -⟩ := hF S hS fam hcompat
  have hcr : ∀ (V : C) (f : V ⟶ U) (hf : S f),
      Q.obj.map f.op c = π.hom.app (op V) (x.toB (Over.mk f) (pt V f hf)) :=
    fun V f hf => hc f hf
  -- Step 4: Verify the defining property for all `W : Over U` and `p`, and uniqueness.
  have hspec : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      π.hom.app (op W.left) (x.toB W p) = Q.obj.map W.hom.op c := by
    intro W p
    apply (hF (S.pullback W.hom) (J.pullback_stable W.hom hS)).isSeparatedFor.ext
    intro Z g hg
    change Q.obj.map g.op (π.hom.app (op W.left) (x.toB W p)) =
      Q.obj.map g.op (Q.obj.map W.hom.op c)
    have hlhs : Q.obj.map g.op (π.hom.app (op W.left) (x.toB W p)) =
        π.hom.app (op Z) (x.toB (Over.mk (g ≫ W.hom))
          (x.torsor.sheaf.obj.map (Over.homMk g rfl : Over.mk (g ≫ W.hom) ⟶ W).op p)) := by
      rw [← NatTrans.naturality_apply π.hom g.op (x.toB W p)]
      exact congrArg (π.hom.app (op Z))
        (x.toB_natural (Over.homMk g rfl : Over.mk (g ≫ W.hom) ⟶ W) p)
    have hrhs : Q.obj.map g.op (Q.obj.map W.hom.op c) =
        π.hom.app (op Z) (x.toB (Over.mk (g ≫ W.hom)) (pt Z (g ≫ W.hom) hg)) := by
      change (Q.obj.map W.hom.op ≫ Q.obj.map g.op) c = _
      rw [← Q.obj.map_comp, ← op_comp]
      exact hcr Z (g ≫ W.hom) hg
    rw [hlhs, hrhs]
    exact indep (Over.mk (g ≫ W.hom)) _ _
  refine ⟨c, hspec, ?_⟩
  intro c' hc'
  apply (hF S hS).isSeparatedFor.ext
  intro V f hf
  change Q.obj.map f.op c' = Q.obj.map f.op c
  exact (hc' (Over.mk f) (pt V f hf)).symm.trans (hcr V f hf).symm

/-- The canonical class in `(cokernel d)(U)` attached to an object `x` of `[B/A](U)`. -/
noncomputable def quotientObjectClass (U : C) (x : sliceQuotientObjects J A B d U) :
    (Limits.cokernel d).obj.obj (op U) :=
  (quotientObjectClass_existsUnique U x).choose

/-- On every `W : Over U` and section `p` of `x.torsor` over `W`, the image of `x.toB W p` in
`cokernel d` equals the restriction of `quotientObjectClass U x` along `W.hom`. -/
theorem quotientObjectClass_spec (U : C) (x : sliceQuotientObjects J A B d U)
    (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    (cokernel.π d).hom.app (op W.left) (x.toB W p) =
      (Limits.cokernel d).obj.map W.hom.op (quotientObjectClass U x) :=
  (quotientObjectClass_existsUnique U x).choose_spec.1 W p

/-- Uniqueness characterization of `quotientObjectClass U x`: any section `c` of `cokernel d`
over `U` whose restrictions match `cokernel.π d` applied to `x.toB` equals
`quotientObjectClass U x`. -/
theorem quotientObjectClass_unique (U : C) (x : sliceQuotientObjects J A B d U)
    (c : (Limits.cokernel d).obj.obj (op U))
    (hc : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (cokernel.π d).hom.app (op W.left) (x.toB W p) =
        (Limits.cokernel d).obj.map W.hom.op c) :
    c = quotientObjectClass U x :=
  (quotientObjectClass_existsUnique U x).choose_spec.2 c hc

end HodgeAtoms.Stack
