module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Automorphisms

public section

universe t w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- An object of `[B/A]` over `U` has a small type of automorphisms when the sections
over `U` of the kernel of `d` form a small type. -/
theorem quotientObject_small_end {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    [hsmall : Small.{t} {a : A.obj.obj (op U) // d.hom.app (op U) a = 0}]
    (y : sliceQuotientObjects J A B d U) : Small.{t} (y ⟶ y) := by
  classical
  let J' := J.over U
  let A' := A.over U
  let B' := B.over U
  let d' : A' ⟶ B' := (J.overPullback AddCommGrpCat.{w} U).map d
  let G := (abelianSheafToGrpSheaf J').obj A'
  have : ∀ Z, IsMulCommutative (G.obj.obj Z) := fun Z => ⟨⟨fun a b => by
    obtain ⟨a', rfl⟩ := (abelianSheafToGrpSheafObjEquiv A' Z).surjective a
    obtain ⟨b', rfl⟩ := (abelianSheafToGrpSheafObjEquiv A' Z).surjective b
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  let T : Over U := Over.mk (𝟙 U)
  let s : (y ⟶ y) → (G.obj ⋙ forget GrpCat).sections := fun f =>
    y.torsor.translationEquiv.symm ⟨QuotientIso.toIso f⟩
  let c : (y ⟶ y) → ∀ Z : (Over U)ᵒᵖ, G.obj.obj Z := fun f Z => (s f).val Z
  let a : (y ⟶ y) → A'.obj.obj (op T) := fun f =>
    ((abelianSheafToGrpSheafObjEquiv A' (op T)).symm (c f (op T))).toAdd
  have hsT : ∀ (f : y ⟶ y) (Z : Over U) (g : Z ⟶ T),
      G.obj.map g.op (c f (op T)) = c f (op Z) :=
    fun f Z g => (s f).property g.op
  have hker : ∀ f, d'.hom.app (op T) (a f) = 0 := by
    intro f
    let F := (sheafCompose J' (forget AddCommGrpCat.{w})).obj B'
    have hF : Presieve.IsSheaf J' F.obj := (isSheaf_iff_isSheaf_of_type _ _).1 F.property
    refine (hF _ (y.torsor.coversTop T)).isSeparatedFor.ext fun Z g hg => ?_
    obtain ⟨⟨V, ⟨p⟩⟩, ⟨h⟩⟩ := hg
    let q : y.torsor.sheaf.obj.obj (op Z) := y.torsor.sheaf.obj.map h.op p
    have h1 : c f (op Z) • q = (QuotientIso.toIso f).hom.hom.hom.app (op Z) q := by
      have h2 : c f (op Z) =
          y.torsor.displacement (QuotientIso.toIso f).hom (op Z) q :=
        y.torsor.translationEquiv_symm_apply_val ⟨QuotientIso.toIso f⟩ (op Z) q
      rw [h2]
      exact y.torsor.displacement_smul (QuotientIso.toIso f).hom (op Z) q
    have h3 : abelianSheafToGrpSheafObjEquiv A' (op Z)
        (Multiplicative.ofAdd (A'.obj.map g.op (a f))) = c f (op Z) := by
      have h5 : A'.obj.map g.op (a f) =
          ((abelianSheafToGrpSheafObjEquiv A' (op Z)).symm (c f (op Z))).toAdd := by
        rw [← hsT f Z g]
        exact Sheaf.map_abelianSheafToGrpSheafObjEquiv_symm_toAdd A' g.op (c f (op T))
      rw [h5, ofAdd_toAdd, MulEquiv.apply_symm_apply]
    have h4 : d'.hom.app (op Z) (A'.obj.map g.op (a f)) = 0 := by
      have e := y.equivariant Z (A'.obj.map g.op (a f)) q
      rw [h3, h1, QuotientIso.compatible f Z q] at e
      exact add_eq_right.mp e.symm
    change B'.obj.map g.op (d'.hom.app (op T) (a f)) = B'.obj.map g.op 0
    rw [map_zero, ← h4]
    exact (NatTrans.naturality_apply d'.hom g.op (a f)).symm
  have : Small.{t} {a : A'.obj.obj (op T) // d'.hom.app (op T) a = 0} := hsmall
  refine small_of_injective (f := fun f : y ⟶ y =>
    (⟨a f, hker f⟩ : {a : A'.obj.obj (op T) // d'.hom.app (op T) a = 0})) ?_
  intro f g hfg
  have e : c f (op T) = c g (op T) :=
    (abelianSheafToGrpSheafObjEquiv A' (op T)).symm.injective
      (Multiplicative.toAdd.injective (congrArg Subtype.val hfg))
  have es : s f = s g := by
    apply Subtype.ext
    funext Z
    have hf := hsT f Z.unop (Over.mkIdTerminal.from Z.unop)
    have hg := hsT g Z.unop (Over.mkIdTerminal.from Z.unop)
    exact hf.symm.trans ((congrArg _ e).trans hg)
  exact QuotientIso.ext (congrArg Aut.asIso (y.torsor.translationEquiv.symm.injective es))

end HodgeAtoms.Stack
