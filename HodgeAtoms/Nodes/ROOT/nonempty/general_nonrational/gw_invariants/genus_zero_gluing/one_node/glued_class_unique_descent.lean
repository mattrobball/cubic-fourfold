module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Scheme maps to an affine scheme are determined by their composite with a flat
surjective morphism: the latter is injective on global sections. -/
theorem schemeHom_eq_of_comp_flat_surjective {V V' S : Scheme.{0}} [IsAffine S]
    {π : V' ⟶ V} [Flat π] [Surjective π] {f g : V ⟶ S} (h : π ≫ f = π ≫ g) :
    f = g := by
  have hinj := Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective π
  haveI : Mono π.appTop := ⟨fun {Z} a b hh => by
    ext x
    apply hinj
    have hx := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) x
    simpa using hx⟩
  exact Scheme.Hom.eq_of_comp_eq_of_mono_appTop π h

/-- Two maps into a scheme stack that agree after precomposition with `q` are equal,
provided every point of the codomain lifts to the domain after a flat surjective
base change. -/
theorem schemeStackHom_eq_of_vcomp_eq_of_cover {B C : StackInGroupoids.{0}}
    {S : Scheme.{0}} [IsAffine S]
    {q : StackInGroupoids.Hom C B} {α β : StackInGroupoids.Hom B (schemeStack S)}
    (hcov : ∀ (V : Scheme.{0}) (y : B.toSchPseudofunctor.obj (.mk (op V))),
      ∃ (V' : Scheme.{0}) (π : V' ⟶ V) (_ : Flat π) (_ : Surjective π)
        (z : C.toSchPseudofunctor.obj (.mk (op V'))),
        Nonempty ((q.app (.mk (op V'))).toFunctor.obj z ≅
          (B.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj y))
    (h : q.vcomp α = q.vcomp β) : α = β := by
  refine strongTrans_ofPresheaf_ext α β (fun a y => ?_)
  obtain ⟨⟨V⟩⟩ := a
  obtain ⟨V', π, hπflat, hπsurj, z, ⟨ez⟩⟩ := hcov V y
  haveI := hπflat
  haveI := hπsurj
  -- The two scheme maps agree after pullback along `π`.
  have hcomp : π ≫ ((α.app (.mk (op V))).toFunctor.obj y).down.as =
      π ≫ ((β.app (.mk (op V))).toFunctor.obj y).down.as := by
    have hα : ((α.app (.mk (op V'))).toFunctor.obj
        ((B.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj y)).down.as =
        π ≫ ((α.app (.mk (op V))).toFunctor.obj y).down.as := by
      have hnat := (α.naturality π.op.toLoc).hom.toNatTrans.app y
      have heq := Discrete.eq_of_hom hnat
      exact heq
    have hβ : ((β.app (.mk (op V'))).toFunctor.obj
        ((B.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj y)).down.as =
        π ≫ ((β.app (.mk (op V))).toFunctor.obj y).down.as := by
      have hnat := (β.naturality π.op.toLoc).hom.toNatTrans.app y
      have heq := Discrete.eq_of_hom hnat
      exact heq
    rw [← hα, ← hβ]
    have h1 : ((α.app (.mk (op V'))).toFunctor.obj
        ((B.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj y)).down.as =
        (((q.vcomp α).app (.mk (op V'))).toFunctor.obj z).down.as :=
      (Discrete.eq_of_hom ((α.app (.mk (op V'))).toFunctor.map ez.hom)).symm
    have h2 : ((β.app (.mk (op V'))).toFunctor.obj
        ((B.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj y)).down.as =
        (((q.vcomp β).app (.mk (op V'))).toFunctor.obj z).down.as :=
      (Discrete.eq_of_hom ((β.app (.mk (op V'))).toFunctor.map ez.hom)).symm
    rw [h1, h2, h]
  exact schemeHom_eq_of_comp_flat_surjective hcomp

end HodgeAtoms.Stack
