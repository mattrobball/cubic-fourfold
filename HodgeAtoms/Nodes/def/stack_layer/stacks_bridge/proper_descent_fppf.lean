module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.absolute_relocalized_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_proper
import StacksFrontier.AlgebraicGeometry.Quot.StackOfSpacesGroupoid
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # Properness of algebraic spaces over a scheme is fppf local on the scheme -/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from an algebraic space to a scheme is proper if its base change along a flat
surjective morphism locally of finite presentation is proper. -/
@[blueprint "proper_descent_fppf"]
theorem isProperHom_of_isPullback_fppf {T W : Scheme.{u}} (w : W ⟶ T) [Flat w]
    [LocallyOfFinitePresentation w] [Surjective w]
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T)
    (Z : SchemePresheaf.{u}) (hZs : Spaces.IsAlgebraicSpace Z) (p : Z ⟶ yoneda.obj W)
    (a : Z ⟶ X) (h : IsPullback a p π (yoneda.map w)) (hp : IsProperHom p) :
    IsProperHom π := by
  obtain ⟨A, a₀, ha₀⟩ := hX.exists_etaleAtlas
  obtain ⟨A', a₁, ha₁⟩ := hZs.exists_etaleAtlas
  let bounds : Set Scheme.{u} := {Stacks.AlgebraicGeometry.integerBase, T, W, A, A'}
  have : Small.{u} bounds := by dsimp only [bounds]; infer_instance
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing bounds
  have hI : B.Contains Stacks.AlgebraicGeometry.integerBase := hB _ (by simp [bounds])
  have hT : B.Contains T := hB _ (by simp [bounds])
  have hW : B.Contains W := hB _ (by simp [bounds])
  have hA : B.Contains A := hB _ (by simp [bounds])
  have hA' : B.Contains A' := hB _ (by simp [bounds])
  let atlas : EtalePresentation X := ⟨A, a₀, ha₀⟩
  let atlas' : EtalePresentation Z := ⟨A', a₁, ha₁⟩
  let K := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hI
  let gT : B.obj hT ⟶ B.obj hI := ObjectProperty.homMk (specULiftZIsTerminal.from T)
  let T₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hI := Over.mk gT
  let gW : B.obj hW ⟶ B.obj hI := ObjectProperty.homMk (specULiftZIsTerminal.from W)
  let W₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hI := Over.mk gW
  have hG := StacksBridge.isAlgebraicSpace_spaceRestriction B T hT X hX π atlas hA
  have hH := StacksBridge.isAlgebraicSpace_spaceRestriction B W hW Z hZs p atlas' hA'
  let G : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT := ⟨_, hG⟩
  let H : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW := ⟨_, hH⟩
  let D := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T Stacks.AlgebraicGeometry.integerBase hT hI gT).obj G
  let E := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B W Stacks.AlgebraicGeometry.integerBase hW hI gW).obj H
  let r := Stacks.AlgebraicGeometry.algebraicSpaceMap B Stacks.AlgebraicGeometry.integerBase hI T₀ D
  let s := Stacks.AlgebraicGeometry.algebraicSpaceMap B Stacks.AlgebraicGeometry.integerBase hI W₀ E
  obtain ⟨eX, heX⟩ := absolute_relocalized_restriction B hI T hT X π hG
  obtain ⟨eZ, heZ⟩ := absolute_relocalized_restriction B hI W hW Z p hH
  apply (StacksBridge.isProperHom_iff_isProper_spaceRestriction
    B Stacks.AlgebraicGeometry.integerBase hI T₀ X hX π atlas hA hG).2
  change Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase hI r.hom
  have hs : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase hI s.hom :=
    (StacksBridge.isProperHom_iff_isProper_spaceRestriction
      B Stacks.AlgebraicGeometry.integerBase hI W₀ Z hZs p atlas' hA' hH).1 hp
  let w₀ : W₀ ⟶ T₀ :=
    Over.homMk (ObjectProperty.homMk w)
      (by apply ObjectProperty.hom_ext; exact specULiftZIsTerminal.hom_ext _ _)
  let hK : K.FullyFaithful :=
    { preimage := fun l => Over.homMk (ObjectProperty.homMk l)
        (by apply ObjectProperty.hom_ext; exact specULiftZIsTerminal.hom_ext _ _)
      map_preimage := fun _ => rfl
      preimage_map := fun _ => Over.OverMorphism.ext rfl }
  let eY (Y : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hI) :
      yoneda.obj Y ≅ K.op ⋙ yoneda.obj (K.obj Y) :=
    NatIso.ofComponents (fun V => (hK.homEquiv (X := V.unop) (Y := Y)).toIso) (by
      intro V V' l
      ext m
      exact K.map_comp l.unop m)
  let restrict := (Functor.whiskeringLeft _ _ (Type u)).obj K.op
  have hr : eX.hom ≫ restrict.map π = r.hom ≫ (eY T₀).hom := by
    ext V x
    exact heX V.unop x
  have hs' : eZ.hom ≫ restrict.map p = s.hom ≫ (eY W₀).hom := by
    ext V x
    exact heZ V.unop x
  have hw : (eY W₀).hom ≫ restrict.map (yoneda.map w) = yoneda.map w₀ ≫ (eY T₀).hom := by
    ext V m
    exact (K.map_comp m w₀).symm
  let b₀ : E.obj.left ⟶ D.obj.left := eZ.hom ≫ restrict.map a ≫ eX.inv
  have hb₀ : IsPullback b₀ s.hom r.hom (yoneda.map w₀) := by
    refine (h.map restrict).of_iso' eZ eX (eY W₀) (eY T₀) ?_ hs' hr hw
    simp [b₀]
  exact Stacks.AlgebraicGeometry.SpacesDescent.of_forall_isPullback_of_isLocalAtTarget (hS := hI)
    (Stacks.AlgebraicGeometry.Space.properProperty B Stacks.AlgebraicGeometry.integerBase hI)
    D.property r.hom (fun _ : PUnit.{u + 1} => W₀) (fun _ => w₀)
    (fun _ => show Flat w by infer_instance)
    (fun _ => show LocallyOfFinitePresentation w by infer_instance)
    (fun x => ⟨⟨⟩, w.surjective x⟩)
    (fun _ => E.obj.left) (fun _ => E.property) (fun _ => b₀) (fun _ => s.hom) (fun _ => hb₀)
    (fun _ => hs)

end HodgeAtoms.Stack
