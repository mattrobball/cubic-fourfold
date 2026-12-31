module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-!
# Arrows in the part of the deformation space where the parameter is invertible

Where the parameter is invertible, the deformation space is the product with the punctured line. So
an arrow between the projections of two points with the same invertible parameter lifts.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- In a 2-Cartesian square over a stack without nontrivial automorphisms, arrows between the two
projections of two objects come from an arrow between the objects. -/
private theorem exists_map_eq_of_isTwoCartesian {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) {T : Scheme.{u}}
    (hD : ∀ a b : D.toSchPseudofunctor.obj ⟨op T⟩, Subsingleton (a ⟶ b))
    {x y : A.toSchPseudofunctor.obj ⟨op T⟩}
    (σ : (top.app ⟨op T⟩).toFunctor.obj x ⟶ (top.app ⟨op T⟩).toFunctor.obj y)
    (τ : (left.app ⟨op T⟩).toFunctor.obj x ⟶ (left.app ⟨op T⟩).toFunctor.obj y) :
    ∃ θ : x ⟶ y, (top.app ⟨op T⟩).toFunctor.map θ = σ := by
  obtain ⟨cell, he⟩ := h.exists_lift_isEquivalence
  have := he (op T)
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    right bottom top left cell).app ⟨op T⟩).toFunctor
  let φ : L.obj x ⟶ L.obj y := ⟨σ, τ, (hD _ _).elim _ _⟩
  exact ⟨L.preimage φ, congrArg (fun ψ => ψ.fst) (L.map_preimage φ)⟩

/-- Let `D` be a deformation space of a map to `Z`. An arrow between the projections to `Z` of two
points of `D` with the same invertible parameter lifts to an arrow between the points. -/
theorem StackDeformationSpace.exists_map_projection_eq {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsSeparatedDMFiniteType Z) {T : Scheme.{u}}
    (y y' : D.total.X.toSchPseudofunctor.obj ⟨op T⟩)
    (g : T ⟶ ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))).basicOpen
      (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit)).toScheme)
    (hy : ((D.parameter.app ⟨op T⟩).toFunctor.obj y).down.as =
      g ≫ ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))).basicOpen
        (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit)).ι)
    (hy' : ((D.parameter.app ⟨op T⟩).toFunctor.obj y').down.as =
      g ≫ ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))).basicOpen
        (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit)).ι)
    (σ : (D.projection.left.app ⟨op T⟩).toFunctor.obj y ⟶
      (D.projection.left.app ⟨op T⟩).toFunctor.obj y') :
    ∃ τ : y ⟶ y', (D.projection.left.app ⟨op T⟩).toFunctor.map τ = σ := by
  let G := (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))).basicOpen
    (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit)
  obtain ⟨b, hb, hsq⟩ := exists_isTwoCartesian_openPart w hZ D
  rw [D.openProjection_left] at hsq
  have hmem : ∀ z : D.total.X.toSchPseudofunctor.obj ⟨op T⟩,
      ((D.parameter.app ⟨op T⟩).toFunctor.obj z).down.as = g ≫ G.ι →
        (D.zero.openComplementObjects D.total.X).prop ⟨op T⟩ z := by
    intro z hz
    refine (mem_openComplement_iff_parameter_public D T z).2 ?_
    rw [hz]
    rintro _ ⟨t, rfl⟩
    exact (g.base t).2
  have hval : ∀ z : (D.zero.openComplement D.total).1.X.toSchPseudofunctor.obj ⟨op T⟩,
      ((D.parameter.app ⟨op T⟩).toFunctor.obj z.obj).down.as = g ≫ G.ι →
        ((b.app ⟨op T⟩).toFunctor.obj z).down.as = g := by
    intro z hz
    have h := congrArg (fun m : StackInGroupoids.Hom (D.zero.openComplement D.total).1.X
      (schemeStack 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))) =>
        ((m.app ⟨op T⟩).toFunctor.obj z).down.as) hb
    exact (cancel_mono G.ι).mp (h.trans hz)
  let z : (D.zero.openComplement D.total).1.X.toSchPseudofunctor.obj ⟨op T⟩ := ⟨y, hmem y hy⟩
  let z' : (D.zero.openComplement D.total).1.X.toSchPseudofunctor.obj ⟨op T⟩ := ⟨y', hmem y' hy'⟩
  have hbz : (b.app ⟨op T⟩).toFunctor.obj z = (b.app ⟨op T⟩).toFunctor.obj z' :=
    ULift.ext (Discrete.ext ((hval z hy).trans (hval z' hy').symm))
  obtain ⟨θ, hθ⟩ := exists_map_eq_of_isTwoCartesian hsq
    (fun a c => (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1}
      (yoneda.obj (Spec (CommRingCat.of k))) ⟨op T⟩).subsingleton a c)
    (x := z) (y := z') σ (eqToHom hbz)
  exact ⟨θ.hom, hθ⟩

end HodgeAtoms.Stack
