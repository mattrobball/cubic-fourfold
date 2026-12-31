module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- On a Cartesian chart, membership in a closed substack is precisely
factorization through the closed subscheme. -/
theorem regularSpecialization_chartMember {B : Scheme.{0}} {X : StackOver B}
    (L : ClosedSubstack X.X) {A C : Scheme.{0}} {i : C ⟶ A}
    {s : StackInGroupoids.Hom (schemeStack C) L.toStack}
    {a : StackInGroupoids.Hom (schemeStack A) X.X}
    (sq : IsTwoCartesian s (schemeStackMap i) (L.inclusionOver X).left a)
    {T : Scheme.{0}} (v : T ⟶ A) :
    (∃ b : T ⟶ C, b ≫ i = v) ↔
      L.objects.prop ⟨op T⟩ ((a.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) := by
  let _ := L.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
  rw [chartFactors sq v]
  constructor
  · rintro ⟨b, ⟨e⟩⟩
    exact (L.objects.prop ⟨op T⟩).prop_of_iso e b.property
  · intro h
    exact ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩

/-- On the punctured deformation a test factors through the chart of
the closure exactly when its projection belongs to the original substack. -/
theorem regularSpecialization_puncturedTest {B : Scheme.{0}} {W V : StackOver B}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    (L : ClosedSubstack D.total.X) (CE : ClosedSubstack V.X)
    (eq : L.inverseImage (D.zero.openComplement D.total).2.left =
      CE.inverseImage D.openProjection.left)
    {A C : Scheme.{0}} {i : C ⟶ A} {s : StackInGroupoids.Hom (schemeStack C) L.toStack}
    {a : StackInGroupoids.Hom (schemeStack A) D.total.X}
    (sq : IsTwoCartesian s (schemeStackMap i) (L.inclusionOver D.total).left a)
    {T : Scheme.{0}} (v : T ⟶ A) :
    let x := (a.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩
    Set.range (((D.parameter.app ⟨op T⟩).toFunctor.obj x).down.as).base ⊆
        ((𝔸(PUnit.{1}; B)).basicOpen (AffineSpace.coord B PUnit.unit) : Set (𝔸(PUnit.{1}; B))) →
      ((∃ b : T ⟶ C, b ≫ i = v) ↔
        CE.objects.prop ⟨op T⟩ ((D.projection.left.app ⟨op T⟩).toFunctor.obj x)) := by
  intro x hx
  rw [regularSpecialization_chartMember L sq v]
  let y : (D.zero.openComplement D.total).1.X.toSchPseudofunctor.obj ⟨op T⟩ :=
    ⟨x, (mem_openComplement_iff_parameter_public D T x).mpr hx⟩
  have h : (L.inverseImage (D.zero.openComplement D.total).2.left).objects.prop ⟨op T⟩ y ↔
      (CE.inverseImage D.openProjection.left).objects.prop ⟨op T⟩ y := by rw [eq]
  rw [ClosedSubstack.mem_inverseImage_iff L (D.zero.openComplement D.total).2.left ⟨op T⟩ y,
    ClosedSubstack.mem_inverseImage_iff CE D.openProjection.left ⟨op T⟩ y] at h
  have ho : (D.openProjection.left.app ⟨op T⟩).toFunctor.obj y =
      (D.projection.left.app ⟨op T⟩).toFunctor.obj x :=
    congrArg (fun η : (D.zero.openComplement D.total).1.X.toSchPseudofunctor ⟶
      V.X.toSchPseudofunctor => (η.app ⟨op T⟩).toFunctor.obj y) D.openProjection_left
  rw [ho] at h
  exact h

end HodgeAtoms.Stack
