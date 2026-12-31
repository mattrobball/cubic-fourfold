module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_embedding.cone_map

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An object of a deformation space lies on the zero fibre exactly when its parameter is the
zero section of the affine line. -/
theorem deformation_zero_prop_iff_zero_section {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) (S : Scheme.{u})
    (y : D.total.X.toSchPseudofunctor.obj ⟨op S⟩) :
    D.zero.objects.prop ⟨op S⟩ y ↔
      ∃ a : (schemeStack B).toSchPseudofunctor.obj ⟨op S⟩,
        Nonempty (((schemeStackMap (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B)
          fun _ => 0)).app ⟨op S⟩).toFunctor.obj a ≅
            (D.parameter.app ⟨op S⟩).toFunctor.obj y) := by
  constructor
  · intro hy
    obtain ⟨θ⟩ := D.zero_isFibre.twoCell
    let c : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj ⟨op S⟩ := ⟨y, hy⟩
    exact ⟨((D.zero.toStackOver D.total).toBase.app ⟨op S⟩).toFunctor.obj c,
      ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op S⟩)).app c⟩⟩
  · rintro ⟨a, h⟩
    obtain ⟨c, ⟨e⟩⟩ := D.exists_zero_lift S y a h
    have := D.zero.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
    exact (D.zero.objects.prop ⟨op S⟩).prop_of_iso e c.property

/-- The zero fibre of the source deformation is the inverse image of the zero fibre of the
target along a parameter-preserving map `m`. -/
theorem zero_fibre_eq_inverseImage {B : Scheme.{u}} {W Z W₁ Z₁ : StackOver B}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (m : StackOver.Hom D₁.total D.total)
    (hm : m.left.vcomp D.parameter = D₁.parameter) :
    D₁.zero = D.zero.inverseImage m.left := by
  let mm : StackInGroupoids.Hom D₁.total.X D.total.X := m.left
  change D₁.zero = D.zero.inverseImage mm
  have hnat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : D₁.total.X.toSchPseudofunctor.obj T),
      (D.parameter.app T).toFunctor.obj ((mm.app T).toFunctor.obj x) ≅
        (D₁.parameter.app T).toFunctor.obj x := by
    intro T x
    have h1 : (m.left.vcomp D.parameter).app T = D₁.parameter.app T :=
      congrArg (fun s => s.app T) hm
    rw [← h1]
    exact Iso.refl _
  have hp₁ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : D₁.total.X.toSchPseudofunctor.obj T),
      D₁.zero.objects.prop T x ↔ D.zero.objects.prop T ((mm.app T).toFunctor.obj x) := by
    intro T x
    rw [deformation_zero_prop_iff_zero_section D₁, deformation_zero_prop_iff_zero_section D]
    constructor
    · rintro ⟨a, ⟨e⟩⟩
      exact ⟨a, ⟨e ≪≫ (hnat T x).symm⟩⟩
    · rintro ⟨a, ⟨e⟩⟩
      exact ⟨a, ⟨e ≪≫ hnat T x⟩⟩
  have hp₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : D₁.total.X.toSchPseudofunctor.obj T),
      (D.zero.inverseImage mm).objects.prop T x ↔
        D.zero.objects.prop T ((mm.app T).toFunctor.obj x) :=
    fun T x => ClosedSubstack.mem_inverseImage_iff D.zero mm T x
  exact (D.zero.existsUnique_inverseImage mm).unique hp₁ hp₂

/-- A parameter-preserving map between deformation spaces induces a map of zero fibres whose
inclusion square is 2-Cartesian. -/
theorem exists_zero_fibre_map {K : Type u} [Field K]
    {W W₁ Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (m : StackOver.Hom D₁.total D.total)
    (hm : m.left.vcomp D.parameter = D₁.parameter) :
    ∃ c : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total),
      IsTwoCartesian c.left (D₁.zero.inclusionOver D₁.total).left
        (D.zero.inclusionOver D.total).left m.left := by
  have key : ∀ (C₁ : ClosedSubstack D₁.total.X), C₁ = D.zero.inverseImage m.left →
      ∃ c : StackOver.Hom (C₁.toStackOver D₁.total) (D.zero.toStackOver D.total),
        IsTwoCartesian c.left (C₁.inclusionOver D₁.total).left
          (D.zero.inclusionOver D.total).left m.left := by
    intro C₁ h₁
    subst h₁
    obtain ⟨r, ⟨Q⟩⟩ :=
      cartier_inverseImage_isTwoCartesian (B := Spec (CommRingCat.of K)) m D.zero
    exact ⟨r, Q.square, Q.apex_eq, Q.fst_heq, Q.snd_heq⟩
  exact key D₁.zero (zero_fibre_eq_inverseImage D D₁ m hm)

end HodgeAtoms.Stack
