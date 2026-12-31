module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.space_property_list.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Std.Sat.CNF.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

/-- Base changing the target of a cartesian square of algebraic spaces along the
pushout map of square-zero extensions produces the corresponding cartesian square
on the special fibre, and preserves flatness of the extension-space morphism. -/
@[blueprint "fixed_source_obstruction_change_ideal_geometry"]
theorem fixedSourceObstructionChangeIdealGeometry
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (π' : X' ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E.Ring)))
    (sq : IsPullback j π π'
      (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom E.π.toRingHom)))) :
    let E' := E.pushout m
    let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
    let a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)
    ∃ (Xnew : AlgSpace.{u}) (c' : Xnew ⟶ X')
      (πnew : Xnew ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E'.Ring)))
      (baseChange : IsPullback c' πnew π' (AlgSpace.ofScheme.map a')),
      let comm : j ≫ π' = (π ≫ AlgSpace.ofScheme.map i') ≫ AlgSpace.ofScheme.map a' := by
        have hSpec : i' ≫ a' =
            Spec.map (CommRingCat.ofHom E.π.toRingHom) := by
          dsimp [i', a']
          rw [← Spec.map_comp]
          congr 1
          ext x
          exact E.π_toPushout m x
        rw [Category.assoc, ← Functor.map_comp, hSpec, sq.w]
      let jnew : X ⟶ Xnew := baseChange.lift j (π ≫ AlgSpace.ofScheme.map i') comm
      ∃ (sq' : IsPullback jnew π πnew (AlgSpace.ofScheme.map i')),
        (HoldsViaSome @Flat π'.hom → HoldsViaSome @Flat πnew.hom) ∧
          jnew ≫ c' = j := by
  let E' := E.pushout m
  let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
  let a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)
  let Xnew : AlgSpace.{u} :=
    ⟨pullback π'.hom (AlgSpace.ofScheme.map a').hom,
      isAlgebraicSpace_pullback _ _ X'.property
        (AlgSpace.ofScheme.obj (Spec (CommRingCat.of E'.Ring))).property
        (AlgSpace.ofScheme.obj (Spec (CommRingCat.of E.Ring))).property⟩
  let c' : Xnew ⟶ X' :=
    ObjectProperty.homMk (pullback.fst π'.hom (AlgSpace.ofScheme.map a').hom)
  let πnew : Xnew ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E'.Ring)) :=
    ObjectProperty.homMk (pullback.snd π'.hom (AlgSpace.ofScheme.map a').hom)
  have hpb : IsPullback (pullback.fst π'.hom (AlgSpace.ofScheme.map a').hom)
      (pullback.snd π'.hom (AlgSpace.ofScheme.map a').hom) π'.hom
      (AlgSpace.ofScheme.map a').hom :=
    IsPullback.of_hasPullback _ _
  have baseChange : IsPullback c' πnew π' (AlgSpace.ofScheme.map a') :=
    IsPullback.of_map_of_faithful (F := AlgSpace.toPresheaf) hpb
  refine ⟨Xnew, c', πnew, baseChange, ?_⟩
  have hSpec : i' ≫ a' = Spec.map (CommRingCat.ofHom E.π.toRingHom) := by
    show Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom) = _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact E.π_toPushout m x
  have hcomm : j ≫ π' = (π ≫ AlgSpace.ofScheme.map i') ≫ AlgSpace.ofScheme.map a' := by
    rw [Category.assoc, ← Functor.map_comp, hSpec, sq.w]
  let jnew : X ⟶ Xnew := baseChange.lift j (π ≫ AlgSpace.ofScheme.map i') hcomm
  have hfst : jnew ≫ c' = j := baseChange.lift_fst j _ hcomm
  have hsnd : jnew ≫ πnew = π ≫ AlgSpace.ofScheme.map i' :=
    baseChange.lift_snd j _ hcomm
  have hbot : (AlgSpace.ofScheme.map i') ≫ (AlgSpace.ofScheme.map a') =
      AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom E.π.toRingHom)) := by
    rw [← Functor.map_comp, hSpec]
  have houter : IsPullback (jnew ≫ c') π π'
      ((AlgSpace.ofScheme.map i') ≫ (AlgSpace.ofScheme.map a')) := by
    rw [hfst, hbot]
    exact sq
  have _sq' : IsPullback jnew π πnew (AlgSpace.ofScheme.map i') :=
    (IsPullback.paste_horiz_iff baseChange hsnd).mp houter
  refine ⟨_sq', ?_, hfst⟩
  intro hflat
  have hP : IsSpaceProperty (HoldsViaSome.{u} @Flat) :=
    isSpaceProperty_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h := space_base_change hP hflat a'
  exact h

end HodgeAtoms.Stack
