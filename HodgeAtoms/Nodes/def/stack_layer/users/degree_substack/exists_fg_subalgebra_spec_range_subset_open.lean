module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_map_factors_fg_subalgebra

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- A finitely generated subalgebra can be enlarged so that the image of its spectrum in the
spectrum of the original subalgebra lies in a prescribed open containing the image of `Spec A`. -/
@[blueprint "def.stack_layer.users.degree_substack.exists_fg_subalgebra_spec_range_subset_open"]
theorem exists_fg_subalgebra_spec_range_subset_open
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (B : Subalgebra R A) (hB : B.FG)
    (U : (Spec (.of B)).Opens)
    (hU : Set.range (Spec.map (CommRingCat.ofHom B.val.toRingHom)) ⊆ U) :
    ∃ B' : Subalgebra R A, B'.FG ∧ ∃ h : B ≤ B',
      Set.range (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)) ⊆ U := by
  classical
  -- The algebra map `B → A` is the underlying map of `B`.
  have hmap : (algebraMap ↥B A) = B.val.toRingHom := by
    ext b
    simp
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap ↥B A)))
      ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι, hmap]
    exact hU
  -- The lift of `Spec A` to `U`, as a morphism over `Spec B`.
  let φ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ↥B A))) ⟶ Over.mk U.ι :=
    Over.homMk (IsOpenImmersion.lift U.ι _ hrange) (by
      simp [IsOpenImmersion.lift_fac])
  have hT : LocallyOfFiniteType (Over.mk U.ι).hom := by
    simp only [Over.mk_hom]
    exact locallyOfFiniteType_of_isOpenImmersion U.ι
  obtain ⟨A0, hA0FG, g, hg⟩ := spec_map_factors_fg_subalgebra ↥B A (Over.mk U.ι) hT φ
  -- Restrict scalars from `B` to `R`.
  have hFG : (A0.restrictScalars R).FG := by
    have h1 : Algebra.FiniteType R ↥B := (Subalgebra.fg_iff_finiteType B).mp hB
    have h2 : Algebra.FiniteType ↥B ↥A0 := (Subalgebra.fg_iff_finiteType A0).mp hA0FG
    have h3 : Algebra.FiniteType R ↥A0 := Algebra.FiniteType.trans h1 h2
    exact (Subalgebra.fg_iff_finiteType _).mpr h3
  have hBB' : B ≤ A0.restrictScalars R := by
    intro x hx
    simp only [Subalgebra.mem_restrictScalars]
    have hmem : algebraMap ↥B A ⟨x, hx⟩ ∈ A0 := A0.algebraMap_mem _
    simpa using hmem
  refine ⟨A0.restrictScalars R, hFG, hBB', ?_⟩
  -- Identity ring equivalence between `A0` and its restriction of scalars.
  let e : ↥A0 ≃+* ↥(A0.restrictScalars R) :=
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun a => ⟨a.1, a.2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun a => Subtype.ext rfl
      map_mul' := fun a b => Subtype.ext rfl
      map_add' := fun a b => Subtype.ext rfl }
  have he : ∀ a : ↥A0, ((e a : ↥(A0.restrictScalars R)) : A) = (a : A) := fun a => rfl
  -- The inclusion `B → B'` is `e` after the algebra map `B → A0`.
  have hring : e.toRingHom.comp (algebraMap ↥B ↥A0) = (Subalgebra.inclusion hBB').toRingHom := by
    ext b
    simp [he]
  let ψ : Spec (.of ↥(A0.restrictScalars R)) ⟶ Spec (.of ↥A0) :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
  have hmorph : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB').toRingHom)
      = ψ ≫ (g.left ≫ U.ι) := by
    have hw := Over.w g
    have hw' : Spec.map (CommRingCat.ofHom (algebraMap ↥B ↥A0)) = g.left ≫ U.ι := by
      simpa using hw.symm
    have hmorph1 : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB').toRingHom)
        = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥B ↥A0)) := by
      rw [← hring]
      simp [ψ, Spec.map_comp]
    rw [hmorph1]
    congr 1
  rw [hmorph]
  have hrange' : Set.range ⇑(g.left ≫ U.ι) ⊆ Set.range ⇑U.ι := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨g.left x, rfl⟩
  rw [Scheme.Opens.range_ι] at hrange'
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  exact hrange' ⟨ψ x, rfl⟩

end HodgeAtoms.Stack
