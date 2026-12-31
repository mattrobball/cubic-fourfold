module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_etale_descent.local_maps_glue
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_etale_descent.local_factorization_modification
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import Mathlib.CategoryTheory.Sites.IsSheafFor
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.points_lift_of_jointly_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Compatible local factorizations through an étale cover glue to a global factorization. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_etale_descent"]
theorem wellNighAffine_coarse_among_spaces_etale_descent
    (W : StackInGroupoids.{u}) (U : Scheme.{u})
    (w : StackInGroupoids.Hom W (schemeStack U))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (I : Type u) (B : I → Scheme.{u}) (e : ∀ i, B i ⟶ U)
    (d : ∀ i, AlgSpace.ofScheme.obj (B i) ⟶ A)
    (hEt : ∀ i, Etale (e i))
    (hCover : ∀ p : Points (yoneda.obj U),
      ∃ i, p ∈ Set.range (Points.map (AlgSpace.ofScheme.map (e i)).hom))
    (hOverlap : ∀ i j (T : Scheme.{u}) (tᵢ : T ⟶ B i) (tⱼ : T ⟶ B j),
      tᵢ ≫ e i = tⱼ ≫ e j →
        (d i).hom.app (op T) tᵢ = (d j).hom.app (op T) tⱼ)
    (hFactor : ∀ i (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
        (t : T ⟶ B i),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ e i →
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = (d i).hom.app (op T) t) :
    ∃ d₀ : AlgSpace.ofScheme.obj U ⟶ A,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)) h) := by
  have hcoverPts : ∀ x : U, ∃ i, x ∈ Set.range ⇑(e i) := by
    intro x
    have hcov : ∀ p : Points (yoneda.obj U),
        ∃ i, ∃ y : Points (yoneda.obj (B i)),
          Points.map (yoneda.map (e i)) y = p := by
      intro p
      obtain ⟨i, hi⟩ := hCover p
      obtain ⟨y, hy⟩ := hi
      exact ⟨i, y, hy⟩
    obtain ⟨i, y, hy⟩ := jointly_surjective_of_points_lift e hcov x
    exact ⟨i, y, hy⟩
  have hCover' : Presieve.ofArrows B e ∈ AlgebraicGeometry.Scheme.etalePrecoverage U :=
    (AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff (@Etale)).mpr ⟨hcoverPts, hEt⟩
  have hOverlap' : Presieve.Arrows.Compatible A.obj e
      (fun i => AlgSpace.homFromSchemeEquiv (B i) A (d i)) := by
    intro i j Z gi gj h
    have hi : (d i).hom.app (op Z) gi
        = A.obj.map gi.op (AlgSpace.homFromSchemeEquiv (B i) A (d i)) := by
      have h := AlgSpace.homFromSchemeEquiv_symm_app (B i) A
        (AlgSpace.homFromSchemeEquiv (B i) A (d i)) Z gi
      rwa [Equiv.symm_apply_apply] at h
    have hj : (d j).hom.app (op Z) gj
        = A.obj.map gj.op (AlgSpace.homFromSchemeEquiv (B j) A (d j)) := by
      have h := AlgSpace.homFromSchemeEquiv_symm_app (B j) A
        (AlgSpace.homFromSchemeEquiv (B j) A (d j)) Z gj
      rwa [Equiv.symm_apply_apply] at h
    show A.obj.map gi.op (AlgSpace.homFromSchemeEquiv (B i) A (d i))
        = A.obj.map gj.op (AlgSpace.homFromSchemeEquiv (B j) A (d j))
    rw [← hi, ← hj]
    exact hOverlap i j Z gi gj h
  obtain ⟨d₀, hAmalg⟩ :=
    wellNighAffineCoarseAmongSpacesEtaleDescentLocalMapsGlue U A I B e d hCover' hOverlap'
  have hRestriction : ∀ i (T : Scheme.{u}) (t : T ⟶ B i),
      d₀.hom.app (op T) (t ≫ e i) = (d i).hom.app (op T) t := by
    intro i T t
    have hrestr : A.obj.map (e i).op (AlgSpace.homFromSchemeEquiv U A d₀)
        = AlgSpace.homFromSchemeEquiv (B i) A (d i) := by
      have h := (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows _ _ _ _).mp hAmalg i
      simpa using h
    have e0 : d₀.hom.app (op T) (t ≫ e i)
        = A.obj.map ((t ≫ e i).op) (AlgSpace.homFromSchemeEquiv U A d₀) := by
      have h := AlgSpace.homFromSchemeEquiv_symm_app U A
        (AlgSpace.homFromSchemeEquiv U A d₀) T (t ≫ e i)
      rwa [Equiv.symm_apply_apply] at h
    have ei : (d i).hom.app (op T) t
        = A.obj.map t.op (AlgSpace.homFromSchemeEquiv (B i) A (d i)) := by
      have h := AlgSpace.homFromSchemeEquiv_symm_app (B i) A
        (AlgSpace.homFromSchemeEquiv (B i) A (d i)) T t
      rwa [Equiv.symm_apply_apply] at h
    rw [e0, ei, ← hrestr]
    simp [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp]
  have hMod :=
    wellNighAffineCoarseAmongSpacesEtaleDescentLocalFactorizationModification
      W U w A h I B e d hEt hCover d₀ hRestriction hFactor
  exact ⟨d₀, hMod⟩

end HodgeAtoms.Stack
