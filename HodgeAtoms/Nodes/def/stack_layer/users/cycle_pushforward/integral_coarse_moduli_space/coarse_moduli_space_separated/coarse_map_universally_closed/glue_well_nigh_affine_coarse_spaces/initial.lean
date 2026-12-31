module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.etale_family_maps_glue
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.cartesian_cover_modification

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Local categorical moduli spaces, 2-cartesian squares, and overlap-compatible local maps imply
the global initiality property. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_initial"]
theorem glue_wellNighAffine_coarseSpaces_initial (X : StackInGroupoids.{u})
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_cov : ∀ x : dmFiniteTypeProperStacks.points X,
      ∃ i : I, x ∈ Set.range (Classical.choose (stackPoints_map_continuous (f i))))
    (U : I → Scheme.{u})
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M' : AlgSpace.{u})
    (π' : StackInGroupoids.Hom X (ofAlgSpace M'))
    (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M')
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    (hCovM : ∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom))
    (hCart : ∀ i, IsTwoCartesian (f i) (w i) π'
      (HodgeAtoms.Stack.ofPresheafHom (g i).hom))
    (hOverlap : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom X (ofAlgSpace A))
      (d : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ A),
      (∀ i,
        letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace A)) :=
          Pseudofunctor.StrongTrans.homCategory
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (d i).hom))
          ((f i).vcomp h))) →
      ∀ (i j : I) (L : Scheme.{u}) (uᵢ : L ⟶ U i) (uⱼ : L ⟶ U j),
        (g i).hom.app (op L) uᵢ = (g j).hom.app (op L) uⱼ →
          (d i).hom.app (op L) uᵢ = (d j).hom.app (op L) uⱼ) :
    ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom X (ofAlgSpace A)),
      ∃! d : M' ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) := by
  intro A h
  -- Local factorizations through each categorical moduli space U i.
  have hLoc : ∀ i, ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) ((f i).vcomp h)) :=
    fun i => hw_init i A ((f i).vcomp h)
  let dLoc : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ A :=
    fun i => (hLoc i).choose
  have hdLoc : ∀ i, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (dLoc i).hom)) ((f i).vcomp h)) :=
    fun i => (hLoc i).choose_spec.1
  -- The local maps agree on overlaps of the etale cover g.
  have hAgree : ∀ (i j : I) (L : Scheme.{u}) (uᵢ : L ⟶ U i) (uⱼ : L ⟶ U j),
      (g i).hom.app (op L) uᵢ = (g j).hom.app (op L) uⱼ →
        (dLoc i).hom.app (op L) uᵢ = (dLoc j).hom.app (op L) uⱼ :=
    fun i j L uᵢ uⱼ hgj => hOverlap A h dLoc hdLoc i j L uᵢ uⱼ hgj
  obtain ⟨d, hd, hUnique⟩ :=
    etaleFamily_algSpace_maps_glue M' A U g hEt hCovM dLoc hAgree
  -- Compare the two routes from a chart to A using the square over M'.
  have hChart (a : M' ⟶ A) (i : I) (T : Scheme.{u})
      (z : (W i).toSchPseudofunctor.obj ⟨op T⟩) :
      Pseudofunctor.ofPresheaf.objEquiv (op T)
        ((((f i).vcomp (π'.vcomp (ofPresheafHom a.hom))).app ⟨op T⟩).toFunctor.obj z) =
      Pseudofunctor.ofPresheaf.objEquiv (op T)
        ((((w i).vcomp (ofPresheafHom (g i ≫ a).hom)).app ⟨op T⟩).toFunctor.obj z) := by
    let _ : Category (StackInGroupoids.Hom (W i) (ofAlgSpace M')) :=
      Pseudofunctor.StrongTrans.homCategory
    obtain ⟨cell⟩ := (hCart i).twoCell
    have hcell : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((f i).vcomp π') ((w i).vcomp (ofPresheafHom (g i).hom))) := ⟨cell.hom.as⟩
    have he := modification_pointwise_iff.mp hcell T z
    exact congrArg (a.hom.app (op T)) he
  have hMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π'.vcomp (ofPresheafHom d.hom)) h) := by
    apply stack_modification_of_cartesian_etale_cover π' U g hEt hCovM W f w hCart
    intro i
    apply modification_pointwise_iff.mpr
    intro T z
    have hi : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((w i).vcomp (ofPresheafHom (g i ≫ d).hom)) ((f i).vcomp h)) := by
      rw [hd i]
      exact hdLoc i
    exact (hChart d i T z).trans (modification_pointwise_iff.mp hi T z)
  refine ⟨d, hMod, fun d' hMod' => hUnique d' ?_⟩
  intro i
  apply (hLoc i).choose_spec.2
  apply modification_pointwise_iff.mpr
  intro T z
  exact (hChart d' i T z).symm.trans
    (modification_pointwise_iff.mp hMod' T (((f i).app ⟨op T⟩).toFunctor.obj z))

end HodgeAtoms.Stack
