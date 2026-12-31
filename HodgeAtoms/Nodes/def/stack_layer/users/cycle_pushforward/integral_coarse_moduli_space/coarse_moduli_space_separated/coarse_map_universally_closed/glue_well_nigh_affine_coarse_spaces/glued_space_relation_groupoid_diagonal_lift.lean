module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Every map to a coarse chart lifts to the corresponding stack after an integral
surjective base change. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_diagonal_lift"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_diagonalLift (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : I → I → Scheme.{u}) (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
    (het : ∀ i j, Etale (mi i j) ∧ Etale (mj i j) ∧ JointlyMono₂ (mi i j) (mj i j))
    (hchar : ∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ r : T ⟶ M i j,
          r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          r ≫ mj i j = uⱼ) :
    ∀ (i : I) (T : Scheme.{u}) (a : T ⟶ U i),
      ∃ (Z : Scheme.{u}) (p : Z ⟶ T),
        IsIntegralHom p ∧ Surjective p ∧
        ∃ z : (W i).toSchPseudofunctor.obj ⟨op Z⟩,
          pt (yoneda.obj (U i)) (((w i).app ⟨op Z⟩).toFunctor.obj z) = p ≫ a := by
  intro i T a
  let x := ((v i).app ⟨op (V i)⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 (V i))))
  let q := pt (yoneda.obj (U i)) (((w i).app ⟨op (V i)⟩).toFunctor.obj x)
  obtain ⟨U₀, w₀, q₀, hU₀, hq₀, hmod, hinit₀⟩ :=
    wellNighAffine_coarse_affine (W i) (hW i) (V i) (hV i) (v i) (hv i)
  have hv' : IsRepresentableWith
      (fun Y T g => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ g = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v i) :=
    ⟨(schemeStack (V i)).isGroupoid, (W i).isGroupoid, hv i⟩
  have haff : ∀ (A : Scheme.{u}) (_ : IsAffine A)
      (h : StackInGroupoids.Hom (W i) (schemeStack A)),
      ∃! d : U₀ ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
        (w₀.vcomp (ofPresheafHom (yoneda.map d))) h) := by
    intro A _ h
    obtain ⟨d, hd, huniq⟩ := hinit₀ (AlgSpace.ofScheme.obj A) h
    let e := AlgSpace.ofScheme.preimage d
    have he : AlgSpace.ofScheme.map e = d := Functor.map_preimage _ _
    refine ⟨e, ?_, ?_⟩
    · rw [← he] at hd
      exact hd
    · intro e' he'
      apply AlgSpace.ofScheme.map_injective
      rw [he]
      apply huniq
      exact he'
  have hsurj₀ := wellNighAffine_coarse_spaces_q_surjective
    (W i) (hW i) (V i) (hV i) (v i) hv' U₀ w₀ q₀ hU₀ hq₀ hmod haff
  have hq : IsIntegralHom q ∧ Surjective q := by
    obtain ⟨d, hd, _⟩ := hinit₀ (AlgSpace.ofScheme.obj (U i)) (w i)
    obtain ⟨d', hd', _⟩ := hw_init i (AlgSpace.ofScheme.obj U₀) w₀
    let e := AlgSpace.ofScheme.preimage d
    let e' := AlgSpace.ofScheme.preimage d'
    have he : AlgSpace.ofScheme.map e = d := Functor.map_preimage _ _
    have he' : AlgSpace.ofScheme.map e' = d' := Functor.map_preimage _ _
    rw [← he] at hd
    rw [← he'] at hd'
    have hp (T : Scheme.{u}) (y : (W i).toSchPseudofunctor.obj ⟨op T⟩) :
        pt (yoneda.obj U₀) ((w₀.app ⟨op T⟩).toFunctor.obj y) ≫ e =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y) :=
      modification_pointwise_iff.mp hd T y
    have hp' (T : Scheme.{u}) (y : (W i).toSchPseudofunctor.obj ⟨op T⟩) :
        pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y) ≫ e' =
          pt (yoneda.obj U₀) ((w₀.app ⟨op T⟩).toFunctor.obj y) :=
      modification_pointwise_iff.mp hd' T y
    have he_inv : e ≫ e' = 𝟙 U₀ := by
      obtain ⟨d₀, _, huniq⟩ := haff U₀ hU₀ w₀
      refine (huniq _ ?_).trans (huniq _ ?_).symm
      · apply modification_pointwise_iff.mpr
        intro T y
        change pt (yoneda.obj U₀) ((w₀.app ⟨op T⟩).toFunctor.obj y) ≫ (e ≫ e') =
          pt (yoneda.obj U₀) ((w₀.app ⟨op T⟩).toFunctor.obj y)
        rw [← Category.assoc, hp T y, hp' T y]
      · apply modification_pointwise_iff.mpr
        intro T y
        change _ ≫ 𝟙 U₀ = _
        exact Category.comp_id _
    have hinv_e : e' ≫ e = 𝟙 (U i) := by
      obtain ⟨d₀, _, huniq⟩ := hw_init i (AlgSpace.ofScheme.obj (U i)) (w i)
      apply AlgSpace.ofScheme.map_injective
      refine (huniq _ ?_).trans (huniq _ ?_).symm
      · change Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (ofPresheafHom (yoneda.map (e' ≫ e)))) (w i))
        apply modification_pointwise_iff.mpr
        intro T y
        change pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y) ≫ (e' ≫ e) =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y)
        rw [← Category.assoc, hp' T y, hp T y]
      · change Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (ofPresheafHom (yoneda.map (𝟙 (U i))))) (w i))
        apply modification_pointwise_iff.mpr
        intro T y
        change _ ≫ 𝟙 (U i) = _
        exact Category.comp_id _
    let E : U₀ ≅ U i := ⟨e, e', he_inv, hinv_e⟩
    have hx₀ : pt (yoneda.obj U₀) ((w₀.app ⟨op (V i)⟩).toFunctor.obj x) = q₀ := by
      have h := modification_pointwise_iff.mp hmod (V i) (ULift.up (Discrete.mk (𝟙 (V i))))
      change pt (yoneda.obj U₀) ((w₀.app ⟨op (V i)⟩).toFunctor.obj x) =
        𝟙 (V i) ≫ q₀ at h
      rwa [Category.id_comp] at h
    have hcompare : q₀ ≫ E.hom = q := by
      change q₀ ≫ e = _
      rw [← hx₀, hp]
    have hIso : IsIso E.hom := E.isIso_hom
    have hIntE : IsIntegralHom E.hom := inferInstance
    have hSurjE : Surjective E.hom := inferInstance
    rw [← hcompare]
    exact ⟨MorphismProperty.comp_mem (@IsIntegralHom) q₀ E.hom hq₀ hIntE,
      ⟨hSurjE.surj.comp hsurj₀.surj⟩⟩
  have : IsIntegralHom q := hq.1
  have : Surjective q := hq.2
  refine ⟨pullback q a, pullback.snd q a, inferInstance, inferInstance, ?_⟩
  let g := pullback.fst q a
  refine ⟨((W i).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x, ?_⟩
  have hnat := (Cat.Hom.toNatIso ((w i).naturality g.op.toLoc)).app x
  have hpt := hom_eq (yoneda.obj (U i)) hnat.hom
  exact hpt.trans (pullback.condition (f := q) (g := a))

end HodgeAtoms.Stack
