module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The composition of the relation charts: in the situation of the relation-chart step, there
is for each triple of indices a morphism from the pullback of the two charts over the middle
coarse scheme to the outer chart, compatible with the two outer projections. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_composition"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_composition (X : StackInGroupoids.{u})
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
    ∀ i j k, ∃ c : pullback (mj i j) (mi j k) ⟶ M i k,
      c ≫ mi i k = pullback.fst (mj i j) (mi j k) ≫ mi i j ∧
      c ≫ mj i k = pullback.snd (mj i j) (mi j k) ≫ mj j k := by
  intro i j k
  obtain ⟨C, hCinit, hCTriI, hCTriK⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial X hX W hW V hV v hv
      f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar i j k
  obtain ⟨ψ, hψi, hψk⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleMap X hX W hW V hV v hv
      f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar i j k
  obtain ⟨φalg, ⟨μ⟩, -⟩ := hCinit (AlgSpace.ofScheme.obj (M i k)) ψ
  let c : pullback (mj i j) (mi j k) ⟶ M i k := AlgSpace.ofScheme.preimage φalg
  have hc : AlgSpace.ofScheme.map c = φalg := AlgSpace.ofScheme.map_preimage φalg
  have hμpt : ∀ (T : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj
        ⟨op T⟩),
      φalg.hom.app (op T)
          (pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C.app ⟨op T⟩).toFunctor.obj y))) =
        pt (yoneda.obj (M i k)) (((ψ.app ⟨op T⟩).toFunctor.obj y)) := by
    intro T y
    have h := hom_eq (yoneda.obj (M i k)) ((μ.app ⟨op T⟩).toNatTrans.app y)
    have hleft := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj φalg.hom
      (((C.app ⟨op T⟩).toFunctor.obj y))
    exact hleft.symm.trans h
  refine ⟨c, ?_, ?_⟩
  · apply AlgSpace.ofScheme.map_injective
    have heq : φalg ≫ AlgSpace.ofScheme.map (mi i k) =
        AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k) ≫ mi i j) := by
      obtain ⟨_, _, huniq⟩ := hCinit (AlgSpace.ofScheme.obj (U i))
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))
      refine (huniq _ ?_).trans (huniq _ hCTriI).symm
      apply modification_pointwise_iff.mpr
      intro T y
      have hψpt : pt (yoneda.obj (M i k)) (((ψ.app ⟨op T⟩).toFunctor.obj y)) ≫ mi i k =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst.fst) :=
        modification_pointwise_iff.mp hψi T y
      change (φalg ≫ AlgSpace.ofScheme.map (mi i k)).hom.app (op T)
          (pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C.app ⟨op T⟩).toFunctor.obj y))) =
        pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst.fst)
      show (AlgSpace.ofScheme.map (mi i k)).hom.app (op T)
          (φalg.hom.app (op T)
            (pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C.app ⟨op T⟩).toFunctor.obj y)))) =
        pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst.fst)
      rw [hμpt T y, AlgSpace.ofScheme_map_hom]
      exact hψpt
    simpa only [Functor.map_comp, hc] using heq
  · apply AlgSpace.ofScheme.map_injective
    have heq : φalg ≫ AlgSpace.ofScheme.map (mj i k) =
        AlgSpace.ofScheme.map (pullback.snd (mj i j) (mi j k) ≫ mj j k) := by
      obtain ⟨_, _, huniq⟩ := hCinit (AlgSpace.ofScheme.obj (U k))
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          (w k)))
      refine (huniq _ ?_).trans (huniq _ hCTriK).symm
      apply modification_pointwise_iff.mpr
      intro T y
      have hψpt : pt (yoneda.obj (M i k)) (((ψ.app ⟨op T⟩).toFunctor.obj y)) ≫ mj i k =
          pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y.snd) :=
        modification_pointwise_iff.mp hψk T y
      change (φalg ≫ AlgSpace.ofScheme.map (mj i k)).hom.app (op T)
          (pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C.app ⟨op T⟩).toFunctor.obj y))) =
        pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y.snd)
      show (AlgSpace.ofScheme.map (mj i k)).hom.app (op T)
          (φalg.hom.app (op T)
            (pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C.app ⟨op T⟩).toFunctor.obj y)))) =
        pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y.snd)
      rw [hμpt T y, AlgSpace.ofScheme_map_hom]
      exact hψpt
    simpa only [Functor.map_comp, hc] using heq

end HodgeAtoms.Stack
