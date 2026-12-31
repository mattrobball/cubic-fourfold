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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_flip

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_section
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_composition

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The groupoid data on the charts of the gluing theorem: given étale, jointly monic charts with
the point characterization of the relation-chart step, there are sections of the diagonal charts,
flips exchanging the two projections, and compositions over the middle index, each compatible
with the projections. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid (X : StackInGroupoids.{u})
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
    ∃ (e : ∀ i, U i ⟶ M i i) (σ : ∀ i j, M i j ⟶ M j i)
      (c : ∀ i j k, pullback (mj i j) (mi j k) ⟶ M i k),
      (∀ i, e i ≫ mi i i = 𝟙 (U i) ∧ e i ≫ mj i i = 𝟙 (U i)) ∧
      (∀ i j, σ i j ≫ mi j i = mj i j ∧ σ i j ≫ mj j i = mi i j) ∧
      (∀ i j k, c i j k ≫ mi i k = pullback.fst (mj i j) (mi j k) ≫ mi i j ∧
        c i j k ≫ mj i k = pullback.snd (mj i j) (mi j k) ≫ mj j k) := by
  have hE : ∀ i, ∃ e : U i ⟶ M i i, e ≫ mi i i = 𝟙 (U i) ∧ e ≫ mj i i = 𝟙 (U i) :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_section
      X W f U w hw_init M mi mj het hchar
  have hS : ∀ i j, ∃ σ : M i j ⟶ M j i, σ ≫ mi j i = mj i j ∧ σ ≫ mj j i = mi i j :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_flip X hX W hW V hV v hv
      f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
  have hC : ∀ i j k, ∃ c : pullback (mj i j) (mi j k) ⟶ M i k,
      c ≫ mi i k = pullback.fst (mj i j) (mi j k) ≫ mi i j ∧
      c ≫ mj i k = pullback.snd (mj i j) (mi j k) ≫ mj j k :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_composition X hX W hW V hV v hv
      f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
  choose e he using hE
  choose σ hσ using hS
  choose c hc using hC
  exact ⟨e, σ, c, he, hσ, hc⟩

end HodgeAtoms.Stack

