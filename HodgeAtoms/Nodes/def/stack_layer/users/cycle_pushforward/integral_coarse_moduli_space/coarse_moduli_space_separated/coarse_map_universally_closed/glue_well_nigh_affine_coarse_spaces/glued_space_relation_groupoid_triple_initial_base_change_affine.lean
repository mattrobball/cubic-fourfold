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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change_affine_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Affine-base case of the base change step: in the situation of the relation-chart step,
given the initial pairwise chart map for `(i, j)`, an affine scheme `B` and an etale morphism
`b : B -> M i j`, the second projection from the 2-fibre product of the double chart and `B`
over `M i j` to `B` is initial among morphisms from that fibre product to algebraic spaces.
This is the affine-base form of stability of the coarse chart map under etale base change
(Stacks Project, Theorem 106.13.9, Tag 0DUT): over an affine base the presentation-and-descent
machine for a well-nigh affine stack applies to the pulled-back double chart. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine (X : StackInGroupoids.{u})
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
          r ≫ mj i j = uⱼ)
    {i j : I}
    {B : Scheme.{u}} (hB : IsAffine B) {b : B ⟶ M i j} (hb : Etale b)
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (hψij_init : ∀ (A : AlgSpace.{u})
      (h : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! d : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∀ (A : AlgSpace.{u})
      (θ : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map b).hom))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj B ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map b).hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ.hom)) θ) := by
  classical
  intro A θ
  obtain ⟨P, hP, _p1, vS, hFalg, hvS, -⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_presentation
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
      (b := b) hB ψij hψij_init
  obtain ⟨U', w', _q', hU'aff, _hq', _hqmod, hw'init⟩ :=
    wellNighAffine_coarse_affine _ hFalg P hP vS hvS
  obtain ⟨φ1, hφ1mod, -⟩ := hw'init (AlgSpace.ofScheme.obj B)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
      (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
  obtain ⟨e, hemod, -⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
      hB hb ψij hψij_init U' hU'aff w'
  obtain ⟨d', hd'mod, hd'uniq⟩ := hw'init A θ
  refine ⟨AlgSpace.ofScheme.map e ≫ d', ?_, ?_⟩
  · apply modification_pointwise_iff.mpr
    intro T x
    have h1 : pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op T⟩).toFunctor.obj x) ≫ e =
        pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x) :=
      modification_pointwise_iff.mp hemod T x
    have h2 : d'.hom.app (op T) (pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x)) =
        pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x) :=
      modification_pointwise_iff.mp hd'mod T x
    have hφ : (AlgSpace.ofScheme.map e ≫ d').hom =
        (AlgSpace.ofScheme.map e).hom ≫ d'.hom := rfl
    rw [hφ]
    show d'.hom.app (op T)
        (pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op T⟩).toFunctor.obj x) ≫ e) =
      pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x)
    exact (congrArg (d'.hom.app (op T)) h1).trans h2
  · intro φ' hφ'
    have hstep : φ1 ≫ φ' = d' := by
      apply hd'uniq
      apply modification_pointwise_iff.mpr
      intro T x
      have ha : φ1.hom.app (op T) (pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x)) =
          pt (yoneda.obj B)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
              ⟨op T⟩).toFunctor.obj x) :=
        modification_pointwise_iff.mp hφ1mod T x
      have hb : φ'.hom.app (op T)
            (pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op T⟩).toFunctor.obj x)) =
          pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x) :=
        modification_pointwise_iff.mp hφ' T x
      have hcomp : (φ1 ≫ φ').hom = φ1.hom ≫ φ'.hom := rfl
      rw [hcomp]
      show φ'.hom.app (op T)
          (φ1.hom.app (op T) (pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x))) =
        pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x)
      exact (congrArg (φ'.hom.app (op T)) ha).trans hb
    have heφ1 : AlgSpace.ofScheme.map e ≫ φ1 = 𝟙 (AlgSpace.ofScheme.obj B) := by
      obtain ⟨eB0, -, huniqB⟩ :=
        glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial
          X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
          hB hb ψij hψij_init B hB
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
      have heBmod : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (φ1.hom.app (op B) e))))
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))) := by
        apply modification_pointwise_iff.mpr
        intro T x
        have h1 : pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op T⟩).toFunctor.obj x) ≫ e =
            pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x) :=
          modification_pointwise_iff.mp hemod T x
        have ha : φ1.hom.app (op T) (pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x)) =
            pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op T⟩).toFunctor.obj x) :=
          modification_pointwise_iff.mp hφ1mod T x
        show pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op T⟩).toFunctor.obj x) ≫ φ1.hom.app (op B) e =
            pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op T⟩).toFunctor.obj x)
        have hnat := φ1.hom.naturality_apply
          (pt (yoneda.obj B)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
              ⟨op T⟩).toFunctor.obj x)).op e
        rw [← h1] at ha
        exact hnat.symm.trans ha
      have hidmod : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 B))))
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))) := by
        apply modification_pointwise_iff.mpr
        intro T x
        show pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op T⟩).toFunctor.obj x) ≫ 𝟙 B =
            pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op T⟩).toFunctor.obj x)
        simp
      have heB : φ1.hom.app (op B) e = 𝟙 B :=
        (huniqB _ heBmod).trans (huniqB _ hidmod).symm
      apply (AlgSpace.homFromSchemeEquiv B (AlgSpace.ofScheme.obj B)).injective
      rw [AlgSpace.homFromSchemeEquiv_apply, AlgSpace.homFromSchemeEquiv_apply]
      show φ1.hom.app (op B) e = 𝟙 B
      exact heB
    calc φ' = (AlgSpace.ofScheme.map e ≫ φ1) ≫ φ' := by rw [heφ1, CategoryTheory.Category.id_comp]
      _ = AlgSpace.ofScheme.map e ≫ (φ1 ≫ φ') := CategoryTheory.Category.assoc _ _ _
      _ = AlgSpace.ofScheme.map e ≫ d' := by rw [hstep]

end HodgeAtoms.Stack
