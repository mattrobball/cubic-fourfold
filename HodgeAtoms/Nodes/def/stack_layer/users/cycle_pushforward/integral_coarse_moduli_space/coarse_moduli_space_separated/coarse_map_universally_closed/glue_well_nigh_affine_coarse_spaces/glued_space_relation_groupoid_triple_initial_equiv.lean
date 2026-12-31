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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_unique
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The fibre product of the double chart with the pullback chart over the first
chart is hit by the triple chart: in the situation of the relation-chart step, given the
pairwise chart map for `(i, j)` and the triple map to the pullback chart with its three
projection compatibilities, there is a morphism from the triple fibre product to the
2-fibre product of the double chart and the pullback chart over `M i j`, compatible with
both projections, and it is an equivalence of groupoids over every scheme. Pointwise this
is the point characterisation for the pair
`(j, k)` applied to the middle point and the second chart point. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_equiv"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_equiv (X : StackInGroupoids.{u})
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
    {i j k : I}
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (hψij_i : Nonempty (Pseudofunctor.StrongTrans.Modification
      (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))
    (hψij_j : Nonempty (Pseudofunctor.StrongTrans.Modification
      (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))))
    (C : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))
      (schemeStack (pullback (mj i j) (mi j k))).toSchPseudofunctor)
    (hC_i : Nonempty (Pseudofunctor.StrongTrans.Modification
      (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k) ≫ mi i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i)))))
    (hC_j : Nonempty (Pseudofunctor.StrongTrans.Modification
      (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k) ≫ mj i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j)))))
    (hC_k : Nonempty (Pseudofunctor.StrongTrans.Modification
      (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pullback.snd (mj i j) (mi j k) ≫ mj j k)).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp (w k)))) :
    ∃ e : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)) (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom)),
      (∀ T : Scheme.{u}, ((e.app ⟨op T⟩).toFunctor).IsEquivalence) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (e.vcomp (TauCeti.Stack.twoFiberProduct.fst ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom))) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (e.vcomp (TauCeti.Stack.twoFiberProduct.snd ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom))) C) := by
  -- Pointwise equations from the given modifications.
  have hψi : ∀ (T : Scheme.{u})
      (d : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op T⟩),
      pt (yoneda.obj (M i j)) (((ψij).app ⟨op T⟩).toFunctor.obj d) ≫ mi i j =
        pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj d.fst) := by
    intro T d
    have h := modification_pointwise_iff.mp hψij_i T d
    change (AlgSpace.ofScheme.map (mi i j)).hom.app (op T)
        (pt (yoneda.obj (M i j)) (((ψij).app ⟨op T⟩).toFunctor.obj d)) =
      pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj d.fst) at h
    rw [AlgSpace.ofScheme_map_hom] at h
    exact h
  have hψj : ∀ (T : Scheme.{u})
      (d : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op T⟩),
      pt (yoneda.obj (M i j)) (((ψij).app ⟨op T⟩).toFunctor.obj d) ≫ mj i j =
        pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj d.snd) := by
    intro T d
    have h := modification_pointwise_iff.mp hψij_j T d
    change (AlgSpace.ofScheme.map (mj i j)).hom.app (op T)
        (pt (yoneda.obj (M i j)) (((ψij).app ⟨op T⟩).toFunctor.obj d)) =
      pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj d.snd) at h
    rw [AlgSpace.ofScheme_map_hom] at h
    exact h
  have hCi : ∀ (T : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj
        ⟨op T⟩),
      pt (yoneda.obj (pullback (mj i j) (mi j k)))
          (((C).app ⟨op T⟩).toFunctor.obj y) ≫
          (pullback.fst (mj i j) (mi j k) ≫ mi i j) =
        pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst.fst) := by
    intro T y
    have h := modification_pointwise_iff.mp hC_i T y
    change (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k) ≫ mi i j)).hom.app (op T)
        (pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C).app ⟨op T⟩).toFunctor.obj y)) =
      pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst.fst) at h
    rw [AlgSpace.ofScheme_map_hom] at h
    exact h
  have hCj : ∀ (T : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj
        ⟨op T⟩),
      pt (yoneda.obj (pullback (mj i j) (mi j k)))
          (((C).app ⟨op T⟩).toFunctor.obj y) ≫
          (pullback.fst (mj i j) (mi j k) ≫ mj i j) =
        pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.fst.snd) := by
    intro T y
    have h := modification_pointwise_iff.mp hC_j T y
    change (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k) ≫ mj i j)).hom.app (op T)
        (pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C).app ⟨op T⟩).toFunctor.obj y)) =
      pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.fst.snd) at h
    rw [AlgSpace.ofScheme_map_hom] at h
    exact h
  have hCk : ∀ (T : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj
        ⟨op T⟩),
      pt (yoneda.obj (pullback (mj i j) (mi j k)))
          (((C).app ⟨op T⟩).toFunctor.obj y) ≫
          (pullback.snd (mj i j) (mi j k) ≫ mj j k) =
        pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y.snd) := by
    intro T y
    have h := modification_pointwise_iff.mp hC_k T y
    change (AlgSpace.ofScheme.map (pullback.snd (mj i j) (mi j k) ≫ mj j k)).hom.app (op T)
        (pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C).app ⟨op T⟩).toFunctor.obj y)) =
      pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y.snd) at h
    rw [AlgSpace.ofScheme_map_hom] at h
    exact h
  -- The pairwise chart point of a triple point equals the first pullback component of its
  -- triple chart point, by joint monicity over `U i` and `U j`.
  have hpt_eq : ∀ (T : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj
        ⟨op T⟩),
      pt (yoneda.obj (M i j)) (((ψij).app ⟨op T⟩).toFunctor.obj y.fst) =
        pt (yoneda.obj (pullback (mj i j) (mi j k))) (((C).app ⟨op T⟩).toFunctor.obj y) ≫
          pullback.fst (mj i j) (mi j k) := by
    intro T y
    apply (het i j).2.2.right_cancellation
    · rw [hψi T y.fst, Category.assoc, hCi T y]
    · rw [hψj T y.fst, Category.assoc, hCj T y]
  -- The invertible modification between the two composites to `M i j`.
  let eiso : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k) ≫ ψij ≅
      C ≫ HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom :=
    Pseudofunctor.StrongTrans.isoMk
      (fun (X : LocallyDiscrete Scheme.{u}ᵒᵖ) ↦ Cat.Hom.isoMk (NatIso.ofComponents
        (fun y ↦ Pseudofunctor.ofPresheaf.isoMk (hpt_eq X.as.unop y))
        (fun φ ↦ by
          have hd : IsDiscrete
              ((Pseudofunctor.toOplax (schemeStack (M i j)).toSchPseudofunctor).obj X) :=
            StackInGroupoids.isDiscrete_ofSheaf_obj _ _
          exact Subsingleton.elim _ _)))
      (fun {a b} f ↦ by ext y; exact Discrete.hom_eq)
  let e : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom)) :=
    TauCeti.Stack.twoFiberProduct.lift ψij
      (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)) C eiso
  refine ⟨e, ?_, ?_, ?_⟩
  · intro T
    have hv' : ∀ i, IsRepresentableWith
        (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v i) := by
      intro i
      refine ⟨(schemeStack (V i)).isGroupoid, (W i).isGroupoid, fun T t ↦ ?_⟩
      obtain ⟨R, Z, e, p, he, h1, h2, h3, h4⟩ := hv i T t
      exact ⟨R, Z, e, p, he, h1, h2, h3, h4⟩
    have hdM : IsDiscrete ((schemeStack (M i j)).toSchPseudofunctor.obj ⟨op T⟩) :=
      StackInGroupoids.isDiscrete_ofSheaf_obj _ _
    have hdP : IsDiscrete
        ((schemeStack (pullback (mj i j) (mi j k))).toSchPseudofunctor.obj ⟨op T⟩) :=
      StackInGroupoids.isDiscrete_ofSheaf_obj _ _
    constructor
    · -- Faithful: the `W k` component is determined by its `X` image, by stabiliser
      -- preservation.
      refine ⟨?_⟩
      intro y y' φ ψ h
      have hfst : φ.fst = ψ.fst := by
        have h' := congrArg CategoricalPullback.Hom.fst h
        exact h'
      have hwφ : ((f i).app ⟨op T⟩).toFunctor.map φ.fst.fst ≫ y'.iso.hom =
          y.iso.hom ≫ ((f k).app ⟨op T⟩).toFunctor.map φ.snd := φ.w
      have hwψ : ((f i).app ⟨op T⟩).toFunctor.map ψ.fst.fst ≫ y'.iso.hom =
          y.iso.hom ≫ ((f k).app ⟨op T⟩).toFunctor.map ψ.snd := ψ.w
      have hfk : ((f k).app ⟨op T⟩).toFunctor.map φ.snd =
          ((f k).app ⟨op T⟩).toFunctor.map ψ.snd := by
        apply (cancel_epi y.iso.hom).mp
        rw [← hwφ, ← hwψ, hfst]
      have hsnd : φ.snd = ψ.snd :=
        glueWellNighAffine_localComparison_full_affine_liftX_unique (f k) (hf_stab k)
          (op T) y.snd y'.snd φ.snd ψ.snd hfk
      exact CategoricalPullback.hom_ext hfst hsnd
    · -- Full: lift the determined `X` morphism to `W k` by the local comparison, using
      -- that the two `W k` points have the same coarse point.
      refine ⟨?_⟩
      intro y y' θ
      have hptC : pt (yoneda.obj (pullback (mj i j) (mi j k)))
            (((C).app ⟨op T⟩).toFunctor.obj y) =
          pt (yoneda.obj (pullback (mj i j) (mi j k)))
            (((C).app ⟨op T⟩).toFunctor.obj y') :=
        hom_eq _ θ.snd
      have hptk : pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y.snd) =
          pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y'.snd) := by
        rw [← hCk T y, ← hCk T y', hptC]
      obtain ⟨γ, hγf, -⟩ :=
        glueWellNighAffine_localComparison_full X hX (W k) (hW k) (V k) (hV k) (v k) (hv' k)
          (f k) (hf_et k) (hf_sep k) (hf_stab k) (U k) (hU k) (w k) (hw_init k)
          (op T) y.snd y'.snd
          (y.iso.inv ≫ ((f i).app ⟨op T⟩).toFunctor.map θ.fst.fst ≫ y'.iso.hom)
          (homOfEq (yoneda.obj (U k)) hptk)
      have hγf' : ((f k).app ⟨op T⟩).toFunctor.map γ =
          y.iso.inv ≫ ((f i).app ⟨op T⟩).toFunctor.map θ.fst.fst ≫ y'.iso.hom := hγf
      have hw : ((f i).app ⟨op T⟩).toFunctor.map θ.fst.fst ≫ y'.iso.hom =
          y.iso.hom ≫ ((f k).app ⟨op T⟩).toFunctor.map γ := by
        simp only [hγf', Iso.hom_inv_id_assoc]
        exact rfl
      refine ⟨{ fst := θ.fst, snd := γ, w := hw }, ?_⟩
      apply CategoricalPullback.hom_ext
      · rfl
      · exact Subsingleton.elim _ _
    · -- Essentially surjective: the second chart point over `U j` gives a `W k` point by
      -- the point characterisation for `(j, k)`.
      refine ⟨?_⟩
      intro z
      have hptz : pt (yoneda.obj (M i j)) (((ψij).app ⟨op T⟩).toFunctor.obj z.fst) =
          pt (yoneda.obj (pullback (mj i j) (mi j k))) z.snd ≫
            pullback.fst (mj i j) (mi j k) :=
        hom_eq _ z.iso.hom
      have h1i : (pt (yoneda.obj (pullback (mj i j) (mi j k))) z.snd ≫
            pullback.fst (mj i j) (mi j k)) ≫ mi i j =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z.fst.fst) := by
        rw [← hptz]
        exact hψi T z.fst
      have h1j : (pt (yoneda.obj (pullback (mj i j) (mi j k))) z.snd ≫
            pullback.fst (mj i j) (mi j k)) ≫ mj i j =
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj z.fst.snd) := by
        rw [← hptz]
        exact hψj T z.fst
      have h2j : (pt (yoneda.obj (pullback (mj i j) (mi j k))) z.snd ≫
            pullback.snd (mj i j) (mi j k)) ≫ mi j k =
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj z.fst.snd) := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        exact h1j
      obtain ⟨zk, e_jk, hzk⟩ := (hchar j k T z.fst.snd
        ((pt (yoneda.obj (pullback (mj i j) (mi j k))) z.snd ≫
          pullback.snd (mj i j) (mi j k)) ≫ mj j k)).mpr
        ⟨pt (yoneda.obj (pullback (mj i j) (mi j k))) z.snd ≫
          pullback.snd (mj i j) (mi j k), h2j, rfl⟩
      have hCeq : pt (yoneda.obj (pullback (mj i j) (mi j k)))
            (((C).app ⟨op T⟩).toFunctor.obj ⟨z.fst, zk, z.fst.iso.trans e_jk⟩) =
          pt (yoneda.obj (pullback (mj i j) (mi j k))) z.snd := by
        apply pullback.hom_ext
        · apply (het i j).2.2.right_cancellation
          · trans pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z.fst.fst)
            · rw [Category.assoc]
              exact hCi T _
            · exact h1i.symm
          · trans pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj z.fst.snd)
            · rw [Category.assoc]
              exact hCj T _
            · exact h1j.symm
        · apply (het j k).2.2.right_cancellation
          · trans pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj z.fst.snd)
            · rw [Category.assoc, ← pullback.condition]
              exact hCj T _
            · exact h2j.symm
          · trans pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj zk)
            · rw [Category.assoc]
              exact hCk T _
            · exact hzk
      refine ⟨⟨z.fst, zk, z.fst.iso.trans e_jk⟩, ⟨?_⟩⟩
      exact CategoricalPullback.mkIso (Iso.refl _)
        (Pseudofunctor.ofPresheaf.isoMk hCeq) (Subsingleton.elim _ _)
  · exact ⟨(TauCeti.Stack.twoFiberProduct.liftCompFst ψij
      (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)) C eiso).hom.as⟩
  · exact ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd ψij
      (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)) C eiso).hom.as⟩

end HodgeAtoms.Stack
