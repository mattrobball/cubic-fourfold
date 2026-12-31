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
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.modification_symm_of_presheaf_codomain

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u
/-- Saturated-piece coarse data for the double chart: in the setting of
`glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift`
(the same hypotheses), the scheme `S` representing `V i ×_{W i} (W i ×_X W j)` from
`glue_wellNighAffine_coarseSpaces_relationChartPresentation` is covered by saturated affine
opens `A k` cutting out open substacks `O k` of the double chart, and each piece has an
affine coarse scheme `U k` (initial morphism `w k`, integral surjective `q k : A k ⟶ U k`
from `wellNighAffine_coarse_affine`, upgraded by
`wellNighAffine_coarse_among_spaces`) together with a comparison morphism
`d k : U k ⟶ M i j` compatible with `c` through `o k` and `w k`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_coarse"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceCoarse (X : StackInGroupoids.{u})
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
    (c : ∀ i j, Pseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (hEt : ∀ i j, Etale (mi i j) ∧ Etale (mj i j))
    (hInit : ∀ i j (A : AlgSpace.{u})
      (ψ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c i j).vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ))
    (hTriI : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))
    (hTriJ : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j)))) :
    ∀ i j, ∃ (S : Scheme.{u}) (qS : S ⟶ V i)
      (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack (f i) (f j)))
      (Idx : Type u) (A : Idx → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
      (ι : ∀ k, A k ⟶ S)
      (O : Idx → StackInGroupoids.{u})
      (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack (f i) (f j)))
      (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
      (U : Idx → Scheme.{u})
      (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
      (q : ∀ k, A k ⟶ U k) (d : ∀ k, U k ⟶ M i j),
      Etale qS ∧
      IsSeparated qS ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (s.vcomp (TauCeti.Stack.twoFiberProduct.fst (f i) (f j)))
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map qS)).vcomp (v i))) ∧
      (∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j))),
        ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
      (∀ k, IsOpenImmersion (ι k)) ∧
      (∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x) ∧
      (∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
        Nonempty
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp s).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp s).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ((∃ w' : T ⟶ A k, w' ≫ ι k = u₁) ↔ ∃ w' : T ⟶ A k, w' ≫ ι k = u₂)) ∧
      (∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ι k))) (o k) s) ∧
      (∀ k (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j))),
        ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
          (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) ∧
      (∀ k (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (O k)),
        ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
          (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
      (∀ k, IsAlgebraicStack (O k) ∧ IsAffine (U k)) ∧
      (∀ k (B : AlgSpace.{u}) (h : StackInGroupoids.Hom (O k) (ofAlgSpace B)),
        ∃! δ : AlgSpace.ofScheme.obj (U k) ⟶ B,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h)) ∧
      (∀ k, Surjective (q k)) ∧
      (∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((a k).vcomp (w k)) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (q k))))) ∧
      (∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((o k).vcomp (c i j))
        ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (d k)))))) := by
  classical
  intro i j
  obtain ⟨S, qS, hqS_et, hqS_sep, s, hmodfst, hreps_s, Idx, Ak, hAk, ιk,
      hιopen, hιcov, hsat, Ok, ok, ak, hcart, horeps, hareps⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation X W V hV v hv f hf_et hf_sep i j
  have hDalg : IsAlgebraicStack (twoFibreProductStack (f i) (f j)) :=
    twoFibreProduct_isAlgebraicStack (f i) (f j) (hW i) hX (hW j)
  have hOk : ∀ k, IsAlgebraicStack (Ok k) := by
    intro k
    apply isAlgebraicStack_of_open_substack (ok k) hDalg
    refine ⟨(Ok k).isGroupoid, (twoFibreProductStack (f i) (f j)).isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, he, hp⟩ := horeps k T t
    exact ⟨R, Z, e, p, he, hp⟩
  have hpiece : ∀ k, ∃ (Uk : Scheme.{u})
      (wk : StackInGroupoids.Hom (Ok k) (schemeStack Uk)) (qk : Ak k ⟶ Uk)
      (dk : Uk ⟶ M i j),
      IsAffine Uk ∧ Surjective qk ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ak k).vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ok k).vcomp (c i j))
        ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map dk)))) ∧
      (∀ (B : AlgSpace.{u}) (h : StackInGroupoids.Hom (Ok k) (ofAlgSpace B)),
        ∃! δ : AlgSpace.ofScheme.obj Uk ⟶ B,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h)) := by
    intro k
    obtain ⟨Uk, wk, qk, hUk, hqint, hmod, hinit⟩ :=
      wellNighAffine_coarse_affine (Ok k) (hOk k) (Ak k) (hAk k) (ak k) (hareps k)
    have hvrep : IsRepresentableWith
        (fun X T (g : X ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ X) (p : Z ⟶ T),
            e.hom ≫ g = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (ak k) :=
      ⟨(schemeStack (Ak k)).isGroupoid, (Ok k).isGroupoid, fun T t => by
        obtain ⟨R, Z, e, p, h⟩ := hareps k T t
        exact ⟨R, Z, e, p, h⟩⟩
    have haff : ∀ (A' : Scheme.{u}) (_hA' : IsAffine A')
        (h : StackInGroupoids.Hom (Ok k) (schemeStack A')),
        ∃! d' : Uk ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))) h) := by
      intro A' _ h
      obtain ⟨δ, hδ, hδuniq⟩ := hinit (AlgSpace.ofScheme.obj A') h
      let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
      refine ⟨FF.preimage δ, ?_, ?_⟩
      · obtain ⟨μ⟩ := hδ
        have hdmap : AlgSpace.ofScheme.map (FF.preimage δ) = δ := FF.map_preimage δ
        have hdhom : δ.hom = yoneda.map (FF.preimage δ) := by
          rw [← hdmap]
          simpa using AlgSpace.ofScheme_map_hom (FF.preimage δ)
        rw [hdhom] at μ
        exact ⟨μ⟩
      · intro d' hd'
        obtain ⟨μ⟩ := hd'
        have hδ' : Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map d').hom)) h) := by
          rw [AlgSpace.ofScheme_map_hom d']
          exact ⟨μ⟩
        obtain ⟨μδ⟩ := hδ'
        have hmap : AlgSpace.ofScheme.map d' = δ := hδuniq _ ⟨μδ⟩
        calc d' = FF.preimage (AlgSpace.ofScheme.map d') := (FF.preimage_map d').symm
          _ = FF.preimage δ := congrArg FF.preimage hmap
    have hqsurj : Surjective qk :=
      wellNighAffine_coarse_spaces_q_surjective (Ok k) (hOk k) (Ak k) (hAk k) (ak k) hvrep
        Uk wk qk hUk hqint hmod haff
    obtain ⟨δ, hδ, -⟩ := hinit (AlgSpace.ofScheme.obj (M i j)) ((ok k).vcomp (c i j))
    let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
    refine ⟨Uk, wk, qk, FF.preimage δ, hUk, hqsurj, hmod, ?_, hinit⟩
    obtain ⟨μ⟩ := hδ
    have hdmap : AlgSpace.ofScheme.map (FF.preimage δ) = δ := FF.map_preimage δ
    have hdhom : δ.hom = yoneda.map (FF.preimage δ) := by
      rw [← hdmap]
      simpa using AlgSpace.ofScheme_map_hom (FF.preimage δ)
    rw [hdhom] at μ
    exact @strongTransModification_symm_ofPresheaf _
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (M i j))) (yoneda.obj (M i j)) _ _ μ
  choose Uk wk qk dk hUk hqsurj hmodawq hmodocwd hinitw using hpiece
  exact ⟨S, qS, s, Idx, Ak, hAk, ιk, Ok, ok, ak, Uk, wk, qk, dk,
    hqS_et, hqS_sep, hmodfst, hreps_s, hιopen, hιcov, hsat, hcart, horeps, hareps,
    fun k => ⟨hOk k, hUk k⟩, hinitw, hqsurj, hmodawq, hmodocwd⟩

end HodgeAtoms.Stack
