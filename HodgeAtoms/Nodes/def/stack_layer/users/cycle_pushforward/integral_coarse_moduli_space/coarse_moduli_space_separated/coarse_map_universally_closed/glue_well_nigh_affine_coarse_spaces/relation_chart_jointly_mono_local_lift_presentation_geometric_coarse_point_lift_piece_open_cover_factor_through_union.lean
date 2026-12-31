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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.family_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.object_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_fst_stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_components_iso
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u
 /-- Step of `glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover`:
in the saturated-piece setting, the initial morphism `c` from the double chart to `M i j`
factors through the open subscheme `W` of `M i j` spanned by the images of the comparison
morphisms `d k`, and every point of `W` lies in the image of some `d k`. Proof route: the
pieces `O k` cover the double chart via the finite flat surjective presentation `s` and the
saturated cover of `S` by the `A k` (2-Cartesian squares for the inclusions), so `c`
restricted to each piece factors through the corresponding `d k`; glue over the union of the
open images. In Lean: each `d k` is an open immersion by the `d_open_immersion` step, the pieces
`O k` are representably étale and cover the points of the double chart (via `s`, the cover of `S`
by the `A k`, and the 2-Cartesian squares), so `familyDescent` glues the piece maps to `W`, and
the factorisation is checked on points after pullback to the étale cover. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_factor_through_union"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_factor_through_union (X : StackInGroupoids.{u})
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
    ∀ i j (S : Scheme.{u}) (qS : S ⟶ V i)
      (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack (f i) (f j)))
      (Idx : Type u) (A : Idx → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
      (ι : ∀ k, A k ⟶ S)
      (O : Idx → StackInGroupoids.{u})
      (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack (f i) (f j)))
      (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
      (U : Idx → Scheme.{u})
      (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
      (q : ∀ k, A k ⟶ U k) (d : ∀ k, U k ⟶ M i j),
      Etale qS →
      IsSeparated qS →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (s.vcomp (TauCeti.Stack.twoFiberProduct.fst (f i) (f j)))
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map qS)).vcomp (v i))) →
      (∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j))),
        ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) →
      (∀ k, IsOpenImmersion (ι k)) →
      (∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x) →
      (∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
        Nonempty
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp s).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp s).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ((∃ w' : T ⟶ A k, w' ≫ ι k = u₁) ↔ ∃ w' : T ⟶ A k, w' ≫ ι k = u₂)) →
      (∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ι k))) (o k) s) →
      (∀ k (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j))),
        ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
          (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) →
      (∀ k (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (O k)),
        ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
          (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) →
      (∀ k, IsAlgebraicStack (O k) ∧ IsAffine (U k)) →
      (∀ k (B : AlgSpace.{u}) (h : StackInGroupoids.Hom (O k) (ofAlgSpace B)),
        ∃! δ : AlgSpace.ofScheme.obj (U k) ⟶ B,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h)) →
      (∀ k, Surjective (q k)) →
      (∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((a k).vcomp (w k)) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (q k))))) →
      (∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((o k).vcomp (c i j))
        ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (d k)))))) →
      ∃ (W : (M i j).Opens)
        (cW : Pseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
          (schemeStack W).toSchPseudofunctor),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((cW).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι))) (c i j)) ∧
          (∀ z : (W : Scheme.{u}).carrier, ∃ k, ∃ y : (U k).carrier,
            (d k).base y = W.ι.base z) := by
  intro i j S qS s Idx A hA ι O o a Uk wk qk dk hEtQ hSepQ hcompS hRepS hOpenI hCovS hSat
    hCart hRepO hRepA hOalgU hinitO hqsurj hqa hcompatdk
  classical
  have _ := hX
  have _ := hW
  have _ := hV
  have _ := hv
  have _ := hf_et
  have _ := hf_sep
  have _ := hf_stab
  have _ := hU
  have _ := hw_init
  have _ := hEt
  have _ := hTriI
  have _ := hTriJ
  have _ := hA
  have hdopen : ∀ k, IsOpenImmersion (dk k) := by
    intro k
    have hv_i_rep : IsRepresentableWith
        (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v i) := by
      refine ⟨(schemeStack (V i)).isGroupoid, (W i).isGroupoid, fun T t => ?_⟩
      obtain ⟨R, Z, e, p, h⟩ := hv i T t
      exact ⟨R, Z, e, p, h⟩
    have hv_j_rep : IsRepresentableWith
        (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v j) := by
      refine ⟨(schemeStack (V j)).isGroupoid, (W j).isGroupoid, fun T t => ?_⟩
      obtain ⟨R, Z, e, p, h⟩ := hv j T t
      exact ⟨R, Z, e, p, h⟩
    have hw_i_inj := wellNighAffine_coarse_geometric_injective (W i) (hW i)
      (V i) (hV i) (v i) hv_i_rep (U i) (hU i) (w i) (hw_init i)
    have hw_j_inj := wellNighAffine_coarse_geometric_injective (W j) (hW j)
      (V j) (hV j) (v j) hv_j_rep (U j) (hU j) (w j) (hw_init j)
    have ho_rep : IsRepresentableWith
        (fun Y T (r : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            e.hom ≫ r = yoneda.map p ∧ IsOpenImmersion p) (o k) := by
      refine ⟨(O k).isGroupoid, (twoFibreProductStack (f i) (f j)).isGroupoid,
        fun T t => ?_⟩
      obtain ⟨R, Z, e, p, h⟩ := hRepO k T t
      exact ⟨R, Z, e, p, h⟩
    have ho_et : IsRepresentableWith (HoldsViaSome @Etale) (o k) := by
      apply isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion ho_rep
      intro S T p hp
      haveI := hp
      infer_instance
    have ho_stab : IsStabilizerPreserving (o k) :=
      isStabilizerPreserving_of_isRepresentableOpenImmersion ho_rep
    have hfst_et : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)) :=
      twoFibreProductFst_isRepresentableWith (f i) (f j) (hf_et j)
    have hg_et : IsRepresentableWith (HoldsViaSome @Etale)
        ((o k).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j))) :=
      compositionRepresentableEtale _ _ ho_et hfst_et
    have hfst_stab : IsStabilizerPreserving
        (X := twoFibreProductStack (f i) (f j)) (Y := W i)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)) :=
      twoFibreProduct_fst_isStabilizerPreserving (f i) (f j) (hf_stab j)
    have hg_stab : IsStabilizerPreserving
        ((o k).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j))) := by
      rw [isStabilizerPreserving_iff]
      intro T x
      exact ((isStabilizerPreserving_iff _).mp hfst_stab T
        (((o k).app ⟨op T⟩).toFunctor.obj x)).comp
        ((isStabilizerPreserving_iff _).mp ho_stab T x)
    have hc_inj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (x x' : (twoFibreProductStack (f i) (f j)).toSchPseudofunctor.obj
          ⟨op (Spec (.of K))⟩),
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op (Spec (.of K))⟩).toFunctor.obj x) =
          pt (yoneda.obj (M i j)) (((c i j).app ⟨op (Spec (.of K))⟩).toFunctor.obj x') →
        Nonempty (x ≅ x') := by
      intro K _ _ x x' hx
      have hpt_i : pt (yoneda.obj (U i))
          (((w i).app ⟨op (Spec (.of K))⟩).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x)) =
          pt (yoneda.obj (U i))
          (((w i).app ⟨op (Spec (.of K))⟩).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x')) := by
        have hm := (modification_pointwise_iff.mp (hTriI i j)) (Spec (.of K)) x
        have hm' := (modification_pointwise_iff.mp (hTriI i j)) (Spec (.of K)) x'
        have hcomp : ∀ y, pt (yoneda.obj (U i))
            ((((c i j).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
                ⟨op (Spec (.of K))⟩).toFunctor.obj y) =
            pt (yoneda.obj (M i j)) (((c i j).app ⟨op (Spec (.of K))⟩).toFunctor.obj y) ≫
              mi i j := fun _ => rfl
        calc pt (yoneda.obj (U i))
              (((w i).app ⟨op (Spec (.of K))⟩).toFunctor.obj
                (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).app
                  ⟨op (Spec (.of K))⟩).toFunctor.obj x))
            = pt (yoneda.obj (U i))
              ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
                (w i)).app ⟨op (Spec (.of K))⟩).toFunctor.obj x) := rfl
          _ = pt (yoneda.obj (U i))
              ((((c i j).vcomp
                (HodgeAtoms.Stack.ofPresheafHom
                  (AlgSpace.ofScheme.map (mi i j)).hom)).app
                  ⟨op (Spec (.of K))⟩).toFunctor.obj x) := hm.symm
          _ = pt (yoneda.obj (M i j))
              (((c i j).app ⟨op (Spec (.of K))⟩).toFunctor.obj x) ≫ mi i j := hcomp x
          _ = pt (yoneda.obj (M i j))
              (((c i j).app ⟨op (Spec (.of K))⟩).toFunctor.obj x') ≫ mi i j := by
            rw [hx]
          _ = pt (yoneda.obj (U i))
              ((((c i j).vcomp
                (HodgeAtoms.Stack.ofPresheafHom
                  (AlgSpace.ofScheme.map (mi i j)).hom)).app
                  ⟨op (Spec (.of K))⟩).toFunctor.obj x') := (hcomp x').symm
          _ = pt (yoneda.obj (U i))
              ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
                (w i)).app ⟨op (Spec (.of K))⟩).toFunctor.obj x') := hm'
          _ = pt (yoneda.obj (U i))
              (((w i).app ⟨op (Spec (.of K))⟩).toFunctor.obj
                (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).app
                  ⟨op (Spec (.of K))⟩).toFunctor.obj x')) := rfl
      have hpt_j : pt (yoneda.obj (U j))
          (((w j).app ⟨op (Spec (.of K))⟩).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x)) =
          pt (yoneda.obj (U j))
          (((w j).app ⟨op (Spec (.of K))⟩).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x')) := by
        have hm := (modification_pointwise_iff.mp (hTriJ i j)) (Spec (.of K)) x
        have hm' := (modification_pointwise_iff.mp (hTriJ i j)) (Spec (.of K)) x'
        have hcomp : ∀ y, pt (yoneda.obj (U j))
            ((((c i j).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
                ⟨op (Spec (.of K))⟩).toFunctor.obj y) =
            pt (yoneda.obj (M i j)) (((c i j).app ⟨op (Spec (.of K))⟩).toFunctor.obj y) ≫
              mj i j := fun _ => rfl
        calc pt (yoneda.obj (U j))
              (((w j).app ⟨op (Spec (.of K))⟩).toFunctor.obj
                (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
                  ⟨op (Spec (.of K))⟩).toFunctor.obj x))
            = pt (yoneda.obj (U j))
              ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
                (w j)).app ⟨op (Spec (.of K))⟩).toFunctor.obj x) := rfl
          _ = pt (yoneda.obj (U j))
              ((((c i j).vcomp
                (HodgeAtoms.Stack.ofPresheafHom
                  (AlgSpace.ofScheme.map (mj i j)).hom)).app
                  ⟨op (Spec (.of K))⟩).toFunctor.obj x) := hm.symm
          _ = pt (yoneda.obj (M i j))
              (((c i j).app ⟨op (Spec (.of K))⟩).toFunctor.obj x) ≫ mj i j := hcomp x
          _ = pt (yoneda.obj (M i j))
              (((c i j).app ⟨op (Spec (.of K))⟩).toFunctor.obj x') ≫ mj i j := by
            rw [hx]
          _ = pt (yoneda.obj (U j))
              ((((c i j).vcomp
                (HodgeAtoms.Stack.ofPresheafHom
                  (AlgSpace.ofScheme.map (mj i j)).hom)).app
                  ⟨op (Spec (.of K))⟩).toFunctor.obj x') := (hcomp x').symm
          _ = pt (yoneda.obj (U j))
              ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
                (w j)).app ⟨op (Spec (.of K))⟩).toFunctor.obj x') := hm'
          _ = pt (yoneda.obj (U j))
              (((w j).app ⟨op (Spec (.of K))⟩).toFunctor.obj
                (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
                  ⟨op (Spec (.of K))⟩).toFunctor.obj x')) := rfl
      obtain ⟨e₁⟩ := hw_i_inj K _ _ hpt_i
      obtain ⟨e₂⟩ := hw_j_inj K _ _ hpt_j
      obtain ⟨e, -⟩ := twoFibreProduct_exists_iso_of_components (f i) (f j)
        (Spec (.of K)) x x' e₁ e₂
        ((isStabilizerPreserving_iff (f j)).mp (hf_stab j) (Spec (.of K))
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
            ⟨op (Spec (.of K))⟩).toFunctor.obj x'))
      exact ⟨e⟩
    exact @glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_dOpenImmersion
      (twoFibreProductStack (f i) (f j)) (O k) (M i j) (Uk k)
      ((hOalgU k).1) (c i j) (hInit i j) (o k) (wk k) (hinitO k) (dk k) (hcompatdk k) (hRepO k)
      (A k) (hA k) (a k) (hRepA k) ((hOalgU k).2) hc_inj
      (W i) (V i) (hV i) (v i) (hv i) (U i) (hU i) (w i) (hw_init i)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j))
      ((o k).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)))
      (mi i j) ((hEt i j).1) (hTriI i j)
      ⟨Pseudofunctor.StrongTrans.Modification.id _⟩ hg_et hg_stab
  -- The open subscheme of `M i j` spanned by the images of the `d k`.
  set Wopen : (M i j).Opens := ⨆ k, @Scheme.Hom.opensRange _ _ (dk k) (hdopen k) with hWopen
  have hmemW : ∀ {x : (M i j).carrier}, x ∈ Wopen.carrier →
      ∃ k, ∃ y : (Uk k).carrier, (dk k).base y = x := by
    intro x hx
    rw [hWopen] at hx
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hk
    exact ⟨k, y, hy⟩
  have hdkW : ∀ k, ∃ g : Uk k ⟶ (Wopen : Scheme.{u}), g ≫ Wopen.ι = dk k := by
    intro k
    refine ⟨IsOpenImmersion.lift Wopen.ι (dk k) (fun y hy => ?_),
      IsOpenImmersion.lift_fac Wopen.ι (dk k) _⟩
    obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨(dk k).base x, by
      rw [hWopen]
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩⟩, rfl⟩
  choose dkW hdkW using hdkW
  have hWcov : ∀ z : (Wopen : Scheme.{u}).carrier, ∃ k, ∃ y : (Uk k).carrier,
      (dk k).base y = Wopen.ι.base z := by
    intro z
    obtain ⟨k, y, hy⟩ := hmemW (x := z.1) z.2
    exact ⟨k, y, hy⟩
  -- Point of a scheme-valued object is unchanged by isomorphisms and modifications.
  have hpt_mod : ∀ {G : SchPseudofunctor.{u}} {S : Scheme.{u}}
      {α β : Pseudofunctor.StrongTrans G (schemeStack S).toSchPseudofunctor}
      (Γ : Pseudofunctor.StrongTrans.Modification α β) (T : Scheme.{u})
      (z : G.obj ⟨op T⟩),
      pt (yoneda.obj S) ((α.app ⟨op T⟩).toFunctor.obj z) =
        pt (yoneda.obj S) ((β.app ⟨op T⟩).toFunctor.obj z) :=
    fun Γ T z => hom_eq _ ((Γ.app ⟨op T⟩).toNatTrans.app z)
  -- The maps from the pieces to the open subscheme `Wopen`.
  let ψ : ∀ k, StackInGroupoids.Hom (O k)
      (ofAlgSpace (AlgSpace.ofScheme.obj (Wopen : Scheme.{u}))) :=
    fun k => (wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (dkW k)))
  have hψ : ∀ k, ψ k =
      (wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (dkW k))) := fun k => rfl
  -- Postcomposition with `Wopen.ι` is injective on scheme points.
  have hinjW : ∀ (T : Scheme.{u})
      {a b : (yoneda.obj (Wopen : Scheme.{u})).obj (op T)},
      (yoneda.map Wopen.ι).app (op T) a = (yoneda.map Wopen.ι).app (op T) b → a = b := by
    intro T a b hab
    change a ≫ Wopen.ι = b ≫ Wopen.ι at hab
    exact (cancel_mono Wopen.ι).mp hab
  -- The point of `ψ k` at `z`, followed by `Wopen.ι`, is the point of `c` at `o k z`.
  have key : ∀ (k : Idx) (T : Scheme.{u}) (z : (O k).toSchPseudofunctor.obj ⟨op T⟩),
      (yoneda.map Wopen.ι).app (op T)
          (pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
            (((ψ k).app ⟨op T⟩).toFunctor.obj z)) =
        pt (yoneda.obj (M i j)) ((((o k).vcomp (c i j)).app ⟨op T⟩).toFunctor.obj z) := by
    intro k T z
    have hptψ : pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
          (((ψ k).app ⟨op T⟩).toFunctor.obj z) =
        (yoneda.map (dkW k)).app (op T)
          (pt (yoneda.obj (Uk k)) (((wk k).app ⟨op T⟩).toFunctor.obj z)) := by
      rw [hψ k]
      change pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
          ((((wk k).app ⟨op T⟩ ≫
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (dkW k))).app ⟨op T⟩).toFunctor).obj z) = _
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map (dkW k)) (((wk k).app ⟨op T⟩).toFunctor.obj z)
    have hptc : pt (yoneda.obj (M i j)) ((((o k).vcomp (c i j)).app ⟨op T⟩).toFunctor.obj z) =
        (yoneda.map (dk k)).app (op T)
          (pt (yoneda.obj (Uk k)) (((wk k).app ⟨op T⟩).toFunctor.obj z)) := by
      rw [hpt_mod (hcompatdk k).some T z]
      change pt (yoneda.obj (M i j))
          ((((wk k).app ⟨op T⟩ ≫
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (dk k))).app ⟨op T⟩).toFunctor).obj z) = _
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map (dk k)) (((wk k).app ⟨op T⟩).toFunctor.obj z)
    rw [hptψ, hptc]
    rw [← hdkW k, yoneda.map_comp]
    rfl
  have hAgreeψ : ∀ (k l : Idx) (T : Scheme.{u})
      (z : (O k).toSchPseudofunctor.obj ⟨op T⟩)
      (z' : (O l).toSchPseudofunctor.obj ⟨op T⟩)
      (e : ((o k).app ⟨op T⟩).toFunctor.obj z ≅ ((o l).app ⟨op T⟩).toFunctor.obj z'),
      pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
          (((ψ k).app ⟨op T⟩).toFunctor.obj z) =
        pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
          (((ψ l).app ⟨op T⟩).toFunctor.obj z') := by
    intro k l T z z' e
    apply hinjW T
    rw [key k T z, key l T z']
    change pt (yoneda.obj (M i j))
        (((c i j).app ⟨op T⟩).toFunctor.obj (((o k).app ⟨op T⟩).toFunctor.obj z)) =
      pt (yoneda.obj (M i j))
        (((c i j).app ⟨op T⟩).toFunctor.obj (((o l).app ⟨op T⟩).toFunctor.obj z'))
    exact hom_eq _ (((c i j).app ⟨op T⟩).toFunctor.mapIso e).hom
  -- Each `o k` is representably étale, from its representability by open immersions.
  have hf_et_o : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (o k) := by
    intro k
    rw [isRepresentableWith_iff]
    refine ⟨fun T => (O k).isGroupoid T,
      fun T => (twoFibreProductStack (f i) (f j)).isGroupoid T, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, he, hp⟩ := hRepO k T t
    refine ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
    have hpre : yoneda.preimage (e.hom ≫ R.toBase) = p := by
      rw [he]
      exact yoneda.map_injective (yoneda.map_preimage (yoneda.map p))
    rw [hpre]
    haveI := hp
    infer_instance
  -- Every point of the double chart lies in the range of some piece `o k`:
  -- a geometric point lifts through `s` to a point of `S`, hence to some `A k`,
  -- and the 2-Cartesian square for that piece gives an object of `O k`.
  have hf_cov_o : ∀ x : dmFiniteTypeProperStacks.points (twoFibreProductStack (f i) (f j)),
      ∃ k, x ∈ Set.range (stackPointsMap (o k)) := by
    intro xpt
    induction xpt using Quot.ind with
    | mk a =>
      obtain ⟨S0, hS0, x0⟩ := a
      let tK := pointTrans (twoFibreProductStack (f i) (f j)).toSchPseudofunctor S0 x0
      obtain ⟨R, Z, e, pZ, he, -, -, -, hsurj⟩ := hRepS S0 tK
      obtain ⟨pt0⟩ := (isSpecOfField_subsingleton hS0).2
      haveI := hsurj
      obtain ⟨ζ, hζ⟩ := Scheme.Hom.surjective pZ pt0
      let yZ : R.space.obj (op Z) := e.hom.app (op Z) (𝟙 Z)
      let cR := R.objOf yZ
      have hbase : R.toBase.app (op Z) yZ = pZ := by
        show (e.hom ≫ R.toBase).app (op Z) (𝟙 Z) = pZ
        rw [he]
        simp
      have hsnd : cR.snd = ULift.up (Discrete.mk pZ) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S0) (op Z)).injective
        show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S0) (op Z) cR.snd = _
        rw [← SpaceRep.toBase_app]
        exact hbase
      let zS : Z ⟶ S := pt (yoneda.obj S) cR.fst
      obtain ⟨k, α, hα⟩ := hCovS (zS.base ζ)
      obtain ⟨ℓ, hℓfst, hℓsnd⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := zS) (g := ι k) ζ α hα.symm
      let L : Scheme.{u} := Spec ((Limits.pullback zS (ι k)).residueField ℓ)
      have hL : IsSpecOfField L :=
        ⟨(Limits.pullback zS (ι k)).residueField ℓ, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let gPB : L ⟶ Limits.pullback zS (ι k) :=
        (Limits.pullback zS (ι k)).fromSpecResidueField ℓ
      let gZ : L ⟶ Z := gPB ≫ Limits.pullback.fst zS (ι k)
      let gA : L ⟶ A k := gPB ≫ Limits.pullback.snd zS (ι k)
      let wS : L ⟶ S := gZ ≫ zS
      have hwS : gA ≫ ι k = wS := by
        simp only [wS, gZ, gA, Category.assoc]
        rw [Limits.pullback.condition]
      let zO : (O k).toSchPseudofunctor.obj ⟨op L⟩ :=
        ((a k).app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk gA))
      obtain ⟨cell⟩ := (hCart k).twoCell
      let e1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op L⟩)).app
        (ULift.up (Discrete.mk gA))
      have hfst : ((schemeStack S).toSchPseudofunctor.map gZ.op.toLoc).toFunctor.obj cR.fst =
          ULift.up (Discrete.mk wS) := by
        have hfsteq : cR.fst = ULift.up (Discrete.mk zS) := by
          apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op Z)).injective
          rfl
        rw [hfsteq]
        rfl
      have hsndL : (tK.app ⟨op L⟩).toFunctor.obj
            (((schemeStack S0).toSchPseudofunctor.map gZ.op.toLoc).toFunctor.obj cR.snd) =
          ((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
            (gZ ≫ pZ).op.toLoc).toFunctor.obj x0 := by
        rw [hsnd]
        rfl
      let iso1 : ((o k).app ⟨op L⟩).toFunctor.obj zO ≅
          (s.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk wS)) :=
        e1 ≪≫ eqToIso (show (s.app ⟨op L⟩).toFunctor.obj
            (ULift.up (Discrete.mk (gA ≫ ι k))) =
          (s.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk wS)) from by rw [hwS])
      let iso2 : (s.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk wS)) ≅
          ((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
            (gZ ≫ pZ).op.toLoc).toFunctor.obj x0 :=
        Functor.mapIso (s.app ⟨op L⟩).toFunctor (eqToIso hfst).symm ≪≫
          (s.naturalityObjIso gZ.op.toLoc cR.fst) ≪≫
          Functor.mapIso ((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
            gZ.op.toLoc).toFunctor cR.iso ≪≫
          (tK.naturalityObjIso gZ.op.toLoc cR.snd).symm ≪≫ eqToIso hsndL
      let isoall : ((o k).app ⟨op L⟩).toFunctor.obj zO ≅
          ((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
            (gZ ≫ pZ).op.toLoc).toFunctor.obj x0 := iso1 ≪≫ iso2
      let iso'' : ((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
            (𝟙 L).op.toLoc).toFunctor.obj (((o k).app ⟨op L⟩).toFunctor.obj zO) ≅
          ((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
            (gZ ≫ pZ).op.toLoc).toFunctor.obj x0 :=
        ((Cat.Hom.toNatIso ((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.mapId
            ⟨op L⟩)).app (((o k).app ⟨op L⟩).toFunctor.obj zO)) ≪≫ isoall
      refine ⟨k, Quot.mk _ ⟨L, hL, zO⟩, ?_⟩
      rw [stackPointsMap_mk]
      exact StackPoints.mk_eq_mk.mpr (Relation.EqvGen.rel _ _ (StackPoints.rel_iff.mpr
        ⟨L, hL, 𝟙 L, gZ ≫ pZ, ⟨iso''⟩⟩))
  -- Etale-local lifts to the pieces, and descent of the piece maps to `Wopen`.
  have hLiftO := glue_wellNighAffine_coarseSpaces_objectLift
    (twoFibreProductStack (f i) (f j)) O o hf_et_o hf_cov_o
  obtain ⟨cW0, hcW0⟩ := glue_wellNighAffine_coarseSpaces_familyDescent
    (twoFibreProductStack (f i) (f j)) O o hLiftO
    (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})) ψ hAgreeψ
  -- The descended map followed by `Wopen.ι` has the same points as `c`:
  -- check after pullback to a piece of the étale cover, where it is `c` by `hcW0` and `key`.
  have hptEq : ∀ (T : Scheme.{u})
      (x : (twoFibreProductStack (f i) (f j)).toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj (M i j))
          ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
            ⟨op T⟩).toFunctor.obj x) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨J, U, idx, φ, hEt, hCov, hLiftx⟩ := hLiftO T x
    have hpull : ∀ q, (yoneda.obj (M i j)).map (φ q).op
          (pt (yoneda.obj (M i j))
            ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
              ⟨op T⟩).toFunctor.obj x)) =
        (yoneda.obj (M i j)).map (φ q).op
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op T⟩).toFunctor.obj x)) := by
      intro q
      obtain ⟨z, ⟨ej⟩⟩ := hLiftx q
      have step1 : pt (yoneda.obj (M i j))
            ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
              ⟨op (U q)⟩).toFunctor.obj
                (((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
                  (φ q).op.toLoc).toFunctor.obj x)) =
          pt (yoneda.obj (M i j))
            ((((o (idx q)).vcomp
              ((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι)))).app
                ⟨op (U q)⟩).toFunctor.obj z) :=
        hom_eq _ ((((cW0).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
              ⟨op (U q)⟩).toFunctor.mapIso ej.symm).hom
      have step2 : pt (yoneda.obj (M i j))
            ((((o (idx q)).vcomp
              ((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι)))).app
                ⟨op (U q)⟩).toFunctor.obj z) =
          pt (yoneda.obj (M i j))
            ((((o (idx q)).vcomp (c i j)).app ⟨op (U q)⟩).toFunctor.obj z) := by
        have Γ1 : Pseudofunctor.StrongTrans.Modification
            (((o (idx q)).vcomp cW0).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι)))
            ((ψ (idx q)).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))) := by
          letI : Category (StackInGroupoids.Hom (O (idx q))
              (ofAlgSpace (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})))) :=
            Pseudofunctor.StrongTrans.homCategory
          exact (Pseudofunctor.StrongTrans.whiskerRight (hcW0 (idx q)).some.hom
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).as
        have h2a := hpt_mod Γ1 (U q) z
        have h2c : pt (yoneda.obj (M i j))
              ((((ψ (idx q)).vcomp
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
                  ⟨op (U q)⟩).toFunctor.obj z) =
            (yoneda.map Wopen.ι).app (op (U q))
              (pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
                (((ψ (idx q)).app ⟨op (U q)⟩).toFunctor.obj z)) := by
          change pt (yoneda.obj (M i j))
              ((((ψ (idx q)).app ⟨op (U q)⟩ ≫
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι)).app
                  ⟨op (U q)⟩).toFunctor).obj z) = _
          exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
            (yoneda.map Wopen.ι) (((ψ (idx q)).app ⟨op (U q)⟩).toFunctor.obj z)
        exact h2a.trans (h2c.trans (key (idx q) (U q) z))
      have step3 : pt (yoneda.obj (M i j))
            ((((o (idx q)).vcomp (c i j)).app ⟨op (U q)⟩).toFunctor.obj z) =
          pt (yoneda.obj (M i j))
            (((c i j).app ⟨op (U q)⟩).toFunctor.obj
                (((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
                  (φ q).op.toLoc).toFunctor.obj x)) :=
        hom_eq _ (((c i j).app ⟨op (U q)⟩).toFunctor.mapIso ej).hom
      have e1 : (yoneda.obj (M i j)).map (φ q).op
            (pt (yoneda.obj (M i j))
              ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
                ⟨op T⟩).toFunctor.obj x)) =
          pt (yoneda.obj (M i j))
            ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
              ⟨op (U q)⟩).toFunctor.obj
                (((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
                  (φ q).op.toLoc).toFunctor.obj x)) := by
        rw [← pt_map]
        exact hom_eq _ ((((cW0).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).naturalityObjIso
              (φ q).op.toLoc x).symm).hom
      have e2 : pt (yoneda.obj (M i j))
            (((c i j).app ⟨op (U q)⟩).toFunctor.obj
                (((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.map
                  (φ q).op.toLoc).toFunctor.obj x)) =
          (yoneda.obj (M i j)).map (φ q).op
            (pt (yoneda.obj (M i j)) (((c i j).app ⟨op T⟩).toFunctor.obj x)) :=
        (hom_eq _ (((c i j).naturalityObjIso (φ q).op.toLoc x)).hom).trans
          (pt_map (yoneda.obj (M i j)) (φ q) _)
      exact e1.trans (step1.trans (step2.trans (step3.trans e2)))
    have hSheafM : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj (M i j)) :=
      (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology (yoneda.obj (M i j))).1
        (AlgSpace.ofScheme.obj (M i j)).property.isSheaf
    have hSF : (Presieve.ofArrows U φ).IsSheafFor (yoneda.obj (M i j)) := by
      have hMem : Presieve.ofArrows U φ ∈
          Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T :=
        (Scheme.ofArrows_mem_precoverage_iff _).2
          ⟨hCov, fun j => ⟨(Etale.iff_flat_and_formallyUnramified).1 (hEt j) |>.1,
            (Etale.iff_flat_and_formallyUnramified).1 (hEt j) |>.2.2⟩⟩
      exact hSheafM.isSheafFor_of_mem_precoverage hMem
    set a := pt (yoneda.obj (M i j))
      ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
        ⟨op T⟩).toFunctor.obj x) with ha
    set b := pt (yoneda.obj (M i j)) (((c i j).app ⟨op T⟩).toFunctor.obj x) with hb
    have hcomp : Presieve.Arrows.Compatible (P := yoneda.obj (M i j)) (π := φ)
        (fun r => (yoneda.obj (M i j)).map (φ r).op a) := by
      intro i1 i2 Z g1 g2 hg
      simp only [← Functor.map_comp_apply, ← op_comp, hg]
    obtain ⟨q, hqAmal, hqUniq⟩ := hSF hcomp.familyOfElements
      hcomp.familyOfElements_compatible
    have haAmal : hcomp.familyOfElements.IsAmalgamation a :=
      (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := yoneda.obj (M i j))
        (π := φ) (x := hcomp.familyOfElements) (t := a)).2 fun j =>
        (hcomp.familyOfElements_ofArrows_mk j).symm
    have hbAmal : hcomp.familyOfElements.IsAmalgamation b :=
      (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := yoneda.obj (M i j))
        (π := φ) (x := hcomp.familyOfElements) (t := b)).2 fun j =>
        Eq.trans (Eq.symm (hpull j)) (Eq.symm (hcomp.familyOfElements_ofArrows_mk j))
    exact (hqUniq a haAmal).trans (hqUniq b hbAmal).symm
  refine ⟨Wopen, cW0, ?_, hWcov⟩
  letI : Category (StackInGroupoids.Hom (twoFibreProductStack (f i) (f j))
      (schemeStack (M i j))) :=
    Pseudofunctor.StrongTrans.homCategory
  let eIso : @Iso (StackInGroupoids.Hom (twoFibreProductStack (f i) (f j))
        (schemeStack (M i j)))
      Pseudofunctor.StrongTrans.homCategory
      ((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))) (c i j) :=
    Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => Pseudofunctor.ofPresheaf.isoMk (X := a.as) (hptEq a.as.unop x))
      (fun φ => by
        have hd : IsDiscrete
            ((Pseudofunctor.toOplax (schemeStack (M i j)).toSchPseudofunctor).obj a) :=
          StackInGroupoids.isDiscrete_ofSheaf_obj _ _
        exact Subsingleton.elim _ _)))
      (fun {a b} _g => by ext x; exact Discrete.hom_eq)
  exact ⟨eIso.hom.as⟩

end HodgeAtoms.Stack
