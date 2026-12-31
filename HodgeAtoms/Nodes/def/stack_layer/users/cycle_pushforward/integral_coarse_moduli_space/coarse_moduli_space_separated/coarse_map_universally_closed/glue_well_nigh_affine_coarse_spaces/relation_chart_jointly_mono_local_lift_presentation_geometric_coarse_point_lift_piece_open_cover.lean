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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_surj_of_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_factor_through_union
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_components_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_fst_stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u
/-- The comparison morphisms from the saturated-piece coarse schemes to `M i j` are open
immersions and jointly surjective on points: in the setting and with the saturated-piece
coarse data of
`glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceCoarse`,
each `d k : U k ⟶ M i j` is an open immersion and every point of `M i j` lies in the image
of some `d k`. Route (Stacks Project, Tag 0DUR): the coarse scheme of an open substack is
open in the coarse scheme of the ambient stack; the union of the images is an open
subscheme of `M i j` through which the initial morphism `c` factors (the pieces cover the
double chart via the saturated cover of `S`), so initiality of `c` by uniqueness forces
the union to be all of `M i j`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover (X : StackInGroupoids.{u})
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
      (∀ k, IsOpenImmersion (d k)) ∧
        (∀ x : (M i j).carrier, ∃ k, ∃ y : (U k).carrier, (d k).base y = x) := by
  intro i j S qS s Idx A hA ι O o a Uk wk qk dk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨Wopen, cW, hfac, hWcov⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_factor_through_union
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ
      i j S qS s Idx A hA ι O o a Uk wk qk dk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  refine ⟨fun k => ?_, fun x => ?_⟩
  · have hv_i_rep : IsRepresentableWith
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
      obtain ⟨R, Z, e, p, h⟩ := h9 k T t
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
      ((h11 k).1) (c i j) (hInit i j) (o k) (wk k) (h12 k) (dk k) (h15 k) (h9 k)
      (A k) (hA k) (a k) (h10 k) ((h11 k).2) hc_inj
      (W i) (V i) (hV i) (v i) (hv i) (U i) (hU i) (w i) (hw_init i)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j))
      ((o k).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)))
      (mi i j) ((hEt i j).1) (hTriI i j)
      ⟨Pseudofunctor.StrongTrans.Modification.id _⟩ hg_et hg_stab
  · obtain ⟨y, hy⟩ :=
      glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_surj_of_factor
        (c i j) (hInit i j) Wopen cW hfac x
    obtain ⟨k, y2, hy2⟩ := hWcov y
    exact ⟨k, y2, hy2.trans hy⟩

end HodgeAtoms.Stack
