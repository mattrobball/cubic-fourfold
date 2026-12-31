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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_surjective_of_geometric_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A scheme presentation of the double chart over its pairwise coarse scheme: a scheme `P`,
a morphism from the stack of `P` to the double chart `W i ×_X W j`, and a surjective morphism
`q : P ⟶ M i j` such that the composite of the presentation with the initial morphism `c` is
the morphism induced by `q`. Route: the scheme representing `V i ×_{W i} (W i ×_X W j)` (the
`SpaceRep` of `v i` over the first projection of the double chart, finite flat surjective over
the double chart by the well-nigh affine presentation of `W i`), with `q` integral over `M i j`
and surjective by the globals-injectivity argument for well-nigh affine coarse spaces applied
over affine opens of `M i j`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation (X : StackInGroupoids.{u})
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
    ∀ i j, ∃ (P : Scheme.{u})
      (d : Pseudofunctor.StrongTrans (schemeStack P).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)))
      (q : P ⟶ M i j),
      Surjective q ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (d.vcomp (c i j)) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))) := by
  classical
  intro i j
  obtain ⟨A⟩ := (twoFibreProduct_isAlgebraicStack (f i) (f j) (hW i) hX (hW j)).nonempty_smoothAtlas
  obtain ⟨q, hmod⟩ := schemeStackStrongTrans_exists_yonedaMap (A.map.vcomp (c i j))
  refine ⟨A.U, A.map, q, ?_, hmod⟩
  apply glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_surjective_of_geometricLift q
  intro K instK instAlgK r
  letI := instK
  letI := instAlgK
  obtain ⟨L, instFL, instAlgL, ι, y, hy⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ
      i j K r
  letI := instFL
  letI := instAlgL
  obtain ⟨s, ⟨e⟩⟩ := A.lift_geometricPoint L y
  refine ⟨L, instFL, instAlgL, ι, s, ?_⟩
  let t0 : (schemeStack A.U).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩ :=
    (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of L) ⟶ A.U)) from ⟨⟨s⟩⟩)
  have hpt_t0 : pt (yoneda.obj A.U) t0 = s := rfl
  obtain ⟨μ⟩ := hmod
  have hptmod : pt (yoneda.obj (M i j))
      ((((A.map.vcomp (c i j)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) =
      pt (yoneda.obj (M i j))
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
          ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) :=
    hom_eq (yoneda.obj (M i j)) ((μ.app ⟨op (Spec (CommRingCat.of L))⟩).toNatTrans.app t0)
  have hright : pt (yoneda.obj (M i j))
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
        ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) = s ≫ q := by
    have h := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map q) t0
    have h' : Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of L))) t0 = s :=
      hpt_t0
    rw [h'] at h
    exact h
  have hleft : ((((A.map.vcomp (c i j)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) =
      (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
        (((A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0))) := rfl
  rw [hleft] at hptmod
  have hmid : pt (yoneda.obj (M i j))
      (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
        (((A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0))) =
      pt (yoneda.obj (M i j))
        (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y) :=
    hom_eq (yoneda.obj (M i j))
      (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map e.hom)
  exact hright.symm.trans (hptmod.symm.trans (hmid.trans hy))

end HodgeAtoms.Stack
