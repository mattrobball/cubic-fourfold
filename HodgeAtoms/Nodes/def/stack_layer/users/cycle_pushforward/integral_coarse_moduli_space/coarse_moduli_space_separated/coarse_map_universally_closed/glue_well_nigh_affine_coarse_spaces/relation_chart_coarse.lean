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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The pairwise coarse scheme of the double chart `W i ×_X W j`: a scheme `M i j` with étale
maps to `U i` and `U j` and an initial morphism from the 2-fibre product, compatible with the
two chart coarse maps. This is the no-base form of the pairwise overlap coarse scheme
(`etaleCoarsePresentation_overlap_pairwise`, Stacks Project, Theorem 106.13.9, Tag 0DUT).
Route: `glue_wellNighAffine_coarseSpaces_relationChartCoarseExists` glues the affine coarse
schemes of the saturated pieces of the double chart (Tag 0DUS) to `M i j` with an initial
morphism, and
`glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale` shows the induced maps
to `U i`, `U j` are étale (Tag 0DUQ applied locally). No single affine presentation of the
whole double chart exists in general, so `wellNighAffine_coarse_affine` does not apply to
the whole double chart. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarse (X : StackInGroupoids.{u})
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
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ (M : I → I → Scheme.{u}) (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
      (c : ∀ i j, Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (schemeStack (M i j)).toSchPseudofunctor),
      (∀ i j, Etale (mi i j) ∧ Etale (mj i j)) ∧
      (∀ i j (A : AlgSpace.{u})
        (ψ : Pseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
          (ofAlgSpace A).toSchPseudofunctor),
        ∃! φ : AlgSpace.ofScheme.obj (M i j) ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((c i j).vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ)) ∧
      (∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((c i j).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i)))) ∧
      (∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((c i j).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j)))) := by
  classical
  have hcoarse : ∀ i j, ∃ (Mij : Scheme.{u})
      (c : StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack Mij)),
      ∀ (A : AlgSpace.{u})
        (h : StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (ofAlgSpace A)),
        ∃! d : AlgSpace.ofScheme.obj Mij ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) := fun i j =>
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExists X hX (W i) (W j) (hW i) (hW j)
      (V i) (V j) (hV i) (hV j) (v i) (v j) (hv i) (hv j) (f i) (f j)
      (hf_et i) (hf_sep i) (hf_stab i) (hf_et j) (hf_sep j) (hf_stab j)
  choose M c hcinit using hcoarse
  have hinduced : ∀ i j, ∃ (mi : M i j ⟶ U i) (mj : M i j ⟶ U j),
      Etale mi ∧ Etale mj ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((c i j).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mi).hom))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((c i j).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mj).hom))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))) := fun i j =>
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale X hX (W i) (W j)
      (hW i) (hW j) (V i) (V j) (hV i) (hV j) (v i) (v j) (hv i) (hv j) (f i) (f j)
      (hf_et i) (hf_sep i) (hf_stab i) (hf_et j) (hf_sep j) (hf_stab j)
      (U i) (U j) (hU i) (hU j) (w i) (w j) (hw_init i) (hw_init j) (M i j) (c i j) (hcinit i j)
  choose mi mj hmj using hinduced
  refine ⟨M, mi, mj, c, fun i j => ⟨(hmj i j).1, (hmj i j).2.1⟩, ?_,
    fun i j => (hmj i j).2.2.1, fun i j => (hmj i j).2.2.2⟩
  intro i j A ψ
  exact hcinit i j A ψ

end HodgeAtoms.Stack
