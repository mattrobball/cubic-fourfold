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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_point_local_lift_geometric
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_point_local_lift_of_geometric

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Local lift for the backward direction of the point characterisation: given a point
`r : T ⟶ M i j` over the coarse point of `zᵢ` and over `uⱼ`, after an étale surjective cover
`p : Z ⟶ T` there is an object of `W j` over `Z` mapping isomorphically in `X` to the pullback
of `zᵢ` and over the pullback of `uⱼ`. Route: the 2-fibre product of `f j` with
`f i` applied to `zᵢ` is, by representability of `f j` by étale algebraic spaces, an algebraic
space étale over `T`; an étale presentation gives a scheme `Z` étale over `T`; surjectivity of
`Z ⟶ T` is checked on geometric points, where the point `r` lifts through the initial morphism
`c` from the double chart (a coarse point of the double chart comes from a double-chart object
after a field extension), and the `W j`-component of that object is the required lift. Proved
from the geometric case (`..._local_lift_geometric`) and the representing-space step
(`..._local_lift_of_geometric`). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_point_local_lift"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift (X : StackInGroupoids.{u})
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
    ∀ (i j : I) (T : Scheme.{u})
      (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j) (r : T ⟶ M i j),
      r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) →
      r ≫ mj i j = uⱼ →
      ∃ (Z : Scheme.{u}) (p : Z ⟶ T), Etale p ∧ Surjective p ∧
        ∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op Z⟩)
          (_e : ((f j).app ⟨op Z⟩).toFunctor.obj zⱼ ≅
            (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
              (((f i).app ⟨op T⟩).toFunctor.obj zᵢ)),
          pt (yoneda.obj (U j)) (((w j).app ⟨op Z⟩).toFunctor.obj zⱼ) = p ≫ uⱼ := by
  exact glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift_ofGeometric X hX W hW V hV v
    hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ
    (glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift_geometric X hX W hW V hV v
      hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ)

end HodgeAtoms.Stack
