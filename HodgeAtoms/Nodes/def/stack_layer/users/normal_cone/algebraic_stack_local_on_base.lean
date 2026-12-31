module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.representable_local_representations
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.smooth_atlas_from_family
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_local_representations
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack

/-!
# Algebraicity of a stack is étale-local on the base

New-layer restatement (all schemes of a universe `u`, no base) of the old node
`…perfect_complex_vector_bundle_stack.algebraic_stack_local_on_base` and its children (stated
there for stacks on schemes over `Spec ℂ`, universe `0`).

`E` is a groupoid-valued fppf stack on all schemes of a universe `u` with values in
`Cat.{u+1, u+1}` (morphism sets in `Type (u+1)`); stacks in groupoids (TauCeti's
`StackInGroupoids`, values in `Cat.{u, u+1}`) are compared with it through the universe lift of
hom types `catULift.{u+1}`. If `π : E ⟶ lift X` with `X` algebraic, and each `E ×_X V_i` (for an
étale jointly surjective family of maps `h_{V_i} ⟶ X` from schemes) is equivalent to the lift of
an algebraic stack, then `E` is equivalent to the lift of an algebraic stack. Being an algebraic
stack is invariant under equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Representability by algebraic spaces of a morphism `f : F ⟶ G` of stacks in groupoids on all
schemes is local on the target for an étale jointly surjective family of morphisms
`v_i : h_{V_i} ⟶ G` from the stacks of schemes: if every second projection
`F ×_G h_{V_i} ⟶ h_{V_i}` is representable by algebraic spaces, so is `f`. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.representable_local_on_target"]
theorem representable_by_algebraic_spaces_local_on_target
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G) {I : Type u}
    (V : I → Scheme.{u}) (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) G)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) G) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hlocal : ∀ i, IsRepresentableWith (fun _ _ _ => True) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (v i))) :
    IsRepresentableWith (fun _ _ _ => True) f := by
  refine ⟨F.isGroupoid, G.isGroupoid, ?_⟩
  intro T t
  obtain ⟨J, W, q, hq_etale, hq_joint, hlocalRep⟩ :=
    representable_local_etale_representations f V v hv_etale hv_joint hlocal T t
  rcases spaceRep_descends_etale_local f t W q hq_etale hq_joint hlocalRep with ⟨R⟩
  exact ⟨R, trivial⟩

/-- Being an algebraic stack is invariant under equivalence of the underlying pseudofunctors of
stacks in groupoids on all schemes. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.artin_invariant_under_equivalence"]
theorem isArtinStack_equivalence_invariant {F G : StackInGroupoids.{u}}
    (e : Bicategory.Equivalence F.toSchPseudofunctor G.toSchPseudofunctor) :
    IsAlgebraicStack F ↔ IsAlgebraicStack G := by
  have key : ∀ {F G : StackInGroupoids.{u}},
      Bicategory.Equivalence F.toSchPseudofunctor G.toSchPseudofunctor →
        IsAlgebraicStack F → IsAlgebraicStack G := by
    intro F G e hF
    refine ⟨fun U w => ?_, ?_⟩
    · exact ((representability_for_artin_clauses_transport e.symm U w).1).2
        (hF.diagonal U (w ≫ e.symm.hom))
    · obtain ⟨A⟩ := hF.nonempty_smoothAtlas
      exact ⟨{ U := A.U
               map := A.map ≫ e.hom
               isSmooth :=
                 ((representability_for_artin_clauses_transport e A.U A.map).2.1).1 A.isSmooth
               isSurjective :=
                 ((representability_for_artin_clauses_transport e A.U A.map).2.2).1
                   A.isSurjective }⟩
  exact ⟨key e, key e.symm⟩

/-- Essential smallness: under the hypotheses of `algebraicStack_localOnBase`, `E` is equivalent
to the lift of a stack in groupoids `E'`, with `π` corresponding to the lift of some
`π' : E' ⟶ X`, each `E' ×_X V_i` equivalent to `A_i`, and the morphism sets of `E` essentially
`u`-small. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.small_model"]
theorem exists_small_model
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    (hEgrp : ∀ S : Scheme.{u}, IsGroupoid (E.obj ⟨op S⟩))
    (hEstk : E.IsStack Scheme.fppfTopology)
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    (A : I → StackInGroupoids.{u}) (hA : ∀ i, IsAlgebraicStack (A i))
    (a : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶ E)
    (b : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶
      (schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1})
    (θ : ∀ i, a i ≫ π ≅ b i ≫ liftStrongTrans (v i))
    (hcart : ∀ (i : I) (S : Scheme.{u}),
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
        (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩)).obj
        ({ fst := ((a i).app ⟨op S⟩).toFunctor
           snd := ((b i).app ⟨op S⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := (θ i).hom.as.app ⟨op S⟩
               inv := (θ i).inv.as.app ⟨op S⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op S⟩) (θ i).hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op S⟩) (θ i).inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
            (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩))).IsEquivalence) :
    ∃ (E' : StackInGroupoids.{u}) (π' : StackInGroupoids.Hom E' X)
      (e : Bicategory.Equivalence (E'.toSchPseudofunctor.comp catULift.{u + 1}) E),
      Nonempty (e.hom ≫ π ≅ liftStrongTrans π') ∧
      (∀ i, Nonempty (Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i))
        (A i).toSchPseudofunctor)) ∧
      ∀ S : Scheme.{u}, LocallySmall.{u} (E.obj ⟨op S⟩) := by
  have hsmall := fibres_locallySmall_of_etale_local_data hX V v hv_etale hv_joint E hEgrp
    hEstk π A hA a b θ hcart
  obtain ⟨E', π', e, he, hfib⟩ := smallModel_of_locallySmall_fibres hX V v hv_etale
    hv_joint E hEgrp hEstk π A hA a b θ hcart hsmall
  exact ⟨E', π', e, he, hfib, hsmall⟩

/-- Atlas step: a stack in groupoids `E'` over an algebraic stack `X` whose 2-fibre products with
an étale jointly surjective family of maps `h_{V_i} ⟶ X` from schemes are algebraic stacks has a
smooth atlas. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_step"]
theorem nonempty_smoothAtlas_of_etale_local
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    {E' : StackInGroupoids.{u}} (π' : StackInGroupoids.Hom E' X)
    (hfib : ∀ i, IsAlgebraicStack
      { toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i)
        isGroupoid := twoFibreProduct_isGroupoid.{u, u + 1} π' (v i) E'.isGroupoid
          (schemeStack (V i)).isGroupoid
        isStack := haveI := E'.isStack; haveI := X.isStack; haveI := (schemeStack (V i)).isStack
          twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology π' (v i) }) :
    Nonempty (SmoothAtlas E'.toSchPseudofunctor) := by
  have hAtlas : ∀ i, Nonempty (SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i))) := by
    intro i
    exact (hfib i).nonempty_smoothAtlas
  exact smoothAtlas_from_local_fiber_atlases hX V v hv_etale hv_joint π'
    (fun i => Classical.choice (hAtlas i))

/-- Diagonal step: under the same hypotheses, every morphism `h_U ⟶ E'` from the stack of a
scheme is representable by algebraic spaces. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_step"]
theorem representable_of_etale_local
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    {E' : StackInGroupoids.{u}} (π' : StackInGroupoids.Hom E' X)
    (hfib : ∀ i, IsAlgebraicStack
      { toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i)
        isGroupoid := twoFibreProduct_isGroupoid.{u, u + 1} π' (v i) E'.isGroupoid
          (schemeStack (V i)).isGroupoid
        isStack := haveI := E'.isStack; haveI := X.isStack; haveI := (schemeStack (V i)).isStack
          twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology π' (v i) }) :
    ∀ (U : Scheme.{u}) (w : StackInGroupoids.Hom (schemeStack U) E'),
      IsRepresentableWith (fun _ _ _ => True) w := by
  intro U w
  refine ⟨(schemeStack U).isGroupoid, E'.isGroupoid, ?_⟩
  intro T t
  obtain ⟨J, W, q, hq_etale, hq_joint, hlocalRep⟩ :=
    diagonal_local_representations V v hv_etale hv_joint π' hfib U w T t
  have hdesc : Nonempty (SpaceRep w t) :=
    spaceRep_descends_etale_local w t W q hq_etale hq_joint hlocalRep
  rcases hdesc with ⟨R⟩
  exact ⟨R, trivial⟩

/-- Let `X` be an algebraic stack (for instance a Deligne–Mumford stack), `v_i : h_{V_i} ⟶ X` an
étale, representable, jointly surjective family of morphisms from the stacks of schemes, and
`π : E ⟶ lift X` a morphism from a groupoid-valued fppf stack `E` with morphism sets in
`Type (u+1)`. Suppose each `E ×_X V_i` is equivalent to the lift of an algebraic stack `A_i`, in
fibrewise form: a 2-commutative square `a_i : lift A_i ⟶ E`, `b_i : lift A_i ⟶ lift h_{V_i}`,
`θ_i : a_i ≫ π ≅ b_i ≫ lift v_i` whose comparison functors `(lift A_i)(S) ⥤ E(S) ×_{(lift X)(S)}
(lift h_{V_i})(S)` into the categorical pullbacks are equivalences. Then `E` is equivalent to the
lift of an algebraic stack and its morphism sets are essentially `u`-small; and being an
algebraic stack is invariant under equivalence. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base"]
theorem algebraicStack_localOnBase
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X ∨ IsDeligneMumford X) {I : Type u}
    (V : I → Scheme.{u}) (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    (hEgrp : ∀ S : Scheme.{u}, IsGroupoid (E.obj ⟨op S⟩))
    (hEstk : E.IsStack Scheme.fppfTopology)
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    (A : I → StackInGroupoids.{u}) (hA : ∀ i, IsAlgebraicStack (A i))
    (a : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶ E)
    (b : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶
      (schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1})
    (θ : ∀ i, a i ≫ π ≅ b i ≫ liftStrongTrans (v i))
    (hcart : ∀ (i : I) (S : Scheme.{u}),
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
        (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩)).obj
        ({ fst := ((a i).app ⟨op S⟩).toFunctor
           snd := ((b i).app ⟨op S⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := (θ i).hom.as.app ⟨op S⟩
               inv := (θ i).inv.as.app ⟨op S⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op S⟩) (θ i).hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op S⟩) (θ i).inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
            (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩))).IsEquivalence) :
    (∃ A' : StackInGroupoids.{u}, IsAlgebraicStack A' ∧
      Nonempty (Bicategory.Equivalence (A'.toSchPseudofunctor.comp catULift.{u + 1}) E)) ∧
    (∀ S : Scheme.{u}, LocallySmall.{u} (E.obj ⟨op S⟩)) ∧
    ∀ {F G : StackInGroupoids.{u}},
      Bicategory.Equivalence F.toSchPseudofunctor G.toSchPseudofunctor →
        (IsAlgebraicStack F ↔ IsAlgebraicStack G) := by
  have hX' : IsAlgebraicStack X := hX.elim id (·.isAlgebraicStack)
  obtain ⟨E', π', e, -, hfib, hsmall⟩ :=
    exists_small_model hX' V v hv_etale hv_joint E hEgrp hEstk π A hA a b θ hcart
  have hfibA : ∀ i, IsAlgebraicStack
      { toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i)
        isGroupoid := twoFibreProduct_isGroupoid.{u, u + 1} π' (v i) E'.isGroupoid
          (schemeStack (V i)).isGroupoid
        isStack := haveI := E'.isStack; haveI := X.isStack; haveI := (schemeStack (V i)).isStack
          twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology π' (v i) } := fun i =>
    (isArtinStack_equivalence_invariant (hfib i).some).2 (hA i)
  have hE' : IsAlgebraicStack E' :=
    { diagonal := representable_of_etale_local hX' V v hv_etale hv_joint π' hfibA
      nonempty_smoothAtlas :=
        nonempty_smoothAtlas_of_etale_local hX' V v hv_etale hv_joint π' hfibA }
  exact ⟨⟨E', hE', ⟨e⟩⟩, hsmall, fun e' => isArtinStack_equivalence_invariant e'⟩

end HodgeAtoms.Stack
