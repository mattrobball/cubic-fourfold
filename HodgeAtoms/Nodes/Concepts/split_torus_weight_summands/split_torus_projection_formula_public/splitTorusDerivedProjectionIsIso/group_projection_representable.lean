module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep

/-!
# The projection from the product with a group scheme is representable

Let `G` be a scheme over `S` and `Y` a stack over `S`. The projection `G ×_S Y ⟶ Y` is representable
by schemes, with every property of `G ⟶ S` that is stable under base change.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two maps to `Y` that agree up to an equality of their sources are equal as pairs. -/
private theorem sigma_eq_of_eqToHom {C : Type*} [Category* C] {F F' Y : C} (h : F = F')
    {a : F ⟶ Y} {b : F' ⟶ Y} (hab : a = eqToHom h ≫ b) :
    (⟨F, a⟩ : Σ F : C, F ⟶ Y) = ⟨F', b⟩ := by
  subst h
  rw [eqToHom_refl, Category.id_comp] at hab
  rw [hab]

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of scheme stacks given by a morphism of schemes `q` is represented, over a scheme
test, by the projection from the fibre product of schemes. -/
private theorem exists_spaceRep_schemeStackHom {P P' T : Scheme.{u}} (q : P' ⟶ P)
    (m : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj P'))
      (ofAlgSpace (AlgSpace.ofScheme.obj P)))
    (hm : homOfStrongTrans m = yoneda.map q)
    (t : (schemeStack T).toSchPseudofunctor ⟶
      (ofAlgSpace (AlgSpace.ofScheme.obj P)).toSchPseudofunctor) :
    ∃ (g : T ⟶ P) (R : SpaceRep m t),
      (⟨R.space, R.toBase⟩ : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj T) =
        ⟨yoneda.obj (pullback q g), yoneda.map (pullback.snd q g)⟩ := by
  let g : T ⟶ P := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hpb : IsPullback (yoneda.map (pullback.fst q g)) (yoneda.map (pullback.snd q g))
      (homOfStrongTrans m) (homOfStrongTrans t) := by
    have key : ∀ (a : yoneda.obj P' ⟶ yoneda.obj P) (b : yoneda.obj T ⟶ yoneda.obj P),
        a = yoneda.map q → b = yoneda.map g →
          IsPullback (yoneda.map (pullback.fst q g)) (yoneda.map (pullback.snd q g)) a b := by
      rintro _ _ rfl rfl
      exact (IsPullback.of_hasPullback q g).map yoneda
    exact key _ _ hm hg.symm
  obtain ⟨R, he, hR⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj P')
    (Y := AlgSpace.ofScheme.obj P) (m := m) (t := t)
    (IsAlgebraicSpace.yoneda_obj (pullback q g)) hpb
  exact ⟨g, R, sigma_eq_of_eqToHom he hR⟩

/-- Let `G` be a scheme over `S` and `Y` a stack over `S`. If a property of maps to schemes holds
for every base change of `G ⟶ S`, the projection `G ×_S Y ⟶ Y` is representable with it. -/
@[blueprint "group_scheme_action_projection_representable"]
theorem groupSchemeActionProjection_isRepresentableWith {S : Scheme.{u}} (G : Over S)
    (Y : StackOver S) (Q : BaseHomProperty.{u})
    (hQ : ∀ (T : Scheme.{u}) (g : T ⟶ S), Q (yoneda.map (pullback.snd G.hom g))) :
    IsRepresentableWith Q (groupSchemeActionProjectionPseudofunctor G Y) := by
  refine ⟨(groupSchemeActionProduct G Y).X.isGroupoid, Y.X.isGroupoid, fun T t => ?_⟩
  obtain ⟨g, R, hR⟩ := exists_spaceRep_schemeStackHom G.hom (schemeOverStack G).toBase
    (by ext b x; rfl) (t.vcomp Y.toBase)
  obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep (schemeOverStack G).toBase Y.toBase t R
  exact ⟨R', (congrArg (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj T => Q a.2)
    (hR'.trans hR)).mpr (hQ T g)⟩

/-- For `G` affine over `S`, the projection `G ×_S Y ⟶ Y` is quasi-compact and separated. -/
theorem groupSchemeActionProjection_quasiCompact_separated {S : Scheme.{u}} (G : Over S)
    [IsAffineHom G.hom] (Y : StackOver S) :
    IsRepresentableWith (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q)
      (groupSchemeActionProjectionPseudofunctor G Y) :=
  groupSchemeActionProjection_isRepresentableWith G Y _ fun T g =>
    ⟨(scheme_agreement (pullback.snd G.hom g)).2.2.2.2.2.2.1.mpr inferInstance,
      (scheme_agreement (pullback.snd G.hom g)).2.2.2.2.2.1.mpr inferInstance⟩

/-- The projection `G ×_S Y ⟶ Y` is representable by schemes. -/
theorem groupSchemeActionProjection_representable_by_schemes {S : Scheme.{u}} (G : Over S)
    (Y : StackOver S) :
    IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z)
      (groupSchemeActionProjectionPseudofunctor G Y) :=
  groupSchemeActionProjection_isRepresentableWith G Y _ fun T g =>
    inferInstanceAs (Functor.IsRepresentable (yoneda.obj (pullback G.hom g)))

end HodgeAtoms.Stack
