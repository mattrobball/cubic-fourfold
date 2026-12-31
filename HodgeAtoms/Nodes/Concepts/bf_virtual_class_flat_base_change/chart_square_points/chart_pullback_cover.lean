module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.space_rep_cover_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Lift an ambient atlas point to the scheme pullback, preserving the prescribed map to U
and the isomorphism in the entire two-fibre product. -/
theorem exists_cover_lift_chartPullback
    {F G : SchPseudofunctor.{u}} {P U D T : Scheme.{u}}
    {f : F ⟶ G} {t : (schemeStack P).toSchPseudofunctor ⟶ G}
    (R : SpaceRep f t) (π : EtalePresentation R.space)
    (a : (schemeStack π.U).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} t f)
    (ha : a = ((ofPresheafHom π.a).vcomp R.bicategoricalEquivalence.hom).vcomp
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} f t))
    {r : π.U ⟶ P} {j : U ⟶ P} {uP : D ⟶ π.U} {uU : D ⟶ U}
    (hpb : IsPullback uP uU r j)
    (e : a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t f ≅ HodgeAtoms.schemeStackMap r)
    (c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} t f).obj ⟨op T⟩)
    (k : T ⟶ U) (hc : c.fst = schemePt (k ≫ j)) :
    ∃ (V : Scheme.{u}) (q : V ⟶ T) (w : V ⟶ D),
      Etale q ∧ Surjective q ∧ w ≫ uU = q ≫ k ∧
      Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t f q.op).obj c ≅
        (a.app ⟨op V⟩).toFunctor.obj (schemePt (w ≫ uP))) := by
  obtain ⟨V, q, v, hq, hs, hv⟩ := exists_cover_lift_spaceRep_swap R π c
  rw [← ha] at hv
  obtain ⟨b⟩ := hv
  have hleft : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t f q.op).obj c).fst =
      schemePt ((q ≫ k) ≫ j) := by
    have h := congrArg ((schemeStack P).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj hc
    exact h.trans ((schemePt_map q.op (k ≫ j)).trans
      (schemePt_ext (d := op V) (Category.assoc q k j).symm))
  have hcomm : (q ≫ k) ≫ j = v ≫ r := by
    apply eq_of_hom_schemePt (d := op V)
    exact eqToHom hleft.symm ≫ b.hom.fst ≫
      (e.hom.as.app ⟨op V⟩).toNatTrans.app (schemePt v) ≫
      eqToHom (schemeStackMap_obj_schemePt r (op V) v)
  refine ⟨V, q, hpb.lift v (q ≫ k) hcomm.symm, hq, hs, hpb.lift_snd _ _ _, ?_⟩
  rw [hpb.lift_fst]
  exact ⟨b⟩

end HodgeAtoms.Stack
