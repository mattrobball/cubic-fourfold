module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_point_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_factor_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_scheme_space_rep

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pointwise étale-local charts on the base can be pulled back to a jointly surjective étale
family of scheme maps to a test scheme, each equipped with a lift to one base chart. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover"]
theorem diagonal_local_chart_cover
    {X E' : StackInGroupoids.{u}} {I : Type u}
    (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (π' : StackInGroupoids.Hom E' X)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) E') :
    ∃ (J : Type u) (W : J → Scheme.{u})
      (q : ∀ j, StackInGroupoids.Hom (schemeStack (W j)) (schemeStack T))
      (i : J → I)
      (r : ∀ j, StackInGroupoids.Hom (schemeStack (W j)) (schemeStack (V (i j)))),
      (∀ j, IsRepresentableWith (HoldsViaSome @Etale) (q j)) ∧
      (∀ (x : T), ∃ (j : J)
        (R : SpaceRep (q j) (Pseudofunctor.StrongTrans.id _))
        (y : Points R.space), Points.map R.toBase y = schemePoint T x) ∧
      ∀ j, Nonempty (@CategoryTheory.Iso
        (StackInGroupoids.Hom (schemeStack (W j)) X)
        (Bicategory.homCategory (schemeStack (W j)).toSchPseudofunctor X.toSchPseudofunctor)
        (((q j).vcomp t).vcomp π') ((r j).vcomp (v (i j)))) := by
  classical
  have key : ∀ i, ∃ (R : SpaceRep (v i) (t.vcomp π')) (π : EtalePresentation R.space),
      Etale (yoneda.preimage (π.a ≫ R.toBase)) := by
    intro i
    obtain ⟨R, π, hπ⟩ := (hv_etale i).2.2 T (t.vcomp π')
    exact ⟨R, π, hπ⟩
  choose R π hπ using key
  have keyr : ∀ i, ∃ r : (schemeStack ((π i).U)).toSchPseudofunctor ⟶
        (schemeStack (V i)).toSchPseudofunctor,
      Nonempty (@CategoryTheory.Iso ((schemeStack ((π i).U)).toSchPseudofunctor ⟶
          X.toSchPseudofunctor)
        (Bicategory.homCategory (schemeStack ((π i).U)).toSchPseudofunctor X.toSchPseudofunctor)
        (((ofPresheafHom (yoneda.map (yoneda.preimage ((π i).a ≫ (R i).toBase))) :
            (schemeStack ((π i).U)).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫
          (t.vcomp π')))
        (r ≫ (v i))) := by
    intro i
    obtain ⟨r, _, hr⟩ := diagonal_chart_cover_factor_iso (R i) (π i).a
    exact ⟨r, hr⟩
  choose r hr using keyr
  have hcast : ∀ {A B : SchemePresheaf.{u}} (e : A = B) (p : Points B),
      Points.map (eqToHom e) (e.symm ▸ p) = p := by
    intro A B e p
    cases e
    exact pointsMap_id _ _
  refine ⟨I, fun i => (π i).U,
    fun i => (ofPresheafHom (yoneda.map (yoneda.preimage ((π i).a ≫ (R i).toBase))) :
      (schemeStack ((π i).U)).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor),
    id, r, ?_, ?_, ?_⟩
  · intro i
    exact schemeMap_isRepresentableWith _ (hπ i)
  · intro x
    obtain ⟨i, Rhv, y, hy⟩ := hv_joint T (t.vcomp π') x
    obtain ⟨y', hy'⟩ := spaceRep_point_transport Rhv (R i) y
    obtain ⟨w, hw⟩ := etaleAtlas_points_surjective (π i).a (π i).isEtaleAtlas y'
    change Points.map (π i).a (schemePoint ((π i).U) w) = y' at hw
    obtain ⟨Rq, e, hto⟩ :=
      diagonal_chart_cover_scheme_spaceRep (yoneda.preimage ((π i).a ≫ (R i).toBase))
    refine ⟨i, Rq, e.symm ▸ schemePoint ((π i).U) w, ?_⟩
    calc Points.map Rq.toBase (e.symm ▸ schemePoint ((π i).U) w)
        = Points.map (yoneda.map (yoneda.preimage ((π i).a ≫ (R i).toBase)))
            (schemePoint ((π i).U) w) := by
          rw [hto, pointsMap_comp, hcast]
      _ = Points.map ((π i).a ≫ (R i).toBase) (schemePoint ((π i).U) w) := by
          rw [yoneda.map_preimage]
      _ = Points.map (R i).toBase (Points.map (π i).a (schemePoint ((π i).U) w)) :=
          pointsMap_comp _ _ _
      _ = Points.map (R i).toBase y' := by rw [hw]
      _ = schemePoint T x := hy'.trans hy
  · intro i
    obtain ⟨eiso⟩ := hr i
    exact ⟨(Bicategory.associator _ _ _).trans eiso⟩

end HodgeAtoms.Stack
