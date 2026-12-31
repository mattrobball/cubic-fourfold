module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A strong transformation between scheme stacks whose component functors send every
point `w : T ⟶ V` to `w ≫ f` is the strong transformation induced by `f` itself. -/
@[blueprint "etale_chart_pullback_phi_eq"]
theorem etaleChartPullback_phi_eq {V U : Scheme.{u}} (f : V ⟶ U)
    (φs : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (hφs : ∀ (T : Scheme.{u}) (w : T ⟶ V),
      (φs.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk (w ≫ f))) :
    φs = ofPresheafHom (yoneda.map f) := by
  have hpoint : ∀ (T : Scheme.{u})
      (x : (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T)
          ((φs.app ⟨op T⟩).toFunctor.obj x) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T)
          (((ofPresheafHom (yoneda.map f)).app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    set ψ : T ⟶ V :=
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op T) x with hψ
    have hx : x =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op T)).symm ψ :=
      (Equiv.symm_apply_apply _ x).symm
    have hφ : (φs.app ⟨op T⟩).toFunctor.obj x =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T)).symm (ψ ≫ f) := by
      rw [hx]
      exact hφs T ψ
    have hθeq : ofPresheafHom (yoneda.map f) = HodgeAtoms.schemeStackMap f :=
      (HodgeAtoms.schemeStackMap_def f).symm
    have hθ : ((ofPresheafHom (yoneda.map f)).app ⟨op T⟩).toFunctor.obj x =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T)).symm (ψ ≫ f) := by
      rw [hx, hθeq]
      exact schemeStackMap_app_obj_point f ψ
    rw [hφ, hθ]
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification φs
      (ofPresheafHom (yoneda.map f))) :=
    modification_pointwise_iff.mpr hpoint
  exact strongTrans_eq_of_modification_ofAlgSpace
    (M := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U)
    (η := φs) (θ := ofPresheafHom (yoneda.map f)) hmod

end HodgeAtoms.Stack
