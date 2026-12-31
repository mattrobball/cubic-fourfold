module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

/-- Étale locally at a test point, the test map factors through the affine base of
a nodal scheme chart whose map to the stack is itself representable étale. -/
theorem exists_etale_factor_nodalChart {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S) (hS : IsDeligneMumford S)
    (hc : hasAffineNodalSchemeCharts f) {T : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack T) S) (x : T) :
    ∃ (U : NodalSchemeChart f) (V : Scheme.{0}) (v : V ⟶ T) (u : V ⟶ U.base),
      IsAffine U.base ∧ IsRepresentableWith (HoldsViaSome @Etale) U.toBase ∧
      IsAffine V ∧ Etale v ∧ (∃ y, v y = x) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := S.toSchPseudofunctor))
        ((schemeStackMap v).vcomp t) ((schemeStackMap u).vcomp U.toBase)) := by
  obtain ⟨B, b, het, hsurj⟩ := hS.exists_etale_atlas
  obtain ⟨V₀, v₀, u₀, -, hv, ⟨y₀, hy⟩, ⟨β⟩⟩ :=
    exists_affine_etale_lift_through_atlas b het hsurj t x
  obtain ⟨U, r, hU, hr, ⟨z, hz⟩, ⟨α⟩⟩ :=
    (hasAffineNodalSchemeCharts_iff f).mp hc B b (u₀ y₀)
  have hbase : IsRepresentableWith (HoldsViaSome @Etale) U.toBase :=
    isRepresentableWith_of_iso α
      (compositionRepresentableEtale (schemeStackMap r) b (schemeStackMap_representableEtale r) het)
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := u₀) (g := r) y₀ z hz.symm
  obtain ⟨R, i, hi, ⟨y, hyi⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (X := pullback u₀ r) (x := w) (U := ⊤) (by simp)
  let a : Spec R ⟶ V₀ := i ≫ pullback.fst u₀ r
  let u : Spec R ⟶ U.base := i ≫ pullback.snd u₀ r
  have ha : Etale a := by unfold a; infer_instance
  have he : a ≫ u₀ = u ≫ r := by
    unfold a u
    rw [Category.assoc, Category.assoc, pullback.condition]
  refine ⟨U, Spec R, a ≫ v₀, u, hU, hbase, inferInstance, inferInstance, ⟨y, ?_⟩, ⟨?_⟩⟩
  · change v₀ (pullback.fst u₀ r (i y)) = x
    rw [hyi, hw, hy]
  · rw [schemeStackMap_comp_eq a v₀]
    refine (Pseudofunctor.StrongTrans.associator (schemeStackMap a) (schemeStackMap v₀) t).trans ?_
    refine (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap a) β).trans ?_
    refine (Pseudofunctor.StrongTrans.associator (schemeStackMap a) (schemeStackMap u₀) b).symm.trans ?_
    have eq : (schemeStackMap a).vcomp (schemeStackMap u₀) =
        (schemeStackMap u).vcomp (schemeStackMap r) := by
      rw [← schemeStackMap_comp_eq, he, schemeStackMap_comp_eq]
    change @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (Spec R)).toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (((schemeStackMap a).vcomp (schemeStackMap u₀)).vcomp b)
      ((schemeStackMap u).vcomp U.toBase)
    rw [eq]
    exact (Pseudofunctor.StrongTrans.associator (schemeStackMap u) (schemeStackMap r) b).trans
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap u) α)

end HodgeAtoms.Stack
