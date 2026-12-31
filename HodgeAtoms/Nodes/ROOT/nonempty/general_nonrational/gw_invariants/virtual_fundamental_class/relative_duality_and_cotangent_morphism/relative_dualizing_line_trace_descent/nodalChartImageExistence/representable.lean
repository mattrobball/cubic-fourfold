module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_scheme_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- A morphism of stacks in groupoids admitting affine nodal scheme charts is representable
by algebraic spaces. -/
theorem nodalChart_isRepresentable {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hf : hasAffineNodalSchemeCharts f) :
    IsRepresentableWith (fun _ _ _ => True) f := by
  refine (isRepresentableWith_iff f).mpr ⟨X.isGroupoid, S.isGroupoid, ?_⟩
  intro T t
  have hchart (x : T) := (hasAffineNodalSchemeCharts_iff f).mp hf T t x
  let U : T → NodalSchemeChart f := fun x => (hchart x).choose
  let r : ∀ x : T, (U x).base ⟶ T := fun x => (hchart x).choose_spec.choose
  have hrEt : ∀ x : T, Etale (r x) := fun x => (hchart x).choose_spec.choose_spec.2.1
  have hry : ∀ x : T, ∃ y : (U x).base, r x y = x :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.1
  have hcell : ∀ x : T,
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U x).base).toSchPseudofunctor) (G := S.toSchPseudofunctor))
        ((schemeStackMap (r x)).vcomp t) (U x).toBase) :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.2
  have hrep : Nonempty (SpaceRep f t) := by
    refine spaceRep_descends_etale_local f t (I := T) (fun x => (U x).base)
      (fun x => schemeStackMap (r x))
      (fun x => by have := hrEt x; exact schemeStackMap_representableEtale (r x))
      (fun x => ?_) (fun x => ?_)
    · obtain ⟨y₀, hy₀⟩ := hry x
      obtain ⟨R, e, hR⟩ := diagonal_chart_cover_scheme_spaceRep (r x)
      refine ⟨x, ?_⟩
      rw [schemeStackMap_def (r x)]
      refine ⟨R, Points.map (eqToHom e.symm) (schemePoint (U x).base y₀), ?_⟩
      rw [← pointsMap_comp, hR, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        schemePoint_map, hy₀]
    · obtain ⟨α⟩ := hcell x
      let sq := (U x).cartesian
      let lift := twoFibreProductLift.{u, u + 1, u, u + 1} f (U x).toBase
        (U x).toCurve (schemeStackMap (U x).family) (cartesianSquareCell sq)
      have hcomm : (TwoCartesianSquareAt.mk sq.square sq.apex_eq sq.fst_heq sq.snd_heq).comm =
          cartesianSquareCell sq :=
        cartesianSquareCell_eq sq
      let R0 : SpaceRep f (U x).toBase :=
        { space := yoneda.obj (U x).curve
          isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj (U x).curve
          equiv := fun b => (lift.app ⟨b⟩).toFunctor
          isEquivalence := fun b => by
            dsimp only [lift]
            rw [← hcomm]
            exact twoCartesianSquareAt_lift_app_isEquivalence sq.square
              (U x).toCurve (schemeStackMap (U x).family) sq.apex_eq sq.fst_heq sq.snd_heq ⟨b⟩
          naturality := fun u => Cat.Hom.toNatIso (lift.naturality u.toLoc) }
      obtain ⟨R', -⟩ := SpaceRep.iso_congr_point (P := fun _ _ _ => True) α.symm R0 trivial
      exact ⟨R'⟩
  obtain ⟨R⟩ := hrep
  exact ⟨R, trivial⟩

/-- Étale locally at a test point, a morphism from a scheme to `S` factors through the affine
base of a nodal scheme chart whose map to `S` is representable étale (in any universe `u`). -/
theorem exists_etale_factor_nodalChart_univ {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hS : IsDeligneMumford S)
    (hc : hasAffineNodalSchemeCharts f) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) S) (x : T) :
    ∃ (U : NodalSchemeChart f) (V : Scheme.{u}) (v : V ⟶ T) (u : V ⟶ U.base),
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
    refine (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a) β).trans ?_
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
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap u) α)

end HodgeAtoms
