module

public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.points_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.generic_fibre_chart_unique_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_function_field_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_generic_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.representable_open_immersion_of_presheaf_hom
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme_eq_iff
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem genericFibreChart_factorization_basePoint
    {X : StackInGroupoids.{u}}
    {M₂ : AlgSpace.{u}}
    {B : Scheme.{u}} [IsIntegral B]
    {jB : yoneda.obj B ⟶ M₂.obj}
    {φsrc : X.toSchPseudofunctor.StrongTrans (ofAlgSpace M₂).toSchPseudofunctor}
    (ξ : StackPoints X)
    (hβsrc_pt : coarseOpenPointMap φsrc ξ =
      Points.map jB (schemePoint B (genericPoint B)))
    (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T)))
    (hy : ∀ t : T, StackPoints.ofObj y t = ξ) :
    ∀ t : T, StackPoints.ofObj ((φsrc.app (.mk (op T))).toFunctor.obj y) t =
      StackPoints.ofScheme
        (show StackInGroupoids.Hom (schemeStack B) (ofAlgSpace M₂) from
          HodgeAtoms.Stack.ofPresheafHom jB)
        (genericPoint B) := by
  let pB : StackInGroupoids.Hom (schemeStack B) (ofAlgSpace M₂) :=
    HodgeAtoms.Stack.ofPresheafHom jB
  let y₂ : (ofAlgSpace M₂).toSchPseudofunctor.obj (.mk (op T)) :=
    (φsrc.app (.mk (op T))).toFunctor.obj y
  intro t
  let S : Scheme.{u} := Spec (T.residueField t)
  have hS : IsSpecOfField S := ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let cₜ : S ⟶ T := T.fromSpecResidueField t
  have hptEq : coarseOpenPointMap φsrc (StackPoints.ofObj y t) =
      Points.map jB (schemePoint B (genericPoint B)) :=
    (congrArg (coarseOpenPointMap φsrc) (hy t)).trans hβsrc_pt
  have hmk : StackPoints.ofObj y t =
      StackPoints.mk ⟨S, hS, (X.toSchPseudofunctor.map cₜ.op.toLoc).toFunctor.obj y⟩ := by
    rw [StackPoints.ofObj_eq_quot_mk]
    rfl
  have hcoarse : coarseOpenPointMap φsrc (StackPoints.ofObj y t) =
      Points.mk ⟨S, hS, pt M₂.obj
        ((φsrc.app ⟨op S⟩).toFunctor.obj
          ((X.toSchPseudofunctor.map cₜ.op.toLoc).toFunctor.obj y))⟩ := by
    rw [hmk]
    exact coarseOpenPointMap_mk φsrc _
  rw [hcoarse, schemePoint_eq, Points.map_mk] at hptEq
  obtain ⟨L, hL, aL, bL, hcomm⟩ := points_mk_eq_iff.1 hptEq
  have hnat : pt M₂.obj ((φsrc.app ⟨op S⟩).toFunctor.obj
        ((X.toSchPseudofunctor.map cₜ.op.toLoc).toFunctor.obj y)) =
      pt M₂.obj (((ofAlgSpace M₂).toSchPseudofunctor.map cₜ.op.toLoc).toFunctor.obj y₂) :=
    hom_eq M₂.obj ((Cat.Hom.toNatIso (φsrc.naturality cₜ.op.toLoc)).hom.app y)
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
  apply Quot.sound
  refine ⟨L, hL, aL, bL, ⟨eqToIso ?_⟩⟩
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := M₂.obj) (op L)).apply_eq_iff_eq.mp
  have hLHS : pt M₂.obj (((ofAlgSpace M₂).toSchPseudofunctor.map aL.op.toLoc).toFunctor.obj
        (((ofAlgSpace M₂).toSchPseudofunctor.map cₜ.op.toLoc).toFunctor.obj y₂)) =
      M₂.obj.map aL.op (pt M₂.obj
        ((φsrc.app ⟨op S⟩).toFunctor.obj
          ((X.toSchPseudofunctor.map cₜ.op.toLoc).toFunctor.obj y))) := by
    rw [hnat]
    exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := M₂.obj) aL.op.toLoc _
  have hRHS : pt M₂.obj (((ofAlgSpace M₂).toSchPseudofunctor.map bL.op.toLoc).toFunctor.obj
        (((ofAlgSpace M₂).toSchPseudofunctor.map
          (B.fromSpecResidueField (genericPoint B)).op.toLoc).toFunctor.obj
          ((pB.app ⟨op B⟩).toFunctor.obj
            (show (schemeStack B).toSchPseudofunctor.obj ⟨op B⟩ from ⟨⟨𝟙 B⟩⟩)))) =
      M₂.obj.map bL.op
        (jB.app (op (Spec (B.residueField (genericPoint B))))
          (B.fromSpecResidueField (genericPoint B))) := by
    have hjnat : M₂.obj.map (B.fromSpecResidueField (genericPoint B)).op (jB.app (op B) (𝟙 B)) =
        jB.app (op (Spec (B.residueField (genericPoint B))))
          (B.fromSpecResidueField (genericPoint B)) := by
      simpa [Category.comp_id] using
        (jB.naturality_apply (B.fromSpecResidueField (genericPoint B)).op (𝟙 B)).symm
    have hstep1 : pt M₂.obj (((ofAlgSpace M₂).toSchPseudofunctor.map bL.op.toLoc).toFunctor.obj
          (((ofAlgSpace M₂).toSchPseudofunctor.map
            (B.fromSpecResidueField (genericPoint B)).op.toLoc).toFunctor.obj
            ((pB.app ⟨op B⟩).toFunctor.obj
              (show (schemeStack B).toSchPseudofunctor.obj ⟨op B⟩ from ⟨⟨𝟙 B⟩⟩)))) =
        M₂.obj.map bL.op (pt M₂.obj
          (((ofAlgSpace M₂).toSchPseudofunctor.map
            (B.fromSpecResidueField (genericPoint B)).op.toLoc).toFunctor.obj
            ((pB.app ⟨op B⟩).toFunctor.obj
              (show (schemeStack B).toSchPseudofunctor.obj ⟨op B⟩ from ⟨⟨𝟙 B⟩⟩)))) :=
      Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := M₂.obj) bL.op.toLoc _
    have hstep2 : pt M₂.obj
          (((ofAlgSpace M₂).toSchPseudofunctor.map
            (B.fromSpecResidueField (genericPoint B)).op.toLoc).toFunctor.obj
            ((pB.app ⟨op B⟩).toFunctor.obj
              (show (schemeStack B).toSchPseudofunctor.obj ⟨op B⟩ from ⟨⟨𝟙 B⟩⟩))) =
        M₂.obj.map (B.fromSpecResidueField (genericPoint B)).op (jB.app (op B) (𝟙 B)) :=
      (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := M₂.obj)
        (B.fromSpecResidueField (genericPoint B)).op.toLoc _).trans
        (congrArg (M₂.obj.map (B.fromSpecResidueField (genericPoint B)).op)
          (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj jB
            (show (schemeStack B).toSchPseudofunctor.obj ⟨op B⟩ from ⟨⟨𝟙 B⟩⟩)))
    exact hstep1.trans (congrArg (M₂.obj.map bL.op) (hstep2.trans hjnat))
  exact hLHS.trans (hcomm.trans hRHS.symm)

private theorem genericFibreChart_factorization_baseLift
    {X : StackInGroupoids.{u}}
    {M₂ : AlgSpace.{u}}
    {B : Scheme.{u}} [IsIntegral B]
    {jB : yoneda.obj B ⟶ M₂.obj}
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    {φsrc : X.toSchPseudofunctor.StrongTrans (ofAlgSpace M₂).toSchPseudofunctor}
    (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T)))
    (hT : IsReduced T)
    (hy₂ : ∀ t : T, StackPoints.ofObj ((φsrc.app (.mk (op T))).toFunctor.obj y) t =
      StackPoints.ofScheme
        (show StackInGroupoids.Hom (schemeStack B) (ofAlgSpace M₂) from
          HodgeAtoms.Stack.ofPresheafHom jB)
        (genericPoint B)) :
    ∃ b : T ⟶ Spec (B.residueField (genericPoint B)),
      (φsrc.app ⟨op T⟩).toFunctor.obj y =
        ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app ⟨op T⟩).toFunctor.obj
          (show (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj
            ⟨op T⟩ from ⟨⟨b⟩⟩) := by
  let pB : StackInGroupoids.Hom (schemeStack B) (ofAlgSpace M₂) :=
    HodgeAtoms.Stack.ofPresheafHom jB
  let y₂ : (ofAlgSpace M₂).toSchPseudofunctor.obj (.mk (op T)) :=
    (φsrc.app (.mk (op T))).toFunctor.obj y
  obtain ⟨fB, gB, ⟨hisoB⟩, hfB⟩ :=
    denseOpenChartFunctionFieldFactorization (X := ofAlgSpace M₂) (U := B)
      pB
      (representableOpenImmersion_ofPresheafHom hjB_open) T y₂ hT hy₂
  have := Stacks.AlgebraicGeometry.isIso_residue_genericPoint B
  let b : T ⟶ Spec (B.residueField (genericPoint B)) :=
    gB ≫ inv (Spec.map (B.residue (genericPoint B)))
  have hb : b ≫ B.fromSpecResidueField (genericPoint B) = fB := by
    dsimp only [b, Scheme.fromSpecResidueField]
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
    exact hfB.symm
  refine ⟨b, ?_⟩
  have h1 : pt M₂.obj ((pB.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨fB⟩⟩)) =
      pt M₂.obj y₂ :=
    hom_eq M₂.obj hisoB.hom
  have h1' : pt M₂.obj ((pB.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨fB⟩⟩)) =
      jB.app (op T) fB :=
    Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj jB
      (show (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨fB⟩⟩)
  have h2 : jB.app (op T) fB = jB.app (op T) (b ≫ B.fromSpecResidueField (genericPoint B)) :=
    congrArg (jB.app (op T)) hb.symm
  have h3 : pt M₂.obj (((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app ⟨op T⟩).toFunctor.obj
        (show (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj
          ⟨op T⟩ from ⟨⟨b⟩⟩)) =
      jB.app (op T) (b ≫ B.fromSpecResidueField (genericPoint B)) :=
    Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      (show (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj
        ⟨op T⟩ from ⟨⟨b⟩⟩)
  have hptT : pt M₂.obj y₂ =
      pt M₂.obj (((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app ⟨op T⟩).toFunctor.obj
        (show (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj
          ⟨op T⟩ from ⟨⟨b⟩⟩)) :=
    (h1.symm.trans (h1'.trans h2)).trans h3.symm
  exact (Pseudofunctor.ofPresheaf.objEquiv (P := M₂.obj) (op T)).apply_eq_iff_eq.mp hptT

private theorem genericFibreChart_factorization_pairLift
    {X : StackInGroupoids.{u}}
    {G : SchPseudofunctor.{u}}
    {S₀ : Scheme.{u}}
    {φsrc : X.toSchPseudofunctor.StrongTrans G}
    {tB : (schemeStack S₀).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep φsrc tB)
    {F : Scheme.{u}} (e : yoneda.obj F ≅ R.space)
    (pF : StackInGroupoids.Hom (schemeStack F) X)
    (hpF : ∀ {S : Scheme.{u}} (u : S ⟶ F),
      (pF.app (.mk (op S))).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨u⟩⟩) =
        ((R.equiv (op S)).obj ⟨⟨e.hom.app (op S) u⟩⟩).fst)
    (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T)))
    (b : T ⟶ S₀)
    (hobjT : (φsrc.app ⟨op T⟩).toFunctor.obj y =
      (tB.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack S₀).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨b⟩⟩)) :
    ∃ f : T ⟶ F, Nonempty
      ((pF.app (.mk (op T))).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) := by
  let cT : Limits.CategoricalPullback (φsrc.app ⟨op T⟩).toFunctor (tB.app ⟨op T⟩).toFunctor :=
    ⟨y, show (schemeStack S₀).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨b⟩⟩, eqToIso hobjT⟩
  let f : T ⟶ F := e.inv.app (op T) (R.pointOf cT)
  refine ⟨f, ⟨?_⟩⟩
  have h1 : (pF.app ⟨op T⟩).toFunctor.obj
      (show (schemeStack F).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨f⟩⟩) =
      ((R.equiv (op T)).obj ⟨⟨e.hom.app (op T) f⟩⟩).fst := hpF f
  have h2 : e.hom.app (op T) f = R.pointOf cT :=
    ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op T)) (R.pointOf cT)
  have h12 : (pF.app ⟨op T⟩).toFunctor.obj
      (show (schemeStack F).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨f⟩⟩) =
      ((R.equiv (op T)).obj ⟨⟨R.pointOf cT⟩⟩).fst :=
    h1.trans (congrArg (fun r => ((R.equiv (op T)).obj ⟨⟨r⟩⟩).fst) h2)
  have := R.isEquivalence (op T)
  have h4 : (R.equiv (op T)).obj ⟨⟨R.pointOf cT⟩⟩ ≅ cT :=
    (R.equiv (op T)).asEquivalence.counitIso.app cT
  have h4fst : ((R.equiv (op T)).obj ⟨⟨R.pointOf cT⟩⟩).fst ≅ y :=
    (Limits.CategoricalPullback.π₁ (φsrc.app ⟨op T⟩).toFunctor (tB.app ⟨op T⟩).toFunctor).mapIso h4
  exact (eqToIso h12).trans h4fst

private theorem genericFibreChart_factorization_generic
    {X : StackInGroupoids.{u}}
    {M₂ : AlgSpace.{u}}
    {B : Scheme.{u}} [IsIntegral B]
    {jB : yoneda.obj B ⟶ M₂.obj}
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    {φsrc : X.toSchPseudofunctor.StrongTrans (ofAlgSpace M₂).toSchPseudofunctor}
    (R : SpaceRep φsrc
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)))
    {F : Scheme.{u}} [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (pF : StackInGroupoids.Hom (schemeStack F) X)
    (hpF : ∀ {S : Scheme.{u}} (u : S ⟶ F),
      (pF.app (.mk (op S))).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨u⟩⟩) =
        ((R.equiv (op S)).obj ⟨⟨e.hom.app (op S) u⟩⟩).fst)
    (ξ : StackPoints X)
    (hFgen : StackPoints.ofScheme pF (genericPoint F) = ξ)
    (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T)))
    (hy : ∀ t : T, StackPoints.ofObj y t = ξ)
    (f : T ⟶ F)
    (hpFT : (pF.app (.mk (op T))).toFunctor.obj
      (show (schemeStack F).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) :
    ∀ t : T, f t = genericPoint F := by
  intro t
  have h1 : StackPoints.ofScheme pF (f t) =
      StackPoints.ofObj ((pF.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨f⟩⟩)) t :=
    (StackPoints.ofObj_app_schemeMap pF f t).symm
  have h2 : StackPoints.ofObj ((pF.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨f⟩⟩)) t =
      StackPoints.ofObj y t :=
    coarseGenericPoint_eq_of_iso _ y hpFT t
  have hEq : StackPoints.ofScheme pF (f t) = StackPoints.ofScheme pF (genericPoint F) :=
    h1.trans (h2.trans ((hy t).trans hFgen.symm))
  obtain ⟨L, _, l, t₁, t₂, ht₁, ht₂, hisoL⟩ :=
    (StackPoints.ofScheme_eq_iff pF (f t) (genericPoint F)).mp hEq
  have htEq : t₁ = t₂ := genericFibreChart_unique_lift hjB_open R e pF hpF t₁ t₂ hisoL
  rw [← ht₁, htEq, ht₂]

/-- Any object of `X` over a reduced test scheme `T` whose every point maps to a stack point `ξ`
lying over the generic point of `B` and hit by the generic point of the generic-fibre scheme `F`
lifts along the generic-fibre chart `pF` and factors through `Spec K(F)`. -/
theorem genericFibreChart_factorization
    {X : StackInGroupoids.{u}}
    {M₂ : AlgSpace.{u}}
    {B : Scheme.{u}} [IsIntegral B]
    {jB : yoneda.obj B ⟶ M₂.obj}
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    {φsrc : X.toSchPseudofunctor.StrongTrans (ofAlgSpace M₂).toSchPseudofunctor}
    (R : SpaceRep φsrc
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)))
    {F : Scheme.{u}} [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (pF : StackInGroupoids.Hom (schemeStack F) X)
    (hpF : ∀ {S : Scheme.{u}} (u : S ⟶ F),
      (pF.app (.mk (op S))).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨u⟩⟩) =
        ((R.equiv (op S)).obj ⟨⟨e.hom.app (op S) u⟩⟩).fst)
    (ξ : StackPoints X)
    (hβsrc_pt : coarseOpenPointMap φsrc ξ =
      Points.map jB (schemePoint B (genericPoint B)))
    (hFgen : StackPoints.ofScheme pF (genericPoint F) = ξ)
    (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T)))
    (hT : IsReduced T) (hy : ∀ t : T, StackPoints.ofObj y t = ξ) :
    ∃ (f : T ⟶ F) (g : T ⟶ Spec F.functionField),
      Nonempty
        ((pF.app (.mk (op T))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) ∧
        f = g ≫ F.fromSpecStalk (genericPoint F) := by
  have hy₂ := genericFibreChart_factorization_basePoint ξ hβsrc_pt T y hy
  obtain ⟨b, hobjT⟩ := genericFibreChart_factorization_baseLift hjB_open T y hT hy₂
  obtain ⟨f, ⟨hpFT⟩⟩ := genericFibreChart_factorization_pairLift R e pF hpF T y b hobjT
  have hft := genericFibreChart_factorization_generic hjB_open R e pF hpF ξ hFgen T y hy f hpFT
  obtain ⟨g, hg⟩ :=
    denseOpenChartGenericFactor T (genericPoint F) f (fun t => (hft t).symm ▸ specializes_rfl)
  exact ⟨f, g, ⟨hpFT⟩, hg⟩

end HodgeAtoms.Stack
