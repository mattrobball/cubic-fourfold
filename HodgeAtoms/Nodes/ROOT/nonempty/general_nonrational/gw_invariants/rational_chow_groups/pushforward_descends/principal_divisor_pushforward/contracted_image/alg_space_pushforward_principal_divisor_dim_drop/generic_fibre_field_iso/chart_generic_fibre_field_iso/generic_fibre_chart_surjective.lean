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
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.generic_fibre_chart_unique_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.generic_fibre_chart_factorization
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The generic-point evaluation homomorphism along the scheme chart `pF` of a represented
generic fibre over a dense open scheme chart `jB : h_B ⟶ M₂` is surjective onto `K(F)`. -/
theorem genericFibreChart_evaluation_surjective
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
    (hξpts : ∀ t : Spec F.functionField,
      StackPoints.ofObj
        ((pF.app (.mk (op (Spec F.functionField)))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op (Spec F.functionField))) from
            ⟨⟨F.fromSpecStalk (genericPoint F)⟩⟩)) t = ξ) :
    Function.Surjective (genericPointEvaluation X ξ F pF hξpts) := by
  classical
  set q := F.fromSpecStalk (genericPoint F)
  set K := F.functionField
  have hUnique : ∀ {T : Scheme.{u}} (f₁ f₂ : T ⟶ F),
      Nonempty ((pF.app (.mk (op T))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₁⟩⟩) ≅
        (pF.app (.mk (op T))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₂⟩⟩)) →
      f₁ = f₂ :=
    fun f₁ f₂ h => genericFibreChart_unique_lift hjB_open R e pF hpF f₁ f₂ h
  have hAppTop_eq : ∀ {S : Scheme.{u}} (g₁ g₂ : S ⟶ Spec K),
      g₁ ≫ q = g₂ ≫ q → ∀ t : Γ(Spec K, ⊤), g₁.appTop t = g₂.appTop t := by
    intro S g₁ g₂ hgh t
    rw [(cancel_mono q).mp hgh]
  choose f g hfac using fun (a : {a : (T : Scheme.{u}) ×
      X.toSchPseudofunctor.obj (.mk (op T)) // IsReduced a.1 ∧
      ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}) =>
    genericFibreChart_factorization hjB_open R e pF hpF ξ hβsrc_pt hFgen a.1.1 a.1.2 a.2.1 a.2.2
  intro c
  let a₀ : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨Spec K, (pF.app (.mk (op (Spec K)))).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj (.mk (op (Spec K))) from ⟨⟨q⟩⟩)⟩,
      inferInstance, hξpts⟩
  have hMem : (fun a => (g a).appTop ((Scheme.ΓSpecIso K).inv c)) ∈ functionField X ξ := by
    intro a b g' h
    obtain ⟨hb⟩ := (hfac b).1
    obtain ⟨ha⟩ := (hfac a).1
    obtain ⟨he⟩ := h
    have hNat := (Cat.Hom.toNatIso (pF.naturality g'.op.toLoc)).app
      (show (schemeStack F).toSchPseudofunctor.obj (.mk (op a.1.1)) from ⟨⟨f a⟩⟩)
    have hij : Nonempty ((pF.app (.mk (op b.1.1))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op b.1.1)) from ⟨⟨f b⟩⟩) ≅
        (pF.app (.mk (op b.1.1))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op b.1.1)) from ⟨⟨g' ≫ f a⟩⟩)) :=
      ⟨hb ≪≫ he ≪≫ (X.toSchPseudofunctor.map g'.op.toLoc).toFunctor.mapIso ha.symm ≪≫
        hNat.symm⟩
    have hf : f b = g' ≫ f a := hUnique (f b) (g' ≫ f a) hij
    have hqab : g b ≫ q = (g' ≫ g a) ≫ q := by
      calc g b ≫ q = f b := (hfac b).2.symm
        _ = g' ≫ f a := hf
        _ = g' ≫ (g a ≫ q) := by rw [(hfac a).2]
        _ = (g' ≫ g a) ≫ q := by rw [Category.assoc]
    have hEq := hAppTop_eq (g b) (g' ≫ g a) hqab ((Scheme.ΓSpecIso K).inv c)
    rw [Scheme.Hom.comp_appTop] at hEq
    simpa using hEq
  let s : ↥(functionField X ξ) :=
    ⟨fun a => (g a).appTop ((Scheme.ΓSpecIso K).inv c), hMem⟩
  refine ⟨s, ?_⟩
  have hEval' : (genericPointEvaluation X ξ F pF hξpts) s =
      (Scheme.ΓSpecIso K).hom.hom ((g a₀).appTop ((Scheme.ΓSpecIso K).inv c)) := by
    rw [genericPointEvaluation_apply ξ F pF hξpts s]
  rw [hEval']
  have ha₀ : f a₀ = q := hUnique (f a₀) q (hfac a₀).1
  have h1 : g a₀ ≫ q = (𝟙 (Spec K)) ≫ q := by
    calc g a₀ ≫ q = f a₀ := (hfac a₀).2.symm
      _ = q := ha₀
      _ = (𝟙 (Spec K)) ≫ q := (Category.id_comp q).symm
  have h3 := hAppTop_eq (g a₀) (𝟙 (Spec K)) h1 ((Scheme.ΓSpecIso K).inv c)
  rw [Scheme.Hom.id_appTop] at h3
  rw [show (g a₀).appTop ((Scheme.ΓSpecIso K).inv c) = (Scheme.ΓSpecIso K).inv c from h3]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso K).inv_hom_id c

end HodgeAtoms.Stack
