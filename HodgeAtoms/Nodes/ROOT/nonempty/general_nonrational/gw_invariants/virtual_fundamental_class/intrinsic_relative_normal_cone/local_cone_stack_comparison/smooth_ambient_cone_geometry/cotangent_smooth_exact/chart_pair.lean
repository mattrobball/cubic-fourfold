module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Rep" T:max => StackInGroupoids.toSchPseudofunctor (schemeStack T)

/-- The map of stacks of a composite of scheme maps, as an isomorphism of 1-morphisms. -/
private noncomputable def compIso {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    Iso (C := (Rep A ⟶ Rep C)) (schemeStackMap (a ≫ b)) (schemeStackMap a ≫ schemeStackMap b) :=
  eqToIso (schemeStackMap_comp_eq a b)

/-- An étale chart of `P ×_S V` lifts along `q : P' ⟶ P` to an étale chart of `P' ×_S V` on every scheme
étale over the scheme pullback, with the pasted cell. -/
@[blueprint "cotangent_smooth_exact_restricted_chart"]
theorem exists_restrictedChart {S : StackInGroupoids.{u}} {P P' V Q Q' : Scheme.{u}}
    (p : Rep P ⟶ S.toSchPseudofunctor) (p' : Rep P' ⟶ S.toSchPseudofunctor) (q : P' ⟶ P)
    (v : Rep V ⟶ S.toSchPseudofunctor)
    (η : Iso (C := (Rep P' ⟶ S.toSchPseudofunctor)) p' (schemeStackMap q ≫ p))
    (x : Rep Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p v) (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    {r : Q ⟶ P} {s : Q ⟶ V}
    (er : Iso (C := (Rep Q ⟶ Rep P)) (x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) (schemeStackMap r))
    (es : Iso (C := (Rep Q ⟶ Rep V)) (x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) (schemeStackMap s))
    (c : Iso (C := (Rep Q ⟶ S.toSchPseudofunctor)) (schemeStackMap r ≫ p) (schemeStackMap s ≫ v))
    (hcQ : whiskerRightIso er.symm p ≪≫ α_ x _ p ≪≫
      whiskerLeftIso x (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p v) ≪≫ (α_ x _ v).symm ≪≫ whiskerRightIso es v = c)
    (j : Q' ⟶ pullback q r) [Etale j] {t : Q' ⟶ V}
    (ω : Iso (C := (Rep Q' ⟶ Rep P)) (schemeStackMap (j ≫ pullback.fst q r) ≫ schemeStackMap q)
      (schemeStackMap (j ≫ pullback.snd q r) ≫ schemeStackMap r))
    (τ : Iso (C := (Rep Q' ⟶ Rep V)) (schemeStackMap t)
      (schemeStackMap (j ≫ pullback.snd q r) ≫ schemeStackMap s)) :
    ∃ x' : Rep Q' ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p' v,
      IsRepresentableWith (HoldsViaSome @Etale) x' ∧
      ∃ (er' : Iso (C := (Rep Q' ⟶ Rep P')) (x' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v)
          (schemeStackMap (j ≫ pullback.fst q r)))
        (es' : Iso (C := (Rep Q' ⟶ Rep V)) (x' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' v) (schemeStackMap t)),
        whiskerRightIso er'.symm p' ≪≫ α_ x' _ p' ≪≫
          whiskerLeftIso x' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p' v) ≪≫ (α_ x' _ v).symm ≪≫ whiskerRightIso es' v =
        whiskerLeftIso _ η ≪≫ (α_ _ _ p).symm ≪≫ whiskerRightIso ω p ≪≫ α_ _ _ p ≪≫
          whiskerLeftIso _ c ≪≫ (α_ _ _ v).symm ≪≫ whiskerRightIso τ.symm v := by
  let ω₀ : Iso (C := (Rep (pullback q r) ⟶ Rep P))
      (schemeStackMap (pullback.fst q r) ≫ schemeStackMap q)
      (schemeStackMap (pullback.snd q r) ≫ schemeStackMap r) :=
    (compIso _ _).symm ≪≫ eqToIso (congrArg schemeStackMap pullback.condition) ≪≫ compIso _ _
  obtain ⟨x₀, er₀, es₀, h₀, ⟨e⟩⟩ := exists_liftedChart p p' (schemeStackMap q) v η x
    (schemeStackMap r) (schemeStackMap s) er es c hcQ (schemeStackMap (pullback.fst q r))
    (schemeStackMap (pullback.snd q r)) ω₀
  have hx₀ : IsRepresentableWith (HoldsViaSome @Etale) x₀ :=
    isRepresentableWith_etale_of_liftedChart (V := schemeStack V) p p' q v η x hx
      (IsPullback.of_hasPullback q r) er x₀ er₀ e
  let σ := compIso j (pullback.snd q r)
  let κ : Iso (C := (Rep Q' ⟶ Rep V)) (schemeStackMap t)
      (schemeStackMap j ≫ schemeStackMap (pullback.snd q r) ≫ schemeStackMap s) :=
    τ ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) σ (schemeStackMap s) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) (schemeStackMap j)
        (schemeStackMap (pullback.snd q r)) (schemeStackMap s)
  refine ⟨schemeStackMap j ≫ x₀,
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale j) hx₀, _, _,
    chartCell_restrict (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p' v) er₀ es₀ η c ω₀ (Iso.refl _) ω τ
      (compIso j (pullback.fst q r)) σ κ
      (schemeStack_twoCell_eq _ _ _ _ _) (schemeStack_twoCell_eq _ _ _ _ _) h₀⟩

/-- A scheme étale over the scheme pullback is an étale chart of the 2-fibre product of the two maps. -/
@[blueprint "cotangent_smooth_exact_fibre_product_chart"]
theorem exists_fibreProductChart {P P' Q Q' : Scheme.{u}} (q : P' ⟶ P) (r : Q ⟶ P)
    (j : Q' ⟶ pullback q r) [Etale j] :
    ∃ x : Rep Q' ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (F := Rep P') (G := Rep Q) (H := Rep P)
        (schemeStackMap q) (schemeStackMap r),
      IsRepresentableWith (HoldsViaSome @Etale) x ∧
      Nonempty (Iso (C := (Rep Q' ⟶ Rep P'))
        (x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeStackMap q) (schemeStackMap r))
        (schemeStackMap (j ≫ pullback.fst q r))) ∧
      Nonempty (Iso (C := (Rep Q' ⟶ Rep Q))
        (x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap q) (schemeStackMap r))
        (schemeStackMap (j ≫ pullback.snd q r))) := by
  let ω₀ : Iso (C := (Rep (pullback q r) ⟶ Rep P))
      (schemeStackMap (pullback.fst q r) ≫ schemeStackMap q)
      (schemeStackMap (pullback.snd q r) ≫ schemeStackMap r) :=
    (compIso _ _).symm ≪≫ eqToIso (congrArg schemeStackMap pullback.condition) ≪≫ compIso _ _
  let x₀ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeStackMap q) (schemeStackMap r) _ _ ω₀
  let e₁ : x₀ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeStackMap q) (schemeStackMap r) ≅ _ :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (schemeStackMap q) (schemeStackMap r) _ _ ω₀
  let e₂ : x₀ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap q) (schemeStackMap r) ≅ _ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (schemeStackMap q) (schemeStackMap r) _ _ ω₀
  have hx₀ : IsRepresentableWith (HoldsViaSome @Etale) x₀ :=
    isRepresentableWith_etale_of_pullbackLift
      (T := twoFibreProductStack (schemeStackMap q) (schemeStackMap r)) (M := schemeStack Q)
      (isTwoCartesian_snd_fst (schemeStackMap q) (schemeStackMap r)) (schemeStackMap (𝟙 Q))
      (schemeStackMap_representableEtale (𝟙 Q))
      ((compIso _ _).symm ≪≫ eqToIso (congrArg schemeStackMap (Category.id_comp r)))
      (IsPullback.of_hasPullback q r) x₀ e₁
      (e₂ ≪≫ eqToIso (congrArg schemeStackMap (Category.comp_id _).symm) ≪≫ compIso _ _)
  exact ⟨schemeStackMap j ≫ x₀,
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale j) hx₀,
    ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ e₁ ≪≫ (compIso _ _).symm⟩,
    ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ e₂ ≪≫ (compIso _ _).symm⟩⟩

end HodgeAtoms.Stack
