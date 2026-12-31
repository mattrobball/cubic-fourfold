module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Stack.IntegralSubstack

/-- The inclusion of a closed substack is fully faithful on every fibre. -/
private theorem cartier_inclusion_full_faithful {B : Scheme.{u}} (X : StackOver B)
    (W : ClosedSubstack X.X) :
    ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((W.inclusionOver X).left.app b).toFunctor.Full ∧
        ((W.inclusionOver X).left.app b).toFunctor.Faithful :=
  fun b => ⟨(ObjectProperty.fullyFaithfulι (W.objects.prop b)).full,
    (ObjectProperty.fullyFaithfulι (W.objects.prop b)).faithful⟩

/-- A morphism of stacks with a strict two-sided inverse is fully faithful on
every fibre. -/
private theorem cartier_inverse_full_faithful {S T : StackInGroupoids.{u}}
    (F : StackInGroupoids.Hom S T) (G : StackInGroupoids.Hom T S)
    (h1 : F.vcomp G = Pseudofunctor.StrongTrans.id _)
    (h2 : G.vcomp F = Pseudofunctor.StrongTrans.id _)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (F.app b).toFunctor.Full ∧ (F.app b).toFunctor.Faithful := by
  have h1' : (F.app b).toFunctor ⋙ (G.app b).toFunctor = 𝟭 _ :=
    congrArg (fun m => (m.app b).toFunctor) h1
  have h2' : (G.app b).toFunctor ⋙ (F.app b).toFunctor = 𝟭 _ :=
    congrArg (fun m => (m.app b).toFunctor) h2
  let e := CategoryTheory.Equivalence.mk (F.app b).toFunctor (G.app b).toFunctor
    (eqToIso h1'.symm) (eqToIso h2')
  haveI : (F.app b).toFunctor.IsEquivalence := e.isEquivalence_functor
  exact ⟨inferInstance, inferInstance⟩

/-- The identity morphism of a stack is fully faithful on every fibre. -/
private theorem cartier_id_full_faithful (S : StackInGroupoids.{u})
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((Pseudofunctor.StrongTrans.id S.toSchPseudofunctor).app b).toFunctor.Full ∧
      ((Pseudofunctor.StrongTrans.id S.toSchPseudofunctor).app b).toFunctor.Faithful :=
  ⟨CategoryTheory.Functor.Full.id, CategoryTheory.Functor.Faithful.id⟩

/-- Over a closed subscheme of an integral substack of the chart, the fibre of
the chart map over an étale atlas of the zero fibre of the image is the scheme
theoretic preimage in the atlas. -/
theorem cartier_chart_fibre_square {K : Type u} [Field K]
    {X D : StackOver (Spec (CommRingCat.of K))} (C : ClosedSubstack D.X)
    (p : StackOver.Hom X D)
    (WX0 : IntegralClosedSubstack X) (V : IntegralClosedSubstack D)
    (rV : StackOver.Hom (WX0.W.toStackOver X) (V.W.toStackOver D))
    (hfac : Nonempty (((show WX0.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from rV.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from
          (V.W.inclusionOver D).left)) ≅
      ((show WX0.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (WX0.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from p.left))))
    {Ws Ds A_V Z_A PU Z_PU E : Scheme.{u}}
    (chartW : StackInGroupoids.Hom (schemeStack Ws) WX0.W.toStack)
    (invW : StackInGroupoids.Hom WX0.W.toStack (schemeStack Ws))
    (hinvW : invW.vcomp chartW = Pseudofunctor.StrongTrans.id _)
    (hchartW : chartW.vcomp invW = Pseudofunctor.StrongTrans.id _)
    (t_V : StackInGroupoids.Hom (schemeStack A_V) V.W.toStack)
    (q0 : StackInGroupoids.Hom (schemeStack PU) WX0.W.toStack)
    (projU : PU ⟶ A_V)
    (hcartPU : IsTwoCartesian q0 (HodgeAtoms.schemeStackMap projU) rV.left t_V)
    (zi : Z_A ⟶ A_V) (qC : StackInGroupoids.Hom (schemeStack Z_A) C.toStack)
    (hqC1 : qC.vcomp (C.inclusionOver D).left =
      (HodgeAtoms.schemeStackMap zi).vcomp (t_V.vcomp (V.W.inclusionOver D).left))
    (πW : PU ⟶ Ws) (hπW : HodgeAtoms.schemeStackMap πW = q0.vcomp invW)
    (δ : Ds ⟶ Ws) (qD : StackInGroupoids.Hom (schemeStack Ds) C.toStack)
    (hqD : Nonempty (((show (schemeStack Ds).toSchPseudofunctor ⟶
          C.toStack.toSchPseudofunctor from qD) ≫
        (show C.toStack.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from
          (C.inclusionOver D).left)) ≅
      ((show (schemeStack Ds).toSchPseudofunctor ⟶
          (schemeStack Ws).toSchPseudofunctor from HodgeAtoms.schemeStackMap δ) ≫
        (show (schemeStack Ws).toSchPseudofunctor ⟶
          WX0.W.toStack.toSchPseudofunctor from chartW) ≫
        (show WX0.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (WX0.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from p.left))))
    (a : Z_PU ⟶ PU) (b : Z_PU ⟶ Z_A) (hZ : IsPullback a b projU zi)
    (e1 : E ⟶ Z_PU) (e2 : E ⟶ Ds) (hE : IsPullback e1 e2 (a ≫ πW) δ) :
    IsTwoCartesian (HodgeAtoms.schemeStackMap e2)
      (HodgeAtoms.schemeStackMap (e1 ≫ b)) qD qC := by
  have S1 := schemePullbackIsTwoCartesian hZ
  have S2 := isTwoCartesian_paste_left hcartPU S1
    (top' := (HodgeAtoms.schemeStackMap a).vcomp q0)
    (bottom' := (HodgeAtoms.schemeStackMap zi).vcomp t_V) rfl rfl
  let sa : (schemeStack Z_PU).toSchPseudofunctor ⟶ (schemeStack PU).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap a
  let sπ : (schemeStack PU).toSchPseudofunctor ⟶ (schemeStack Ws).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap πW
  let q0s : (schemeStack PU).toSchPseudofunctor ⟶ WX0.W.toStack.toSchPseudofunctor := q0
  let cw : (schemeStack Ws).toSchPseudofunctor ⟶ WX0.W.toStack.toSchPseudofunctor := chartW
  let iw : WX0.W.toStack.toSchPseudofunctor ⟶ (schemeStack Ws).toSchPseudofunctor := invW
  have eq0 : sπ ≫ cw ≅ q0s :=
    eqToIso (congrArg (fun m => m ≫ cw) (show sπ = q0s ≫ iw from hπW)) ≪≫
      α_ q0s iw cw ≪≫ Bicategory.whiskerLeftIso q0s (eqToIso (show iw ≫ cw = 𝟙 _ from hinvW))
      ≪≫ ρ_ q0s
  let saπ : (schemeStack Z_PU).toSchPseudofunctor ⟶ (schemeStack Ws).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap (a ≫ πW)
  have etop : sa ≫ q0s ≅ saπ ≫ cw :=
    Bicategory.whiskerLeftIso sa eq0.symm ≪≫ (α_ sa sπ cw).symm ≪≫
      eqToIso (congrArg (fun m => m ≫ cw)
        (show sa ≫ sπ = saπ from (schemeStackMap_comp_eq a πW).symm))
  have S3 : IsTwoCartesian (HodgeAtoms.schemeStackMap (a ≫ πW))
      (HodgeAtoms.schemeStackMap b) (chartW.vcomp rV.left)
      ((HodgeAtoms.schemeStackMap zi).vcomp t_V) := by
    let rs0 : WX0.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor := rV.left
    let sz : (schemeStack Z_A).toSchPseudofunctor ⟶ (schemeStack A_V).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap zi
    let tv : (schemeStack A_V).toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor := t_V
    exact isTwoCartesian_cancel_full (j := chartW) (c := rV.left)
      (v := Pseudofunctor.StrongTrans.id V.W.toStack.toSchPseudofunctor)
      (cartier_inverse_full_faithful chartW invW hchartW hinvW)
      (cartier_id_full_faithful V.W.toStack) (ρ_ (cw ≫ rs0)).symm
      (isTwoCartesian_of_iso_top_bot etop (ρ_ (sz ≫ tv)).symm S2)
  have S4 := isTwoCartesian_paste_left (isTwoCartesian_swap S3)
    (schemePullbackIsTwoCartesian hE)
    (top' := HodgeAtoms.schemeStackMap (e1 ≫ b))
    (bottom' := (HodgeAtoms.schemeStackMap δ).vcomp (chartW.vcomp rV.left))
    (schemeStackMap_comp_eq e1 b) rfl
  have S6 := isTwoCartesian_swap (isTwoCartesian_comp_full
    (v := (V.W.inclusionOver D).left) (cartier_inclusion_full_faithful D V.W) S4)
  refine isTwoCartesian_cancel_full (c := ((HodgeAtoms.schemeStackMap δ).vcomp
      (chartW.vcomp rV.left)).vcomp (V.W.inclusionOver D).left)
    (v := (C.inclusionOver D).left)
    (j := Pseudofunctor.StrongTrans.id (schemeStack Ds).toSchPseudofunctor)
    (cartier_id_full_faithful (schemeStack Ds))
    (cartier_inclusion_full_faithful D C) ?_
    (isTwoCartesian_of_iso_top_bot
      (ρ_ (show (schemeStack E).toSchPseudofunctor ⟶ (schemeStack Ds).toSchPseudofunctor from
        HodgeAtoms.schemeStackMap e2)).symm
      (α_ (show (schemeStack Z_A).toSchPseudofunctor ⟶ (schemeStack A_V).toSchPseudofunctor
            from HodgeAtoms.schemeStackMap zi)
          (show (schemeStack A_V).toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from t_V)
          (show V.W.toStack.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from
            (V.W.inclusionOver D).left) ≪≫ eqToIso hqC1.symm) S6)
  let efac := Classical.choice hfac
  let eD := Classical.choice hqD
  let sδ : (schemeStack Ds).toSchPseudofunctor ⟶ (schemeStack Ws).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap δ
  let cw : (schemeStack Ws).toSchPseudofunctor ⟶ WX0.W.toStack.toSchPseudofunctor := chartW
  let rs : WX0.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor := rV.left
  let vi : V.W.toStack.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor := (V.W.inclusionOver D).left
  let wi : WX0.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := (WX0.W.inclusionOver X).left
  let ps : X.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor := p.left
  have h : (sδ ≫ (cw ≫ rs)) ≫ vi ≅ sδ ≫ cw ≫ wi ≫ ps :=
    α_ sδ (cw ≫ rs) vi ≪≫ Bicategory.whiskerLeftIso sδ
      (α_ cw rs vi ≪≫ Bicategory.whiskerLeftIso cw efac)
  exact (λ_ ((sδ ≫ cw ≫ rs) ≫ vi)) ≪≫ h ≪≫ eD.symm

end HodgeAtoms.Stack
