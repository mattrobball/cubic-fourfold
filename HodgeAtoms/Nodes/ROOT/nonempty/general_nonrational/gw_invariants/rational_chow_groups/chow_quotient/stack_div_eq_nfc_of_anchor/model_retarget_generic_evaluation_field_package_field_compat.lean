module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_integral_nbhd
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairNativeComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.openImmersion_presheaf_cancel
import HodgeAtoms.Nodes.«def».stack_layer.spaceRep_etalePres_mod
import HodgeAtoms.Nodes.«def».stack_layer.normFieldPullback_proj
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

open _root_.HodgeAtoms.Stack.IntegralSubstack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

private lemma presheaf_eq_of_mod_chain {S T₁ T₂ : Scheme.{u}} {D₁s D₂s S₁s S₂s Wst W2st : StackInGroupoids.{u}}
  {M₁ M₂ : AlgSpace.{u}} {V₁ V₂ : Scheme.{u}}
  (mz₁ : StackInGroupoids.Hom (schemeStack S) (schemeStack T₁))
  (mz₂ : StackInGroupoids.Hom (schemeStack S) (schemeStack T₂))
  (tS₁ : StackInGroupoids.Hom (schemeStack T₁) D₁s)
  (tS₂ : StackInGroupoids.Hom (schemeStack T₂) D₂s)
  (i₁s : StackInGroupoids.Hom D₁s S₁s) (i₂s : StackInGroupoids.Hom D₂s S₂s)
  (Φ : StackInGroupoids.Hom S₁s S₂s)
  (Φw : StackInGroupoids.Hom D₁s D₂s)
  (νm : StackInGroupoids.Hom S₁s Wst) (νL : StackInGroupoids.Hom S₂s Wst)
  (ν2m : StackInGroupoids.Hom S₂s W2st)
  (AWπ : StackInGroupoids.Hom Wst (ofAlgSpace M₁))
  (AW'π : StackInGroupoids.Hom W2st (ofAlgSpace M₂))
  (hπ2 : StackInGroupoids.Hom Wst (ofAlgSpace M₂))
  (eMhom : M₁.obj ⟶ M₂.obj)
  (z₁ : S ⟶ T₁) (z₂ : S ⟶ T₂) (g₁ : T₁ ⟶ V₁) (g₂ : T₂ ⟶ V₂)
  (j₁ : yoneda.obj V₁ ⟶ M₁.obj) (j₂ : yoneda.obj V₂ ⟶ M₂.obj)
  (hProj1 : Nonempty (Pseudofunctor.StrongTrans.Modification
    ((tS₁.vcomp i₁s).vcomp (νm.vcomp AWπ))
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₁ ≫ j₁))))
  (hProj2 : Nonempty (Pseudofunctor.StrongTrans.Modification
    ((tS₂.vcomp i₂s).vcomp (ν2m.vcomp AW'π))
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₂ ≫ j₂))))
  (hModZ : Nonempty (Pseudofunctor.StrongTrans.Modification
    (mz₂.vcomp tS₂) (mz₁.vcomp (tS₁.vcomp Φw))))
  (hΦν : Nonempty (Pseudofunctor.StrongTrans.Modification
    (Φ.vcomp νL) νm))
  (hΦw_incl : Nonempty (Pseudofunctor.StrongTrans.Modification
    (Φw.vcomp i₂s) (i₁s.vcomp Φ)))
  (hModW : Nonempty (Pseudofunctor.StrongTrans.Modification
    (AWπ.vcomp (HodgeAtoms.Stack.ofPresheafHom eMhom)) hπ2))
  (hνπ : νL.vcomp hπ2 = ν2m.vcomp AW'π)
  (hmz₁ : mz₁ = HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₁))
  (hmz₂ : mz₂ = HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₂)) :
  yoneda.map (z₁ ≫ g₁) ≫ j₁ ≫ eMhom = yoneda.map (z₂ ≫ g₂) ≫ j₂ := by
  let em := HodgeAtoms.Stack.ofPresheafHom eMhom
  have hModEq : Nonempty (Pseudofunctor.StrongTrans.Modification
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (z₁ ≫ g₁) ≫ j₁ ≫ eMhom))
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (z₂ ≫ g₂) ≫ j₂))) := by
    have h0 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (z₁ ≫ g₁) ≫ j₁ ≫ eMhom))
        (mz₁.vcomp ((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g₁ ≫ j₁)).vcomp em))) :=
      by rw [hmz₁]; exact nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl)
    have hL : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mz₁.vcomp ((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map g₁ ≫ j₁)).vcomp em))
        (mz₁.vcomp (((tS₁.vcomp i₁s).vcomp (νm.vcomp AWπ)).vcomp em))) :=
      (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as)
        ((nonempty_modification_symm_stack hProj1).map fun Γ =>
          (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ em).as))
    have hA1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mz₁.vcomp (((tS₁.vcomp i₁s).vcomp (νm.vcomp AWπ)).vcomp em))
        (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp ((νm.vcomp AWπ).vcomp em)))) :=
      Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as)
        ⟨(Pseudofunctor.StrongTrans.associator (tS₁.vcomp i₁s)
          (νm.vcomp AWπ) em).hom.as⟩
    have hA2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp ((νm.vcomp AWπ).vcomp em)))
        (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp (νm.vcomp (AWπ.vcomp em))))) :=
      (show Nonempty (Pseudofunctor.StrongTrans.Modification
          ((νm.vcomp AWπ).vcomp em) (νm.vcomp (AWπ.vcomp em))) from
        ⟨(Pseudofunctor.StrongTrans.associator νm AWπ em).hom.as⟩).map
        (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft (tS₁.vcomp i₁s) ⟨Γ⟩).as) |>.map
        (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as)
    have hA3 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp (νm.vcomp (AWπ.vcomp em))))
        (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp (νm.vcomp hπ2)))) :=
      hModW.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft νm ⟨Γ⟩).as) |>.map
        (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft (tS₁.vcomp i₁s) ⟨Γ⟩).as) |>.map
        (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as)
    have hA4 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp (νm.vcomp hπ2)))
        (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp ((Φ.vcomp νL).vcomp hπ2)))) :=
      ((nonempty_modification_symm_stack hΦν).map fun Γ =>
        (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ hπ2).as) |>.map
        (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft (tS₁.vcomp i₁s) ⟨Γ⟩).as) |>.map
        (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as)
    have hA5 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp ((Φ.vcomp νL).vcomp hπ2)))
        ((mz₁.vcomp (tS₁.vcomp i₁s)).vcomp ((Φ.vcomp νL).vcomp hπ2))) :=
      ⟨(Pseudofunctor.StrongTrans.associator mz₁ (tS₁.vcomp i₁s)
        ((Φ.vcomp νL).vcomp hπ2)).inv.as⟩
    have hBridge : Nonempty (Pseudofunctor.StrongTrans.Modification
        (((mz₁.vcomp (tS₁.vcomp i₁s)).vcomp ((Φ.vcomp νL).vcomp hπ2)))
        ((mz₁.vcomp (tS₁.vcomp Φw)).vcomp
          (i₂s.vcomp (ν2m.vcomp AW'π)))) := by
      exact nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mz₁ (tS₁.vcomp i₁s) _).hom.as⟩)
        (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁
            ((Pseudofunctor.StrongTrans.associator tS₁ i₁s _).hom)).as⟩)
          (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁
              (Pseudofunctor.StrongTrans.whiskerLeft tS₁
                (Pseudofunctor.StrongTrans.whiskerLeft i₁s
                  ((Pseudofunctor.StrongTrans.associator Φ νL hπ2).hom)))).as⟩)
            (nonempty_modification_trans ((nonempty_modification_of_eq (congrArg (Φ.vcomp) hνπ)).map
                (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft i₁s ⟨Γ⟩).as) |>.map
                (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft tS₁ ⟨Γ⟩).as) |>.map
                (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as))
              (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁
                  (Pseudofunctor.StrongTrans.whiskerLeft tS₁
                    ((Pseudofunctor.StrongTrans.associator i₁s Φ _).inv))).as⟩)
                (nonempty_modification_trans ((Nonempty.map
                    (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as)
                    (Nonempty.map
                      (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft tS₁ ⟨Γ⟩).as)
                      ((nonempty_modification_symm_stack hΦw_incl).map fun Γ =>
                        (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ _).as))))
                  (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁
                      (Pseudofunctor.StrongTrans.whiskerLeft tS₁
                        ((Pseudofunctor.StrongTrans.associator Φw i₂s _).hom))).as⟩)
                    (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁
                        ((Pseudofunctor.StrongTrans.associator tS₁ Φw _).inv)).as⟩)
                      (⟨(Pseudofunctor.StrongTrans.associator mz₁ (tS₁.vcomp Φw) _).inv.as⟩))))))))
    have hMid2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((mz₁.vcomp (tS₁.vcomp Φw)).vcomp (i₂s.vcomp (ν2m.vcomp AW'π)))
        ((mz₂.vcomp tS₂).vcomp (i₂s.vcomp (ν2m.vcomp AW'π)))) :=
      ((nonempty_modification_symm_stack hModZ).map fun Γ =>
        (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ _).as)
    have hA2' : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((mz₂.vcomp tS₂).vcomp (i₂s.vcomp (ν2m.vcomp AW'π)))
        (mz₂.vcomp ((tS₂.vcomp i₂s).vcomp (ν2m.vcomp AW'π)))) :=
      nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mz₂ tS₂ _).hom.as⟩)
        (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₂ ⟨Γ⟩).as)
          (show Nonempty (Pseudofunctor.StrongTrans.Modification
              (tS₂.vcomp (i₂s.vcomp (ν2m.vcomp AW'π)))
              ((tS₂.vcomp i₂s).vcomp (ν2m.vcomp AW'π))) from
            ⟨(Pseudofunctor.StrongTrans.associator tS₂ i₂s _).inv.as⟩))
    have hR : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mz₂.vcomp ((tS₂.vcomp i₂s).vcomp (ν2m.vcomp AW'π)))
        (mz₂.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₂ ≫ j₂)))) :=
      (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₂ ⟨Γ⟩).as) hProj2)
    have hEnd : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mz₂.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₂ ≫ j₂)))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (z₂ ≫ g₂) ≫ j₂))) :=
      by rw [hmz₂]; exact nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl)
    exact nonempty_modification_trans h0 (nonempty_modification_trans hL (nonempty_modification_trans hA1 (nonempty_modification_trans hA2
      (nonempty_modification_trans hA3 (nonempty_modification_trans hA4 (nonempty_modification_trans hA5 (nonempty_modification_trans hBridge
        (nonempty_modification_trans hMid2 (nonempty_modification_trans hA2' (nonempty_modification_trans hR hEnd))))))))))
  have hEq := strongTrans_eq_of_modification_ofAlgSpace hModEq
  ext b f
  have hpt := congrArg (fun η => pt M₂.obj ((η.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)) hEq
  change (yoneda.map (z₁ ≫ g₁) ≫ j₁ ≫ eMhom).app b f =
    (yoneda.map (z₂ ≫ g₂) ≫ j₂).app b f at hpt
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hpt
  exact hpt

private lemma functionFieldMap_comp_apply' {A B C : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral C] (a : A ⟶ B) (b : B ⟶ C)
    [IsDominant a] [IsDominant b] {c : A ⟶ C} [IsDominant c] (hc : a ≫ b = c)
    (t : C.functionField) :
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap a)
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap b) t) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap c) t := by
  subst hc
  exact (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp a b) t).symm

private lemma pullback_eq_of_presheaf_eq {S Ω Ω' CW T₁ T₂ V₁ V₂ : Scheme.{u}}
    {M₁ M₂ : AlgSpace.{u}}
    [AlgebraicGeometry.IsIntegral Ω'] [AlgebraicGeometry.IsIntegral CW] [AlgebraicGeometry.IsIntegral V₁] [AlgebraicGeometry.IsIntegral V₂]
    (ι' : Ω' ⟶ Ω) (ι : Ω ⟶ S) (z₁ : S ⟶ T₁) (z₂ : S ⟶ T₂)
    (r₁ : Ω' ⟶ T₁) (r₂ : Ω' ⟶ T₂) (g₁ : T₁ ⟶ V₁) (g₂ : T₂ ⟶ V₂)
    (p₁ : CW ⟶ V₁) (p₂ : CW ⟶ V₂)
    [IsDominant p₁] [IsDominant p₂] [IsDominant (r₁ ≫ g₁)] [IsDominant (r₂ ≫ g₂)]
    (j₁ : yoneda.obj V₁ ⟶ M₁.obj) (j₂ : yoneda.obj V₂ ⟶ M₂.obj)
    (hj₂ : (@IsOpenImmersion).presheaf j₂)
    (eMhom : M₁.obj ⟶ M₂.obj)
    (hr₁ : r₁ = ι' ≫ ι ≫ z₁) (hr₂ : r₂ = ι' ≫ ι ≫ z₂)
    (hZ : yoneda.map (z₁ ≫ g₁) ≫ j₁ ≫ eMhom = yoneda.map (z₂ ≫ g₂) ≫ j₂)
    (hComm : yoneda.map p₂ ≫ j₂ = yoneda.map p₁ ≫ j₁ ≫ eMhom)
    (hp₁open : IsOpenImmersion p₁) (hp₂open : IsOpenImmersion p₂)
    (hp₁dense : DenseRange p₁) (hp₂dense : DenseRange p₂)
    (hgen : (r₁ ≫ g₁) (genericPoint Ω') = genericPoint V₁)
    (T : V₁.functionField ≃+* V₂.functionField)
    (hpull : ∀ x : V₁.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (T x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x) :
    ∀ x : V₁.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ g₁)) x =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ g₂)) (T x) := by
  have hgenmem : genericPoint Ω' ∈ (r₁ ≫ g₁) ⁻¹ᵁ p₁.opensRange := by
    show (r₁ ≫ g₁) (genericPoint Ω') ∈ p₁.opensRange
    rw [hgen]
    exact ⟨genericPoint CW, p₁.genericPoint_eq_of_isDominant⟩
  let Ω'' : Ω'.Opens := (r₁ ≫ g₁) ⁻¹ᵁ p₁.opensRange
  have hΩ''ne : Nonempty Ω''.toScheme := ⟨⟨genericPoint Ω', hgenmem⟩⟩
  have _ : Nonempty Ω''.toScheme := hΩ''ne
  have _ : AlgebraicGeometry.IsIntegral Ω''.toScheme := isIntegral_of_isOpenImmersion Ω''.ι
  have _ : IsDominant Ω''.ι := by
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨y, -, hyA, hyΩ''⟩ :=
      PreirreducibleSpace.isPreirreducible_univ A (Ω'' : Set Ω')
        hA Ω''.isOpen (by simpa using hAne)
        (by obtain ⟨x⟩ := hΩ''ne; exact ⟨x.1, trivial, x.2⟩)
    exact ⟨y, hyA, ⟨y, hyΩ''⟩, rfl⟩
  let ℓ : Ω''.toScheme ⟶ CW := IsOpenImmersion.lift p₁ (Ω''.ι ≫ (r₁ ≫ g₁)) (by
    rintro _ ⟨x, rfl⟩; exact Scheme.Hom.mem_opensRange.mp x.2)
  have hℓ1 : ℓ ≫ p₁ = Ω''.ι ≫ (r₁ ≫ g₁) := IsOpenImmersion.lift_fac p₁ _ _
  haveI : IsDominant ℓ := by
    haveI : IsDominant (ℓ ≫ p₁) := by rw [hℓ1]; infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion ℓ p₁
  have hℓ2 : ℓ ≫ p₂ = Ω''.ι ≫ (r₂ ≫ g₂) := by
    apply openImmersion_presheaf_cancel hj₂
    calc yoneda.map (ℓ ≫ p₂) ≫ j₂
        = yoneda.map ℓ ≫ (yoneda.map p₂ ≫ j₂) := by simp [yoneda.map_comp]
      _ = yoneda.map ℓ ≫ (yoneda.map p₁ ≫ j₁ ≫ eMhom) := by rw [hComm]
      _ = yoneda.map (Ω''.ι ≫ (r₁ ≫ g₁)) ≫ j₁ ≫ eMhom := by
          rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, hℓ1, Category.assoc]
      _ = yoneda.map (Ω''.ι ≫ (r₂ ≫ g₂)) ≫ j₂ := by
          have h1 : r₁ ≫ g₁ = (ι' ≫ ι) ≫ (z₁ ≫ g₁) := by rw [hr₁]; simp [Category.assoc]
          have h2 : r₂ ≫ g₂ = (ι' ≫ ι) ≫ (z₂ ≫ g₂) := by rw [hr₂]; simp [Category.assoc]
          rw [h1, h2, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            Category.assoc, Category.assoc, hZ]
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have hr_g : ∀ x : V₁.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ g₁)) x =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ g₂)) (T x) := by
    intro x
    have hpullW' := hpull x
    have hΩ''eq : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Ω''.ι ≫ (r₁ ≫ g₁))) x =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Ω''.ι ≫ (r₂ ≫ g₂))) (T x) := by
      have e1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Ω''.ι ≫ (r₁ ≫ g₁))) x =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x) :=
        (functionFieldMap_comp_apply' ℓ p₁ hℓ1 x).symm
      have e2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Ω''.ι ≫ (r₂ ≫ g₂))) (T x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (T x)) :=
        (functionFieldMap_comp_apply' ℓ p₂ hℓ2 (T x)).symm
      rw [e1, e2, hpullW']
    apply RingHom.injective
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap Ω''.ι).hom
    have c1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap Ω''.ι)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ g₁)) x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Ω''.ι ≫ (r₁ ≫ g₁))) x :=
      functionFieldMap_comp_apply' Ω''.ι (r₁ ≫ g₁) rfl x
    have c2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap Ω''.ι)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ g₂)) (T x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Ω''.ι ≫ (r₂ ≫ g₂))) (T x) :=
      functionFieldMap_comp_apply' Ω''.ι (r₂ ≫ g₂) rfl (T x)
    rw [c1, c2]
    exact hΩ''eq
  exact hr_g

/-- Field equality across two bases, given a coarse-space package for the whole sources
and a coarse-pair package for `W, W'` whose function-field isomorphism is the transport
`T`: `φ` carries `ν.fieldIso x` to `νY.fieldIso (T x)`. -/
@[blueprint "stack_div_anchor_model_retarget_generic_evaluation_field_package_field_compat"]
theorem stackDivAnchorModelRetargetGenericEvaluationFieldPackageFieldCompat
    {B₁ B₂ : Scheme.{u}}
    [B₁.IsSeparated] [CompactSpace B₁] [IsLocallyNoetherian B₁]
    [B₂.IsSeparated] [CompactSpace B₂] [IsLocallyNoetherian B₂]
    (X : StackOver B₁) (Y : StackOver B₂)
    (W : IntegralClosedSubstack X) (W' : IntegralClosedSubstack Y)
    (hToStack : W'.W.toStack = W.W.toStack)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Y W').2.2.1]
    (Φ : StackInGroupoids.Hom ν.source.X νY.source.X)
    (hΦν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp (Eq.ndrec
        (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack))
      ν.nu.left))
    (Φw : StackInGroupoids.Hom ν.sourceWhole.W.toStack νY.sourceWhole.W.toStack)
    (Ψw : StackInGroupoids.Hom νY.sourceWhole.W.toStack ν.sourceWhole.W.toStack)
    (hΦw_incl : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φw.vcomp (ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left)
      ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp Φ)))
    (hΦΨw : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φw.vcomp Ψw) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦw : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψw.vcomp Φw) (Pseudofunctor.StrongTrans.id _)))
    (eM : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left ≅
      (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).1.left)
    (C : Scheme.{u})
    (pC₁ : C ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
    (pC₂ : C ⟶ (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.2.1)
    (φ : substackFunctionField ν.source ν.sourceWhole ≃+*
      substackFunctionField νY.source νY.sourceWhole)
    (hModM : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom eM.hom.hom))
      (Φw.vcomp (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.1.left)))
    (hCommM : yoneda.map pC₂ ≫ (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.2.2.1 =
      yoneda.map pC₁ ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ≫
        eM.hom.hom)
    (hpC₁_open : IsOpenImmersion pC₁) (_hpC₂_open : IsOpenImmersion pC₂)
    (hpC₁_dense : DenseRange pC₁) (hpC₂_dense : DenseRange pC₂)
    (hφ_pull : ∀ [AlgebraicGeometry.IsIntegral C] [IsDominant pC₁] [IsDominant pC₂]
      (x : substackFunctionField ν.source ν.sourceWhole),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂) (φ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁) x)
    (eWM : (selectedCoarseDenseAffineOpen X W).1.left ≅
      (selectedCoarseDenseAffineOpen Y W').1.left)
    (CW : Scheme.{u})
    (pW₁ : CW ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
    (pW₂ : CW ⟶ (selectedCoarseDenseAffineOpen Y W').2.2.1)
    (φW : substackFunctionField X W ≃+* substackFunctionField Y W')
    (hModW : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen X W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom eWM.hom.hom))
      (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom Z (ofAlgSpace (selectedCoarseDenseAffineOpen Y W').1.left))
        (selectedCoarseDenseAffineOpen Y W').2.1.left hToStack)))
    (hCommW : yoneda.map pW₂ ≫ (selectedCoarseDenseAffineOpen Y W').2.2.2.1 =
      yoneda.map pW₁ ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫ eWM.hom.hom)
    (hpW₁_open : IsOpenImmersion pW₁) (hpW₂_open : IsOpenImmersion pW₂)
    (hpW₁_dense : DenseRange pW₁) (hpW₂_dense : DenseRange pW₂)
    (hpullW : ∀ [AlgebraicGeometry.IsIntegral CW] [IsDominant pW₁] [IsDominant pW₂]
      (x : substackFunctionField X W),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap pW₂) (φW x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap pW₁) x)
    (T : substackFunctionField X W ≃+* substackFunctionField Y W')
    (hT : ∀ x : substackFunctionField X W, φW x = T x) :
    ∀ x : substackFunctionField X W, φ (ν.fieldIso x) = νY.fieldIso (T x) := by
  classical
  let AW := selectedCoarseDenseAffineOpen X W
  let AW' := selectedCoarseDenseAffineOpen Y W'
  let AS₁ := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole
  let AS₂ := selectedCoarseDenseAffineOpen νY.source νY.sourceWhole
  let _ : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let _ : Nonempty C := hpC₁_dense.nonempty
  let _ : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion pC₁
  let _ : IsDominant pC₁ := ⟨hpC₁_dense⟩
  let _ : IsDominant pC₂ := ⟨hpC₂_dense⟩
  have hfp₁ := ν.fieldIso_pullback
  have hfp₂ := νY.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hfp₁ hfp₂
  obtain ⟨_, _, _, _, hfp₁⟩ := hfp₁
  obtain ⟨_, _, _, _, hfp₂⟩ := hfp₂
  obtain ⟨U₁, T₁, a₁, i₁, g₁, hT₁, hi₁, hg₁, tProd₁, _, _, tOpen₁, tS₁, _, hEt_tS₁,
    hm₁_open, hm₁_S, hm₁_W, hm₁_AS, hfield₁⟩ := hfp₁
  obtain ⟨U₂, T₂, a₂, i₂, g₂, hT₂, hi₂, hg₂, tProd₂, _, _, tOpen₂, tS₂, _, hEt_tS₂,
    hm₂_open, hm₂_S, hm₂_W, hm₂_AS, hfield₂⟩ := hfp₂
  -- Pull back `tS₂ : h_{T₂} ⟶ S₂'` along `tS₁ ≫ Φw : h_{T₁} ⟶ S₂'`
  let tS₁_Φ : StackInGroupoids.Hom (schemeStack T₁) νY.sourceWhole.W.toStack := tS₁.vcomp Φw
  have hEt_tS₁_Φ : IsRepresentableWith (HoldsViaSome @Etale) tS₁_Φ := by
    obtain ⟨h1mod⟩ := hΦΨw
    obtain ⟨h2mod⟩ := hΨΦw
    exact isRepresentableWith_postcomp_of_equivalenceData hEt_tS₁ Φw Ψw
      (asIso (⟨h1mod⟩ : Φw ≫ Ψw ⟶ 𝟙 ν.sourceWhole.W.toStack.toSchPseudofunctor))
      (asIso (⟨h2mod⟩ : Ψw ≫ Φw ⟶ 𝟙 νY.sourceWhole.W.toStack.toSchPseudofunctor))
  obtain ⟨R, π, hπ_et⟩ := hEt_tS₂.2.2 T₁ tS₁_Φ
  let Z : Scheme.{u} := π.U
  let z₁ : Z ⟶ T₁ := yoneda.preimage (π.a ≫ R.toBase)
  have hz₁_et : Etale z₁ := hπ_et
  let z₂ : Z ⟶ T₂ := yoneda.preimage (π.a ≫ R.toSource)
  -- `Z` is nonempty because `tS₁_Φ` and `tS₂` have nonempty open images in irreducible `|S₂'|`
  have hZne : Nonempty Z := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points νY.sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology νY.sourceWhole.W.toStack
    have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points νY.sourceWhole.W.toStack) :=
      νY.sourceWhole.irreducible
    have representableFlatLfp {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
        (t : StackInGroupoids.Hom (schemeStack T) Y)
        (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
        IsRepresentableWith
          (HoldsViaSome (fun {V W : Scheme.{u}} (f : V ⟶ W) =>
            Flat f ∧ LocallyOfFinitePresentation f)) t := by
      rcases ht with ⟨hSource, hTarget, hRepresentations⟩
      refine ⟨hSource, hTarget, ?_⟩
      intro S p
      obtain ⟨R, hEtale⟩ := hRepresentations S p
      obtain ⟨π, hπ⟩ := hEtale
      refine ⟨R, ⟨π, ?_⟩⟩
      exact ⟨(Etale.iff_flat_and_formallyUnramified.mp hπ).1,
        (Etale.iff_flat_and_formallyUnramified.mp hπ).2.2⟩
    have hOpen₁ : IsOpen (Set.range (StackPoints.ofScheme tS₁_Φ)) := by
      rw [← Set.image_univ]
      exact etaleAtlas_isOpenMap tS₁_Φ (representableFlatLfp tS₁_Φ hEt_tS₁_Φ)
        Set.univ isOpen_univ
    have hOpen₂ : IsOpen (Set.range (StackPoints.ofScheme tS₂)) := by
      rw [← Set.image_univ]
      exact etaleAtlas_isOpenMap tS₂ (representableFlatLfp tS₂ hEt_tS₂)
        Set.univ isOpen_univ
    have _ : AlgebraicGeometry.IsIntegral T₁ := hT₁
    have _ : AlgebraicGeometry.IsIntegral T₂ := hT₂
    obtain ⟨t₁⟩ : Nonempty T₁ := inferInstance
    obtain ⟨t₂⟩ : Nonempty T₂ := inferInstance
    have hne₁ : (Set.univ ∩ Set.range (StackPoints.ofScheme tS₁_Φ)).Nonempty :=
      ⟨StackPoints.ofScheme tS₁_Φ t₁, trivial, t₁, rfl⟩
    have hne₂ : (Set.univ ∩ Set.range (StackPoints.ofScheme tS₂)).Nonempty :=
      ⟨StackPoints.ofScheme tS₂ t₂, trivial, t₂, rfl⟩
    obtain ⟨_, -, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ :=
      @PreirreducibleSpace.isPreirreducible_univ _
        (dmFiniteTypeProperStacks.pointsTopology νY.sourceWhole.W.toStack)
        νY.sourceWhole.irreducible.toPreirreducibleSpace
        _ _ hOpen₁ hOpen₂ hne₁ hne₂
    have hptEq : StackPoints.ofScheme tS₂ y₂ = StackPoints.ofScheme tS₁_Φ y₁ :=
      hy₂.trans hy₁.symm
    obtain ⟨S, hS, k₂, k₁, ⟨hiso⟩⟩ := stackPoints_exact.mp hptEq
    let u₁ : S ⟶ T₁ := k₁ ≫ T₁.fromSpecResidueField y₁
    let u₂ : S ⟶ T₂ := k₂ ≫ T₂.fromSpecResidueField y₂
    have hnat : ∀ {A : Scheme.{u}} {G : StackInGroupoids.{u}}
        (f : StackInGroupoids.Hom (schemeStack A) G) {B : Scheme.{u}} (m : B ⟶ A),
        (f.app ⟨op B⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (B ⟶ A)) from ⟨⟨m⟩⟩) ≅
          (G.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj
            ((f.app ⟨op A⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩)) := by
      intro A G f B m
      let x₀ : (schemeStack A).toSchPseudofunctor.obj ⟨op B⟩ := ⟨⟨m⟩⟩
      let x₁ : (schemeStack A).toSchPseudofunctor.obj ⟨op B⟩ :=
        ((schemeStack A).toSchPseudofunctor.map m.op.toLoc).toFunctor.obj
          (show (schemeStack A).toSchPseudofunctor.obj ⟨op A⟩ from ⟨⟨𝟙 A⟩⟩)
      have hm : pt (yoneda.obj A) x₀ = pt (yoneda.obj A) x₁ := (Category.comp_id m).symm
      exact (f.app ⟨op B⟩).toFunctor.mapIso
        ⟨homOfEq (yoneda.obj A) hm, homOfEq (yoneda.obj A) hm.symm,
          Discrete.hom_eq, Discrete.hom_eq⟩ ≪≫
        (Cat.Hom.toNatIso (f.naturality m.op.toLoc)).app
          (show (schemeStack A).toSchPseudofunctor.obj ⟨op A⟩ from ⟨⟨𝟙 A⟩⟩)
    let G := νY.sourceWhole.W.toStack.toSchPseudofunctor
    let cS : CategoricalPullback (tS₂.app ⟨op S⟩).toFunctor (tS₁_Φ.app ⟨op S⟩).toFunctor :=
      ⟨⟨⟨u₂⟩⟩, ⟨⟨u₁⟩⟩,
        hnat tS₂ u₂ ≪≫
        (Cat.Hom.toNatIso (G.mapComp (T₂.fromSpecResidueField y₂).op.toLoc k₂.op.toLoc)).app _ ≪≫
        hiso ≪≫
        ((Cat.Hom.toNatIso (G.mapComp (T₁.fromSpecResidueField y₁).op.toLoc k₁.op.toLoc)).app _).symm ≪≫
        (hnat tS₁_Φ u₁).symm⟩
    let τ : yoneda.obj S ⟶ R.space := yonedaEquiv.symm (R.pointOf cS)
    have hSurjS : Surjective (π.isEtaleAtlas.relativelyRepresentable.snd τ) :=
      π.isEtaleAtlas.surjective_snd τ
    obtain ⟨s0⟩ : Nonempty S := (isSpecOfField_subsingleton hS).2
    obtain ⟨w, _⟩ := hSurjS.surj s0
    exact ⟨π.isEtaleAtlas.relativelyRepresentable.fst' τ w⟩
  obtain ⟨z₀⟩ := hZne
  -- Build the étale chart `h_Z ⟶ ν.source.X` to get an integral affine open `Ω ⊆ Z` around `z₀`
  let mz₁ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T₁) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₁)
  have hmz₁_et : IsRepresentableWith (HoldsViaSome @Etale) mz₁ := by
    refine ⟨fun T => isGroupoid (yoneda.obj Z) T, fun T => isGroupoid (yoneda.obj T₁) T, ?_⟩
    intro T t
    let t_sch : T ⟶ T₁ := yoneda.preimage (homOfStrongTrans (C := Scheme.{u}) t)
    have hpb : IsPullback (yoneda.map (pullback.fst z₁ t_sch))
        (yoneda.map (pullback.snd z₁ t_sch))
        (homOfStrongTrans (C := Scheme.{u}) mz₁) (homOfStrongTrans (C := Scheme.{u}) t) := by
      have hm : homOfStrongTrans (C := Scheme.{u}) mz₁ = yoneda.map z₁ := rfl
      have ht : homOfStrongTrans (C := Scheme.{u}) t = yoneda.map t_sch :=
        (yoneda.map_preimage _).symm
      rw [hm, ht]
      exact (IsPullback.of_hasPullback z₁ t_sch).map yoneda
    obtain ⟨Rp, e, hRp⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj Z) (Y := AlgSpace.ofScheme.obj T₁) (m := mz₁) (t := t)
      (IsAlgebraicSpace.yoneda_obj (pullback z₁ t_sch)) hpb
    let Rp' : SpaceRep mz₁ t := Rp
    have e' : Rp'.space = yoneda.obj (pullback z₁ t_sch) := e
    have hRp' : Rp'.toBase = eqToHom e' ≫ yoneda.map (pullback.snd z₁ t_sch) := hRp
    let πp : EtalePresentation Rp'.space :=
      ⟨pullback z₁ t_sch, eqToHom e'.symm, EtaleAtlas.of_isIso (eqToHom e'.symm)⟩
    refine ⟨Rp', πp, ?_⟩
    have hcomp : yoneda.preimage (πp.a ≫ Rp'.toBase) = pullback.snd z₁ t_sch := by
      simp [πp, hRp']
    change Etale (yoneda.preimage (πp.a ≫ Rp'.toBase))
    rw [hcomp]
    exact MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback z₁ t_sch) hz₁_et
  let incl₁ : StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X :=
    (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  have hIncl₁_eqv : IsRepresentableWith (HoldsViaSome @Etale) (tS₁.vcomp incl₁) := by
    refine (closedSubstackTop_repIff (Z := ν.source.X) (V := ν.sourceWhole.W) (U := T₁)
      (f := tS₁.vcomp incl₁) (f' := tS₁)
      ν.sourceWhole.W.isClosedUnderMapObj ν.source_is_whole rfl (HoldsViaSome @Etale)).2 hEt_tS₁
  let pZ : StackInGroupoids.Hom (schemeStack Z) ν.source.X := mz₁.vcomp (tS₁.vcomp incl₁)
  have hpZ_et : IsRepresentableWith (HoldsViaSome @Etale) pZ :=
    compositionRepresentableEtale mz₁ (tS₁.vcomp incl₁) hmz₁_et hIncl₁_eqv
  obtain ⟨Ω, _, hΩint, hz₀Ω⟩ := chartRegularRep_integralNbhd X W ν Z pZ hpZ_et z₀
  let _ : AlgebraicGeometry.IsIntegral Ω.toScheme := hΩint
  -- `q₁ := Ω.ι ≫ z₁` and `q₂ := Ω.ι ≫ z₂` are dominant!
  let q₁ : Ω.toScheme ⟶ T₁ := Ω.ι ≫ z₁
  let q₂ : Ω.toScheme ⟶ T₂ := Ω.ι ≫ z₂
  have hq₁_dom : IsDominant q₁ := by
    have _ : Etale q₁ := inferInstance
    refine ⟨?_⟩
    have hopen : IsOpen (Set.range q₁) := by
      rw [← Set.image_univ]; exact q₁.isOpenMap Set.univ isOpen_univ
    have hne : (Set.range q₁).Nonempty := ⟨q₁ ⟨z₀, hz₀Ω⟩, ⟨z₀, hz₀Ω⟩, rfl⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨y, -, hyA, hyR⟩ := PreirreducibleSpace.isPreirreducible_univ A (Set.range q₁)
      hA hopen (by simpa using hAne) (by simpa using hne)
    exact ⟨y, hyA, hyR⟩
  -- `z₂` is also open (hence `q₂` is dominant) via `R.firstProjection_isRepresentableWith`
  have hq₂_dom : IsDominant q₂ := by
    let mz₂ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T₂) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₂)
    have hfst_et : IsRepresentableWith (HoldsViaSome @Etale)
        (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tS₂ tS₁_Φ)) :=
      R.firstProjection_isRepresentableWith (schemeStack T₂).isGroupoid hEt_tS₁_Φ
    let mπ : StackInGroupoids.Hom (schemeStack Z) (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩) :=
      HodgeAtoms.Stack.ofPresheafHom π.a
    have hmπ_et : IsRepresentableWith (HoldsViaSome @Etale) mπ := by
      refine ⟨fun T => isGroupoid (yoneda.obj Z) T, fun T => isGroupoid R.space T, ?_⟩
      intro T t
      let g : yoneda.obj T ⟶ R.space := homOfStrongTrans (C := Scheme.{u}) t
      obtain ⟨W', w', fst', hpb⟩ := π.isEtaleAtlas.etale.1 g
      have hpb' : IsPullback fst' (yoneda.map w') (homOfStrongTrans mπ) g := hpb
      obtain ⟨Rp, e, hRp⟩ := exists_spaceRep_toBase_eq
        (X := AlgSpace.ofScheme.obj Z) (Y := ⟨R.space, R.isAlgebraicSpace⟩) (m := mπ) (t := t)
        (IsAlgebraicSpace.yoneda_obj W') hpb'
      let Rp' : SpaceRep mπ t := Rp
      have e' : Rp'.space = yoneda.obj W' := e
      have hRp' : Rp'.toBase = eqToHom e' ≫ yoneda.map w' := hRp
      let πp : EtalePresentation Rp'.space :=
        ⟨W', eqToHom e'.symm, EtaleAtlas.of_isIso (eqToHom e'.symm)⟩
      refine ⟨Rp', πp, ?_⟩
      have hcomp : yoneda.preimage (πp.a ≫ Rp'.toBase) = w' := by simp [πp, hRp']
      change Etale (yoneda.preimage (πp.a ≫ Rp'.toBase))
      rw [hcomp]
      exact π.isEtaleAtlas.etale.2 g fst' w' hpb
    have hmz₂_eq : mπ.vcomp (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tS₂ tS₁_Φ)) = mz₂ := by
      apply strongTrans_eq_of_pt
      intro T f
      let f' : T ⟶ Z := pt (yoneda.obj Z) f
      change (π.a ≫ R.toSource).app (op T) f' = (yoneda.map z₂).app (op T) f'
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (yoneda.map_preimage (π.a ≫ R.toSource)).symm (op T)) f'
    have hmz₂_et : IsRepresentableWith (HoldsViaSome @Etale) mz₂ := by
      rw [← hmz₂_eq]
      exact compositionRepresentableEtale mπ _ hmπ_et hfst_et
    obtain ⟨Rz, πz, hπz_et⟩ := hmz₂_et.2.2 T₂ (Pseudofunctor.StrongTrans.id _)
    have hpb_id : IsPullback (𝟙 (yoneda.obj Z)) (yoneda.map z₂)
        (homOfStrongTrans mz₂) (homOfStrongTrans (Pseudofunctor.StrongTrans.id _)) :=
      IsPullback.of_id_fst
    obtain ⟨Rz0, e0, hRz0⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj Z) (Y := AlgSpace.ofScheme.obj T₂) (m := mz₂)
      (t := Pseudofunctor.StrongTrans.id _) (IsAlgebraicSpace.yoneda_obj Z) hpb_id
    let Rz0' : SpaceRep mz₂ (Pseudofunctor.StrongTrans.id _) := Rz0
    obtain ⟨isoR, hisoR⟩ := space_representation_iso_over_base Rz Rz0'
    let fZ : πz.U ⟶ Z := yoneda.preimage (πz.a ≫ isoR.hom ≫ eqToHom e0)
    have hfZ_surj : Surjective fZ := by
      let τ : yoneda.obj Z ⟶ Rz.space := eqToHom e0.symm ≫ isoR.inv
      let hr := πz.isEtaleAtlas.relativelyRepresentable
      have hSurj2 : Surjective (hr.snd τ) := πz.isEtaleAtlas.surjective_snd τ
      have hcomp : hr.fst' τ ≫ fZ = hr.snd τ := by
        apply yoneda.map_injective
        dsimp only [fZ]
        rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage,
          ← Category.assoc, hr.w τ]
        simp [τ]
      refine ⟨fun z => ?_⟩
      obtain ⟨w, hw⟩ := hSurj2.surj z
      exact ⟨hr.fst' τ w, by rw [← Scheme.Hom.comp_apply, hcomp, hw]⟩
    have hcomp_et : Etale (fZ ≫ z₂) := by
      have heq : fZ ≫ z₂ = yoneda.preimage (πz.a ≫ Rz.toBase) := by
        apply yoneda.map_injective
        rw [CategoryTheory.Functor.map_comp,
          yoneda.map_preimage (πz.a ≫ isoR.hom ≫ eqToHom e0),
          yoneda.map_preimage (πz.a ≫ Rz.toBase),
          Category.assoc, Category.assoc]
        have h1 : eqToHom e0 ≫ yoneda.map z₂ = Rz0'.toBase := hRz0.symm
        rw [h1, hisoR]
      rw [heq]; exact hπz_et
    refine ⟨?_⟩
    have _ : Etale (fZ ≫ z₂) := hcomp_et
    have hA_open : IsOpen ((fZ ≫ z₂) '' (fZ ⁻¹' (Ω : Set Z))) :=
      (fZ ≫ z₂).isOpenMap _ (Ω.isOpen.preimage fZ.continuous)
    obtain ⟨w₀, hw₀⟩ := hfZ_surj.surj z₀
    have hA_ne : ((fZ ≫ z₂) '' (fZ ⁻¹' (Ω : Set Z))).Nonempty :=
      ⟨(fZ ≫ z₂) w₀, w₀, by show fZ w₀ ∈ Ω; rw [hw₀]; exact hz₀Ω, rfl⟩
    have hA_sub : (fZ ≫ z₂) '' (fZ ⁻¹' (Ω : Set Z)) ⊆ Set.range q₂ := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨fZ w, hw⟩, rfl⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨y, -, hyA, hyImg⟩ := PreirreducibleSpace.isPreirreducible_univ A _
      hA hA_open (by simpa using hAne) (by simpa using hA_ne)
    exact ⟨y, hyA, hA_sub hyImg⟩
  -- Key compatibility on `Z`: `mz₂ ≫ tS₂ ≈ mz₁ ≫ tS₁ ≫ Φw`
  let mz₂ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T₂) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₂)
  have hModZ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (mz₂.vcomp tS₂) (mz₁.vcomp tS₁_Φ)) :=
    spaceRep_etalePres_mod tS₂ tS₁_Φ R π.a
  -- Deduce `z₁ ≫ g₁ = z₂ ≫ g₂` on `Z` (hence `q₁ ≫ g₁ = q₂ ≫ g₂` on `Ω`)
  have hProj1 := normFieldPullback_proj X W ν a₁ g₁ tProd₁ tOpen₁ tS₁ hm₁_open hm₁_S hm₁_W
  have hProj2 := normFieldPullback_proj Y W' νY a₂ g₂ tProd₂ tOpen₂ tS₂ hm₂_open hm₂_S hm₂_W
  let νL : StackInGroupoids.Hom νY.source.X W.W.toStack :=
    Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack
  let hπ2 : StackInGroupoids.Hom W.W.toStack (ofAlgSpace AW'.1.left) :=
    Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom Z (ofAlgSpace AW'.1.left)) AW'.2.1.left hToStack
  have hνπ : νL.vcomp hπ2 = νY.nu.left.vcomp AW'.2.1.left := by
    have key : ∀ {S Z₁ Z₂ : StackInGroupoids.{u}} (h : Z₁ = Z₂)
        (f : StackInGroupoids.Hom S Z₁)
        (π : StackInGroupoids.Hom Z₁ (ofAlgSpace AW'.1.left)),
        (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom S Z) f h).vcomp
        (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom Z (ofAlgSpace AW'.1.left)) π h) = f.vcomp π := by
      intro S Z₁ Z₂ h f π
      subst h
      rfl
    exact key hToStack νY.nu.left AW'.2.1.left
  have hZ_iW : yoneda.map (z₁ ≫ g₁) ≫ AW.2.2.2.1 ≫ eWM.hom.hom =
      yoneda.map (z₂ ≫ g₂) ≫ AW'.2.2.2.1 :=
    presheaf_eq_of_mod_chain mz₁ mz₂ tS₁ tS₂
      (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
      (ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left
      Φ Φw ν.nu.left νL νY.nu.left AW.2.1.left AW'.2.1.left hπ2 eWM.hom.hom
      z₁ z₂ g₁ g₂ AW.2.2.2.1 AW'.2.2.2.1
      hProj1 hProj2 hModZ hΦν hΦw_incl hModW hνπ rfl rfl
  -- Deduce `yoneda.map (z₁ ≫ i₁) ≫ AS₁.2.2.2.1 ≫ eM.hom.hom = yoneda.map (z₂ ≫ i₂) ≫ AS₂.2.2.2.1`
  have hZ_i : yoneda.map (z₁ ≫ i₁) ≫ AS₁.2.2.2.1 ≫ eM.hom.hom =
      yoneda.map (z₂ ≫ i₂) ≫ AS₂.2.2.2.1 := by
    have hModEq : Nonempty (Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (z₁ ≫ i₁) ≫ AS₁.2.2.2.1 ≫ eM.hom.hom))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (z₂ ≫ i₂) ≫ AS₂.2.2.2.1))) := by
      let em := HodgeAtoms.Stack.ofPresheafHom eM.hom.hom
      have h1 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as) ((nonempty_modification_symm_stack hm₁_AS).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ em).as))
      have h2 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft (mz₁.vcomp tS₁) ⟨Γ⟩).as) hModM)
      have h3 := ((nonempty_modification_symm_stack hModZ).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ AS₂.2.1.left).as)
      have h4 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₂ ⟨Γ⟩).as) hm₂_AS)
      exact nonempty_modification_trans (nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl))
        (nonempty_modification_trans h1
          (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁ ((Pseudofunctor.StrongTrans.associator tS₁ AS₁.2.1.left em).hom)).as⟩)
            (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mz₁ tS₁ (AS₁.2.1.left.vcomp em)).inv.as⟩)
              (nonempty_modification_trans h2
                (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator (mz₁.vcomp tS₁) Φw AS₂.2.1.left).inv.as⟩)
                  (nonempty_modification_trans ⟨(Pseudofunctor.StrongTrans.whiskerRight (Pseudofunctor.StrongTrans.associator mz₁ tS₁ Φw).hom AS₂.2.1.left).as⟩
                    (nonempty_modification_trans h3
                      (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mz₂ tS₂ AS₂.2.1.left).hom.as⟩)
                        (nonempty_modification_trans h4 (nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl)))))))))))
    have hEq := strongTrans_eq_of_modification_ofAlgSpace hModEq
    ext b f
    have hpt := congrArg (fun η => pt AS₂.1.left.obj ((η.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)) hEq
    change (yoneda.map (z₁ ≫ i₁) ≫ AS₁.2.2.2.1 ≫ eM.hom.hom).app b f =
      (yoneda.map (z₂ ≫ i₂) ≫ AS₂.2.2.2.1).app b f at hpt
    exact hpt
  -- Restrict `Ω` to the nonempty open `Ω' := (q₁ ≫ i₁) ⁻¹ᵁ pC₁.opensRange`
  have _ : IsDominant (q₁ ≫ i₁) := inferInstance
  let Ω' : Ω.toScheme.Opens := (q₁ ≫ i₁) ⁻¹ᵁ pC₁.opensRange
  have hΩ'ne : Nonempty Ω'.toScheme := by
    have hd : DenseRange (q₁ ≫ i₁) := IsDominant.denseRange
    obtain ⟨w, hw⟩ := hd.exists_mem_open pC₁.opensRange.isOpen
      (by obtain ⟨c⟩ := ‹Nonempty C›; exact ⟨pC₁ c, c, rfl⟩)
    exact ⟨⟨w, hw⟩⟩
  have _ : Nonempty Ω'.toScheme := hΩ'ne
  have _ : AlgebraicGeometry.IsIntegral Ω'.toScheme := isIntegral_of_isOpenImmersion Ω'.ι
  have _ : IsDominant Ω'.ι := by
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨y, -, hyA, hyΩ'⟩ := PreirreducibleSpace.isPreirreducible_univ A (Ω' : Set Ω.toScheme)
      hA Ω'.isOpen (by simpa using hAne) (by obtain ⟨x⟩ := hΩ'ne; exact ⟨x.1, trivial, x.2⟩)
    exact ⟨y, hyA, ⟨y, hyΩ'⟩, rfl⟩
  let r₁ : Ω'.toScheme ⟶ T₁ := Ω'.ι ≫ q₁
  let r₂ : Ω'.toScheme ⟶ T₂ := Ω'.ι ≫ q₂
  have _ : IsDominant r₁ := inferInstance
  have _ : IsDominant r₂ := inferInstance
  let qC : Ω'.toScheme ⟶ C := IsOpenImmersion.lift pC₁ (r₁ ≫ i₁) (by
    rintro _ ⟨x, rfl⟩; exact x.2)
  have hqC₁ : qC ≫ pC₁ = r₁ ≫ i₁ := IsOpenImmersion.lift_fac _ _ _
  have hqC_dom : IsDominant qC := by
    have _ : IsDominant (qC ≫ pC₁) := by rw [hqC₁]; infer_instance
    have hd : DenseRange (qC ≫ pC₁) := IsDominant.denseRange
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    have hImgOpen : IsOpen (pC₁ '' A) := pC₁.isOpenMap A hA
    obtain ⟨_, ⟨y, hyA, rfl⟩, ⟨w, hw⟩⟩ :=
      hd.inter_open_nonempty _ hImgOpen (hAne.image pC₁)
    have hqCw : qC w = y := pC₁.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, hw])
    exact ⟨y, hyA, w, hqCw⟩
  have hqC₂ : qC ≫ pC₂ = r₂ ≫ i₂ := by
    apply openImmersion_presheaf_cancel AS₂.2.2.2.2.2.2.2.2.2.1
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hCommM, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, hqC₁]
    have h1 : r₁ ≫ i₁ = (Ω'.ι ≫ Ω.ι) ≫ (z₁ ≫ i₁) := by simp [r₁, q₁, Category.assoc]
    have h2 : r₂ ≫ i₂ = (Ω'.ι ≫ Ω.ι) ≫ (z₂ ≫ i₂) := by simp [r₂, q₂, Category.assoc]
    rw [h1, h2, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, hZ_i]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  haveI : IsDominant pW₁ := ⟨hpW₁_dense⟩
  haveI : IsDominant pW₂ := ⟨hpW₂_dense⟩
  haveI : Nonempty CW := hpW₁_dense.nonempty
  haveI : AlgebraicGeometry.IsIntegral CW := isIntegral_of_isOpenImmersion pW₁
  haveI : AlgebraicGeometry.IsIntegral Ω'.toScheme := isIntegral_of_isOpenImmersion Ω'.ι
  haveI : IsDominant g₁ := hg₁
  haveI : IsDominant (r₁ ≫ g₁) := by infer_instance
  haveI : IsDominant g₂ := hg₂
  haveI : IsDominant (r₂ ≫ g₂) := by infer_instance
  have hgen1 : (r₁ ≫ g₁) (genericPoint Ω'.toScheme) = genericPoint AW.2.2.1 :=
    (r₁ ≫ g₁).genericPoint_eq_of_isDominant
  have hpullW' : ∀ x : substackFunctionField X W,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap pW₂) (T x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap pW₁) x := by
    intro x
    have h := hpullW x
    rwa [hT x] at h
  have hr_g : ∀ x : substackFunctionField X W,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ g₁)) x =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ g₂)) (T x) :=
    pullback_eq_of_presheaf_eq Ω'.ι Ω.ι z₁ z₂ r₁ r₂ g₁ g₂ pW₁ pW₂
      AW.2.2.2.1 AW'.2.2.2.1 AW'.2.2.2.2.2.2.2.2.2.1 eWM.hom.hom
      (by simp [r₁, q₁, Category.assoc]) (by simp [r₂, q₂, Category.assoc])
      hZ_iW hCommW hpW₁_open hpW₂_open hpW₁_dense hpW₂_dense hgen1 T hpullW'
  have hff_congr : ∀ {U' V' : Scheme.{u}} [AlgebraicGeometry.IsIntegral U'] [AlgebraicGeometry.IsIntegral V']
      {f g : U' ⟶ V'} [IsDominant f] [IsDominant g], f = g →
      ∀ y : V'.functionField, (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) y = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) y := by
    intro U' V' _ _ f g _ _ hfg y
    subst hfg; rfl
  -- Chase `x : κ(W)` around `functionFieldMap` on `Ω'`!
  intro x
  have hinj : Function.Injective ((AlgebraicGeometry.Scheme.Hom.functionFieldMap qC).hom.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂).hom) :=
    RingHom.injective _
  apply hinj
  change (AlgebraicGeometry.Scheme.Hom.functionFieldMap qC) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (φ (ν.fieldIso x))) =
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap qC) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (νY.fieldIso (T x)))
  rw [hφ_pull (ν.fieldIso x)]
  have hL : AlgebraicGeometry.Scheme.Hom.functionFieldMap qC (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁ (ν.fieldIso x)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ g₁)) x := by
    have h1 : AlgebraicGeometry.Scheme.Hom.functionFieldMap qC (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁ (ν.fieldIso x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (qC ≫ pC₁)) (ν.fieldIso x) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp qC pC₁) (ν.fieldIso x)).symm
    have h2 : AlgebraicGeometry.Scheme.Hom.functionFieldMap (qC ≫ pC₁) (ν.fieldIso x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ i₁)) (ν.fieldIso x) :=
      hff_congr hqC₁ (ν.fieldIso x)
    have h3 : AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ i₁) (ν.fieldIso x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁) (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₁ (ν.fieldIso x)) :=
      ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp r₁ i₁) (ν.fieldIso x)
    have h4 : AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁ (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₁ (ν.fieldIso x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁) (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₁ x) :=
      congrArg (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁) (hfield₁ x)
    have h5 : AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁ (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₁ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ g₁)) x :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp r₁ g₁) x).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hR : AlgebraicGeometry.Scheme.Hom.functionFieldMap qC (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (νY.fieldIso (T x))) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ g₂)) (T x) := by
    have h1 : AlgebraicGeometry.Scheme.Hom.functionFieldMap qC (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (νY.fieldIso (T x))) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (qC ≫ pC₂)) (νY.fieldIso (T x)) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp qC pC₂) (νY.fieldIso (T x))).symm
    have h2 : AlgebraicGeometry.Scheme.Hom.functionFieldMap (qC ≫ pC₂) (νY.fieldIso (T x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ i₂)) (νY.fieldIso (T x)) :=
      hff_congr hqC₂ (νY.fieldIso (T x))
    have h3 : AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ i₂) (νY.fieldIso (T x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂) (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₂ (νY.fieldIso (T x))) :=
      ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp r₂ i₂) (νY.fieldIso (T x))
    have h4 : AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂ (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₂ (νY.fieldIso (T x))) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂) (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₂ (T x)) :=
      congrArg (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂) (hfield₂ (T x))
    have h5 : AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂ (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₂ (T x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ g₂)) (T x) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp r₂ g₂) (T x)).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  exact hL.trans ((hr_g x).trans hR.symm)

end HodgeAtoms.Stack
