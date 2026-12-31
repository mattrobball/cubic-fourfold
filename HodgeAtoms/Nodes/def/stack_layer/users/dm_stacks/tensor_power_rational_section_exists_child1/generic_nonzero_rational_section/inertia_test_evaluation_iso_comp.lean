module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-!
# Composition law for field-point evaluation of a cocycle on a chart overlap

For a natural unit cocycle `d` on pairs of arrows into an étale scheme chart `U → X` of a
Deligne–Mumford stack `X`, the pullback evaluation of `D0 = d π1 π2` at field-valued points
of the overlap `R = U ×_X U` is multiplicative under composition of the structural
isomorphisms `t(a) ≅ t(b)` and `t(b) ≅ t(c)` in the fibre `X(Spec L)`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Evaluating the overlap transition unit `D0 = d π1 π2` on field-valued points of
`R = U ×_X U` turns composition of fibre isomorphisms `t(a) ≅ t(b)` and `t(b) ≅ t(c)`
into multiplication in `Lˣ`. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.inertia_test_evaluation_iso_comp"]
theorem poweredValue_inertia_testEvaluation_iso_comp (X : StackInGroupoids.{u})
    (hDM : IsDeligneMumford X)
    {U : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (d : ∀ {T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (p q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor)),
      (↑(((presheafToSheaf (etaleTopology X.toSchPseudofunctor)
          CommRingCat.{u + 1}).obj
        (structurePresheaf X.toSchPseudofunctor)).obj.obj (op T)))ˣ)
    (hnatd : ∀ {S T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (φ : S ⟶ T)
      (p q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor)),
      Units.map (((presheafToSheaf (etaleTopology X.toSchPseudofunctor)
          CommRingCat.{u + 1}).obj
        (structurePresheaf X.toSchPseudofunctor)).obj.map φ.op).hom (d p q) =
        d (φ ≫ p) (φ ≫ q))
    (hcocd : ∀ {T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (p q r : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor)),
      d p q * d q r = d p r) :
    let J := etaleTopology X.toSchPseudofunctor
    let F := structurePresheaf X.toSchPseudofunctor
    letI : IsIso (toSheafify J F) :=
      isIso_toSheafify J
        (EtaleDiffLF.structurePresheaf_isSheaf_commRing X hDM)
    let R : Sheaf J CommRingCat.{u + 1} := (presheafToSheaf J CommRingCat.{u + 1}).obj F
    let Uobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U, t, ht⟩
    let hW : IsAlgebraicSpace (chartFibrePresheaf Uobj Uobj) :=
      chartFibrePresheaf_isAlgebraicSpace X hDM Uobj Uobj
    let hv : IsRepresentableWith (HoldsViaSome @Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf Uobj Uobj, hW⟩).toSchPseudofunctor ⟶
            X.toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (chartFibreFst Uobj Uobj) ≫ Uobj.v) :=
      compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale Uobj Uobj hW)) ht
    let Robj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      chartFibreObject hW hv
    let π1 : Robj ⟶ Uobj := chartFibreProj₁ hW hv
    let π2 : Robj ⟶ Uobj := chartFibreProj₂ hW hv
    let D0 : (↑(R.obj.obj (op Robj)))ˣ := d π1 π2
    ∀ (eval : ∀ {L : Type u} [Field L],
        (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V) → Lˣ),
      (∀ {L : Type u} [Field L]
        (α : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
        (eval α : L) =
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom
            (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))
              (globalFunctionsMap α.hom
                (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj))))))) →
      ∀ {L : Type u} [Field L] (a b c : Spec (CommRingCat.of L) ⟶ U)
        (e₁ : (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
            (ULift.up (Discrete.mk a)) ≅
          (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
            (ULift.up (Discrete.mk b)))
        (e₂ : (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
            (ULift.up (Discrete.mk b)) ≅
          (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
            (ULift.up (Discrete.mk c))),
        eval (ObjectProperty.homMk (yonedaEquiv.symm
            (⟨Discrete.mk a, Discrete.mk c, e₁ ≪≫ e₂⟩ :
              Robj.V.obj.obj (op (Spec (CommRingCat.of L)))))) =
          eval (ObjectProperty.homMk (yonedaEquiv.symm
              (⟨Discrete.mk a, Discrete.mk b, e₁⟩ :
                Robj.V.obj.obj (op (Spec (CommRingCat.of L)))))) *
            eval (ObjectProperty.homMk (yonedaEquiv.symm
              (⟨Discrete.mk b, Discrete.mk c, e₂⟩ :
                Robj.V.obj.obj (op (Spec (CommRingCat.of L)))))) := by
  intro J F R Uobj hW hv Robj π1 π2 D0 eval hformula L _ a b c e₁ e₂
  have : IsIso (toSheafify J F) :=
    isIso_toSheafify J
      (EtaleDiffLF.structurePresheaf_isSheaf_commRing X hDM)
  have htrans : ∀ {S T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ : S ⟶ T)
      (x : ↑(R.obj.obj (op T))),
      globalFunctionsMap (EtaleSiteHom.φ φ).hom
          (((inv (toSheafify J F)).app (op T)).hom x) =
        (((inv (toSheafify J F)).app (op S)).hom ((R.obj.map φ.op).hom x)) := by
    intro S T φ x
    have h := CategoryTheory.NatTrans.naturality_apply (inv (toSheafify J F)) φ.op x
    change (((inv (toSheafify J F)).app (op S)).hom ((R.obj.map φ.op).hom x)) =
      ((F.map φ.op).hom (((inv (toSheafify J F)).app (op T)).hom x)) at h
    rw [show (F.map φ.op).hom = globalFunctionsMap (EtaleSiteHom.φ φ).hom from
      structurePresheaf_map_hom _ _ _] at h
    exact h.symm
  have hpull : ∀ {S : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ : S ⟶ Robj),
      Units.map (R.obj.map φ.op).hom D0 = d (φ ≫ π1) (φ ≫ π2) :=
    fun φ => hnatd φ π1 π2
  have hW' : IsAlgebraicSpace (chartFibrePresheaf Robj Uobj) :=
    chartFibrePresheaf_isAlgebraicSpace X hDM Robj Uobj
  have hv' : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf Robj Uobj, hW'⟩).toSchPseudofunctor ⟶
          X.toSchPseudofunctor from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst Robj Uobj) ≫ Robj.v) :=
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale Robj Uobj hW')) Robj.isEtale
  let Tobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    chartFibreObject hW' hv'
  let fst' : Tobj ⟶ Robj := chartFibreProj₁ hW' hv'
  let snd' : Tobj ⟶ Uobj := chartFibreProj₂ hW' hv'
  let q1 : Tobj ⟶ Uobj := fst' ≫ π1
  let q2 : Tobj ⟶ Uobj := fst' ≫ π2
  let q3 : Tobj ⟶ Uobj := snd'
  let r13 : Tobj ⟶ Robj := chartFibreLift hW hv q1 q3
  let r23 : Tobj ⟶ Robj := chartFibreLift hW hv q2 q3
  let α₀ : Robj.V.obj.obj (op (Spec (CommRingCat.of L))) :=
    ⟨Discrete.mk a, Discrete.mk b, e₁⟩
  let β₀ : Robj.V.obj.obj (op (Spec (CommRingCat.of L))) :=
    ⟨Discrete.mk b, Discrete.mk c, e₂⟩
  let γ₀ : Robj.V.obj.obj (op (Spec (CommRingCat.of L))) :=
    ⟨Discrete.mk a, Discrete.mk c, e₁ ≪≫ e₂⟩
  let α : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V :=
    ObjectProperty.homMk (yonedaEquiv.symm α₀)
  let β : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V :=
    ObjectProperty.homMk (yonedaEquiv.symm β₀)
  let γ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V :=
    ObjectProperty.homMk (yonedaEquiv.symm γ₀)
  let τ₀ : Tobj.V.obj.obj (op (Spec (CommRingCat.of L))) :=
    ⟨Discrete.mk α₀, Discrete.mk c, e₁ ≪≫ e₂⟩
  let τ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Tobj.V :=
    ObjectProperty.homMk (yonedaEquiv.symm τ₀)
  have hφ_fst' : (EtaleSiteHom.φ fst').hom.app (op (Spec (CommRingCat.of L))) τ₀ = α₀ := rfl
  have hφ_q1 : (EtaleSiteHom.φ q1).hom.app (op (Spec (CommRingCat.of L))) τ₀ = a := by
    change (EtaleSiteHom.φ (fst' ≫ π1)).hom.app (op (Spec (CommRingCat.of L))) τ₀ = a
    rw [EtaleSiteHom.comp_φ]
    rfl
  have hφ_q2 : (EtaleSiteHom.φ q2).hom.app (op (Spec (CommRingCat.of L))) τ₀ = b := by
    change (EtaleSiteHom.φ (fst' ≫ π2)).hom.app (op (Spec (CommRingCat.of L))) τ₀ = b
    rw [EtaleSiteHom.comp_φ]
    rfl
  have hφ_q3 : (EtaleSiteHom.φ q3).hom.app (op (Spec (CommRingCat.of L))) τ₀ = c := rfl
  have hα_fst' : EtaleSiteHom.α fst' (op (Spec (CommRingCat.of L))) τ₀ = Iso.refl _ :=
    etaleSiteHom_α_ofComponents _ _ _ _ _
  have hα_q1 : EtaleSiteHom.α q1 (op (Spec (CommRingCat.of L))) τ₀ =
      Iso.refl _ ≪≫ Iso.refl _ := by
    change EtaleSiteHom.α (fst' ≫ π1) (op (Spec (CommRingCat.of L))) τ₀ = _
    rw [etaleSiteHom_α_comp]
    exact congrArg₂ Iso.trans hα_fst' (etaleSiteHom_α_ofComponents _ _ _ _ _)
  have hα_q2 : EtaleSiteHom.α q2 (op (Spec (CommRingCat.of L))) τ₀ =
      Iso.refl _ ≪≫ e₁ := by
    change EtaleSiteHom.α (fst' ≫ π2) (op (Spec (CommRingCat.of L))) τ₀ = _
    rw [etaleSiteHom_α_comp]
    exact congrArg₂ Iso.trans hα_fst' (etaleSiteHom_α_ofComponents _ _ _ _ _)
  have hα_q3 : EtaleSiteHom.α q3 (op (Spec (CommRingCat.of L))) τ₀ = e₁ ≪≫ e₂ :=
    etaleSiteHom_α_ofComponents _ _ _ _ _
  have hτfst : τ ≫ EtaleSiteHom.φ fst' = α := by
    apply ObjectProperty.hom_ext
    change yonedaEquiv.symm τ₀ ≫ (EtaleSiteHom.φ fst').hom = yonedaEquiv.symm α₀
    rw [yonedaEquiv_symm_naturality_right]
    exact congrArg yonedaEquiv.symm hφ_fst'
  have hτr23 : τ ≫ EtaleSiteHom.φ r23 = β := by
    apply ObjectProperty.hom_ext
    change yonedaEquiv.symm τ₀ ≫ (EtaleSiteHom.φ r23).hom = yonedaEquiv.symm β₀
    rw [yonedaEquiv_symm_naturality_right]
    refine congrArg yonedaEquiv.symm (categoricalPullback_small_eq_of_hom
      (c := (EtaleSiteHom.φ r23).hom.app (op (Spec (CommRingCat.of L))) τ₀)
      (d := β₀) ⟨⟨hφ_q2⟩, ⟨hφ_q3⟩, ?_⟩)
    have hmapL : (CategoryTheory.ULift.upFunctor ⋙
        (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor).map
          (⟨hφ_q2⟩ : Discrete.mk ((EtaleSiteHom.φ q2).hom.app (op (Spec (CommRingCat.of L))) τ₀) ⟶
            Discrete.mk b) =
        eqToHom (congrArg (fun z => (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (ULift.up (Discrete.mk z))) hφ_q2) := by
      cases hφ_q2
      exact (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    have hmapR : (CategoryTheory.ULift.upFunctor ⋙
        (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor).map
          (⟨hφ_q3⟩ : Discrete.mk ((EtaleSiteHom.φ q3).hom.app (op (Spec (CommRingCat.of L))) τ₀) ⟶
            Discrete.mk c) = 𝟙 _ :=
      (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    change (CategoryTheory.ULift.upFunctor ⋙
        (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor).map _ ≫ e₂.hom =
      ((EtaleSiteHom.α q2 (op (Spec (CommRingCat.of L))) τ₀).symm ≪≫
        EtaleSiteHom.α q3 (op (Spec (CommRingCat.of L))) τ₀).hom ≫
        (CategoryTheory.ULift.upFunctor ⋙
          (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor).map _
    erw [hmapL, hmapR, Category.comp_id]
    have hq2_heq : HEq (EtaleSiteHom.α q2 (op (Spec (CommRingCat.of L))) τ₀) (Iso.refl _ ≪≫ e₁) := by
      exact heq_of_eq hα_q2
    -- Note: `hφ_q2` is definitional equality once `EtaleSiteHom.comp_φ` is unfolded; handle via `eqToHom` directly.
    have hinv : ((EtaleSiteHom.α q2 (op (Spec (CommRingCat.of L))) τ₀).symm ≪≫
        EtaleSiteHom.α q3 (op (Spec (CommRingCat.of L))) τ₀).hom =
        eqToHom (congrArg (fun z => (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (ULift.up (Discrete.mk z))) hφ_q2) ≫ e₂.hom := by
      have hα2' : ∀ (b' : Spec (CommRingCat.of L) ⟶ U) (hb : b' = b)
          (i : (Tobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj (ULift.up (Discrete.mk τ₀)) ≅
            (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj (ULift.up (Discrete.mk b'))),
          HEq i (Iso.refl _ ≪≫ e₁) →
          (i.symm ≪≫ (e₁ ≪≫ e₂)).hom =
            eqToHom (congrArg (fun z => (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (ULift.up (Discrete.mk z))) hb) ≫ e₂.hom := by
        rintro _ rfl i hi
        cases eq_of_heq hi
        rw [eqToHom_refl, Category.id_comp, Iso.trans_hom]
        erw [Iso.symm_hom, Iso.trans_inv, Iso.refl_inv, Category.comp_id, Iso.trans_hom]
        exact e₁.inv_hom_id_assoc e₂.hom
      rw [hα_q3]
      exact hα2' _ hφ_q2 _ hq2_heq
    exact hinv.symm
  have hτr13 : τ ≫ EtaleSiteHom.φ r13 = γ := by
    apply ObjectProperty.hom_ext
    change yonedaEquiv.symm τ₀ ≫ (EtaleSiteHom.φ r13).hom = yonedaEquiv.symm γ₀
    rw [yonedaEquiv_symm_naturality_right]
    refine congrArg yonedaEquiv.symm (categoricalPullback_small_eq_of_hom
      (c := (EtaleSiteHom.φ r13).hom.app (op (Spec (CommRingCat.of L))) τ₀)
      (d := γ₀) ⟨⟨hφ_q1⟩, ⟨hφ_q3⟩, ?_⟩)
    have hmapL : (CategoryTheory.ULift.upFunctor ⋙
        (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor).map
          (⟨hφ_q1⟩ : Discrete.mk ((EtaleSiteHom.φ q1).hom.app (op (Spec (CommRingCat.of L))) τ₀) ⟶
            Discrete.mk a) =
        eqToHom (congrArg (fun z => (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (ULift.up (Discrete.mk z))) hφ_q1) := by
      cases hφ_q1
      exact (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    have hmapR : (CategoryTheory.ULift.upFunctor ⋙
        (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor).map
          (⟨hφ_q3⟩ : Discrete.mk ((EtaleSiteHom.φ q3).hom.app (op (Spec (CommRingCat.of L))) τ₀) ⟶
            Discrete.mk c) = 𝟙 _ :=
      (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    change (CategoryTheory.ULift.upFunctor ⋙
        (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor).map _ ≫ (e₁ ≪≫ e₂).hom =
      ((EtaleSiteHom.α q1 (op (Spec (CommRingCat.of L))) τ₀).symm ≪≫
        EtaleSiteHom.α q3 (op (Spec (CommRingCat.of L))) τ₀).hom ≫
        (CategoryTheory.ULift.upFunctor ⋙
          (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor).map _
    erw [hmapL, hmapR, Category.comp_id]
    have hq1_heq : HEq (EtaleSiteHom.α q1 (op (Spec (CommRingCat.of L))) τ₀)
        (Iso.refl _ ≪≫ Iso.refl _) := heq_of_eq hα_q1
    have hinv : ((EtaleSiteHom.α q1 (op (Spec (CommRingCat.of L))) τ₀).symm ≪≫
        EtaleSiteHom.α q3 (op (Spec (CommRingCat.of L))) τ₀).hom =
        eqToHom (congrArg (fun z => (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (ULift.up (Discrete.mk z))) hφ_q1) ≫ (e₁ ≪≫ e₂).hom := by
      have hα1' : ∀ (a' : Spec (CommRingCat.of L) ⟶ U) (ha : a' = a)
          (i : (Tobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj (ULift.up (Discrete.mk τ₀)) ≅
            (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj (ULift.up (Discrete.mk a'))),
          HEq i (Iso.refl ((Tobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (ULift.up (Discrete.mk τ₀))) ≪≫ Iso.refl _) →
          (i.symm ≪≫ (e₁ ≪≫ e₂)).hom =
            eqToHom (congrArg (fun z => (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (ULift.up (Discrete.mk z))) ha) ≫ (e₁ ≪≫ e₂).hom := by
        rintro _ rfl i hi
        cases eq_of_heq hi
        rw [eqToHom_refl, Category.id_comp, Iso.trans_hom]
        erw [Iso.symm_hom, Iso.trans_inv, Iso.refl_inv, Category.comp_id, Category.id_comp]
        rfl
      rw [hα_q3]
      exact hα1' _ hφ_q1 _ hq1_heq
    exact hinv.symm
  have hpullτ : ∀ (φ : Tobj ⟶ Robj) (u v : Tobj ⟶ Uobj),
      φ ≫ π1 = u → φ ≫ π2 = v →
      globalFunctionsMap (EtaleSiteHom.φ φ).hom
          (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj)))) =
        (((inv (toSheafify J F)).app (op Tobj)).hom ((d u v) : ↑(R.obj.obj (op Tobj)))) := by
    intro φ u v hφ1 hφ2
    rw [htrans]
    have h := hpull φ
    rw [hφ1, hφ2] at h
    exact congrArg _ (by simpa using congrArg Units.val h)
  have hγpull : globalFunctionsMap γ.hom
        (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj)))) =
      globalFunctionsMap τ.hom
        (((inv (toSheafify J F)).app (op Tobj)).hom
          ((d q1 q3) : ↑(R.obj.obj (op Tobj)))) := by
    have hγh : γ.hom = τ.hom ≫ (EtaleSiteHom.φ r13).hom :=
      (congrArg (fun m : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V =>
        m.hom) hτr13).symm
    rw [hγh]
    exact (globalFunctionsMap_comp_apply _ _ _).symm.trans
      (congrArg (globalFunctionsMap τ.hom) (hpullτ r13 q1 q3
        (chartFibreLift_fst hW hv q1 q3) (chartFibreLift_snd hW hv q1 q3)))
  have hαpull : globalFunctionsMap α.hom
        (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj)))) =
      globalFunctionsMap τ.hom
        (((inv (toSheafify J F)).app (op Tobj)).hom
          ((d q1 q2) : ↑(R.obj.obj (op Tobj)))) := by
    have hαh : α.hom = τ.hom ≫ (EtaleSiteHom.φ fst').hom :=
      (congrArg (fun m : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V =>
        m.hom) hτfst).symm
    rw [hαh]
    exact (globalFunctionsMap_comp_apply _ _ _).symm.trans
      (congrArg (globalFunctionsMap τ.hom) (hpullτ fst' q1 q2 rfl rfl))
  have hβpull : globalFunctionsMap β.hom
        (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj)))) =
      globalFunctionsMap τ.hom
        (((inv (toSheafify J F)).app (op Tobj)).hom
          ((d q2 q3) : ↑(R.obj.obj (op Tobj)))) := by
    have hβh : β.hom = τ.hom ≫ (EtaleSiteHom.φ r23).hom :=
      (congrArg (fun m : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V =>
        m.hom) hτr23).symm
    rw [hβh]
    exact (globalFunctionsMap_comp_apply _ _ _).symm.trans
      (congrArg (globalFunctionsMap τ.hom) (hpullτ r23 q2 q3
        (chartFibreLift_fst hW hv q2 q3) (chartFibreLift_snd hW hv q2 q3)))
  have hcoc : (((inv (toSheafify J F)).app (op Tobj)).hom
        ((d q1 q3) : ↑(R.obj.obj (op Tobj)))) =
      (((inv (toSheafify J F)).app (op Tobj)).hom
          ((d q1 q2) : ↑(R.obj.obj (op Tobj)))) *
        (((inv (toSheafify J F)).app (op Tobj)).hom
          ((d q2 q3) : ↑(R.obj.obj (op Tobj)))) := by
    rw [← map_mul, ← Units.val_mul, hcocd q1 q2 q3]
  apply Units.ext
  rw [hformula γ, Units.val_mul, hformula α, hformula β, hγpull, hαpull, hβpull, hcoc]
  erw [map_mul (globalFunctionsMap τ.hom),
    map_mul (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))),
    map_mul (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom]

end HodgeAtoms.Stack
