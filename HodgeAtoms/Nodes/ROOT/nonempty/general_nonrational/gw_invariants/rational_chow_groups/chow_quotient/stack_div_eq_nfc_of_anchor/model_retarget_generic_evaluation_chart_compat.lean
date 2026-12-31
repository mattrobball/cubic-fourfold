module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.openImmersion_presheaf_cancel
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u v w

/-- Chart pullback compatibility across two bases, given a coarse-space package: a morphism
`Φw` between the whole sources compatible with the inclusions into the sources and with `Φ`,
an isomorphism `eM` of the selected coarse spaces compatible with the coarse maps, a common
scheme `C` with dense open immersions `pC₁`, `pC₂` into the selected dense affine opens
compatible over `eM`, and a function-field isomorphism `φ` of the whole sources pulling back
along `pC₂` to pullback along `pC₁`. Then the chart rational pullback along `p₁.vcomp Φ`
composed with `φ` equals the chart rational pullback along `p₁`. -/
@[blueprint "stack_div_anchor_model_retarget_generic_evaluation_chart_compat"]
theorem stackDivAnchorModelRetargetGenericEvaluationChartCompat {B₁ B₂ : Scheme.{u}}
    [B₁.IsSeparated] [CompactSpace B₁] [IsLocallyNoetherian B₁]
    [B₂.IsSeparated] [CompactSpace B₂] [IsLocallyNoetherian B₂]
    (X : StackOver B₁) (Y : StackOver B₂)
    (W : IntegralClosedSubstack X) (W' : IntegralClosedSubstack Y)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.2.1]
    (Φ : StackInGroupoids.Hom ν.source.X νY.source.X)
    (Φw : StackInGroupoids.Hom ν.sourceWhole.W.toStack νY.sourceWhole.W.toStack)
    (hΦw_incl : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φw.vcomp (ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left)
      ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp Φ)))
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
    (U : Scheme.{u})
    (p₁ : StackInGroupoids.Hom (schemeStack U) ν.source.X)
    (hEt₁ : IsRepresentableWith (HoldsViaSome @Etale) p₁)
    (hSurj₁ : IsRepresentableWith (HoldsViaSome @Surjective) p₁)
    (hEt₂ : IsRepresentableWith (HoldsViaSome @Etale) (p₁.vcomp Φ))
    (hSurj₂ : IsRepresentableWith (HoldsViaSome @Surjective) (p₁.vcomp Φ))
    (u : U) :
    (chartRationalPullback Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ u).comp φ.toRingHom =
      chartRationalPullback X W ν U p₁ hEt₁ hSurj₁ u := by
  classical
  let AS₁ := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole
  let AS₂ := selectedCoarseDenseAffineOpen νY.source νY.sourceWhole
  let _ : IsAffine AS₁.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).1
  let _ : Nonempty AS₁.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.1
  let _ : IsAffine AS₂.2.2.1 := (selectedCoarseDenseAffineOpen_properties νY.source νY.sourceWhole).1
  let _ : Nonempty AS₂.2.2.1 := (selectedCoarseDenseAffineOpen_properties νY.source νY.sourceWhole).2.1
  let _ : Nonempty C := hpC₁_dense.nonempty
  let _ : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion pC₁
  let _ : IsDominant pC₁ := ⟨hpC₁_dense⟩
  let _ : IsDominant pC₂ := ⟨hpC₂_dense⟩
  let A := U.presheaf.stalk u
  have _ : IsDomain A := (ν.normal U p₁ hEt₁ hSurj₁).isDomain_stalk u
  obtain ⟨ρ₁, pW₁, e₁, hDom₁, hLift₁, hCoarse₁, hρ₁⟩ :=
    chartRationalPullback_genericMap X W ν U p₁ hEt₁ hSurj₁ u
  obtain ⟨ρ₂, pW₂, e₂, hDom₂, hLift₂, hCoarse₂, hρ₂⟩ :=
    chartRationalPullback_genericMap Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ u
  have hEq₁ : ρ₁ = chartRationalPullback X W ν U p₁ hEt₁ hSurj₁ u :=
    (chartRationalPullback_existsUnique X W ν U p₁ hEt₁ hSurj₁ u).unique
      (chartRationalPullback_representedValue X W ν U p₁ hEt₁ hSurj₁ u ρ₁ pW₁ e₁ hDom₁ hLift₁ hCoarse₁ hρ₁)
      (chartRationalPullback_existsUnique X W ν U p₁ hEt₁ hSurj₁ u).choose_spec.1
  have hEq₂ : ρ₂ = chartRationalPullback Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ u :=
    (chartRationalPullback_existsUnique Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ u).unique
      (chartRationalPullback_representedValue Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ u ρ₂ pW₂ e₂ hDom₂ hLift₂ hCoarse₂ hρ₂)
      (chartRationalPullback_existsUnique Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ u).choose_spec.1
  rw [← hEq₁, ← hEq₂]
  have hpW_mod : Nonempty (Pseudofunctor.StrongTrans.Modification (pW₁.vcomp Φw) pW₂) := by
    have hInc : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((pW₁.vcomp Φw).vcomp (ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left)
        (pW₂.vcomp (ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left)) := by
      have h1 := (hLift₁.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ Φ).as)
      have h2 := nonempty_modification_symm_stack hLift₂
      exact nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator pW₁ Φw _).hom.as⟩)
        (nonempty_modification_trans ((Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft pW₁ ⟨Γ⟩).as) hΦw_incl))
          (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator pW₁ _ Φ).inv.as⟩) (nonempty_modification_trans h1 h2)))
    obtain ⟨Γ⟩ := hInc
    refine ⟨{
      app := fun a =>
        ({ app := fun x => ⟨(Γ.app a).toNatTrans.app x⟩
           naturality := fun {x y} m => by apply InducedCategory.hom_ext; exact (Γ.app a).toNatTrans.naturality m } :
          ((pW₁.vcomp Φw).app a).toFunctor ⟶ (pW₂.app a).toFunctor).toCatHom₂
      naturality := fun {a b} f => by
        ext x; apply InducedCategory.hom_ext
        have h1 := congrArg (fun m => m.toNatTrans.app x) (Γ.naturality f)
        change (Γ.app b).toNatTrans.app _ ≫
            ((pW₂.vcomp (ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left).naturality f).hom.toNatTrans.app x =
          (((pW₁.vcomp Φw).vcomp (ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left).naturality f).hom.toNatTrans.app x ≫
            (νY.source.X.toSchPseudofunctor.map f).toFunctor.map ((Γ.app a).toNatTrans.app x) at h1
        erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h1
        have hinc : ∀ z, ((ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left.naturality f).hom.toNatTrans.app z = 𝟙 _ :=
          fun _ => rfl
        erw [hinc, hinc, Category.comp_id, Category.comp_id] at h1
        exact h1 }⟩
  let ηSch : Spec (.of (FractionRing A)) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk u
  let mη : StackInGroupoids.Hom (schemeStack (Spec (.of (FractionRing A)))) (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map ηSch)
  have he_comm : yoneda.map e₁ ≫ AS₁.2.2.2.1 ≫ eM.hom.hom = yoneda.map e₂ ≫ AS₂.2.2.2.1 := by
    have hModEq : Nonempty (Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map e₁ ≫ AS₁.2.2.2.1 ≫ eM.hom.hom))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map e₂ ≫ AS₂.2.2.2.1))) := by
      let em := HodgeAtoms.Stack.ofPresheafHom eM.hom.hom
      have h0 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map e₁ ≫ AS₁.2.2.2.1 ≫ eM.hom.hom))
          ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map e₁ ≫ AS₁.2.2.2.1)).vcomp em)) :=
        nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl)
      have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map e₁ ≫ AS₁.2.2.2.1)).vcomp em)
          ((mη.vcomp (pW₁.vcomp AS₁.2.1.left)).vcomp em)) :=
        ((nonempty_modification_symm_stack hCoarse₁).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ em).as)
      have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((mη.vcomp (pW₁.vcomp AS₁.2.1.left)).vcomp em)
          (mη.vcomp (pW₁.vcomp (AS₁.2.1.left.vcomp em)))) :=
        nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mη (pW₁.vcomp AS₁.2.1.left) em).hom.as⟩)
          (⟨(Pseudofunctor.StrongTrans.whiskerLeft mη ((Pseudofunctor.StrongTrans.associator pW₁ AS₁.2.1.left em).hom)).as⟩)
      have h3 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mη.vcomp (pW₁.vcomp (AS₁.2.1.left.vcomp em)))
          (mη.vcomp ((pW₁.vcomp Φw).vcomp AS₂.2.1.left))) :=
        nonempty_modification_trans ((Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mη ⟨Γ⟩).as) (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft pW₁ ⟨Γ⟩).as) hModM)))
          (⟨(Pseudofunctor.StrongTrans.whiskerLeft mη ((Pseudofunctor.StrongTrans.associator pW₁ Φw AS₂.2.1.left).inv)).as⟩)
      have h4 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mη.vcomp ((pW₁.vcomp Φw).vcomp AS₂.2.1.left))
          (mη.vcomp (pW₂.vcomp AS₂.2.1.left))) :=
        (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mη ⟨Γ⟩).as) (hpW_mod.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ AS₂.2.1.left).as))
      exact nonempty_modification_trans h0 (nonempty_modification_trans h1 (nonempty_modification_trans h2 (nonempty_modification_trans h3 (nonempty_modification_trans h4 hCoarse₂))))
    have hEq := strongTrans_eq_of_modification_ofAlgSpace hModEq
    ext b f
    exact congrArg (fun η => pt AS₂.1.left.obj ((η.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)) hEq
  have he₁_range : Set.range e₁ ⊆ Set.range pC₁ := by
    rintro _ ⟨x, rfl⟩
    have hx : x = genericPoint (Spec (.of (FractionRing A))) := Subsingleton.elim _ _
    rw [hx, e₁.genericPoint_eq_of_isDominant]
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨genericPoint C, pC₁.genericPoint_eq_of_isDominant⟩
  let eC : Spec (.of (FractionRing A)) ⟶ C := IsOpenImmersion.lift pC₁ e₁ he₁_range
  have heC₁ : eC ≫ pC₁ = e₁ := IsOpenImmersion.lift_fac _ _ _
  have heC₂ : eC ≫ pC₂ = e₂ := by
    apply openImmersion_presheaf_cancel AS₂.2.2.2.2.2.2.2.2.2.1
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hCommM, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, heC₁, he_comm]
  have _ : IsDominant eC := by
    refine ⟨?_⟩
    have h1 : eC (genericPoint (Spec (.of (FractionRing A)))) = genericPoint C := by
      apply pC₁.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, heC₁, e₁.genericPoint_eq_of_isDominant,
        pC₁.genericPoint_eq_of_isDominant]
    rw [denseRange_iff_closure_range]
    have hcl : closure ({genericPoint (↥C)} : Set ↥C) = Set.univ := genericPoint_closure ↥C
    exact Set.eq_univ_of_univ_subset (hcl ▸ closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint _, h1⟩))
  -- Compare `ρ₁` and `ρ₂` via the injective ring hom `ιF : FractionRing A →+* (Spec Frac A).functionField`
  let ιF : FractionRing A →+* (Spec (.of (FractionRing A))).functionField :=
    ((Scheme.ΓSpecIso (.of (FractionRing A))).inv ≫
      (Spec (.of (FractionRing A))).germToFunctionField ⊤).hom
  have hρ_eq_ff : ∀ {V : Scheme.{u}} [IsAffine V] [AlgebraicGeometry.IsIntegral V]
      (e : Spec (.of (FractionRing A)) ⟶ V) [IsDominant e]
      (ρ : V.functionField →+* FractionRing A),
      (∀ r : Γ(V, ⊤), ρ (V.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r)) →
      ∀ x : V.functionField, ιF (ρ x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap e) x := by
    intro V _ _ e _ ρ hρ
    have hAgree : ∀ r : Γ(V, ⊤), ιF (ρ (V.germToFunctionField ⊤ r)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap e) (V.germToFunctionField ⊤ r) := by
      intro r
      rw [hρ r]
      have h1 : ιF ((Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r)) =
          (Spec (.of (FractionRing A))).germToFunctionField ⊤ (e.appTop r) := by
        change (Spec (.of (FractionRing A))).germToFunctionField ⊤
          (((Scheme.ΓSpecIso (.of (FractionRing A))).hom ≫
            (Scheme.ΓSpecIso (.of (FractionRing A))).inv) (e.appTop r)) = _
        rw [Iso.hom_inv_id]; rfl
      rw [h1]
      have h2 := congrArg (fun f => f r) (e.germToFunctionField_functionFieldMap ⊤)
      change _ = (V.germToFunctionField ⊤ ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap e)) r
      rw [h2]
      change (Spec (.of (FractionRing A))).presheaf.germ ⊤ (genericPoint _) trivial
          ((e.app ⊤ ≫ (Spec (.of (FractionRing A))).presheaf.map (eqToHom (by simp))) r) =
        (Spec (.of (FractionRing A))).presheaf.germ (e ⁻¹ᵁ ⊤) (genericPoint _) trivial (e.app ⊤ r)
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    intro x
    have hLoc := (isAffineOpen_top V).isLocalization_stalk ⟨genericPoint V, trivial⟩
    obtain ⟨⟨a, b⟩, hab⟩ := @IsLocalization.surj _ _
      ((isAffineOpen_top V).primeIdealOf ⟨genericPoint V, trivial⟩).asIdeal.primeCompl
      _ _ _ hLoc x
    have hb_ne : V.germToFunctionField ⊤ (b : Γ(V, ⊤)) ≠ 0 := by
      intro h0
      have hb0 : (b : Γ(V, ⊤)) = 0 := V.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
      exact b.2 (hb0.symm ▸ ((isAffineOpen_top V).primeIdealOf ⟨genericPoint V, trivial⟩).asIdeal.zero_mem)
    have hmul : x * V.germToFunctionField ⊤ (b : Γ(V, ⊤)) = V.germToFunctionField ⊤ a := hab
    have hLmul : ιF (ρ x) * ιF (ρ (V.germToFunctionField ⊤ (b : Γ(V, ⊤)))) =
        ιF (ρ (V.germToFunctionField ⊤ a)) := by
      rw [← map_mul, ← map_mul, hmul]
    have hRmul : AlgebraicGeometry.Scheme.Hom.functionFieldMap e x * (AlgebraicGeometry.Scheme.Hom.functionFieldMap e) (V.germToFunctionField ⊤ (b : Γ(V, ⊤))) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap e) (V.germToFunctionField ⊤ a) := by
      rw [← map_mul, hmul]
    rw [hAgree b, hAgree a] at hLmul
    have heb_ne : AlgebraicGeometry.Scheme.Hom.functionFieldMap e (V.germToFunctionField ⊤ (b : Γ(V, ⊤))) ≠ 0 :=
      (RingHom.injective (AlgebraicGeometry.Scheme.Hom.functionFieldMap e).hom).ne_iff' (map_zero _) |>.2 hb_ne
    exact mul_right_cancel₀ heb_ne (hLmul.trans hRmul.symm)
  have hff_congr : ∀ {U' V' : Scheme.{u}} [AlgebraicGeometry.IsIntegral U'] [AlgebraicGeometry.IsIntegral V']
      {f g : U' ⟶ V'} [IsDominant f] [IsDominant g], f = g →
      ∀ y : V'.functionField, (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) y = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) y := by
    intro U' V' _ _ f g _ _ hfg y
    subst hfg; rfl
  ext x
  change ρ₂ (φ x) = ρ₁ x
  apply RingHom.injective ιF
  rw [hρ_eq_ff e₂ ρ₂ hρ₂ (φ x), hρ_eq_ff e₁ ρ₁ hρ₁ x]
  rw [hff_congr heC₂.symm (φ x), hff_congr heC₁.symm x,
    Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp]
  change (AlgebraicGeometry.Scheme.Hom.functionFieldMap eC) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (φ x)) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap eC) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁ x)
  rw [hφ_pull x]

end HodgeAtoms.Stack
