module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import Mathlib.RingTheory.Localization.FractionRing
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import Mathlib.RingTheory.TensorProduct.Nontrivial

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

/-- Generic chart pullbacks are natural under a normalization and a compatible stack morphism. -/
@[blueprint "coarse_normalization_chart_field_naturality"]
theorem coarseNormalization_chartField_naturality
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (S Y : StackOver B) (SW : IntegralClosedSubstack S)
    (W : IntegralClosedSubstack Y) (N : normalizationDatum Y W)
    (π : StackOver.Hom S Y)
    (ψ : substackFunctionField Y W →+* substackFunctionField S SW)
    (hψ : ∃ g : StackOver.Hom S (W.W.toStackOver Y),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (g.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left) π.left) ∧
      StackFunctionFieldPullback Y S W SW g ψ)
    (g' : StackOver.Hom S (W.W.toStackOver Y))
    (hg' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (g'.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left) π.left))
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (q : StackInGroupoids.Hom (schemeStack U) S.X)
    (q' : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hover : Nonempty (((show (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor
        from q.vcomp g'.left) ≫
      (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor
        from (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor
        from q'.vcomp N.nu.left) ≫
      (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor
        from (ClosedSubstack.inclusionOver Y W.W).left))))
    (T : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack T) N.source.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (V : Scheme.{u}) (aU : V ⟶ U) (aT : V ⟶ T) (v : V)
    [IsDomain (U.presheaf.stalk (aU v))] [IsDomain (T.presheaf.stalk (aT v))]
    [IsDomain (V.presheaf.stalk v)]
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aT)).vcomp p)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aU)).vcomp q')))
    (ρ : substackFunctionField S SW →+* FractionRing (U.presheaf.stalk (aU v)))
    (hρ : let AS := selectedCoarseDenseAffineOpen S SW
      letI : IsIntegral AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties S SW).2.2
      let A := U.presheaf.stalk (aU v)
      ∃ (qW : StackInGroupoids.Hom (schemeStack U) SW.W.toStack)
        (e : Spec (.of (FractionRing A)) ⟶ AS.2.2.1),
        IsDominant e ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (qW.vcomp (ClosedSubstack.inclusionOver S SW.W).left) q) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (Spec.map (CommRingCat.ofHom
              (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk (aU v)))).vcomp
              (qW.vcomp AS.2.1.left))
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e ≫ AS.2.2.2.1))) ∧
        ∀ r : Γ(AS.2.2.1, ⊤), ρ (AS.2.2.1.germToFunctionField ⊤ r) =
          (Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r))
    (F : FractionRing (U.presheaf.stalk (aU v)) →+* FractionRing (V.presheaf.stalk v))
    (G : FractionRing (T.presheaf.stalk (aT v)) →+* FractionRing (V.presheaf.stalk v))
    (hF : ∀ x, F (algebraMap _ _ x) = algebraMap _ _ ((aU.stalkMap v).hom x))
    (hG : ∀ x, G (algebraMap _ _ x) = algebraMap _ _ ((aT.stalkMap v).hom x)) :
    ∀ x : substackFunctionField Y W,
      F (ρ (ψ x)) = G ((chartRationalPullback Y W N T p hpEt hpSurj (aT v))
        (N.fieldIso x)) := by
  classical
  -- Unpack selected coarse dense affine opens and their properties
  let AS := selectedCoarseDenseAffineOpen S SW
  let AW := selectedCoarseDenseAffineOpen Y W
  let AN := selectedCoarseDenseAffineOpen N.source N.sourceWhole
  have hAS_prop := selectedCoarseDenseAffineOpen_properties S SW
  have hAW_prop := selectedCoarseDenseAffineOpen_properties Y W
  have hAN_prop := selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole
  let : IsAffine AS.2.2.1 := hAS_prop.1
  let : Nonempty AS.2.2.1 := hAS_prop.2.1
  let : IsIntegral AS.2.2.1 := hAS_prop.2.2
  let : IsAffine AW.2.2.1 := hAW_prop.1
  let : Nonempty AW.2.2.1 := hAW_prop.2.1
  let : IsIntegral AW.2.2.1 := hAW_prop.2.2
  let : IsAffine AN.2.2.1 := hAN_prop.1
  let : Nonempty AN.2.2.1 := hAN_prop.2.1
  let : IsIntegral AN.2.2.1 := hAN_prop.2.2
  -- Abbreviations for the fraction fields
  let AU := U.presheaf.stalk (aU v)
  let AT := T.presheaf.stalk (aT v)
  let AV := V.presheaf.stalk v
  let KU := FractionRing AU
  let KT := FractionRing AT
  let KV := FractionRing AV
  let ρT := chartRationalPullback Y W N T p hpEt hpSurj (aT v)
  -- Helper: `(Scheme.ΓSpecIso _).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso _).hom = φ`.
  have hSpec_appTop : ∀ {R R' : CommRingCat.{u}} (φ : R ⟶ R'),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso R').hom = φ := by
    intro R R' φ
    have hnat := Scheme.ΓSpecIso_inv_naturality φ
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Helper: stalk-map compatibility for `η`.
  let ηU : Spec (.of KU) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap AU KU)) ≫ U.fromSpecStalk (aU v)
  let ηT : Spec (.of KT) ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap AT KT)) ≫ T.fromSpecStalk (aT v)
  let ηV : Spec (.of KV) ⟶ V :=
    Spec.map (CommRingCat.ofHom (algebraMap AV KV)) ≫ V.fromSpecStalk v
  have hηU_compat : Spec.map (CommRingCat.ofHom F) ≫ ηU = ηV ≫ aU := by
    dsimp only [ηU, ηV]
    rw [← Category.assoc, ← Spec.map_comp, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    ext x
    exact hF x
  have hηT_compat : Spec.map (CommRingCat.ofHom G) ≫ ηT = ηV ≫ aT := by
    dsimp only [ηT, ηV]
    rw [← Category.assoc, ← Spec.map_comp, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    ext x
    exact hG x
  -- Unpack `hψ`, `hρ`, `hover`, `hmod`, `hg'`, `chartRationalPullback_genericMap_spec`, `N.fieldIso_pullback`
  rcases hψ with ⟨g, ⟨m_g_π⟩, hψ_pb⟩
  rcases hg' with ⟨m_g'_π⟩
  rcases hover with ⟨iso_hover⟩
  rcases hmod with ⟨m_mod⟩
  rw [stackFunctionFieldPullback_eq_substack, substackFunctionFieldPullback_def] at hψ_pb
  rcases hψ_pb with ⟨c, U₁, i₁, j₁, ⟨m_c⟩, hc_comm, hi₁_open, hi₁_dense, hU₁_int, hi₁_dom, hj₁_dom, hψ_ff⟩
  let : IsIntegral U₁ := hU₁_int
  let : IsDominant i₁ := hi₁_dom
  let : IsDominant j₁ := hj₁_dom
  have : IsOpenImmersion i₁ := hi₁_open
  rcases hρ with ⟨qW, eU, heU_dom, ⟨m_qW_q⟩, ⟨m_qW_M⟩, hρ_app⟩
  obtain ⟨pW, eT, heT_dom, ⟨m_pW_p⟩, ⟨m_pW_M⟩, hρT_app⟩ :=
    chartRationalPullback_genericMap_spec Y W N T p hpEt hpSurj (aT v)
  have hN_pb := N.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hN_pb
  rcases hN_pb with ⟨_, _, _, _, UN, TN, aN, iN, gN, hTN_int, hiN_dom, hgN_dom, tProd,
    _, _, tOpen, tS, _, _, ⟨m_tOpen⟩, ⟨m_tS⟩, ⟨m_tOpen_M⟩, ⟨m_tS_M⟩, hN_ff⟩
  let : IsIntegral TN := hTN_int
  let : IsDominant iN := hiN_dom
  let : IsDominant gN := hgN_dom
  -- Step 1: Factor `eU : Spec KU ⟶ AS` through `i₁ : U₁ ⟶ AS` and relate `ρ ∘ ψ` to `e₁ ≫ j₁`.
  have heU_range : Set.range eU.base ⊆ Set.range i₁.base := by
    have hU₁_ne : (Set.range i₁.base).Nonempty := by
      have hne_AS : (Set.univ : Set AS.2.2.1).Nonempty := Set.univ_nonempty
      obtain ⟨y, -, hy⟩ := (dense_iff_inter_open.mp hi₁_dom.denseRange) Set.univ isOpen_univ hne_AS
      exact ⟨y, hy⟩
    obtain ⟨y, hy_i₁, ⟨ξ, rfl⟩⟩ :=
      (dense_iff_inter_open.mp heU_dom.denseRange) _ (IsOpenImmersion.isOpen_range i₁) hU₁_ne
    rintro _ ⟨ξ', rfl⟩
    have hξ : ξ' = ξ := Subsingleton.elim ξ' ξ
    rw [hξ]
    exact hy_i₁
  let e₁ : Spec (.of KU) ⟶ U₁ := IsOpenImmersion.lift i₁ eU heU_range
  have he₁_fac : e₁ ≫ i₁ = eU := IsOpenImmersion.lift_fac i₁ eU heU_range
  have he₁_dom : IsDominant e₁ := by
    constructor
    rw [DenseRange, dense_iff_inter_open]
    intro O hO_open hO_ne
    have hO_AS_open : IsOpen (i₁.base '' O) := i₁.isOpenEmbedding.isOpenMap O hO_open
    have hO_AS_ne : (i₁.base '' O).Nonempty := hO_ne.image _
    obtain ⟨y, ⟨z, hzO, rfl⟩, ⟨ξ, hξ⟩⟩ :=
      (dense_iff_inter_open.mp heU_dom.denseRange) _ hO_AS_open hO_AS_ne
    refine ⟨z, hzO, ξ, ?_⟩
    apply i₁.isOpenEmbedding.injective
    calc i₁.base (e₁.base ξ) = (e₁ ≫ i₁).base ξ := rfl
      _ = eU.base ξ := by rw [he₁_fac]
      _ = i₁.base z := hξ
  let : IsDominant e₁ := he₁_dom
  have : IsIso ((Spec (.of KU)).germToFunctionField ⊤) := by
    have : IsFractionRing Γ(Spec (.of KU), ⊤) (Spec (.of KU)).functionField :=
      functionField_isFractionRing_of_isAffineOpen (Spec (.of KU)) ⊤ (isAffineOpen_top _)
    have hbij : Function.Bijective ((Spec (.of KU)).germToFunctionField ⊤) := by
      constructor
      · exact IsFractionRing.injective Γ(Spec (.of KU), ⊤) (Spec (.of KU)).functionField
      · intro x
        obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ :=
          IsLocalization.surj (nonZeroDivisors Γ(Spec (.of KU), ⊤)) x
        have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
        have hb_img_ne : (Scheme.ΓSpecIso (.of KU)).hom b ≠ 0 :=
          (map_ne_zero_iff _ (Scheme.ΓSpecIso (.of KU)).commRingCatIsoToRingEquiv.injective).mpr hb_ne
        have hbu : IsUnit b := by
          have hu : IsUnit ((Scheme.ΓSpecIso (.of KU)).hom b) := isUnit_iff_ne_zero.mpr hb_img_ne
          have hmap := RingHom.isUnit_map (Scheme.ΓSpecIso (.of KU)).inv.hom hu
          have hinv : (Scheme.ΓSpecIso (.of KU)).inv.hom
              ((Scheme.ΓSpecIso (.of KU)).hom b) = b :=
            ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of KU)).hom_inv_id b
          rwa [hinv] at hmap
        refine ⟨a * ↑hbu.unit⁻¹, ?_⟩
        have hb_ff_ne : (Spec (.of KU)).germToFunctionField ⊤ b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Γ(Spec (.of KU), ⊤)
            (Spec (.of KU)).functionField)).mpr hb_ne
        apply mul_right_cancel₀ hb_ff_ne
        calc (Spec (.of KU)).germToFunctionField ⊤ (a * ↑hbu.unit⁻¹) *
              (Spec (.of KU)).germToFunctionField ⊤ b
            = (Spec (.of KU)).germToFunctionField ⊤ (a * (↑hbu.unit⁻¹ * b)) := by
                rw [← map_mul, mul_assoc]
          _ = (Spec (.of KU)).germToFunctionField ⊤ a := by
                rw [show (↑hbu.unit⁻¹ * b : Γ(Spec (.of KU), ⊤)) = 1 from by
                  change (↑hbu.unit⁻¹ * ↑hbu.unit : Γ(Spec (.of KU), ⊤)) = 1
                  exact Units.inv_mul hbu.unit, mul_one]
          _ = x * (Spec (.of KU)).germToFunctionField ⊤ b := hx.symm
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  let α₁ : U₁.functionField ⟶ CommRingCat.of KU :=
    Scheme.Hom.functionFieldMap e₁ ≫
      inv ((Spec (.of KU)).germToFunctionField ⊤) ≫
      (Scheme.ΓSpecIso (.of KU)).hom
  have hα₁_germ : ∀ (X₀ : Scheme.{u}) [IsIntegral X₀] (f₀ : U₁ ⟶ X₀) [IsDominant f₀]
      (s : Γ(X₀, ⊤)),
      α₁ (Scheme.Hom.functionFieldMap f₀ (X₀.germToFunctionField ⊤ s)) =
        (Scheme.ΓSpecIso (.of KU)).hom ((e₁ ≫ f₀).appTop s) := by
    intro X₀ _ f₀ _ s
    have h1 : X₀.germToFunctionField ⊤ ≫ Scheme.Hom.functionFieldMap f₀ ≫ α₁ =
        (e₁ ≫ f₀).appTop ≫ (Scheme.ΓSpecIso (.of KU)).hom := by
      dsimp only [α₁]
      rw [Scheme.Hom.germToFunctionField_functionFieldMap_assoc]
      rw [Scheme.Hom.germToFunctionField_functionFieldMap_assoc]
      rw [Scheme.Hom.comp_appTop, Category.assoc]
      congr 2
      exact IsIso.hom_inv_id_assoc ((Spec (.of KU)).germToFunctionField ⊤)
        (Scheme.ΓSpecIso (.of KU)).hom
    exact ConcreteCategory.congr_hom h1 s
  have hρ_factor : ∀ r : Γ(AW.2.2.1, ⊤),
      ρ (ψ (AW.2.2.1.germToFunctionField ⊤ r)) =
        (Scheme.ΓSpecIso (.of KU)).hom ((e₁ ≫ j₁).appTop r) := by
    intro r
    have hα₁_comp : ∀ s : AS.2.2.1.functionField,
        α₁ (Scheme.Hom.functionFieldMap i₁ s) = ρ s := by
      have : IsFractionRing Γ(AS.2.2.1, ⊤) AS.2.2.1.functionField :=
        functionField_isFractionRing_of_isAffineOpen AS.2.2.1 ⊤ (isAffineOpen_top _)
      have hEq : (α₁.hom.comp (Scheme.Hom.functionFieldMap i₁).hom) = ρ := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(AS.2.2.1, ⊤))
        ext s
        change α₁ (Scheme.Hom.functionFieldMap i₁ (AS.2.2.1.germToFunctionField ⊤ s)) =
          ρ (AS.2.2.1.germToFunctionField ⊤ s)
        rw [hα₁_germ AS.2.2.1 i₁ s, he₁_fac, hρ_app s]
      exact fun s => congrArg (fun f => f s) hEq
    have hstep := hα₁_comp (ψ (AW.2.2.1.germToFunctionField ⊤ r))
    rw [← hstep, hψ_ff (AW.2.2.1.germToFunctionField ⊤ r), hα₁_germ AW.2.2.1 j₁ r]
  -- Step 2: Factor `eT : Spec KT ⟶ AN` through `AN.fromSpecStalk (genericPoint AN)`
  have heT_factor :
      eT = Spec.map (CommRingCat.ofHom ρT) ≫ AN.2.2.1.fromSpecStalk (genericPoint AN.2.2.1) := by
    rw [← cancel_mono AN.2.2.1.toSpecΓ, Scheme.toSpecΓ_naturality eT, Scheme.toSpecΓ_naturality]
    congr 2
    rw [← cancel_mono (Scheme.ΓSpecIso (.of KT)).hom]
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.fromSpecStalk_appTop, Category.assoc,
      Category.assoc]
    have htop_id : (Spec AN.2.2.1.functionField).presheaf.map (homOfLE le_top).op = 𝟙 _ :=
      (Spec AN.2.2.1.functionField).presheaf.map_id _
    rw [htop_id, Category.id_comp]
    have hspec : (Scheme.ΓSpecIso AN.2.2.1.functionField).inv ≫
        (Spec.map (CommRingCat.ofHom ρT)).appTop ≫ (Scheme.ΓSpecIso (.of KT)).hom =
        CommRingCat.ofHom ρT :=
      hSpec_appTop (R := AN.2.2.1.functionField) (R' := .of KT) (CommRingCat.ofHom ρT)
    change eT.appTop ≫ (Scheme.ΓSpecIso (.of KT)).hom =
      AN.2.2.1.germToFunctionField ⊤ ≫
        ((Scheme.ΓSpecIso AN.2.2.1.functionField).inv ≫
          (Spec.map (CommRingCat.ofHom ρT)).appTop ≫ (Scheme.ΓSpecIso (.of KT)).hom)
    rw [hspec]
    ext r
    exact (hρT_app r).symm
  have hiN_factor :
      TN.fromSpecStalk (genericPoint TN) ≫ iN =
        Spec.map (Scheme.Hom.functionFieldMap iN) ≫ AN.2.2.1.fromSpecStalk (genericPoint AN.2.2.1) :=
    ((iN.eq_functionFieldMap_iff (Scheme.Hom.functionFieldMap iN)).mp rfl).symm
  -- Step 3: Build an algebraically closed field `Ω : Type u` over `AN.2.2.1.functionField`
  -- extending both `KV` (via `G ∘ ρT`) and `TN.functionField` (via `iN.functionFieldMap`).
  obtain ⟨Ω, _, _, φ₀, φN, hφ⟩ :
      ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω)
        (φ₀ : CommRingCat.of KV ⟶ CommRingCat.of Ω)
        (φN : TN.functionField ⟶ CommRingCat.of Ω),
        CommRingCat.ofHom (G.comp ρT) ≫ φ₀ = (Scheme.Hom.functionFieldMap iN) ≫ φN := by
    let _ : Algebra AN.2.2.1.functionField KV := (G.comp ρT).toAlgebra
    let _ : Algebra AN.2.2.1.functionField TN.functionField :=
      (Scheme.Hom.functionFieldMap iN).hom.toAlgebra
    let R := TensorProduct AN.2.2.1.functionField KV TN.functionField
    have : Nontrivial R :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
        AN.2.2.1.functionField KV TN.functionField
        (RingHom.injective (G.comp ρT))
        (RingHom.injective (Scheme.Hom.functionFieldMap iN).hom)
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    let Ω := AlgebraicClosure (R ⧸ m)
    let qΩ : R →+* Ω := (algebraMap (R ⧸ m) Ω).comp (Ideal.Quotient.mk m)
    let incL : KV →+* R :=
      (Algebra.TensorProduct.includeLeft (R := AN.2.2.1.functionField)
        (S := AN.2.2.1.functionField) (A := KV) (B := TN.functionField)).toRingHom
    let incR : TN.functionField →+* R :=
      (Algebra.TensorProduct.includeRight (R := AN.2.2.1.functionField)
        (A := KV) (B := TN.functionField)).toRingHom
    refine ⟨Ω, inferInstance, inferInstance,
      CommRingCat.ofHom (qΩ.comp incL), CommRingCat.ofHom (qΩ.comp incR), ?_⟩
    ext x
    change qΩ ((G (ρT x)) ⊗ₜ[AN.2.2.1.functionField] (1 : TN.functionField)) =
      qΩ ((1 : KV) ⊗ₜ[AN.2.2.1.functionField] (Scheme.Hom.functionFieldMap iN x))
    have h1 : x • (1 : KV) = G (ρT x) := by rw [Algebra.smul_def, mul_one]; rfl
    have h2 : x • (1 : TN.functionField) = Scheme.Hom.functionFieldMap iN x := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [← h1, ← h2, TensorProduct.smul_tmul]
  -- Step 4: Geometric point chase over `L := Spec (.of Ω)`.
  let L : Scheme.{u} := Spec (.of Ω)
  let s₀ : L ⟶ Spec (.of KV) := Spec.map φ₀
  let sU : L ⟶ Spec (.of KU) := s₀ ≫ Spec.map (CommRingCat.ofHom F)
  let sT : L ⟶ Spec (.of KT) := s₀ ≫ Spec.map (CommRingCat.ofHom G)
  let sN : L ⟶ Spec TN.functionField := Spec.map φN
  have hAW_eq : sU ≫ e₁ ≫ j₁ = sN ≫ TN.fromSpecStalk (genericPoint TN) ≫ gN := by
    have : Mono AW.2.2.2.1 := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ AW.2.2.2.2.2.2.2.2.2.1
      intro _ _ f _
      exact inferInstance
    apply yoneda.map_injective
    apply (cancel_mono AW.2.2.2.1).mp
    let αV : L ⟶ V := s₀ ≫ ηV
    let αU : L ⟶ U := αV ≫ aU
    let αT : L ⟶ T := αV ≫ aT
    let αTN : L ⟶ TN := sN ≫ TN.fromSpecStalk (genericPoint TN)
    have hsU_η : sU ≫ ηU = αU := by
      dsimp only [sU, αU, αV]
      rw [Category.assoc, hηU_compat, ← Category.assoc]
    have hsT_η : sT ≫ ηT = αT := by
      dsimp only [sT, αT, αV]
      rw [Category.assoc, hηT_compat, ← Category.assoc]
    have hsT_eT : sT ≫ eT = αTN ≫ iN := by
      rw [heT_factor, ← Category.assoc]
      dsimp only [sT, αTN, s₀]
      rw [← Spec.map_comp, ← Spec.map_comp, Category.assoc, hiN_factor]
      dsimp only [sN]
      rw [← Category.assoc (Spec.map φN), ← Spec.map_comp]
      have hcomp_φ : (CommRingCat.ofHom ρT ≫ CommRingCat.ofHom G) ≫ φ₀ =
          Scheme.Hom.functionFieldMap iN ≫ φN := by
        simpa [Category.assoc] using hφ
      exact congrArg (· ≫ AN.2.2.1.fromSpecStalk (genericPoint AN.2.2.1))
        (congrArg Spec.map hcomp_φ)
    -- Helpers for L-valued points in scheme stacks
    let mk {X₀ : Scheme.{u}} (m : L ⟶ X₀) : (schemeStack X₀).toSchPseudofunctor.obj ⟨op L⟩ :=
      show ULift.{u + 1} (Discrete (L ⟶ X₀)) from ⟨⟨m⟩⟩
    let inclSW := (ClosedSubstack.inclusionOver S SW.W).left
    let inclW := (ClosedSubstack.inclusionOver Y W.W).left
    let inclN := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
    -- Show the two L-points of `AW.1` agree by comparing through `W(L)`
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    -- Objects in the fibers over `L`
    let swObj := (qW.app ⟨op L⟩).toFunctor.obj (mk αU)
    let w₁ := (g.left.app ⟨op L⟩).toFunctor.obj ((inclSW.app ⟨op L⟩).toFunctor.obj swObj)
    let nObj := (pW.app ⟨op L⟩).toFunctor.obj (mk αT)
    let w₂ := (N.nu.left.app ⟨op L⟩).toFunctor.obj ((inclN.app ⟨op L⟩).toFunctor.obj nObj)
    let nObj' := (tS.app ⟨op L⟩).toFunctor.obj (mk αTN)
    let w₃ := (N.nu.left.app ⟨op L⟩).toFunctor.obj ((inclN.app ⟨op L⟩).toFunctor.obj nObj')
    let w₄ := (N.birationalOpenMap.left.app ⟨op L⟩).toFunctor.obj
      ((tOpen.app ⟨op L⟩).toFunctor.obj (mk αTN))
    -- (a) `inclW(w₁) ≅ inclW(w₂)` in `Y.X(L)`
    let e_a1 : (inclW.app ⟨op L⟩).toFunctor.obj w₁ ≅
        (inclW.app ⟨op L⟩).toFunctor.obj ((g.left.app ⟨op L⟩).toFunctor.obj
          ((q.app ⟨op L⟩).toFunctor.obj (mk αU))) :=
      @asIso _ _ _ _ ((inclW.app ⟨op L⟩).toFunctor.map
        ((g.left.app ⟨op L⟩).toFunctor.map ((m_qW_q.app ⟨op L⟩).toNatTrans.app (mk αU))))
        (IsGroupoid.all_isIso _)
    let e_a2 : (inclW.app ⟨op L⟩).toFunctor.obj ((g.left.app ⟨op L⟩).toFunctor.obj
          ((q.app ⟨op L⟩).toFunctor.obj (mk αU))) ≅
        (π.left.app ⟨op L⟩).toFunctor.obj ((q.app ⟨op L⟩).toFunctor.obj (mk αU)) :=
      @asIso _ _ _ _ ((m_g_π.app ⟨op L⟩).toNatTrans.app ((q.app ⟨op L⟩).toFunctor.obj (mk αU)))
        (IsGroupoid.all_isIso _)
    let e_a3 : (π.left.app ⟨op L⟩).toFunctor.obj ((q.app ⟨op L⟩).toFunctor.obj (mk αU)) ≅
        (inclW.app ⟨op L⟩).toFunctor.obj ((g'.left.app ⟨op L⟩).toFunctor.obj
          ((q.app ⟨op L⟩).toFunctor.obj (mk αU))) :=
      (@asIso _ _ _ _ ((m_g'_π.app ⟨op L⟩).toNatTrans.app ((q.app ⟨op L⟩).toFunctor.obj (mk αU)))
        (IsGroupoid.all_isIso _)).symm
    let e_a4 : (inclW.app ⟨op L⟩).toFunctor.obj ((g'.left.app ⟨op L⟩).toFunctor.obj
          ((q.app ⟨op L⟩).toFunctor.obj (mk αU))) ≅
        (inclW.app ⟨op L⟩).toFunctor.obj ((N.nu.left.app ⟨op L⟩).toFunctor.obj
          ((q'.app ⟨op L⟩).toFunctor.obj (mk αU))) :=
      @asIso _ _ _ _ ((iso_hover.hom.as.app ⟨op L⟩).toNatTrans.app (mk αU))
        (IsGroupoid.all_isIso _)
    let e_a5 : (inclW.app ⟨op L⟩).toFunctor.obj ((N.nu.left.app ⟨op L⟩).toFunctor.obj
          ((q'.app ⟨op L⟩).toFunctor.obj (mk αU))) ≅
        (inclW.app ⟨op L⟩).toFunctor.obj ((N.nu.left.app ⟨op L⟩).toFunctor.obj
          ((p.app ⟨op L⟩).toFunctor.obj (mk αT))) :=
      (@asIso _ _ _ _ ((inclW.app ⟨op L⟩).toFunctor.map
        ((N.nu.left.app ⟨op L⟩).toFunctor.map ((m_mod.app ⟨op L⟩).toNatTrans.app (mk αV))))
        (IsGroupoid.all_isIso _)).symm
    let e_a6 : (inclW.app ⟨op L⟩).toFunctor.obj ((N.nu.left.app ⟨op L⟩).toFunctor.obj
          ((p.app ⟨op L⟩).toFunctor.obj (mk αT))) ≅
        (inclW.app ⟨op L⟩).toFunctor.obj w₂ :=
      (@asIso _ _ _ _ ((inclW.app ⟨op L⟩).toFunctor.map
        ((N.nu.left.app ⟨op L⟩).toFunctor.map ((m_pW_p.app ⟨op L⟩).toNatTrans.app (mk αT))))
        (IsGroupoid.all_isIso _)).symm
    let isoY : (inclW.app ⟨op L⟩).toFunctor.obj w₁ ≅ (inclW.app ⟨op L⟩).toFunctor.obj w₂ :=
      e_a1 ≪≫ e_a2 ≪≫ e_a3 ≪≫ e_a4 ≪≫ e_a5 ≪≫ e_a6
    -- Lift `isoY` along the full sub-pseudofunctor inclusion `inclW` to `w₁ ≅ w₂` in `W(L)`.
    let iso12 : w₁ ≅ w₂ :=
      { hom := ⟨isoY.hom⟩
        inv := ⟨isoY.inv⟩
        hom_inv_id := congrArg (fun f => (⟨f⟩ : w₁ ⟶ w₁)) isoY.hom_inv_id
        inv_hom_id := congrArg (fun f => (⟨f⟩ : w₂ ⟶ w₂)) isoY.inv_hom_id }
    -- (b) `w₂ ≅ w₃` via the coarse space `AN.1` over the algebraically closed field `Ω`.
    have hAN_eq :
        pt AN.1.left.obj ((AN.2.1.left.app ⟨op L⟩).toFunctor.obj nObj) =
          pt AN.1.left.obj ((AN.2.1.left.app ⟨op L⟩).toFunctor.obj nObj') := by
      have h1 : pt AN.1.left.obj ((AN.2.1.left.app ⟨op L⟩).toFunctor.obj nObj) =
          AN.2.2.2.1.app (op L) (sT ≫ eT) := by
        have h := hom_eq AN.1.left.obj ((m_pW_M.app ⟨op L⟩).toNatTrans.app (mk sT))
        have hobj : (pW.app ⟨op L⟩).toFunctor.obj (mk (sT ≫ ηT)) = nObj := by
          rw [hsT_η]
        exact (congrArg (fun z => pt AN.1.left.obj ((AN.2.1.left.app ⟨op L⟩).toFunctor.obj z))
          hobj.symm).trans h
      have h2 : pt AN.1.left.obj ((AN.2.1.left.app ⟨op L⟩).toFunctor.obj nObj') =
          AN.2.2.2.1.app (op L) (αTN ≫ iN) :=
        hom_eq AN.1.left.obj ((m_tS_M.app ⟨op L⟩).toNatTrans.app (mk αTN))
      rw [h1, h2, hsT_eT]
    obtain ⟨isoN⟩ := AN.2.2.2.2.2.2.2.1.2.nonempty_iso_obj Ω hAN_eq
    let iso23 : w₂ ≅ w₃ :=
      (N.nu.left.app ⟨op L⟩).toFunctor.mapIso ((inclN.app ⟨op L⟩).toFunctor.mapIso isoN)
    -- (c) `w₃ ≅ w₄` via the 2-fiber product `N.source ×_W N.birationalOpen`.
    let e_c1 : w₃ ≅ (N.nu.left.app ⟨op L⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} N.nu.left N.birationalOpenMap.left).app
          ⟨op L⟩).toFunctor.obj ((tProd.app ⟨op L⟩).toFunctor.obj (mk (αTN ≫ aN)))) :=
      @asIso _ _ _ _ ((N.nu.left.app ⟨op L⟩).toFunctor.map
        ((m_tS.app ⟨op L⟩).toNatTrans.app (mk αTN))) (IsGroupoid.all_isIso _)
    let e_c2 : (N.nu.left.app ⟨op L⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} N.nu.left N.birationalOpenMap.left).app
          ⟨op L⟩).toFunctor.obj ((tProd.app ⟨op L⟩).toFunctor.obj (mk (αTN ≫ aN)))) ≅
        (N.birationalOpenMap.left.app ⟨op L⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left N.birationalOpenMap.left).app
          ⟨op L⟩).toFunctor.obj ((tProd.app ⟨op L⟩).toFunctor.obj (mk (αTN ≫ aN)))) :=
      @asIso _ _ _ _
        (((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} N.nu.left N.birationalOpenMap.left).hom.as.app
          ⟨op L⟩).toNatTrans.app ((tProd.app ⟨op L⟩).toFunctor.obj (mk (αTN ≫ aN))))
        (IsGroupoid.all_isIso _)
    let e_c3 : (N.birationalOpenMap.left.app ⟨op L⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left N.birationalOpenMap.left).app
          ⟨op L⟩).toFunctor.obj ((tProd.app ⟨op L⟩).toFunctor.obj (mk (αTN ≫ aN)))) ≅ w₄ :=
      @asIso _ _ _ _ ((N.birationalOpenMap.left.app ⟨op L⟩).toFunctor.map
        ((m_tOpen.app ⟨op L⟩).toNatTrans.app (mk αTN))) (IsGroupoid.all_isIso _)
    let iso34 : w₃ ≅ w₄ := e_c1 ≪≫ e_c2 ≪≫ e_c3
    -- Push `w₁ ≅ w₄` forward along `AW.2.1.left : W ⟶ ofAlgSpace AW.1`
    have hAW_mid :
        pt AW.1.left.obj ((AW.2.1.left.app ⟨op L⟩).toFunctor.obj w₁) =
          pt AW.1.left.obj ((AW.2.1.left.app ⟨op L⟩).toFunctor.obj w₄) :=
      hom_eq AW.1.left.obj ((AW.2.1.left.app ⟨op L⟩).toFunctor.map (iso12 ≪≫ iso23 ≪≫ iso34).hom)
    -- Compute LHS in `AW.1(L)`
    have hLHS :
        pt AW.1.left.obj ((AW.2.1.left.app ⟨op L⟩).toFunctor.obj w₁) =
          AW.2.2.2.1.app (op L) (sU ≫ e₁ ≫ j₁) := by
      have h1 := (hom_eq AW.1.left.obj ((m_c.app ⟨op L⟩).toNatTrans.app swObj)).symm
      have h2 := congrArg (c.left.hom.app (op L))
        (hom_eq AS.1.left.obj ((m_qW_M.app ⟨op L⟩).toNatTrans.app (mk sU)))
      have hobj : (qW.app ⟨op L⟩).toFunctor.obj (mk (sU ≫ ηU)) = swObj := by
        rw [hsU_η]
      have h2' : c.left.hom.app (op L) (pt AS.1.left.obj ((AS.2.1.left.app ⟨op L⟩).toFunctor.obj swObj)) =
          c.left.hom.app (op L) (AS.2.2.2.1.app (op L) (sU ≫ eU)) := by
        have := congrArg (fun z => c.left.hom.app (op L)
          (pt AS.1.left.obj ((AS.2.1.left.app ⟨op L⟩).toFunctor.obj z))) hobj.symm
        exact this.trans h2
      have h3 : c.left.hom.app (op L) (AS.2.2.2.1.app (op L) (sU ≫ eU)) =
          AW.2.2.2.1.app (op L) (sU ≫ e₁ ≫ j₁) := by
        have hc_pt := congr_fun (congrArg (fun m => (m.app (op L) : _ → _)) hc_comm) (sU ≫ e₁)
        rw [← he₁_fac]
        exact hc_pt
      exact h1.trans (h2'.trans h3)
    -- Compute RHS in `AW.1(L)`
    have hRHS :
        pt AW.1.left.obj ((AW.2.1.left.app ⟨op L⟩).toFunctor.obj w₄) =
          AW.2.2.2.1.app (op L) (αTN ≫ gN) :=
      hom_eq AW.1.left.obj ((m_tOpen_M.app ⟨op L⟩).toNatTrans.app (mk αTN))
    exact hLHS.symm.trans (hAW_mid.trans hRHS)
  -- Step 5: Reduce to global sections of `AW` and read off `hAW_eq`.
  have hEq_gen : ∀ r : Γ(AW.2.2.1, ⊤),
      F (ρ (ψ (AW.2.2.1.germToFunctionField ⊤ r))) =
        G (ρT (N.fieldIso (AW.2.2.1.germToFunctionField ⊤ r))) := by
    intro r
    have htop := congrArg (fun m : L ⟶ AW.2.2.1 =>
      (Scheme.ΓSpecIso (.of Ω)).hom (m.appTop r)) hAW_eq
    have hlhs : (Scheme.ΓSpecIso (.of Ω)).hom ((sU ≫ e₁ ≫ j₁).appTop r) =
        φ₀.hom (F (ρ (ψ (AW.2.2.1.germToFunctionField ⊤ r)))) := by
      rw [hρ_factor r]
      have h1 : (sU ≫ e₁ ≫ j₁).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
          (e₁ ≫ j₁).appTop ≫ (Scheme.ΓSpecIso (.of KU)).hom ≫ CommRingCat.ofHom F ≫ φ₀ := by
        rw [Scheme.Hom.comp_appTop, Category.assoc]
        congr 1
        dsimp only [sU, s₀]
        rw [← Spec.map_comp]
        exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom F ≫ φ₀)
      exact ConcreteCategory.congr_hom h1 r
    have hrhs : (Scheme.ΓSpecIso (.of Ω)).hom
        ((sN ≫ TN.fromSpecStalk (genericPoint TN) ≫ gN).appTop r) =
        φN.hom (Scheme.Hom.functionFieldMap gN (AW.2.2.1.germToFunctionField ⊤ r)) := by
      have h1 : (sN ≫ TN.fromSpecStalk (genericPoint TN) ≫ gN).appTop ≫
          (Scheme.ΓSpecIso (.of Ω)).hom =
          AW.2.2.1.germToFunctionField ⊤ ≫ Scheme.Hom.functionFieldMap gN ≫ φN := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
        rw [Scheme.fromSpecStalk_appTop]
        simp only [Category.assoc]
        have htop_id : (Spec TN.functionField).presheaf.map (homOfLE le_top).op = 𝟙 _ :=
          (Spec TN.functionField).presheaf.map_id _
        rw [htop_id, Category.id_comp]
        rw [Scheme.Hom.germToFunctionField_functionFieldMap_assoc]
        rw [hSpec_appTop (R := TN.functionField) (R' := .of Ω) φN]
        rfl
      exact ConcreteCategory.congr_hom h1 r
    rw [hlhs, hrhs, ← hN_ff (AW.2.2.1.germToFunctionField ⊤ r)] at htop
    have hφ_eval : φN.hom (Scheme.Hom.functionFieldMap iN
        (N.fieldIso (AW.2.2.1.germToFunctionField ⊤ r))) =
        φ₀.hom (G (ρT (N.fieldIso (AW.2.2.1.germToFunctionField ⊤ r)))) :=
      (ConcreteCategory.congr_hom hφ (N.fieldIso (AW.2.2.1.germToFunctionField ⊤ r))).symm
    exact RingHom.injective φ₀.hom (htop.trans hφ_eval)
  have : IsFractionRing Γ(AW.2.2.1, ⊤) AW.2.2.1.functionField :=
    functionField_isFractionRing_of_isAffineOpen AW.2.2.1 ⊤ (isAffineOpen_top _)
  let lhsR : AW.2.2.1.functionField →+* KV := F.comp (ρ.comp ψ)
  let rhsR : AW.2.2.1.functionField →+* KV := G.comp (ρT.comp N.fieldIso.toRingHom)
  have hRingEq : lhsR = rhsR :=
    IsLocalization.ringHom_ext (nonZeroDivisors Γ(AW.2.2.1, ⊤)) (RingHom.ext hEq_gen)
  exact fun x => congrArg (fun f => f x) hRingEq

end HodgeAtoms.Stack
