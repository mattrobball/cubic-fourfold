module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open Bicategory
open scoped Bicategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
set_option quotPrecheck false in
/-- Points over `T` of the fibre product of two charts: the categorical pullback of the
chart functors on the discrete categories of points. -/
local notation "CFP(" A ", " B ", " T ")" => CategoricalPullback
  (CategoryTheory.ULift.upFunctor ⋙ ((A).v.app ⟨T⟩).toFunctor)
  (CategoryTheory.ULift.upFunctor ⋙ ((B).v.app ⟨T⟩).toFunctor)
set_option quotPrecheck false in
local notation "CFB(" A ", " B ", " T ")" => CategoricalPullback
  ((A).v.app ⟨T⟩).toFunctor ((B).v.app ⟨T⟩).toFunctor

variable {X Y Z : StackInGroupoids.{u}}

/-- Equal composite pairs admit a simultaneous presentation on one intermediate chart. -/
theorem etaleCompositeSectionPair_commonChart
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (W : Site(Z)) (U₁ U₂ : Site(Y))
    (s₁ : (sectionPairPresheaf f V hX hY).obj (op U₁))
    (s₂ : (sectionPairPresheaf f V hX hY).obj (op U₂))
    (t₁ : (sectionPairPresheaf g U₁ hY hZ).obj (op W))
    (t₂ : (sectionPairPresheaf g U₂ hY hZ).obj (op W))
    (h : etaleCompositeSectionPair f g hX hY hZ V U₁ W s₁ t₁ =
      etaleCompositeSectionPair f g hX hY hZ V U₂ W s₂ t₂) :
      ∃ (U : Site(Y)) (e₁ : U ⟶ U₁) (e₂ : U ⟶ U₂)
        (t : (sectionPairPresheaf g U hY hZ).obj (op W)),
        (sectionPairPresheaf f V hX hY).map e₁.op s₁ =
          (sectionPairPresheaf f V hX hY).map e₂.op s₂ ∧
        ((sectionPairFunctor g hY hZ).map e₁).hom.app (op W) t =
          t₁ ∧
        ((sectionPairFunctor g hY hZ).map e₂).hom.app (op W) t =
          t₂ := by
  let _ : ∀ (C : Type u) [Category.{u} C], Category.{u} (ULift.{u + 1} C) :=
    fun C _ => CategoryTheory.uliftCategory C
  -- Helper: pointwise isomorphism extracted directly from a section pair's modification
  let isoAt : ∀ {S' S : StackInGroupoids.{u}} {m : StackInGroupoids.Hom S' S}
      {hS : IsDeligneMumford S} {hS' : IsDeligneMumford S'}
      {A : Site(S')} {B : Site(S)}
      (r : (sectionPairPresheaf m B hS hS').obj (op A))
      (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (r.1.hom.app T x))) ≅
        (m.app ⟨T⟩).toFunctor.obj ((A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) :=
    fun r T x =>
      (Cat.Hom.toNatIso
        { hom := r.2.hom.as.app ⟨T⟩
          inv := r.2.inv.as.app ⟨T⟩
          hom_inv_id := congrArg (fun k => k.as.app ⟨T⟩) r.2.hom_inv_id
          inv_hom_id := congrArg (fun k => k.as.app ⟨T⟩) r.2.inv_hom_id }).app
        (ULift.up (Discrete.mk x))
  -- Helper: naturality of a vcomp of strong transformations at a point
  have vcompNat :
      ∀ {F G H : Pseudofunctor (LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
        (η : F.StrongTrans G) (θ : G.StrongTrans H)
        {a₀ b₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ}
        (w : a₀ ⟶ b₀) (x : F.obj a₀),
      ((Pseudofunctor.StrongTrans.vcomp η θ).naturality w).hom.toNatTrans.app x =
        (θ.app b₀).toFunctor.map ((η.naturality w).hom.toNatTrans.app x) ≫
          (θ.naturality w).hom.toNatTrans.app ((η.app a₀).toFunctor.obj x) := by
    intro F G H η θ a₀ b₀ w x
    simp only [Pseudofunctor.StrongTrans.vcomp,
      Pseudofunctor.StrongTrans.mkOfOplax_naturality,
      Oplax.StrongTrans.vcomp_naturality_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.associator_inv_app, Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Category.id_comp, Category.comp_id,
      eqToHom_refl, Category.id_comp]
    rfl
  -- Helper: two section pairs on a chart A give a presheaf map into the chart fibre product
  have mkFibreHom :
      ∀ {S' S : StackInGroupoids.{u}} (m : StackInGroupoids.Hom S' S)
        (hS : IsDeligneMumford S) (hS' : IsDeligneMumford S')
        (A : Site(S')) (B₁ B₂ : Site(S))
        (r₁ : (sectionPairPresheaf m B₁ hS hS').obj (op A))
        (r₂ : (sectionPairPresheaf m B₂ hS hS').obj (op A)),
        { φ : A.V.obj ⟶ chartFibrePresheaf B₁ B₂ //
          ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
            φ.app T x =
              ⟨⟨r₁.1.hom.app T x⟩, ⟨r₂.1.hom.app T x⟩,
                isoAt r₁ T x ≪≫ (isoAt r₂ T x).symm⟩ } := by
    intro S' S m hS hS' A B₁ B₂ r₁ r₂
    have aux : ∀ {C : Type (u + 1)} [Category.{u} C] {Z' WZ B₁' C₁ WB₁ B₂' C₂ WB₂ : C}
        (a₁ : B₁' ≅ Z') (a₂ : B₂' ≅ Z') (N : Z' ⟶ WZ) (α₁ : WB₁ ≅ WZ) (α₂ : WB₂ ≅ WZ)
        (M₁ : B₁' ⟶ C₁) (n₁ : C₁ ⟶ WB₁) (M₂ : B₂' ⟶ C₂) (n₂ : C₂ ≅ WB₂)
        (_ : a₁.hom ≫ N = (M₁ ≫ n₁) ≫ α₁.hom) (_ : a₂.hom ≫ N = (M₂ ≫ n₂.hom) ≫ α₂.hom),
        M₁ ≫ n₁ ≫ (α₁.hom ≫ α₂.inv) ≫ n₂.inv = (a₁.hom ≫ a₂.inv) ≫ M₂ := by
      intro C _ Z' WZ B₁' C₁ WB₁ B₂' C₂ WB₂ a₁ a₂ N α₁ α₂ M₁ n₁ M₂ n₂ h₁ h₂
      have h₁' : M₁ ≫ n₁ ≫ α₁.hom = a₁.hom ≫ N := by
        simpa [Category.assoc] using h₁.symm
      have h₂' : N ≫ α₂.inv ≫ n₂.inv = a₂.inv ≫ M₂ := by
        have := congrArg (fun k => a₂.inv ≫ k ≫ α₂.inv ≫ n₂.inv) h₂
        simpa [Category.assoc] using this
      calc M₁ ≫ n₁ ≫ (α₁.hom ≫ α₂.inv) ≫ n₂.inv
          = (M₁ ≫ n₁ ≫ α₁.hom) ≫ (α₂.inv ≫ n₂.inv) := by simp [Category.assoc]
        _ = (a₁.hom ≫ N) ≫ (α₂.inv ≫ n₂.inv) := by rw [h₁']
        _ = a₁.hom ≫ (N ≫ α₂.inv ≫ n₂.inv) := by simp [Category.assoc]
        _ = a₁.hom ≫ a₂.inv ≫ M₂ := by rw [h₂']
        _ = (a₁.hom ≫ a₂.inv) ≫ M₂ := (Category.assoc _ _ _).symm
    refine ⟨{
      app := fun T => TypeCat.ofHom fun x =>
        (⟨⟨r₁.1.hom.app T x⟩, ⟨r₂.1.hom.app T x⟩, isoAt r₁ T x ≪≫ (isoAt r₂ T x).symm⟩ :
          CFP(B₁, B₂, T))
      naturality := fun T T' w => by
        ext x
        let c : CFP(B₁, B₂, T) :=
          ⟨⟨r₁.1.hom.app T x⟩, ⟨r₂.1.hom.app T x⟩, isoAt r₁ T x ≪≫ (isoAt r₂ T x).symm⟩
        have hiso := twoFibreProduct_map_obj_iso_hom.{u, u + 1} B₁.v B₂.v w
          (⟨ULift.up c.fst, ULift.up c.snd, c.iso⟩ : CFB(B₁, B₂, T))
        have hr₁ : (isoAt r₁ T' (A.V.obj.map w x)).hom ≫
            ((Pseudofunctor.StrongTrans.vcomp A.v m).naturality w.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x)) =
          ((Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom r₁.1.hom) B₁.v).naturality
              w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (S.toSchPseudofunctor.map w.toLoc).toFunctor.map (isoAt r₁ T x).hom :=
          congrArg (fun k => k.toNatTrans.app (ULift.up (Discrete.mk x)))
            (r₁.2.hom.as.naturality w.toLoc)
        have hr₂ : (isoAt r₂ T' (A.V.obj.map w x)).hom ≫
            ((Pseudofunctor.StrongTrans.vcomp A.v m).naturality w.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x)) =
          ((Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom r₂.1.hom) B₂.v).naturality
              w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (S.toSchPseudofunctor.map w.toLoc).toFunctor.map (isoAt r₂ T x).hom :=
          congrArg (fun k => k.toNatTrans.app (ULift.up (Discrete.mk x)))
            (r₂.2.hom.as.naturality w.toLoc)
        erw [vcompNat (HodgeAtoms.Stack.ofPresheafHom r₁.1.hom) B₁.v w.toLoc
          (ULift.up (Discrete.mk x))] at hr₁
        erw [vcompNat (HodgeAtoms.Stack.ofPresheafHom r₂.1.hom) B₂.v w.toLoc
          (ULift.up (Discrete.mk x))] at hr₂
        refine categoricalPullback_small_eq_of_hom
          (c := (⟨⟨r₁.1.hom.app T' (A.V.obj.map w x)⟩, ⟨r₂.1.hom.app T' (A.V.obj.map w x)⟩,
              isoAt r₁ T' (A.V.obj.map w x) ≪≫ (isoAt r₂ T' (A.V.obj.map w x)).symm⟩ :
              CFP(B₁, B₂, T')))
          (d := (fun q : CFB(B₁, B₂, T') =>
              (⟨q.fst.down, q.snd.down, q.iso⟩ : CFP(B₁, B₂, T')))
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} B₁.v B₂.v w).obj
              (⟨ULift.up c.fst, ULift.up c.snd, c.iso⟩ : CFB(B₁, B₂, T))))
          ⟨⟨by exact NatTrans.naturality_apply r₁.1.hom w x⟩,
            ⟨by exact NatTrans.naturality_apply r₂.1.hom w x⟩, ?_⟩
        refine Eq.trans (congrArg (_ ≫ ·) hiso) ?_
        have hmain := aux
          (isoAt r₁ T' (A.V.obj.map w x)) (isoAt r₂ T' (A.V.obj.map w x))
          (((Pseudofunctor.StrongTrans.vcomp A.v m).naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)))
          ((S.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso (isoAt r₁ T x))
          ((S.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso (isoAt r₂ T x))
          _ _ _ ((Cat.Hom.toNatIso (B₂.v.naturality w.toLoc)).app _)
          hr₁ hr₂
        refine Eq.trans ?_ hmain
        dsimp only [c]
        erw [Iso.trans_hom, Functor.map_comp (S.toSchPseudofunctor.map w.toLoc).toFunctor]
        simp only [Iso.symm_hom, Category.assoc]
        exact rfl
    }, fun _ _ => rfl⟩
  -- Step 1: P = U₁ ×_Y U₂ in Site(Y)
  have hP_alg : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂) :=
    chartFibrePresheaf_isAlgebraicSpace Y hY U₁ U₂
  have hP_et := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale U₁ U₂ hP_alg)) U₁.isEtale
  let P : Site(Y) := chartFibreObject hP_alg hP_et
  let p₁ : P ⟶ U₁ := chartFibreProj₁ hP_alg hP_et
  let p₂ : P ⟶ U₂ := chartFibreProj₂ hP_alg hP_et
  -- Step 2: Q = V ×_X V in Site(X) and diagonal Δ : V ⟶ Q
  have hQ_alg : IsAlgebraicSpace (chartFibrePresheaf V V) :=
    chartFibrePresheaf_isAlgebraicSpace X hX V V
  have hQ_et := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale V V hQ_alg)) V.isEtale
  let Q : Site(X) := chartFibreObject hQ_alg hQ_et
  let Δ : V ⟶ Q := chartFibreLift hQ_alg hQ_et (𝟙 V) (𝟙 V)
  have hΔ_et : IsEtaleSpaceHom Δ.φ := etaleSiteHom_isEtale X hX Δ
  -- Step 3: Restrict s₁, s₂ to P and form ψ : P.V ⟶ Q.V
  let σ₁ : (sectionPairPresheaf f V hX hY).obj (op P) :=
    (sectionPairPresheaf f V hX hY).map p₁.op s₁
  let σ₂ : (sectionPairPresheaf f V hX hY).obj (op P) :=
    (sectionPairPresheaf f V hX hY).map p₂.op s₂
  obtain ⟨ψ_hom, hψ_app⟩ := mkFibreHom f hX hY P V V σ₁ σ₂
  let ψ : P.V ⟶ Q.V := ObjectProperty.homMk ψ_hom
  have hψ_app' : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : P.V.obj.obj T),
      ψ.hom.app T x = ⟨⟨σ₁.1.hom.app T x⟩, ⟨σ₂.1.hom.app T x⟩,
        isoAt σ₁ T x ≪≫ (isoAt σ₂ T x).symm⟩ := hψ_app
  -- Step 4: Equalizer subchart U = P ×_Q V in Site(Y)
  have hE_alg : IsAlgebraicSpace (pullback ψ.hom Δ.φ.hom) :=
    isAlgebraicSpace_pullback ψ.hom Δ.φ.hom P.V.property V.V.property Q.V.property
  let EV : AlgSpace.{u} := ⟨pullback ψ.hom Δ.φ.hom, hE_alg⟩
  let ι_hom : EV ⟶ P.V := ObjectProperty.homMk (pullback.fst ψ.hom Δ.φ.hom)
  let j_hom : EV ⟶ V.V := ObjectProperty.homMk (pullback.snd ψ.hom Δ.φ.hom)
  have hpb : IsPullback ι_hom.hom j_hom.hom ψ.hom Δ.φ.hom :=
    IsPullback.of_hasPullback ψ.hom Δ.φ.hom
  have hι_et : IsEtaleSpaceHom ι_hom :=
    isEtaleSpaceHom_of_isPullback_fst ι_hom j_hom ψ Δ.φ hpb hΔ_et
  let U : Site(Y) :=
    { V := EV
      v := (HodgeAtoms.Stack.ofPresheafHom ι_hom.hom).vcomp P.v
      isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hι_et) P.isEtale }
  let ι : U ⟶ P := ⟨ι_hom, Iso.refl _⟩
  let e₁ : U ⟶ U₁ := ι ≫ p₁
  let e₂ : U ⟶ U₂ := ι ≫ p₂
  -- Helper: extensionality for section pairs via HEq of pointwise components
  have pair_ext :
      ∀ {S' S : StackInGroupoids.{u}} {m : StackInGroupoids.Hom S' S}
        {hS : IsDeligneMumford S} {hS' : IsDeligneMumford S'}
        {A : Site(S')} {B : Site(S)}
        (r₁ r₂ : (sectionPairPresheaf m B hS hS').obj (op A)),
        r₁.1 = r₂.1 →
        (∀ (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
          (x : (ofAlgSpace A.V).toSchPseudofunctor.obj T),
          (r₁.2.hom.as.app T).toNatTrans.app x ≍ (r₂.2.hom.as.app T).toNatTrans.app x) →
        r₁ = r₂ := by
    rintro S' S m hS hS' A B ⟨φ₁, η₁⟩ ⟨φ₂, η₂⟩ hφ hη
    dsimp only at hφ
    subst hφ
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (hη T x)
  -- Step 5: s₁ and s₂ agree after restriction to U
  have hs_eq : (sectionPairPresheaf f V hX hY).map e₁.op s₁ =
      (sectionPairPresheaf f V hX hY).map e₂.op s₂ := by
    have hcomp₁ : (sectionPairPresheaf f V hX hY).map e₁.op s₁ =
        (sectionPairPresheaf f V hX hY).map ι.op σ₁ := by
      change (sectionPairPresheaf f V hX hY).map (p₁.op ≫ ι.op) s₁ = _
      rw [Functor.map_comp]
      rfl
    have hcomp₂ : (sectionPairPresheaf f V hX hY).map e₂.op s₂ =
        (sectionPairPresheaf f V hX hY).map ι.op σ₂ := by
      change (sectionPairPresheaf f V hX hY).map (p₂.op ≫ ι.op) s₂ = _
      rw [Functor.map_comp]
      rfl
    rw [hcomp₁, hcomp₂]
    have hcond : ι_hom.hom ≫ ψ.hom = j_hom.hom ≫ Δ.φ.hom := pullback.condition
    have hpt : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (z : U.V.obj.obj T),
        ψ.hom.app T (ι_hom.hom.app T z) = Δ.φ.hom.app T (j_hom.hom.app T z) := fun T z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hcond T) z
    have hφ_eq : ι_hom ≫ σ₁.1 = ι_hom ≫ σ₂.1 := by
      apply ObjectProperty.hom_ext
      ext T z
      have h1 := congrArg (fun q : CFP(V, V, T) => q.fst.as) (hpt T z)
      have h2 := congrArg (fun q : CFP(V, V, T) => q.snd.as) (hpt T z)
      rw [hψ_app' T (ι_hom.hom.app T z)] at h1 h2
      exact h1.trans h2.symm
    refine pair_ext _ _ hφ_eq (fun T z => ?_)
    have hα_ι : (ι.α T.as z.down.as).inv = 𝟙 _ := by
      let _ := Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace U.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor)
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Iso.refl U.v) ⟨T.as⟩)).inv.app
        (ULift.up (Discrete.mk z.down.as)) = 𝟙 _
      rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      rfl
    have hmap_ι : ∀ (σ : (sectionPairPresheaf f V hX hY).obj (op P)),
        (((sectionPairPresheaf f V hX hY).map ι.op σ).2.hom.as.app T).toNatTrans.app z =
          (isoAt σ T.as (ι_hom.hom.app T.as z.down.as)).hom := by
      intro σ
      change (isoAt σ T.as (ι_hom.hom.app T.as z.down.as)).hom ≫
        (f.app T).toFunctor.map (ι.α T.as z.down.as).inv = _
      rw [hα_ι]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hmap_ι σ₁, hmap_ι σ₂]
    have hiso_eq : ∀ {C : Type (u + 1)} [Category.{u} C] {a₁ a₂ b c : C}
        (r₁ : a₁ ≅ c) (r₂ : a₂ ≅ c) (k : b ≅ b),
        k.hom = 𝟙 b →
        (⟨a₁, a₂, r₁ ≪≫ r₂.symm⟩ : Σ x y : C, x ≅ y) = ⟨b, b, k⟩ →
        r₁.hom ≍ r₂.hom := by
      rintro C _ a₁ a₂ b c r₁ r₂ k hk hsig
      cases hsig
      have : r₁.hom ≫ r₂.inv = 𝟙 _ := hk
      exact heq_of_eq (by
        rw [← Category.id_comp r₂.hom, ← this, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    have hsig :
        (⟨(V.v.app T).toFunctor.obj (ULift.up (Discrete.mk (σ₁.1.hom.app T.as (ι_hom.hom.app T.as z.down.as)))),
          (V.v.app T).toFunctor.obj (ULift.up (Discrete.mk (σ₂.1.hom.app T.as (ι_hom.hom.app T.as z.down.as)))),
          isoAt σ₁ T.as (ι_hom.hom.app T.as z.down.as) ≪≫
            (isoAt σ₂ T.as (ι_hom.hom.app T.as z.down.as)).symm⟩ :
          Σ x y : X.toSchPseudofunctor.obj T, x ≅ y) =
        ⟨(V.v.app T).toFunctor.obj (ULift.up (Discrete.mk (j_hom.hom.app T.as z.down.as))),
          (V.v.app T).toFunctor.obj (ULift.up (Discrete.mk (j_hom.hom.app T.as z.down.as))),
          (Δ.φ.hom.app T.as (j_hom.hom.app T.as z.down.as)).iso⟩ := by
      have hraw := congrArg
        (fun q : CFP(V, V, T.as) =>
          (⟨(V.v.app T).toFunctor.obj (ULift.up q.fst),
            (V.v.app T).toFunctor.obj (ULift.up q.snd),
            q.iso⟩ : Σ x y : X.toSchPseudofunctor.obj T, x ≅ y))
        (hpt T.as z.down.as)
      rw [hψ_app' T.as (ι_hom.hom.app T.as z.down.as)] at hraw
      exact hraw
    have hk_id : (Δ.φ.hom.app T.as (j_hom.hom.app T.as z.down.as)).iso.hom = 𝟙 _ :=
      Iso.inv_hom_id (EtaleSiteHom.α (𝟙 V) T.as (j_hom.hom.app T.as z.down.as))
    exact hiso_eq _ _ _ hk_id hsig
  -- Step 6: Lift (t₁, t₂) to t₀ over W
  have ht_exists : ∃ t₀ : (sectionPairPresheaf g U hY hZ).obj (op W),
      ((sectionPairFunctor g hY hZ).map e₁).hom.app (op W) t₀ = t₁ ∧
      ((sectionPairFunctor g hY hZ).map e₂).hom.app (op W) t₀ = t₂ := by
    obtain ⟨φ_P_hom, hφ_P_app⟩ := mkFibreHom g hY hZ W U₁ U₂ t₁ t₂
    let φ_P : W.V ⟶ P.V := ObjectProperty.homMk φ_P_hom
    let v_W : W.V ⟶ V.V := t₁.1 ≫ s₁.1
    have hφ_W : t₁.1 ≫ s₁.1 = t₂.1 ≫ s₂.1 := congrArg Sigma.fst h
    have hsq : φ_P_hom ≫ ψ.hom = v_W.hom ≫ Δ.φ.hom := by
      ext T x
      change ψ.hom.app T (φ_P_hom.app T x) = Δ.φ.hom.app T (v_W.hom.app T x)
      rw [hφ_P_app T x]
      let u : CFP(U₁, U₂, T) :=
        ⟨⟨t₁.1.hom.app T x⟩, ⟨t₂.1.hom.app T x⟩, isoAt t₁ T x ≪≫ (isoAt t₂ T x).symm⟩
      have hfst : σ₁.1.hom.app T u = v_W.hom.app T x := rfl
      have hsnd : σ₂.1.hom.app T u = v_W.hom.app T x :=
        congrArg (fun k : W.V ⟶ V.V => k.hom.app T x) hφ_W.symm
      have hp₁_α : (p₁.α T u).inv = 𝟙 _ := by
        erw [etaleSiteHom_α_ofComponents]
        rfl
      have hp₂_α : (p₂.α T u).inv = (isoAt t₂ T x).hom ≫ (isoAt t₁ T x).inv := by
        erw [etaleSiteHom_α_ofComponents]
        rfl
      have hσ₁_comp : (isoAt σ₁ T u).hom ≫ (f.app ⟨T⟩).toFunctor.map (isoAt t₁ T x).hom =
          ((etaleCompositeSectionPair f g hX hY hZ V U₁ W s₁ t₁).2.hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk x)) := by
        refine Eq.trans ?_ (etaleCompositeSectionPair_snd_app f g hX hY hZ V U₁ W s₁ t₁ ⟨T⟩
          (ULift.up (Discrete.mk x))).symm
        change ((s₁.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (t₁.1.hom.app T x))) ≫
            (f.app ⟨T⟩).toFunctor.map (p₁.α T u).inv) ≫
            (f.app ⟨T⟩).toFunctor.map (isoAt t₁ T x).hom = _
        rw [hp₁_α]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        rfl
      have hσ₂_comp : (isoAt σ₂ T u).hom ≫ (f.app ⟨T⟩).toFunctor.map (isoAt t₁ T x).hom =
          ((etaleCompositeSectionPair f g hX hY hZ V U₂ W s₂ t₂).2.hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk x)) := by
        refine Eq.trans ?_ (etaleCompositeSectionPair_snd_app f g hX hY hZ V U₂ W s₂ t₂ ⟨T⟩
          (ULift.up (Discrete.mk x))).symm
        change ((s₂.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (t₂.1.hom.app T x))) ≫
            (f.app ⟨T⟩).toFunctor.map (p₂.α T u).inv) ≫
            (f.app ⟨T⟩).toFunctor.map (isoAt t₁ T x).hom = _
        rw [hp₂_α]
        erw [Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl
      have hheq : (isoAt σ₁ T u).hom ≫ (f.app ⟨T⟩).toFunctor.map (isoAt t₁ T x).hom ≍
          (isoAt σ₂ T u).hom ≫ (f.app ⟨T⟩).toFunctor.map (isoAt t₁ T x).hom := by
        rw [hσ₁_comp, hσ₂_comp]
        exact congr_arg_heq
          (fun r : (sectionPairPresheaf (g.vcomp f) V hX hZ).obj (op W) =>
            (r.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) h
      have cancel_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {A : Type u} (obj : A → C)
          {x₁ x₂ : A} (hx₁ : x₁ = x₂) {B₀ Z₀ : C}
          (r₁ : obj x₁ ≅ B₀) (r₂ : obj x₂ ≅ B₀) (k : B₀ ≅ Z₀),
          (r₁.hom ≫ k.hom) ≍ (r₂.hom ≫ k.hom) →
          r₁.hom ≫ r₂.inv ≫ eqToHom (congrArg obj hx₁.symm) = 𝟙 (obj x₁) := by
        rintro C _ A obj x₁ _ rfl B₀ Z₀ r₁ r₂ k h'
        have h'' : r₁.hom = r₂.hom := (cancel_mono k.hom).1 (eq_of_heq h')
        simp [h'']
      have h_fst_snd : σ₁.1.hom.app T u = σ₂.1.hom.app T u := hfst.trans hsnd.symm
      have hcancel := cancel_heq
        (fun a => (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a)))
        h_fst_snd (isoAt σ₁ T u) (isoAt σ₂ T u)
        ((f.app ⟨T⟩).toFunctor.mapIso (isoAt t₁ T x)) hheq
      change ψ.hom.app T u = Δ.φ.hom.app T (v_W.hom.app T x)
      rw [hψ_app' T u]
      refine categoricalPullback_small_eq_of_hom
        (c := (⟨⟨σ₁.1.hom.app T u⟩, ⟨σ₂.1.hom.app T u⟩,
          isoAt σ₁ T u ≪≫ (isoAt σ₂ T u).symm⟩ : CFP(V, V, T)))
        (d := Δ.φ.hom.app T (v_W.hom.app T x))
        ⟨⟨hfst⟩, ⟨hsnd⟩, ?_⟩
      have hΔ_id : (Δ.φ.hom.app T (v_W.hom.app T x)).iso.hom = 𝟙 _ :=
        Iso.inv_hom_id (EtaleSiteHom.α (𝟙 V) T (v_W.hom.app T x))
      have hmap_eq : ∀ {a b : V.V.obj.obj T} (hab : a = b),
          (V.v.app ⟨T⟩).toFunctor.map
            (⟨hab⟩ : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk b))) =
            eqToHom (congrArg (fun q => (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk q))) hab) := by
        rintro a _ rfl
        exact (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [hΔ_id]
      erw [Category.comp_id, hmap_eq hfst, hmap_eq hsnd]
      have hcomp_eq : eqToHom (congrArg (fun q => (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk q))) h_fst_snd.symm) ≫
          eqToHom (congrArg (fun q => (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk q))) hfst) =
          eqToHom (congrArg (fun q => (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk q))) hsnd) := by
        simp
      rw [← hcomp_eq]
      erw [Category.assoc, reassoc_of% hcancel]
    let φ_U : W.V ⟶ U.V := ObjectProperty.homMk (pullback.lift φ_P_hom v_W.hom hsq)
    have hφU_ι : φ_U ≫ ι_hom = φ_P := by
      apply ObjectProperty.hom_ext
      exact pullback.lift_fst φ_P_hom v_W.hom hsq
    have hφU_e₁ : φ_U ≫ e₁.φ = t₁.1 := by
      apply ObjectProperty.hom_ext
      ext T x
      change (φ_U ≫ ι_hom ≫ p₁.φ).hom.app T x = t₁.1.hom.app T x
      rw [← Category.assoc, hφU_ι]
      change (φ_P_hom.app T x).fst.as = t₁.1.hom.app T x
      rw [hφ_P_app T x]
    have hφU_e₂ : φ_U ≫ e₂.φ = t₂.1 := by
      apply ObjectProperty.hom_ext
      ext T x
      change (φ_U ≫ ι_hom ≫ p₂.φ).hom.app T x = t₂.1.hom.app T x
      rw [← Category.assoc, hφU_ι]
      change (φ_P_hom.app T x).snd.as = t₂.1.hom.app T x
      rw [hφ_P_app T x]
    let _ := Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor)
    have hφU_e₁_hom : φ_U.hom ≫ e₁.φ.hom = t₁.1.hom := congrArg (fun k => k.hom) hφU_e₁
    let η_U :
        @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _
          ((HodgeAtoms.Stack.ofPresheafHom φ_U.hom).vcomp U.v)
          (W.v.vcomp g) :=
      Bicategory.whiskerLeftIso
          (HodgeAtoms.Stack.ofPresheafHom φ_U.hom) e₁.iso ≪≫
        (Pseudofunctor.StrongTrans.associator
          (HodgeAtoms.Stack.ofPresheafHom φ_U.hom)
          (HodgeAtoms.Stack.ofPresheafHom e₁.φ.hom) U₁.v).symm ≪≫
        Bicategory.whiskerRightIso
          (show HodgeAtoms.Stack.ofPresheafHom (φ_U.hom ≫ e₁.φ.hom) ≅
              HodgeAtoms.Stack.ofPresheafHom φ_U.hom ≫ HodgeAtoms.Stack.ofPresheafHom e₁.φ.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} φ_U.hom e₁.φ.hom).symm U₁.v ≪≫
        eqToIso (congrArg
          (fun k : W.V.obj ⟶ U₁.V.obj =>
            (HodgeAtoms.Stack.ofPresheafHom k).vcomp U₁.v)
          hφU_e₁_hom) ≪≫
        t₁.2
    have hη_U_app : ∀ (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
        (η_U.hom.as.app T).toNatTrans.app x =
          (e₁.α T.as (φ_U.hom.app T.as x.down.as)).hom ≫
            eqToHom (congrArg
              (fun m : W.V.obj ⟶ U₁.V.obj =>
                (U₁.v.app T).toFunctor.obj (ULift.up (Discrete.mk (m.app T.as x.down.as))))
              hφU_e₁_hom) ≫
            (t₁.2.hom.as.app T).toNatTrans.app x := by
      intro T x
      have hgen : ∀ (k : W.V.obj ⟶ U₁.V.obj) (hk : φ_U.hom ≫ e₁.φ.hom = k)
          (t' : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _
            ((HodgeAtoms.Stack.ofPresheafHom k).vcomp U₁.v)
            (W.v.vcomp g)),
          ((Bicategory.whiskerLeftIso
              (HodgeAtoms.Stack.ofPresheafHom φ_U.hom) e₁.iso ≪≫
            (Pseudofunctor.StrongTrans.associator
              (HodgeAtoms.Stack.ofPresheafHom φ_U.hom)
              (HodgeAtoms.Stack.ofPresheafHom e₁.φ.hom) U₁.v).symm ≪≫
            Bicategory.whiskerRightIso
              (show HodgeAtoms.Stack.ofPresheafHom (φ_U.hom ≫ e₁.φ.hom) ≅
              HodgeAtoms.Stack.ofPresheafHom φ_U.hom ≫ HodgeAtoms.Stack.ofPresheafHom e₁.φ.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} φ_U.hom e₁.φ.hom).symm U₁.v ≪≫
            eqToIso (congrArg
              (fun m : W.V.obj ⟶ U₁.V.obj =>
                (HodgeAtoms.Stack.ofPresheafHom m).vcomp U₁.v) hk) ≪≫
            t').hom.as.app T).toNatTrans.app x =
          (e₁.α T.as (φ_U.hom.app T.as x.down.as)).hom ≫
            eqToHom (congrArg
              (fun m : W.V.obj ⟶ U₁.V.obj =>
                (U₁.v.app T).toFunctor.obj (ULift.up (Discrete.mk (m.app T.as x.down.as)))) hk) ≫
            (t'.hom.as.app T).toNatTrans.app x := by
        rintro _ rfl t'
        dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Iso.symm_hom, eqToIso_refl, Iso.refl_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Cat.whiskerLeft_app, Cat.associator_inv_app, Cat.whiskerRight_app]
        have hdisc : ∀ {a : (ofAlgSpace U₁.V).toSchPseudofunctor.obj T} (m : a ⟶ a), m = 𝟙 a := by
          rintro ⟨⟨a⟩⟩ ⟨⟨_⟩⟩
          rfl
        have h1 :
            (((CategoryTheory.Pseudofunctor.ofPresheafMapComp φ_U.hom e₁.φ.hom).inv.as.app
                T).toNatTrans.app x) =
              𝟙 (((HodgeAtoms.Stack.ofPresheafHom (φ_U.hom ≫ e₁.φ.hom)).app T).toFunctor.obj x) :=
          hdisc _
        erw [h1, CategoryTheory.Functor.map_id, eqToHom_refl, Category.id_comp,
          Category.id_comp, Category.id_comp]
        congr 1
        change _ = (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁.iso ⟨T.as⟩)).hom.app
          (ULift.up (Discrete.mk (φ_U.hom.app T.as x.down.as)))
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rfl
      exact hgen t₁.1.hom hφU_e₁_hom t₁.2
    have he₁_α : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (z : U.V.obj.obj T),
        (e₁.α T z).hom = 𝟙 _ := by
      intro T z
      let _ := Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace U.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor)
      erw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents]
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Iso.refl U.v) ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk z)) ≫ 𝟙 _ = 𝟙 _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact Category.comp_id _
    have he₂_α : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (z : U.V.obj.obj T),
        (e₂.α T z).inv = (ι_hom.hom.app T z).iso.inv := by
      intro T z
      let _ := Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace U.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor)
      erw [etaleSiteHom_α_comp, Iso.trans_inv, etaleSiteHom_α_ofComponents]
      change (ι_hom.hom.app T z).iso.inv ≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Iso.refl U.v) ⟨T⟩)).inv.app
          (ULift.up (Discrete.mk z)) = _
      rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      exact Category.comp_id _
    have eqToHom_comp_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c : C}
        (hab : a = b) (k : b ⟶ c), eqToHom hab ≫ k ≍ k := by
      rintro C _ a _ c rfl k
      simp
    refine ⟨⟨φ_U, η_U⟩, ?_, ?_⟩
    · refine pair_ext _ _ hφU_e₁ (fun T x => ?_)
      change (e₁.α T.as (φ_U.hom.app T.as x.down.as)).inv ≫ (η_U.hom.as.app T).toNatTrans.app x ≍ _
      rw [hη_U_app T x, Iso.inv_hom_id_assoc]
      exact eqToHom_comp_heq _ _
    · refine pair_ext _ _ hφU_e₂ (fun T x => ?_)
      change (e₂.α T.as (φ_U.hom.app T.as x.down.as)).inv ≫ (η_U.hom.as.app T).toNatTrans.app x ≍ _
      rw [hη_U_app T x, he₁_α]
      erw [Category.id_comp]
      rw [he₂_α]
      have hu_eq : ι_hom.hom.app T.as (φ_U.hom.app T.as x.down.as) =
          ⟨⟨t₁.1.hom.app T.as x.down.as⟩, ⟨t₂.1.hom.app T.as x.down.as⟩,
            isoAt t₁ T.as x.down.as ≪≫ (isoAt t₂ T.as x.down.as).symm⟩ := by
        have := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun k => k.hom) hφU_ι) T.as) x.down.as
        exact this.trans (hφ_P_app T.as x.down.as)
      have hstep : ∀ (u₀ : CFP(U₁, U₂, T.as))
          (hu : u₀ = ⟨⟨t₁.1.hom.app T.as x.down.as⟩, ⟨t₂.1.hom.app T.as x.down.as⟩,
            isoAt t₁ T.as x.down.as ≪≫ (isoAt t₂ T.as x.down.as).symm⟩)
          (heq_obj : (U₁.v.app T).toFunctor.obj (ULift.up (Discrete.mk u₀.fst.as)) =
            (U₁.v.app T).toFunctor.obj (ULift.up (Discrete.mk (t₁.1.hom.app T.as x.down.as)))),
          u₀.iso.inv ≫ eqToHom heq_obj ≫ (t₁.2.hom.as.app T).toNatTrans.app x ≍
            (t₂.2.hom.as.app T).toNatTrans.app x := by
        rintro _ rfl heq_obj
        refine heq_of_eq ?_
        change ((isoAt t₂ T.as x.down.as).hom ≫ (isoAt t₁ T.as x.down.as).inv) ≫ 𝟙 _ ≫
          (isoAt t₁ T.as x.down.as).hom = (isoAt t₂ T.as x.down.as).hom
        rw [Category.id_comp]
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.inv_hom_id (isoAt t₁ T.as x.down.as))).trans (Category.comp_id _))
      exact hstep (ι_hom.hom.app T.as (φ_U.hom.app T.as x.down.as)) hu_eq _
  obtain ⟨t₀, ht₁, ht₂⟩ := ht_exists
  exact ⟨U, e₁, e₂, t₀, hs_eq, ht₁, ht₂⟩

/-- Two pastings with the same composite section pair agree locally through a common chart. -/
@[blueprint "etale_composite_section_pair_locally_injective"]
theorem etaleCompositeSectionPair_locallyInjective
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (W : Site(Z)) (U₁ U₂ : Site(Y))
    (s₁ : (sectionPairPresheaf f V hX hY).obj (op U₁))
    (s₂ : (sectionPairPresheaf f V hX hY).obj (op U₂))
    (t₁ : (sectionPairPresheaf g U₁ hY hZ).obj (op W))
    (t₂ : (sectionPairPresheaf g U₂ hY hZ).obj (op W))
    (h : etaleCompositeSectionPair f g hX hY hZ V U₁ W s₁ t₁ =
      etaleCompositeSectionPair f g hX hY hZ V U₂ W s₂ t₂) :
    ∃ S ∈ J(Z) W, ∀ ⦃W' : Site(Z)⦄ (b : W' ⟶ W), S b →
      ∃ (U : Site(Y)) (e₁ : U ⟶ U₁) (e₂ : U ⟶ U₂)
        (t : (sectionPairPresheaf g U hY hZ).obj (op W')),
        (sectionPairPresheaf f V hX hY).map e₁.op s₁ =
          (sectionPairPresheaf f V hX hY).map e₂.op s₂ ∧
        ((sectionPairFunctor g hY hZ).map e₁).hom.app (op W') t =
          (sectionPairPresheaf g U₁ hY hZ).map b.op t₁ ∧
        ((sectionPairFunctor g hY hZ).map e₂).hom.app (op W') t =
          (sectionPairPresheaf g U₂ hY hZ).map b.op t₂ := by
  obtain ⟨U, e₁, e₂, t₀, hs_eq, ht₁, ht₂⟩ :=
    etaleCompositeSectionPair_commonChart f g hX hY hZ V W U₁ U₂ s₁ s₂ t₁ t₂ h
  refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun W' b _ => ?_⟩
  refine ⟨U, e₁, e₂, (sectionPairPresheaf g U hY hZ).map b.op t₀, hs_eq, ?_, ?_⟩
  · have hnat := congrArg (fun k => k t₀) (((sectionPairFunctor g hY hZ).map e₁).hom.naturality b.op)
    exact hnat.trans (congrArg ((sectionPairPresheaf g U₁ hY hZ).map b.op) ht₁)
  · have hnat := congrArg (fun k => k t₀) (((sectionPairFunctor g hY hZ).map e₂).hom.naturality b.op)
    exact hnat.trans (congrArg ((sectionPairPresheaf g U₂ hY hZ).map b.op) ht₂)

end HodgeAtoms.Stack
