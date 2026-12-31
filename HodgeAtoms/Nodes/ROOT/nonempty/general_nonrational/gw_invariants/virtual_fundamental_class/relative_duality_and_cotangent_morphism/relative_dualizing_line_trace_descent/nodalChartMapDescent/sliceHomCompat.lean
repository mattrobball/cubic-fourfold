module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismAux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" S "," T ";" m ")" => modulePullback (Oet[S]) (Oet[T]) m
local notation "DM[" T "]" => schemeStack_isDeligneMumford T
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Canonical isomorphism `(etalePostcompFunctor v hv).obj ((sliceForgetFunctor hS Z).obj Q) ≅ Q.left`
whose forward morphism is the section-pair arrow attached to `Q.hom.iso`, natural in `Q : Over Z`. -/
theorem sliceForgetPostcompIso
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V : Scheme.{u}}
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) :
    let Z : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj V, v, hv⟩
    let F := etalePostcompFunctor v hv
    let G := sliceForgetFunctor hS Z
    ∃ e : G ⋙ F ≅ Over.forget Z,
      (∀ Q : Over Z,
        let idQ : EtaleSiteHom Q.left Q.left := 𝟙 Q.left
        let pQ : (sectionPairPresheaf v Q.left hS DM[V]).obj (op (G.obj Q)) :=
          ⟨𝟙 Q.left.V, idQ.iso.symm ≪≫ Q.hom.iso⟩
        e.hom.app Q = etalePostcompSectionPairToHom hS DM[V] v hv pQ) := by
  intro Z F G
  have hα_of : ∀ {X : StackInGroupoids.{u}} {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (g : A ⟶ B) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α g T x).hom = (g.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
    intro X A B g T x
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp g.iso ⟨T⟩)).hom).app _ = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  let pQ (Q : Over Z) : (sectionPairPresheaf v Q.left hS DM[V]).obj (op (G.obj Q)) :=
    let idQ : EtaleSiteHom Q.left Q.left := 𝟙 Q.left
    ⟨𝟙 Q.left.V, idQ.iso.symm ≪≫ Q.hom.iso⟩
  let homQ (Q : Over Z) : F.obj (G.obj Q) ⟶ Q.left :=
    etalePostcompSectionPairToHom hS DM[V] v hv (pQ Q)
  have hhomQ_spec (Q : Over Z) :
      let UQ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
        ⟨Q.left.V, (G.obj Q).v.vcomp v,
          compositionRepresentableEtale (G.obj Q).v v (G.obj Q).isEtale hv⟩
      have hF : F.obj (G.obj Q) = UQ := etalePostcompFunctor_obj v hv (G.obj Q)
      let idQ : EtaleSiteHom Q.left Q.left := 𝟙 Q.left
      homQ Q = eqToHom hF ≫ (⟨𝟙 Q.left.V, Q.hom.iso.symm ≪≫ idQ.iso⟩ : UQ ⟶ Q.left) := by
    intro UQ hF idQ
    have h1 := etalePostcompSectionPairToHom_φ_heq hS DM[V] v hv (pQ Q)
    have h2 := etalePostcompSectionPairToHom_iso_hom_heq hS DM[V] v hv (pQ Q)
    have hgen : ∀ {A B : AlgebraicSpaceEtaleObject S.toSchPseudofunctor} (hAB : A = B)
        (k : A ⟶ Q.left) (k' : B ⟶ Q.left),
        HEq k.φ k'.φ → HEq k.iso.hom k'.iso.hom → k = eqToHom hAB ≫ k' := by
      rintro A _ rfl k k' hφ hiso
      rw [eqToHom_refl, Category.id_comp]
      cases k with | mk φ₁ iso₁ =>
      cases k' with | mk φ₂ iso₂ =>
        have hφ' : φ₁ = φ₂ := eq_of_heq hφ
        subst hφ'
        congr 1
        exact Iso.ext (eq_of_heq hiso)
    exact hgen hF (homQ Q) ⟨𝟙 Q.left.V, Q.hom.iso.symm ≪≫ idQ.iso⟩ h1 h2
  let invQ (Q : Over Z) : Q.left ⟶ F.obj (G.obj Q) :=
    let UQ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
      ⟨Q.left.V, (G.obj Q).v.vcomp v,
        compositionRepresentableEtale (G.obj Q).v v (G.obj Q).isEtale hv⟩
    let idU : EtaleSiteHom UQ UQ := 𝟙 UQ
    (⟨𝟙 Q.left.V, Q.hom.iso ≪≫ idU.iso⟩ : Q.left ⟶ UQ) ≫
      eqToHom (etalePostcompFunctor_obj v hv (G.obj Q)).symm
  have hisoQ (Q : Over Z) : IsIso (homQ Q) := by
    let UQ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
      ⟨Q.left.V, (G.obj Q).v.vcomp v,
        compositionRepresentableEtale (G.obj Q).v v (G.obj Q).isEtale hv⟩
    have hF : F.obj (G.obj Q) = UQ := etalePostcompFunctor_obj v hv (G.obj Q)
    let idQ : EtaleSiteHom Q.left Q.left := 𝟙 Q.left
    let idU : EtaleSiteHom UQ UQ := 𝟙 UQ
    let f₁ : UQ ⟶ Q.left := ⟨𝟙 Q.left.V, Q.hom.iso.symm ≪≫ idQ.iso⟩
    let f₂ : Q.left ⟶ UQ := ⟨𝟙 Q.left.V, Q.hom.iso ≪≫ idU.iso⟩
    have hf₁_α : ∀ (T : Scheme.{u}ᵒᵖ) (x : Q.left.V.obj.obj T),
        (EtaleSiteHom.α f₁ T x).hom = (Q.hom.α T x).inv := by
      intro T x
      have h1 : (EtaleSiteHom.α f₁ T x).hom =
          (Q.hom.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (EtaleSiteHom.α (𝟙 Q.left) T x).hom := by
        rw [hα_of f₁ T x, hα_of (𝟙 Q.left) T x]
        rfl
      rw [h1, etaleSiteHom_id_α_gen Q.left T x, Category.comp_id]
      change _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q.hom.iso ⟨T⟩)).inv).app _
      rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    have hf₂_α : ∀ (T : Scheme.{u}ᵒᵖ) (x : Q.left.V.obj.obj T),
        (EtaleSiteHom.α f₂ T x).hom = (Q.hom.α T x).hom := by
      intro T x
      have h1 : (EtaleSiteHom.α f₂ T x).hom =
          (Q.hom.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (EtaleSiteHom.α (𝟙 UQ) T x).hom := by
        rw [hα_of f₂ T x, hα_of (𝟙 UQ) T x]
        rfl
      rw [h1, etaleSiteHom_id_α_gen UQ T x]
      erw [Category.comp_id]
      rw [hα_of Q.hom T x]
    have h12 : f₁ ≫ f₂ = 𝟙 UQ := by
      refine EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => heq_of_eq ?_)
      rw [EtaleSiteHom.comp_α_hom, etaleSiteHom_id_α_gen]
      change (EtaleSiteHom.α f₁ T x).hom ≫ (EtaleSiteHom.α f₂ T x).hom = 𝟙 _
      rw [hf₁_α, hf₂_α]
      exact (Q.hom.α T x).inv_hom_id
    have h21 : f₂ ≫ f₁ = 𝟙 Q.left := by
      refine EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => heq_of_eq ?_)
      rw [EtaleSiteHom.comp_α_hom, etaleSiteHom_id_α_gen]
      change (EtaleSiteHom.α f₂ T x).hom ≫ (EtaleSiteHom.α f₁ T x).hom = 𝟙 _
      rw [hf₂_α, hf₁_α]
      exact (Q.hom.α T x).hom_inv_id
    refine ⟨⟨invQ Q, ?_, ?_⟩⟩
    · rw [hhomQ_spec Q]
      change (eqToHom hF ≫ f₁) ≫ (f₂ ≫ eqToHom hF.symm) = 𝟙 _
      rw [Category.assoc, ← Category.assoc f₁, h12, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · rw [hhomQ_spec Q]
      change (f₂ ≫ eqToHom hF.symm) ≫ (eqToHom hF ≫ f₁) = 𝟙 _
      rw [Category.assoc, ← Category.assoc (eqToHom hF.symm), eqToHom_trans, eqToHom_refl,
        Category.id_comp, h21]
  have hnat : ∀ {Q₁ Q₂ : Over Z} (h : Q₁ ⟶ Q₂),
      F.map (G.map h) ≫ homQ Q₂ = homQ Q₁ ≫ h.left := by
    intro Q₁ Q₂ h
    let U₁ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
      ⟨Q₁.left.V, (G.obj Q₁).v.vcomp v,
        compositionRepresentableEtale (G.obj Q₁).v v (G.obj Q₁).isEtale hv⟩
    let U₂ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
      ⟨Q₂.left.V, (G.obj Q₂).v.vcomp v,
        compositionRepresentableEtale (G.obj Q₂).v v (G.obj Q₂).isEtale hv⟩
    have hF₁ : F.obj (G.obj Q₁) = U₁ := etalePostcompFunctor_obj v hv (G.obj Q₁)
    have hF₂ : F.obj (G.obj Q₂) = U₂ := etalePostcompFunctor_obj v hv (G.obj Q₂)
    -- Transport `F.map (G.map h)` across `hF₁` and `hF₂` so both sides have explicit objects `U₁ ⟶ Q₂.left`.
    rw [hhomQ_spec Q₁, hhomQ_spec Q₂]
    let idQ₁ : EtaleSiteHom Q₁.left Q₁.left := 𝟙 Q₁.left
    let idQ₂ : EtaleSiteHom Q₂.left Q₂.left := 𝟙 Q₂.left
    let f₁ : U₁ ⟶ Q₁.left := ⟨𝟙 Q₁.left.V, Q₁.hom.iso.symm ≪≫ idQ₁.iso⟩
    let f₂ : U₂ ⟶ Q₂.left := ⟨𝟙 Q₂.left.V, Q₂.hom.iso.symm ≪≫ idQ₂.iso⟩
    change F.map (G.map h) ≫ (eqToHom hF₂ ≫ f₂) = (eqToHom hF₁ ≫ f₁) ≫ h.left
    rw [← Category.assoc, Category.assoc (eqToHom hF₁)]
    have hpull : (eqToHom hF₁.symm ≫ F.map (G.map h) ≫ eqToHom hF₂) ≫ f₂ = f₁ ≫ h.left := by
      let mU : U₁ ⟶ U₂ := eqToHom hF₁.symm ≫ F.map (G.map h) ≫ eqToHom hF₂
      have hmU_φ : mU.φ = h.left.φ := by
        have hφ_heq : HEq (F.map (G.map h)).φ (G.map h).φ :=
          etalePostcompFunctor_map_φ v hv (G.map h)
        have hGφ : (G.map h).φ = h.left.φ := rfl
        have htr : ∀ {A₁ A₂ B₁ B₂ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
            (hA : A₁ = A₂) (hB : B₁ = B₂) (k : A₁ ⟶ B₁),
            HEq (eqToHom hA.symm ≫ k ≫ eqToHom hB).φ k.φ := by
          rintro A₁ _ B₁ _ rfl rfl k
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact eq_of_heq ((htr hF₁ hF₂ (F.map (G.map h))).trans (hφ_heq.trans (heq_of_eq hGφ)))
      have hmU_α : ∀ (T : Scheme.{u}ᵒᵖ) (x : Q₁.left.V.obj.obj T),
          HEq (EtaleSiteHom.α mU T x).hom
            ((v.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α (G.map h) T x).hom) := by
        intro T x
        have hA : (F.obj (G.obj Q₁)).V = (G.obj Q₁).V :=
          etalePostcompFunctor_obj_underlying v hv (G.obj Q₁)
        let x' : (F.obj (G.obj Q₁)).V.obj.obj T := (eqToHom hA.symm).hom.app T x
        have hx'_back : (eqToHom hA).hom.app T x' = x := by
          dsimp only [x']
          change ((eqToHom hA.symm ≫ eqToHom hA).hom.app T) x = x
          rw [eqToHom_trans, eqToHom_refl]; rfl
        have htr : ∀ {A₁ A₂ B₁ B₂ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
            (hA' : A₁ = A₂) (hB' : B₁ = B₂) (k : A₁ ⟶ B₁)
            (y₁ : A₁.V.obj.obj T) (y₂ : A₂.V.obj.obj T),
            HEq y₁ y₂ →
            HEq (EtaleSiteHom.α (eqToHom hA'.symm ≫ k ≫ eqToHom hB') T y₂).hom
              (EtaleSiteHom.α k T y₁).hom := by
          rintro A₁ _ B₁ _ rfl rfl k y₁ _ rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        have hx'_heq : HEq x' x := by
          have hgen : ∀ {X Y : AlgSpace.{u}} (hXY : X = Y) (z : Y.obj.obj T),
              HEq ((eqToHom hXY.symm).hom.app T z) z := by
            rintro X _ rfl z; rw [eqToHom_refl]; rfl
          exact hgen hA x
        have hiso_hom : ∀ {C : Type (u + 1)} [Category.{u} C] {a b a' b' : C}
            {i : a ≅ b} {j : a' ≅ b'}, a = a' → b = b' → HEq i j → HEq i.hom j.hom := by
          rintro _ _ _ _ _ _ _ _ rfl rfl h; cases eq_of_heq h; rfl
        have h0_iso := etalePostcompFunctor_map_α_heq v hv (G.map h) T x'
        rw [hx'_back] at h0_iso
        have hdom_eq : ((F.obj (G.obj Q₁)).v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x')) =
            (v.app ⟨T⟩).toFunctor.obj (((G.obj Q₁).v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
          have hgen : ∀ {A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
              (hAU : A = U₁) (y₁ : A.V.obj.obj T), HEq y₁ x →
              (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₁)) =
                (U₁.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) := by
            rintro A rfl y₁ hy; rw [eq_of_heq hy]
          exact hgen hF₁ x' hx'_heq
        have hcod_eq : ((F.obj (G.obj Q₂)).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((F.map (G.map h)).φ.hom.app T x'))) =
            (v.app ⟨T⟩).toFunctor.obj (((G.obj Q₂).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((G.map h).φ.hom.app T x)))) := by
          have hφ_heq : HEq (F.map (G.map h)).φ (G.map h).φ :=
            etalePostcompFunctor_map_φ v hv (G.map h)
          have hpt_heq : HEq ((F.map (G.map h)).φ.hom.app T x') ((G.map h).φ.hom.app T x) := by
            have hgen : ∀ {X₁ Y₁ X₂ Y₂ : AlgSpace.{u}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
                (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (z₁ : X₁.obj.obj T) (z₂ : X₂.obj.obj T),
                HEq f₁ f₂ → HEq z₁ z₂ → HEq (f₁.hom.app T z₁) (f₂.hom.app T z₂) := by
              rintro X₁ Y₁ _ _ rfl rfl f₁ f₂ z₁ z₂ hf hz
              rw [eq_of_heq hf, eq_of_heq hz]
            exact hgen (etalePostcompFunctor_obj_underlying v hv (G.obj Q₁))
              (etalePostcompFunctor_obj_underlying v hv (G.obj Q₂))
              (F.map (G.map h)).φ (G.map h).φ x' x hφ_heq hx'_heq
          have hgen : ∀ {B : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
              (hBU : B = U₂) (y₂ : B.V.obj.obj T), HEq y₂ ((G.map h).φ.hom.app T x) →
              (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₂)) =
                (U₂.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((G.map h).φ.hom.app T x))) := by
            rintro B rfl y₂ hy; rw [eq_of_heq hy]
          exact hgen hF₂ _ hpt_heq
        have h0 := hiso_hom hdom_eq hcod_eq h0_iso
        exact (htr hF₁ hF₂ (F.map (G.map h)) x' x hx'_heq).trans h0
      change mU ≫ f₂ = f₁ ≫ h.left
      refine EtaleSiteHom.ext_α ?_ (fun T x => ?_)
      · change mU.φ ≫ 𝟙 Q₂.left.V = 𝟙 Q₁.left.V ≫ h.left.φ
        rw [hmU_φ, Category.comp_id, Category.id_comp]
      · rw [EtaleSiteHom.comp_α_hom mU f₂, EtaleSiteHom.comp_α_hom f₁ h.left]
        have hf₁_α : (EtaleSiteHom.α f₁ T x).hom = (Q₁.hom.α T x).inv := by
          have h1 : (EtaleSiteHom.α f₁ T x).hom =
              (Q₁.hom.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
                (EtaleSiteHom.α (𝟙 Q₁.left) T x).hom := by
            rw [hα_of f₁ T x, hα_of (𝟙 Q₁.left) T x]; rfl
          rw [h1, etaleSiteHom_id_α_gen Q₁.left T x, Category.comp_id]
          change _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q₁.hom.iso ⟨T⟩)).inv).app _
          rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        have hf₂_α : ∀ y, (EtaleSiteHom.α f₂ T y).hom = (Q₂.hom.α T y).inv := by
          intro y
          have h1 : (EtaleSiteHom.α f₂ T y).hom =
              (Q₂.hom.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                (EtaleSiteHom.α (𝟙 Q₂.left) T y).hom := by
            rw [hα_of f₂ T y, hα_of (𝟙 Q₂.left) T y]; rfl
          rw [h1, etaleSiteHom_id_α_gen Q₂.left T y, Category.comp_id]
          change _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q₂.hom.iso ⟨T⟩)).inv).app _
          rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        have hw := Over.w h
        have hw_φ_map : h.left.φ ≫ Q₂.hom.φ = Q₁.hom.φ := congrArg EtaleSiteHom.φ hw
        have hw_φ : Q₂.hom.φ.hom.app T (h.left.φ.hom.app T x) = Q₁.hom.φ.hom.app T x :=
          congrFun (congrArg (fun k => k.hom.app T) hw_φ_map) x
        have hmU_pt : HEq (EtaleSiteHom.α mU T x).hom
            (eqToHom (congrArg (fun t => (v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
              hw_φ.symm)) := by
          have hdisc_sub : ∀ {a b : (schemeStack V).toSchPseudofunctor.obj ⟨T⟩}
              (f g : a ⟶ b), f = g := by
            intro a b f g; rcases f with ⟨hf⟩; rcases g with ⟨hg⟩; rfl
          have hdisc : (EtaleSiteHom.α (G.map h) T x).hom =
              eqToHom (congrArg
                (fun t => (ULift.up (Discrete.mk t) : (schemeStack V).toSchPseudofunctor.obj ⟨T⟩))
                hw_φ.symm) :=
            hdisc_sub _ _
          refine (hmU_α T x).trans (heq_of_eq ?_)
          rw [hdisc, eqToHom_map]
        have heq_cancel :
            eqToHom (congrArg (fun t => (v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
                hw_φ.symm) ≫
              (Q₂.hom.α T (h.left.φ.hom.app T x)).inv =
            (Q₁.hom.α T x).inv ≫ (h.left.α T x).hom := by
          apply (cancel_epi (Q₁.hom.α T x).hom).mp
          apply (cancel_mono (Q₂.hom.α T (h.left.φ.hom.app T x)).hom).mp
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
          have hcomp_eq :
              (Q₁.hom.α T x).hom ≫
                eqToHom (congrArg (fun t => (v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
                  hw_φ.symm) =
              (h.left.α T x).hom ≫ (Q₂.hom.α T (h.left.φ.hom.app T x)).hom := by
            have h0 : (EtaleSiteHom.α (h.left ≫ Q₂.hom) T x).hom =
                (EtaleSiteHom.α Q₁.hom T x).hom ≫
                  eqToHom (congrArg (fun t => (v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
                    hw_φ.symm) := by
              have hcomp_heq : HEq (EtaleSiteHom.α (h.left ≫ Q₂.hom) T x).hom
                  (EtaleSiteHom.α Q₁.hom T x).hom := by
                rw [hw]
              have hcod_eq : ∀ {C : Type (u + 1)} [Category.{u} C] {a b b' : C}
                  (f : a ⟶ b) (hb : b = b'), HEq f (f ≫ eqToHom hb) := by
                rintro _ _ _ _ _ f rfl; rw [eqToHom_refl, Category.comp_id]
              exact eq_of_heq (hcomp_heq.trans (hcod_eq _ _))
            rw [EtaleSiteHom.comp_α_hom] at h0
            exact h0.symm
          exact hcomp_eq
        rw [hf₁_α, hf₂_α]
        have hfe_φ : mU.φ.hom.app T x = h.left.φ.hom.app T x :=
          congrFun (congrArg (fun η => η.hom.app T) hmU_φ) x
        have hcomp_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c a' b' c' : C}
            (ha : a = a') (hb : b = b') (hc : c = c')
            (f : a ⟶ b) (g : b ⟶ c) (f' : a' ⟶ b') (g' : b' ⟶ c'),
            HEq f f' → HEq g g' → HEq (f ≫ g) (f' ≫ g') := by
          rintro _ _ _ _ _ _ _ _ rfl rfl rfl f g f' g' hf hg
          rw [eq_of_heq hf, eq_of_heq hg]
        have hb_eq : (U₂.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (mU.φ.hom.app T x))) =
            (v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (Q₂.hom.φ.hom.app T (h.left.φ.hom.app T x)))) := by
          rw [hfe_φ]; rfl
        have hce_eq : (Q₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (mU.φ.hom.app T x))) =
            (Q₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app T x))) := by
          rw [hfe_φ]
        have hQ₂_heq : HEq (Q₂.hom.α T (mU.φ.hom.app T x)).inv
            (Q₂.hom.α T (h.left.φ.hom.app T x)).inv := by
          rw [hfe_φ]
        exact (hcomp_heq rfl hb_eq hce_eq _ _ _ _ hmU_pt hQ₂_heq).trans (heq_of_eq heq_cancel)
    have h2 := congrArg (fun k => eqToHom hF₁ ≫ k) hpull
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp] at h2
    exact h2
  let e : G ⋙ F ≅ Over.forget Z :=
    { hom := { app := homQ, naturality := fun _ _ h => hnat h }
      inv :=
        { app := fun Q => inv (homQ Q)
          naturality := fun {Q₁ Q₂} h => by
            rw [IsIso.comp_inv_eq, Category.assoc]
            exact (IsIso.eq_inv_comp _).mpr (hnat h).symm }
      hom_inv_id := by
        ext Q
        exact IsIso.hom_inv_id (homQ Q)
      inv_hom_id := by
        ext Q
        exact IsIso.inv_hom_id (homQ Q) }
  exact ⟨e, fun _ => rfl⟩

/-- Given a module-pullback morphism `g : P(v).obj M ⟶ P(v).obj N` and a postcomposition pullback
comparison `C` for a representable étale scheme chart `v : schemeStack V ⟶ S`, construct the
corresponding slice module morphism `M.over Z ⟶ N.over Z`. -/
def sliceHomOfPostcomp
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V : Scheme.{u}}
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hc : (etalePostcompFunctor v hv).IsContinuous
      (etaleTopology (schemeStack V).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor))
    (C : P(S, schemeStack V; E[v, hS, DM[V]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor v hv)
          (etalePostcompRingCatIso hS DM[V] v hv).hom)
    (M N : Mod[S])
    (g : (P(S, schemeStack V; E[v, hS, DM[V]])).obj M ⟶
      (P(S, schemeStack V; E[v, hS, DM[V]])).obj N) :
    M.over (⟨AlgSpace.ofScheme.obj V, v, hv⟩ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) ⟶
      N.over ⟨AlgSpace.ofScheme.obj V, v, hv⟩ := by
  let Z : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj V, v, hv⟩
  let F := etalePostcompFunctor v hv
  have : F.IsContinuous (etaleTopology (ofAlgSpace (AlgSpace.ofScheme.obj V)).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor) := hc
  let G := sliceForgetFunctor hS Z
  let ringIso := etalePostcompRingCatIso hS DM[V] v hv
  let ψ : (SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).obj M ⟶
      (SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).obj N :=
    C.inv.app M ≫ g ≫ C.hom.app N
  let e : G ⋙ F ≅ Over.forget Z := (sliceForgetPostcompIso hS v hv).choose
  let O_S := ringCatSheaf (Oet[S])
  have hψ_smul : ∀ (W : AlgebraicSpaceEtaleObject (schemeStack V).toSchPseudofunctor)
      (r : O_S.obj.obj (op (F.obj W))) (m : M.val.obj (op (F.obj W))),
      let y : N.val.obj (op (F.obj W)) := ψ.val.app (op W) m
      (ψ.val.app (op W) (r • m) : N.val.obj (op (F.obj W))) = r • y := by
    intro W r m
    let r' : (ringCatSheaf (Oet[schemeStack V])).obj.obj (op W) :=
      (ringIso.inv.hom.app (op W)) r
    have hr' : (ringIso.hom.hom.app (op W)) r' = r := by
      have hcomp : ringIso.inv.hom.app (op W) ≫ ringIso.hom.hom.app (op W) = 𝟙 _ :=
        congrArg (fun η => η.hom.app (op W)) ringIso.inv_hom_id
      exact ConcreteCategory.congr_hom hcomp r
    let m' : ((SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).obj M).val.obj (op W) := m
    have hsm : (ψ.val.app (op W)) (r' • m') = r' • (ψ.val.app (op W) m') :=
      (ψ.val.app (op W)).hom.map_smul r' m'
    let y : N.val.obj (op (F.obj W)) := ψ.val.app (op W) m
    have hL : (r' • m' : M.val.obj (op (F.obj W))) = r • m := by
      change ((ringIso.hom.hom.app (op W)) r') • m = r • m
      rw [hr']
    have hR : (r' • (ψ.val.app (op W) m') : N.val.obj (op (F.obj W))) = r • y := by
      change ((ringIso.hom.hom.app (op W)) r') • y = r • y
      rw [hr']
    exact (congrArg (ψ.val.app (op W)) hL.symm).trans (hsm.trans hR)
  have hψ_add : ∀ (W : AlgebraicSpaceEtaleObject (schemeStack V).toSchPseudofunctor)
      (m₁ m₂ : M.val.obj (op (F.obj W))),
      (ψ.val.app (op W)) (m₁ + m₂) = (ψ.val.app (op W) m₁) + (ψ.val.app (op W) m₂) :=
    fun W m₁ m₂ => (ψ.val.app (op W)).hom.map_add m₁ m₂
  have hψ_nat : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject (schemeStack V).toSchPseudofunctor}
      (u : W₁ ⟶ W₂) (m : M.val.obj (op (F.obj W₂))),
      (ψ.val.app (op W₁)) (M.val.map (F.map u).op m) =
        N.val.map (F.map u).op (ψ.val.app (op W₂) m) := by
    intro W₁ W₂ u m
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ.val.naturality u.op)) m
  refine ⟨{
    app := fun Qop => by
      let Q := Qop.unop
      let eQ : F.obj (G.obj Q) ≅ Q.left := e.app Q
      refine ModuleCat.ofHom
        { toFun := fun x =>
            N.val.map eQ.inv.op ((ψ.val.app (op (G.obj Q))) (M.val.map eQ.hom.op x))
          map_add' := fun x y => by
            rw [map_add, hψ_add, map_add]
          map_smul' := fun r x => by
            dsimp only [RingHom.id_apply]
            have hM := M.val.map_smul eQ.hom.op r x
            have hN := N.val.map_smul eQ.inv.op (O_S.obj.map eQ.hom.op r)
              ((ψ.val.app (op (G.obj Q))) (M.val.map eQ.hom.op x))
            rw [hM, hψ_smul, hN]
            have hring : O_S.obj.map eQ.inv.op (O_S.obj.map eQ.hom.op r) = r := by
              change (O_S.obj.map eQ.hom.op ≫ O_S.obj.map eQ.inv.op) r = r
              rw [← CategoryTheory.Functor.map_comp, ← op_comp, eQ.inv_hom_id, op_id,
                CategoryTheory.Functor.map_id]
              rfl
            rw [hring] }
    naturality := fun {Q₂op Q₁op} hop => by
      let Q₁ := Q₁op.unop
      let Q₂ := Q₂op.unop
      let h : Q₁ ⟶ Q₂ := hop.unop
      ext x
      let x' : M.val.obj (op Q₂.left) := x
      change N.val.map (e.app Q₁).inv.op
          ((ψ.val.app (op (G.obj Q₁))) (M.val.map (e.app Q₁).hom.op (M.val.map h.left.op x'))) =
        N.val.map h.left.op
          (N.val.map (e.app Q₂).inv.op ((ψ.val.app (op (G.obj Q₂))) (M.val.map (e.app Q₂).hom.op x')))
      have hnat_hom : F.map (G.map h) ≫ (e.app Q₂).hom = (e.app Q₁).hom ≫ h.left :=
        e.hom.naturality h
      have hnat_inv : (e.app Q₁).inv ≫ F.map (G.map h) = h.left ≫ (e.app Q₂).inv := by
        apply (cancel_epi (e.app Q₁).hom).mp
        apply (cancel_mono (e.app Q₂).hom).mp
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
        exact hnat_hom
      have hM_step : M.val.map (e.app Q₁).hom.op (M.val.map h.left.op x') =
          M.val.map (F.map (G.map h)).op (M.val.map (e.app Q₂).hom.op x') := by
        have h1 := PresheafOfModules.map_comp_apply M.val h.left.op (e.app Q₁).hom.op x'
        have h2 := PresheafOfModules.map_comp_apply M.val (e.app Q₂).hom.op (F.map (G.map h)).op x'
        rw [← op_comp] at h1 h2
        exact h1.symm.trans
          ((congrArg (fun k : F.obj (G.obj Q₁) ⟶ Q₂.left => M.val.map k.op x') hnat_hom.symm).trans h2)
      have hN_step : ∀ y : N.val.obj (op (F.obj (G.obj Q₂))),
          N.val.map (e.app Q₁).inv.op (N.val.map (F.map (G.map h)).op y) =
            N.val.map h.left.op (N.val.map (e.app Q₂).inv.op y) := by
        intro y
        have h1 := PresheafOfModules.map_comp_apply N.val (F.map (G.map h)).op (e.app Q₁).inv.op y
        have h2 := PresheafOfModules.map_comp_apply N.val (e.app Q₂).inv.op h.left.op y
        rw [← op_comp] at h1 h2
        exact h1.symm.trans
          ((congrArg (fun k : Q₁.left ⟶ F.obj (G.obj Q₂) => N.val.map k.op y) hnat_inv).trans h2)
      rw [hM_step, hψ_nat (G.map h), hN_step] }⟩

/-- Explicit evaluation formula for `sliceHomOfPostcomp` on sections. -/
theorem sliceHomOfPostcomp_apply
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V : Scheme.{u}}
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hc : (etalePostcompFunctor v hv).IsContinuous
      (etaleTopology (schemeStack V).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor))
    (C : P(S, schemeStack V; E[v, hS, DM[V]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor v hv)
          (etalePostcompRingCatIso hS DM[V] v hv).hom)
    (M N : Mod[S])
    (g : (P(S, schemeStack V; E[v, hS, DM[V]])).obj M ⟶
      (P(S, schemeStack V; E[v, hS, DM[V]])).obj N)
    (Q : Over (⟨AlgSpace.ofScheme.obj V, v, hv⟩ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor))
    (x : M.val.obj (op Q.left)) :
    ((sliceHomOfPostcomp hS v hv hc C M N g).val.app (op Q)) x =
      N.val.map (((sliceForgetPostcompIso hS v hv).choose.app Q).inv).op
        ((C.hom.app N).val.app (op ((sliceForgetFunctor hS ⟨AlgSpace.ofScheme.obj V, v, hv⟩).obj Q))
          (g.val.app (op ((sliceForgetFunctor hS ⟨AlgSpace.ofScheme.obj V, v, hv⟩).obj Q))
            ((C.inv.app M).val.app (op ((sliceForgetFunctor hS ⟨AlgSpace.ofScheme.obj V, v, hv⟩).obj Q))
              (M.val.map (((sliceForgetPostcompIso hS v hv).choose.app Q).hom).op x)))) := by
  rfl

/-- If a global module morphism `t : M ⟶ N` restricts over `Z` to `sliceHomOfPostcomp ... g`,
then `P(v).map t = g`. -/
theorem sliceHomOfPostcomp_pullback_eq
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V : Scheme.{u}}
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hc : (etalePostcompFunctor v hv).IsContinuous
      (etaleTopology (schemeStack V).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor))
    (C : P(S, schemeStack V; E[v, hS, DM[V]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor v hv)
          (etalePostcompRingCatIso hS DM[V] v hv).hom)
    (M N : Mod[S])
    (g : (P(S, schemeStack V; E[v, hS, DM[V]])).obj M ⟶
      (P(S, schemeStack V; E[v, hS, DM[V]])).obj N)
    (t : M ⟶ N)
    (ht : t.over ⟨AlgSpace.ofScheme.obj V, v, hv⟩ = sliceHomOfPostcomp hS v hv hc C M N g) :
    (P(S, schemeStack V; E[v, hS, DM[V]])).map t = g := by
  let Z : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj V, v, hv⟩
  let F := etalePostcompFunctor v hv
  have : F.IsContinuous (etaleTopology (ofAlgSpace (AlgSpace.ofScheme.obj V)).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor) := hc
  let G := sliceForgetFunctor hS Z
  let ringIso := etalePostcompRingCatIso hS DM[V] v hv
  let ψ : (SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).obj M ⟶
      (SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).obj N :=
    C.inv.app M ≫ g ≫ C.hom.app N
  let e : G ⋙ F ≅ Over.forget Z := (sliceForgetPostcompIso hS v hv).choose
  have hpush_eq :
      (SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).map t = ψ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Wop
    induction Wop with | op W' =>
    ext x
    let Q : Over Z := Over.mk (sliceChartArrow hS Z W')
    have hF_W : F.obj W' = Q.left := etalePostcompFunctor_obj v hv W'
    -- `G.obj Q` has `V = W'.V` and `v = ofPresheafHom (sliceMap W').hom`, isomorphic to `W'`.
    have hW'_iso : ∃ u : W' ≅ G.obj Q, F.map u.hom ≫ (e.app Q).hom = eqToHom hF_W := by
      have hα_of : ∀ {X : StackInGroupoids.{u}} {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (k : A ⟶ B) (T : Scheme.{u}ᵒᵖ) (y : A.V.obj.obj T),
          (EtaleSiteHom.α k T y).hom = (k.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := by
        intro X A B k T y
        change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp k.iso ⟨T⟩)).hom).app _ = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have hdisc_sub : ∀ {T : Scheme.{u}ᵒᵖ} {a b : (schemeStack V).toSchPseudofunctor.obj ⟨T⟩}
          (f g : a ⟶ b), f = g := by
        intro T a b f g; rcases f with ⟨hf⟩; rcases g with ⟨hg⟩; rfl
      let isoW : Cell(ofAlgSpace W'.V, schemeStack V; (G.obj Q).v, W'.v) :=
        mapNatTransHomOfStrongTransIso W'.v
      let idW' : EtaleSiteHom W' W' := 𝟙 W'
      let idGQ : EtaleSiteHom (G.obj Q) (G.obj Q) := 𝟙 (G.obj Q)
      let u_hom : W' ⟶ G.obj Q := ⟨𝟙 W'.V, isoW.symm ≪≫ idGQ.iso⟩
      let u_inv : G.obj Q ⟶ W' := ⟨𝟙 W'.V, isoW ≪≫ idW'.iso⟩
      have hu_hl : u_hom ≫ u_inv = 𝟙 W' :=
        EtaleSiteHom.ext_α (Category.id_comp _) (fun _ _ => heq_of_eq (hdisc_sub _ _))
      have hu_lh : u_inv ≫ u_hom = 𝟙 (G.obj Q) :=
        EtaleSiteHom.ext_α (Category.id_comp _) (fun _ _ => heq_of_eq (hdisc_sub _ _))
      refine ⟨⟨u_hom, u_inv, hu_hl, hu_lh⟩, ?_⟩
      have heQ : (e.app Q).hom = etalePostcompSectionPairToHom hS DM[V] v hv
          (⟨𝟙 Q.left.V, (EtaleSiteHom.iso (𝟙 Q.left)).symm ≪≫ Q.hom.iso⟩ :
            (sectionPairPresheaf v Q.left hS DM[V]).obj (op (G.obj Q))) :=
        (sliceForgetPostcompIso hS v hv).choose_spec Q
      have hF_GQ : F.obj (G.obj Q) =
          ⟨W'.V, (G.obj Q).v.vcomp v,
            compositionRepresentableEtale (G.obj Q).v v (G.obj Q).isEtale hv⟩ :=
        etalePostcompFunctor_obj v hv (G.obj Q)
      have h1_φ : HEq (F.map u_hom).φ (𝟙 W'.V) := etalePostcompFunctor_map_φ v hv u_hom
      have h2_φ : HEq ((e.app Q).hom).φ (𝟙 W'.V) := by
        rw [heQ]
        exact etalePostcompSectionPairToHom_φ_heq hS DM[V] v hv _
      have hcomp_φ : (F.map u_hom ≫ (e.app Q).hom).φ = (eqToHom hF_W).φ := by
        have htr : ∀ {A B : AlgebraicSpaceEtaleObject S.toSchPseudofunctor} (hAB : A = B),
            HEq (eqToHom hAB).φ (𝟙 B.V) := by rintro A _ rfl; rfl
        have hcomp_heq : ∀ {A B C : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
            (f : A ⟶ B) (g : B ⟶ C) {X : AlgSpace.{u}} (hA : A.V = X) (hB : B.V = X) (hC : C.V = X),
            HEq f.φ (𝟙 X) → HEq g.φ (𝟙 X) → HEq (f ≫ g).φ (𝟙 X) := by
          intro A B C f g X hA hB hC hf hg
          cases A; cases B; cases C
          dsimp only at hA hB hC
          subst hA; subst hB; subst hC
          have hf' := eq_of_heq hf
          have hg' := eq_of_heq hg
          exact heq_of_eq (by change f.φ ≫ g.φ = 𝟙 _; rw [hf', hg', Category.id_comp])
        have hA : (F.obj W').V = W'.V := etalePostcompFunctor_obj_underlying v hv W'
        have hB : (F.obj (G.obj Q)).V = W'.V := etalePostcompFunctor_obj_underlying v hv (G.obj Q)
        exact eq_of_heq ((hcomp_heq (F.map u_hom) (e.app Q).hom hA hB rfl h1_φ h2_φ).trans
          (htr hF_W).symm)
      refine EtaleSiteHom.ext_α hcomp_φ (fun T y => ?_)
      rw [EtaleSiteHom.comp_α_hom]
      have hA_W : (F.obj W').V = W'.V := etalePostcompFunctor_obj_underlying v hv W'
      have hA_GQ : (F.obj (G.obj Q)).V = W'.V := etalePostcompFunctor_obj_underlying v hv (G.obj Q)
      let y0 : W'.V.obj.obj T := (eqToHom hA_W).hom.app T y
      have hy_heq : HEq y y0 := by
        have hgen : ∀ {X Y : AlgSpace.{u}} (hXY : X = Y) (z : X.obj.obj T),
            HEq z ((eqToHom hXY).hom.app T z) := by
          rintro X _ rfl z; rw [eqToHom_refl]; rfl
        exact hgen hA_W y
      have hpt_heq : HEq ((F.map u_hom).φ.hom.app T y) y0 := by
        have hgen : ∀ {X₁ Y₁ : AlgSpace.{u}} (hX : X₁ = W'.V) (hY : Y₁ = W'.V)
            (f : X₁ ⟶ Y₁) (z : X₁.obj.obj T), HEq f (𝟙 W'.V) → HEq z y0 →
            HEq (f.hom.app T z) y0 := by
          rintro X₁ Y₁ rfl rfl f z hf hz; rw [eq_of_heq hf, eq_of_heq hz]; rfl
        exact hgen hA_W hA_GQ (F.map u_hom).φ y h1_φ hy_heq
      have hpt2_eq : ((e.app Q).hom).φ.hom.app T ((F.map u_hom).φ.hom.app T y) = y0 := by
        have hgen : ∀ {X₁ : AlgSpace.{u}} (hX : X₁ = W'.V) (f : X₁ ⟶ W'.V) (z : X₁.obj.obj T),
            HEq f (𝟙 W'.V) → HEq z y0 → f.hom.app T z = y0 := by
          rintro X₁ rfl f z hf hz; rw [eq_of_heq hf, eq_of_heq hz]; rfl
        exact hgen hA_GQ ((e.app Q).hom).φ _ h2_φ hpt_heq
      have hdom : ((F.obj W').v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y)) =
          (Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)) := by
        have hgen : ∀ {A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
            (hAU : A = Q.left) (z : A.V.obj.obj T), HEq z y0 →
            (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z)) =
              (Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)) := by
          rintro A rfl z hz; rw [eq_of_heq hz]
        exact hgen hF_W y hy_heq
      have hcod : ((F.obj (G.obj Q)).v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((F.map u_hom).φ.hom.app T y))) =
          (Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)) := by
        have hgen : ∀ {B : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
            (hBU : B = ⟨W'.V, (G.obj Q).v.vcomp v,
              compositionRepresentableEtale (G.obj Q).v v (G.obj Q).isEtale hv⟩)
            (z : B.V.obj.obj T), HEq z y0 →
            (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z)) =
              (v.app ⟨T⟩).toFunctor.obj (((G.obj Q).v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0))) := by
          rintro B rfl z hz; rw [eq_of_heq hz]; rfl
        exact hgen hF_GQ _ hpt_heq
      have hcod2 : (Q.left.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (((e.app Q).hom).φ.hom.app T ((F.map u_hom).φ.hom.app T y)))) =
          (Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)) := by
        rw [hpt2_eq]
      have hα_u : HEq (EtaleSiteHom.α (F.map u_hom) T y).hom
          (𝟙 ((Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)))) := by
        have hiso_hom : ∀ {C : Type (u + 1)} [Category.{u} C] {a b a' b' : C}
            {i : a ≅ b} {j : a' ≅ b'}, a = a' → b = b' → HEq i j → HEq i.hom j.hom := by
          rintro _ _ _ _ _ _ _ _ rfl rfl h; cases eq_of_heq h; rfl
        have h0_iso := etalePostcompFunctor_map_α_heq v hv u_hom T y
        have h0 := hiso_hom hdom hcod h0_iso
        have hα_u_id : (EtaleSiteHom.α u_hom T y0).hom =
            𝟙 ((W'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0))) :=
          hdisc_sub _ _
        refine h0.trans (heq_of_eq ?_)
        change (v.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α u_hom T y0).hom = _
        rw [hα_u_id, CategoryTheory.Functor.map_id]
        rfl
      have hα_eQ : HEq (EtaleSiteHom.α (e.app Q).hom T ((F.map u_hom).φ.hom.app T y)).hom
          (𝟙 ((Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)))) := by
        have h2 := etalePostcompSectionPairToHom_iso_hom_heq hS DM[V] v hv
          (⟨𝟙 Q.left.V, (EtaleSiteHom.iso (𝟙 Q.left)).symm ≪≫ Q.hom.iso⟩ :
            (sectionPairPresheaf v Q.left hS DM[V]).obj (op (G.obj Q)))
        have h2_iso : HEq ((e.app Q).hom).iso.hom
            ((Q.hom.iso.symm ≪≫ (EtaleSiteHom.iso (𝟙 Q.left))).hom) := by
          rw [heQ]; exact h2
        let A₀ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
          ⟨W'.V, (G.obj Q).v.vcomp v,
            compositionRepresentableEtale (G.obj Q).v v (G.obj Q).isEtale hv⟩
        have htr : ∀ {A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
            (hA : A = A₀) (k : A ⟶ Q.left) (z : A.V.obj.obj T),
            HEq z y0 → HEq k.φ (𝟙 W'.V) →
            HEq k.iso.hom ((Q.hom.iso.symm ≪≫ (EtaleSiteHom.iso (𝟙 Q.left))).hom) →
            HEq (EtaleSiteHom.α k T z).hom
              (𝟙 ((Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)))) := by
          rintro A rfl k z hz hφ hk
          subst hz
          cases k with | mk φ₀ iso₀ =>
          have hφ' : φ₀ = 𝟙 W'.V := eq_of_heq hφ
          subst hφ'
          have hk' : iso₀.hom = (Q.hom.iso.symm ≪≫ (EtaleSiteHom.iso (𝟙 Q.left))).hom := eq_of_heq hk
          have h1 : (EtaleSiteHom.α ({ φ := 𝟙 W'.V, iso := iso₀ } : A₀ ⟶ Q.left) T y0).hom =
              (Q.hom.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y0)) ≫
                (EtaleSiteHom.α (𝟙 Q.left) T y0).hom := by
            rw [hα_of ({ φ := 𝟙 W'.V, iso := iso₀ } : A₀ ⟶ Q.left) T y0, hk', hα_of (𝟙 Q.left) T y0]; rfl
          rw [h1, etaleSiteHom_id_α_gen Q.left T y0, Category.comp_id]
          have hinv : (Q.hom.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y0)) =
              (Q.hom.α T y0).inv := by
            change _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q.hom.iso ⟨T⟩)).inv).app _
            rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
          rw [hinv]
          have hqi : (Q.hom.α T y0).inv = 𝟙 _ := by
            have hq : (Q.hom.α T y0).hom = 𝟙 _ := by
              change (EtaleSiteHom.α (sliceChartArrow hS Z W') T y0).hom = _
              rw [hα_of (sliceChartArrow hS Z W') T y0]; rfl
            have hc' := (Q.hom.α T y0).hom_inv_id
            rw [hq, Category.id_comp] at hc'
            exact hc'
          exact heq_of_eq hqi
        exact htr hF_GQ (e.app Q).hom _ hpt_heq h2_φ h2_iso
      have hα_eqToHom : HEq (EtaleSiteHom.α (eqToHom hF_W) T y).hom
          (𝟙 ((Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)))) := by
        have htr : ∀ {A B : AlgebraicSpaceEtaleObject S.toSchPseudofunctor} (hAB : A = B)
            (z : A.V.obj.obj T) (z0 : B.V.obj.obj T), HEq z z0 →
            HEq (EtaleSiteHom.α (eqToHom hAB) T z).hom
              (𝟙 ((B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z0)))) := by
          rintro A _ rfl z z0 hz
          subst hz
          rw [eqToHom_refl, etaleSiteHom_id_α_gen]
        exact htr hF_W y y0 hy_heq
      have hcomp_id : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c d : C}
          (ha : a = d) (hb : b = d) (hc : c = d) (f : a ⟶ b) (g : b ⟶ c),
          HEq f (𝟙 d) → HEq g (𝟙 d) → HEq (f ≫ g) (𝟙 d) := by
        rintro _ _ _ _ _ _ rfl rfl rfl f g hf hg
        rw [eq_of_heq hf, eq_of_heq hg, Category.id_comp]
      exact (hcomp_id hdom hcod hcod2 _ _ hα_u hα_eQ).trans hα_eqToHom.symm
    obtain ⟨u, hu⟩ := hW'_iso
    have ht_Q := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun k => k.val.app (op Q)) ht)) (M.val.map (eqToHom hF_W.symm).op x)
    have ht_nat : t.val.app (op (F.obj W')) x =
        N.val.map (eqToHom hF_W).op (t.val.app (op Q.left) (M.val.map (eqToHom hF_W.symm).op x)) := by
      have hn : t.val.app (op (F.obj W')) (M.val.map (eqToHom hF_W).op (M.val.map (eqToHom hF_W.symm).op x)) =
          N.val.map (eqToHom hF_W).op (t.val.app (op Q.left) (M.val.map (eqToHom hF_W.symm).op x)) :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (t.val.naturality (eqToHom hF_W).op)) (M.val.map (eqToHom hF_W.symm).op x)
      have hmap_id : M.val.map (eqToHom hF_W).op (M.val.map (eqToHom hF_W.symm).op x) = x := by
        rw [← PresheafOfModules.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          M.val.map_id]; rfl
      rw [hmap_id] at hn
      exact hn
    have hψ_nat_u : (ψ.val.app (op (G.obj Q))) (M.val.map (F.map u.inv).op x) =
        N.val.map (F.map u.inv).op ((ψ.val.app (op W')) x) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ.val.naturality u.inv.op)) x
    have htr_M : (e.app Q).hom ≫ eqToHom hF_W.symm = F.map u.inv := by
      have h1 : F.map u.inv ≫ eqToHom hF_W = (e.app Q).hom := by
        rw [← hu, ← Category.assoc, ← F.map_comp, u.inv_hom_id, F.map_id, Category.id_comp]
      rw [← h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have htr_N : eqToHom hF_W ≫ (e.app Q).inv ≫ F.map u.inv = 𝟙 (F.obj W') := by
      rw [← hu, Category.assoc, ← Category.assoc (e.app Q).hom, Iso.hom_inv_id, Category.id_comp,
        ← F.map_comp, u.hom_inv_id, F.map_id]
    change t.val.app (op (F.obj W')) x = ψ.val.app (op W') x
    rw [ht_nat]
    change N.val.map (eqToHom hF_W).op ((t.over Z).val.app (op Q) (M.val.map (eqToHom hF_W.symm).op x)) = _
    rw [ht_Q, sliceHomOfPostcomp_apply hS v hv hc C M N g Q _]
    change N.val.map (eqToHom hF_W).op (N.val.map (e.app Q).inv.op
      ((ψ.val.app (op (G.obj Q))) (M.val.map (e.app Q).hom.op (M.val.map (eqToHom hF_W.symm).op x)))) = _
    have hM_tr : M.val.map (e.app Q).hom.op (M.val.map (eqToHom hF_W.symm).op x) =
        M.val.map (F.map u.inv).op x := by
      have h1 := PresheafOfModules.map_comp_apply M.val (eqToHom hF_W.symm).op (e.app Q).hom.op x
      rw [← op_comp, htr_M] at h1
      exact h1.symm
    rw [hM_tr, hψ_nat_u]
    have hN_tr : ∀ z : N.val.obj (op (F.obj W')),
        N.val.map (eqToHom hF_W).op (N.val.map (e.app Q).inv.op (N.val.map (F.map u.inv).op z)) = z := by
      intro z
      have h1 := PresheafOfModules.map_comp_apply N.val (F.map u.inv).op (e.app Q).inv.op z
      have h2 := PresheafOfModules.map_comp_apply N.val ((e.app Q).inv ≫ F.map u.inv).op (eqToHom hF_W).op z
      rw [← op_comp] at h1 h2
      exact (congrArg (N.val.map (eqToHom hF_W).op) h1.symm).trans
        (h2.symm.trans ((congrArg (fun k : F.obj W' ⟶ F.obj W' => N.val.map k.op z) htr_N).trans
          (by rw [op_id, N.val.map_id]; rfl)))
    exact hN_tr _
  have hnat := C.hom.naturality t
  change (P(S, schemeStack V; E[v, hS, DM[V]])).map t ≫ C.hom.app N =
    C.hom.app M ≫ (SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).map t at hnat
  rw [hpush_eq] at hnat
  dsimp only [ψ] at hnat
  rw [Iso.hom_inv_id_app_assoc] at hnat
  exact (cancel_mono (C.hom.app N)).mp hnat

/-- Construct the chart isomorphism and compatible section pairs for `sliceHomOfPostcomp_compat`. -/
theorem sliceHomOfPostcomp_compat_pairs
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V_U V_W : Scheme.{u}}
    (v_U : StackInGroupoids.Hom (schemeStack V_U) S)
    (hv_U : IsRepresentableWith (HoldsViaSome @Etale) v_U)
    (v_W : StackInGroupoids.Hom (schemeStack V_W) S)
    (hv_W : IsRepresentableWith (HoldsViaSome @Etale) v_W)
    (k : (⟨AlgSpace.ofScheme.obj V_W, v_W, hv_W⟩ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) ⟶
      ⟨AlgSpace.ofScheme.obj V_U, v_U, hv_U⟩)
    (m : V_W ⟶ V_U) (hm : yoneda.map m = k.φ.hom)
    (hm_et : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap m))
    (γ : Cell(schemeStack V_W, S; (schemeStackMap m).vcomp v_U, v_W))
    (hγ : γ.hom = (eqToIso (by rw [HodgeAtoms.schemeStackMap_def, hm]; rfl) ≪≫ k.iso.symm).hom)
    (Q : Over (⟨AlgSpace.ofScheme.obj V_W, v_W, hv_W⟩ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)) :
    let Z_U : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj V_U, v_U, hv_U⟩
    let Z_W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj V_W, v_W, hv_W⟩
    let Q_U : Over Z_U := Over.mk (Q.hom ≫ k)
    let F_U := etalePostcompFunctor v_U hv_U
    let W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor :=
      (sliceForgetFunctor hS Z_W).obj Q
    let U'_raw : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor :=
      ⟨W'.V, W'.v.vcomp (schemeStackMap m),
        compositionRepresentableEtale W'.v (schemeStackMap m) W'.isEtale hm_et⟩
    let W_U : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor :=
      (sliceForgetFunctor hS Z_U).obj Q_U
    let e_U := (sliceForgetPostcompIso hS v_U hv_U).choose.app Q_U
    let idQ : EtaleSiteHom Q.left Q.left := 𝟙 Q.left
    let p_W : (sectionPairPresheaf v_W Q.left hS DM[V_W]).obj (op W') :=
      ⟨𝟙 Q.left.V, idQ.iso.symm ≪≫ Q.hom.iso⟩
    let idUr : EtaleSiteHom U'_raw U'_raw := 𝟙 U'_raw
    let t_m : (sectionPairPresheaf (schemeStackMap m) U'_raw DM[V_U] DM[V_W]).obj (op W') :=
      ⟨𝟙 Q.left.V, idUr.iso.symm⟩
    ∃ (u : U'_raw ≅ W_U) (s_U : (sectionPairPresheaf v_U Q.left hS DM[V_U]).obj (op U'_raw)),
      etalePostcompSectionPairToHom hS DM[V_U] v_U hv_U s_U = F_U.map u.hom ≫ e_U.hom ∧
      (⟨(etaleCompositeSectionPair v_U (schemeStackMap m) hS DM[V_U] DM[V_W] Q.left U'_raw W' s_U t_m).1,
        (etaleCompositeSectionPair v_U (schemeStackMap m) hS DM[V_U] DM[V_W] Q.left U'_raw W' s_U t_m).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ⟩ :
        (sectionPairPresheaf v_W Q.left hS DM[V_W]).obj (op W')) = p_W ∧
      etalePostcompSectionPairToHom DM[V_U] DM[V_W] (schemeStackMap m) hm_et t_m =
        eqToHom (etalePostcompFunctor_obj (schemeStackMap m) hm_et W') := by
  intro Z_U Z_W Q_U F_U W' U'_raw W_U e_U idQ p_W idUr t_m
  let hU : IsDeligneMumford (schemeStack V_U) := DM[V_U]
  let hW : IsDeligneMumford (schemeStack V_W) := DM[V_W]
  let p_U : (sectionPairPresheaf v_U Q.left hS hU).obj (op W_U) :=
    ⟨𝟙 Q.left.V, idQ.iso.symm ≪≫ (Q.hom ≫ k).iso⟩
  have he_U_eq : e_U.hom = etalePostcompSectionPairToHom hS hU v_U hv_U p_U :=
    (sliceForgetPostcompIso hS v_U hv_U).choose_spec Q_U
  have hα_of : ∀ {X : StackInGroupoids.{u}} {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (g : A ⟶ B) (T : Scheme.{u}ᵒᵖ) (y : A.V.obj.obj T),
      (EtaleSiteHom.α g T y).hom = (g.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := by
    intro X A B g T y
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp g.iso ⟨T⟩)).hom).app _ = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hdisc_sub : ∀ {T : Scheme.{u}ᵒᵖ} {a b : (schemeStack V_U).toSchPseudofunctor.obj ⟨T⟩}
      (f g : a ⟶ b), f = g := by
    intro T a b f g; rcases f with ⟨hf⟩; rcases g with ⟨hg⟩; rfl
  have hcomp_v : Cell(ofAlgSpace Q.left.V, schemeStack V_U; U'_raw.v, W_U.v) := by
    have hm' : schemeStackMap m = CategoryTheory.Pseudofunctor.ofPresheafMap k.φ.hom := by
      rw [HodgeAtoms.schemeStackMap_def, hm]
    change Cell(ofAlgSpace Q.left.V, schemeStack V_U;
      (CategoryTheory.Pseudofunctor.ofPresheafMap Q.hom.φ.hom).vcomp (schemeStackMap m),
      CategoryTheory.Pseudofunctor.ofPresheafMap (Q.hom.φ ≫ k.φ).hom)
    rw [hm']
    exact (CategoryTheory.Pseudofunctor.ofPresheafMapComp Q.hom.φ.hom k.φ.hom).symm
  let idWU : EtaleSiteHom W_U W_U := 𝟙 W_U
  let u_hom : U'_raw ⟶ W_U := ⟨𝟙 Q.left.V, hcomp_v ≪≫ idWU.iso⟩
  let u_inv : W_U ⟶ U'_raw := ⟨𝟙 Q.left.V, hcomp_v.symm ≪≫ idUr.iso⟩
  have hu_hl : u_hom ≫ u_inv = 𝟙 U'_raw :=
    EtaleSiteHom.ext_α (Category.id_comp _) (fun _ _ => heq_of_eq (hdisc_sub _ _))
  have hu_lh : u_inv ≫ u_hom = 𝟙 W_U :=
    EtaleSiteHom.ext_α (Category.id_comp _) (fun _ _ => heq_of_eq (hdisc_sub _ _))
  let u : U'_raw ≅ W_U := ⟨u_hom, u_inv, hu_hl, hu_lh⟩
  let wvU : (ofAlgSpace Q.left.V).toSchPseudofunctor ⟶ (schemeStack V_U).toSchPseudofunctor := W_U.v
  let urv : (ofAlgSpace Q.left.V).toSchPseudofunctor ⟶ (schemeStack V_U).toSchPseudofunctor := U'_raw.v
  let vU' : (schemeStack V_U).toSchPseudofunctor ⟶ S.toSchPseudofunctor := v_U
  let hcomp_v_iso : urv ≅ wvU := hcomp_v
  let s_U : (sectionPairPresheaf v_U Q.left hS hU).obj (op U'_raw) :=
    ⟨𝟙 Q.left.V,
      idQ.iso.symm ≪≫ (Q.hom ≫ k).iso ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcomp_v_iso.symm vU'⟩
  have htm_eq : etalePostcompSectionPairToHom hU hW (schemeStackMap m) hm_et t_m =
      eqToHom (etalePostcompFunctor_obj (schemeStackMap m) hm_et W') := by
    have hU'_eq := etalePostcompFunctor_obj (schemeStackMap m) hm_et W'
    have h1 := etalePostcompSectionPairToHom_φ_heq hU hW (schemeStackMap m) hm_et t_m
    have h2 := etalePostcompSectionPairToHom_iso_hom_heq hU hW (schemeStackMap m) hm_et t_m
    have hgen : ∀ {A B : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor}
        (hAB : A = B) (k_to : A ⟶ B),
        HEq k_to.φ (𝟙 B.V) → HEq k_to.iso.hom (EtaleSiteHom.iso (𝟙 B)).hom →
        k_to = eqToHom hAB := by
      rintro A _ rfl k_to hφ hiso
      rw [eqToHom_refl]
      cases k_to with | mk φ₀ iso₀ =>
      dsimp only at hφ hiso
      have hφ' : φ₀ = 𝟙 A.V := eq_of_heq hφ
      subst hφ'
      have hiso' : iso₀ = (EtaleSiteHom.iso (𝟙 A)) := Iso.ext (eq_of_heq hiso)
      cases hiso'
      rfl
    exact hgen hU'_eq _ h1 h2
  have hFU_raw : F_U.obj U'_raw =
      ⟨Q.left.V, U'_raw.v.vcomp v_U,
        compositionRepresentableEtale U'_raw.v v_U U'_raw.isEtale hv_U⟩ :=
    etalePostcompFunctor_obj v_U hv_U U'_raw
  have hFU_WU : F_U.obj W_U =
      ⟨Q.left.V, W_U.v.vcomp v_U,
        compositionRepresentableEtale W_U.v v_U W_U.isEtale hv_U⟩ :=
    etalePostcompFunctor_obj v_U hv_U W_U
  have hsU_hom : etalePostcompSectionPairToHom hS hU v_U hv_U s_U = F_U.map u.hom ≫ e_U.hom := by
    have h1_φ : HEq (etalePostcompSectionPairToHom hS hU v_U hv_U s_U).φ (𝟙 Q.left.V) :=
      etalePostcompSectionPairToHom_φ_heq hS hU v_U hv_U s_U
    have heU_φ : HEq e_U.hom.φ (𝟙 Q.left.V) := by
      rw [he_U_eq]
      exact etalePostcompSectionPairToHom_φ_heq hS hU v_U hv_U p_U
    have h2_φ : HEq (F_U.map u.hom ≫ e_U.hom).φ (𝟙 Q.left.V) := by
      have hFu_φ : HEq (F_U.map u.hom).φ (𝟙 Q.left.V) :=
        etalePostcompFunctor_map_φ v_U hv_U u.hom
      have hcomp_heq : ∀ {A B C : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
          (f : A ⟶ B) (g : B ⟶ C) {X : AlgSpace.{u}} (hA : A.V = X) (hB : B.V = X) (hC : C.V = X),
          HEq f.φ (𝟙 X) → HEq g.φ (𝟙 X) → HEq (f ≫ g).φ (𝟙 X) := by
        intro A B C f g X hA hB hC hf hg
        cases A; cases B; cases C
        dsimp only at hA hB hC
        subst hA; subst hB; subst hC
        have hf' := eq_of_heq hf
        have hg' := eq_of_heq hg
        exact heq_of_eq (by change f.φ ≫ g.φ = 𝟙 _; rw [hf', hg', Category.id_comp])
      exact hcomp_heq (F_U.map u.hom) e_U.hom
        (etalePostcompFunctor_obj_underlying v_U hv_U U'_raw)
        (etalePostcompFunctor_obj_underlying v_U hv_U W_U) rfl hFu_φ heU_φ
    refine EtaleSiteHom.ext_α (eq_of_heq (h1_φ.trans h2_φ.symm)) (fun T y' => ?_)
    rw [EtaleSiteHom.comp_α_hom]
    have hA_U : (F_U.obj U'_raw).V = Q.left.V := etalePostcompFunctor_obj_underlying v_U hv_U U'_raw
    let y0 : Q.left.V.obj.obj T := (eqToHom hA_U).hom.app T y'
    have hy'_heq : HEq y' y0 := by
      have hgen : ∀ {X Y : AlgSpace.{u}} (hXY : X = Y) (z : X.obj.obj T),
          HEq z ((eqToHom hXY).hom.app T z) := by
        rintro X _ rfl z; rw [eqToHom_refl]; rfl
      exact hgen hA_U y'
    have h1_α : HEq (EtaleSiteHom.α (etalePostcompSectionPairToHom hS hU v_U hv_U s_U) T y').hom
        ((v_U.app ⟨T⟩).toFunctor.map ((hcomp_v.hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk y0))) ≫
          ((Q.hom ≫ k).α T y0).inv) := by
      have hiso := etalePostcompSectionPairToHom_iso_hom_heq hS hU v_U hv_U s_U
      let B₀ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
        ⟨Q.left.V, U'_raw.v.vcomp v_U,
          compositionRepresentableEtale U'_raw.v v_U U'_raw.isEtale hv_U⟩
      have htr : ∀ {B : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
          (hB : B = B₀) (g : B ⟶ Q.left) (z : B.V.obj.obj T),
          HEq z y0 → HEq g.φ (𝟙 Q.left.V) → HEq g.iso.hom s_U.2.inv →
          HEq (EtaleSiteHom.α g T z).hom
            ((v_U.app ⟨T⟩).toFunctor.map ((hcomp_v.hom.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk y0))) ≫
              ((Q.hom ≫ k).α T y0).inv) := by
        rintro B rfl g z hz hφ hg
        subst hz
        cases g with | mk φ₀ iso₀ =>
        have hφ' : φ₀ = 𝟙 Q.left.V := eq_of_heq hφ
        subst hφ'
        have hg' : iso₀.hom = s_U.2.inv := eq_of_heq hg
        rw [hα_of ({ φ := 𝟙 Q.left.V, iso := iso₀ } : B₀ ⟶ Q.left) T y0, hg']
        dsimp only [s_U, Iso.trans_inv, Bicategory.whiskerRightIso_inv, Iso.symm_inv]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app]
        have hid : (idQ.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y0)) = 𝟙 _ := by
          rw [← hα_of (𝟙 Q.left) T y0, etaleSiteHom_id_α_gen]
        rw [hid, Category.comp_id]
        have hinv : ((Q.hom ≫ k).iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y0)) =
            ((Q.hom ≫ k).α T y0).inv := by
          change _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Q.hom ≫ k).iso ⟨T⟩)).inv).app _
          rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        rw [hinv]
        rfl
      exact htr hFU_raw _ y' hy'_heq h1_φ hiso
    have hpt_heq : HEq ((F_U.map u_hom).φ.hom.app T y') y0 := by
      have h1_u := etalePostcompFunctor_map_φ v_U hv_U u_hom
      have hgen : ∀ {X₁ Y₁ : AlgSpace.{u}} (hX : X₁ = Q.left.V) (hY : Y₁ = Q.left.V)
          (f : X₁ ⟶ Y₁) (z : X₁.obj.obj T), HEq f (𝟙 Q.left.V) → HEq z y0 →
          HEq (f.hom.app T z) y0 := by
        rintro X₁ Y₁ rfl rfl f z hf hz; rw [eq_of_heq hf, eq_of_heq hz]; rfl
      exact hgen hA_U (etalePostcompFunctor_obj_underlying v_U hv_U W_U) (F_U.map u_hom).φ y' h1_u hy'_heq
    have hdom_a : ((F_U.obj U'_raw).v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y')) =
        (v_U.app ⟨T⟩).toFunctor.obj ((U'_raw.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0))) := by
      have hgen : ∀ {A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
          (hAU : A = ⟨Q.left.V, U'_raw.v.vcomp v_U,
            compositionRepresentableEtale U'_raw.v v_U U'_raw.isEtale hv_U⟩)
          (z : A.V.obj.obj T), HEq z y0 →
          (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z)) =
            (v_U.app ⟨T⟩).toFunctor.obj ((U'_raw.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0))) := by
        rintro A rfl z hz; rw [eq_of_heq hz]; rfl
      exact hgen hFU_raw y' hy'_heq
    have hcod_a : ((F_U.obj W_U).v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((F_U.map u_hom).φ.hom.app T y'))) =
        (v_U.app ⟨T⟩).toFunctor.obj ((W_U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0))) := by
      have hgen : ∀ {B : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
          (hBU : B = ⟨Q.left.V, W_U.v.vcomp v_U,
            compositionRepresentableEtale W_U.v v_U W_U.isEtale hv_U⟩)
          (z : B.V.obj.obj T), HEq z y0 →
          (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z)) =
            (v_U.app ⟨T⟩).toFunctor.obj ((W_U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0))) := by
        rintro B rfl z hz; rw [eq_of_heq hz]; rfl
      exact hgen hFU_WU _ hpt_heq
    have hcod_b : (Q.left.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (e_U.hom.φ.hom.app T ((F_U.map u_hom).φ.hom.app T y')))) =
        (Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y0)) := by
      have hgen : ∀ {X₁ : AlgSpace.{u}} (hX : X₁ = Q.left.V) (f : X₁ ⟶ Q.left.V)
          (z : X₁.obj.obj T), HEq f (𝟙 Q.left.V) → HEq z y0 → f.hom.app T z = y0 := by
        rintro X₁ rfl f z hf hz; rw [eq_of_heq hf, eq_of_heq hz]; rfl
      exact congrArg (fun t => (Q.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
        (hgen (etalePostcompFunctor_obj_underlying v_U hv_U W_U) e_U.hom.φ _ heU_φ hpt_heq)
    have h2a_α : HEq (EtaleSiteHom.α (F_U.map u_hom) T y').hom
        ((v_U.app ⟨T⟩).toFunctor.map ((hcomp_v.hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk y0)))) := by
      have hiso_hom : ∀ {C : Type (u + 1)} [Category.{u} C] {a b a' b' : C}
          {i : a ≅ b} {j : a' ≅ b'}, a = a' → b = b' → HEq i j → HEq i.hom j.hom := by
        rintro _ _ _ _ _ _ _ _ rfl rfl h; cases eq_of_heq h; rfl
      have h0_iso := etalePostcompFunctor_map_α_heq v_U hv_U u_hom T y'
      have h0 := hiso_hom hdom_a hcod_a h0_iso
      have hu_α : (EtaleSiteHom.α u_hom T y0).hom =
          (hcomp_v.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y0)) :=
        hdisc_sub _ _
      exact h0.trans (heq_of_eq (congrArg (v_U.app ⟨T⟩).toFunctor.map hu_α))
    have h2b_α : HEq (EtaleSiteHom.α e_U.hom T ((F_U.map u_hom).φ.hom.app T y')).hom
        (((Q.hom ≫ k).α T y0).inv) := by
      have heU_iso : HEq e_U.hom.iso.hom p_U.2.inv := by
        rw [he_U_eq]
        exact etalePostcompSectionPairToHom_iso_hom_heq hS hU v_U hv_U p_U
      let B₁ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
        ⟨Q.left.V, W_U.v.vcomp v_U,
          compositionRepresentableEtale W_U.v v_U W_U.isEtale hv_U⟩
      have htr : ∀ {B : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
          (hB : B = B₁) (g : B ⟶ Q.left) (z : B.V.obj.obj T),
          HEq z y0 → HEq g.φ (𝟙 Q.left.V) → HEq g.iso.hom p_U.2.inv →
          HEq (EtaleSiteHom.α g T z).hom (((Q.hom ≫ k).α T y0).inv) := by
        rintro B rfl g z hz hφ hg
        subst hz
        cases g with | mk φ₀ iso₀ =>
        have hφ' : φ₀ = 𝟙 Q.left.V := eq_of_heq hφ
        subst hφ'
        rw [hα_of ({ φ := 𝟙 Q.left.V, iso := iso₀ } : B₁ ⟶ Q.left) T y0, eq_of_heq hg]
        dsimp only [p_U, Iso.trans_inv, Iso.symm_inv]
        erw [Cat.Hom₂.comp_app]
        have hid : (idQ.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y0)) = 𝟙 _ := by
          rw [← hα_of (𝟙 Q.left) T y0, etaleSiteHom_id_α_gen]
        rw [hid, Category.comp_id]
        change HEq (((Q.hom ≫ k).iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y0)))
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Q.hom ≫ k).iso ⟨T⟩)).inv).app _)
        rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      exact htr hFU_WU e_U.hom _ hpt_heq heU_φ heU_iso
    have hcomp_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c a' b' c' : C}
        (ha : a = a') (hb : b = b') (hc : c = c')
        (f : a ⟶ b) (g : b ⟶ c) (f' : a' ⟶ b') (g' : b' ⟶ c'),
        HEq f f' → HEq g g' → HEq (f ≫ g) (f' ≫ g') := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl f g f' g' hf hg
      rw [eq_of_heq hf, eq_of_heq hg]
    exact h1_α.trans (hcomp_heq hdom_a hcod_a hcod_b _ _ _ _ h2a_α h2b_α).symm
  have hs_comp_eq :
      (⟨(etaleCompositeSectionPair v_U (schemeStackMap m) hS hU hW Q.left U'_raw W' s_U t_m).1,
        (etaleCompositeSectionPair v_U (schemeStackMap m) hS hU hW Q.left U'_raw W' s_U t_m).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ⟩ :
        (sectionPairPresheaf v_W Q.left hS hW).obj (op W')) = p_W := by
    have h1 : (etaleCompositeSectionPair v_U (schemeStackMap m) hS hU hW Q.left U'_raw W' s_U t_m).1 =
        𝟙 Q.left.V := by
      rw [etaleCompositeSectionPair_fst]; exact Category.id_comp _
    refine Sigma.ext h1 (heq_of_eq ?_)
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext z
    rcases T with ⟨T⟩
    rcases z with ⟨⟨z⟩⟩
    change ((etaleCompositeSectionPair v_U (schemeStackMap m) hS hU hW Q.left U'_raw W' s_U t_m).2.hom.as.app
          ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)) ≫
        (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ).hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk z))) =
      (p_W.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z))
    rw [etaleCompositeSectionPair_snd_app, Category.assoc]
    have htm2 : (t_m.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)) = 𝟙 _ :=
      hdisc_sub _ _
    rw [htm2]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [s_U, p_W, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app,
      Cat.whiskerLeft_app]
    have hγ_iso : γ = eqToIso (by rw [HodgeAtoms.schemeStackMap_def, hm]; rfl) ≪≫ k.iso.symm :=
      Iso.ext hγ
    rw [Category.assoc, Category.assoc]
    congr 1
    have hQk : ((Q.hom ≫ k).iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)) =
        (Q.hom.α T z).hom ≫ (k.α T (Q.hom.φ.hom.app T z)).hom := by
      rw [← hα_of (Q.hom ≫ k) T z, EtaleSiteHom.comp_α_hom]
    have hQ : (Q.hom.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)) =
        (Q.hom.α T z).hom := (hα_of Q.hom T z).symm
    change ((Q.hom ≫ k).iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)) ≫
        (v_U.app ⟨T⟩).toFunctor.map
          ((hcomp_v_iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z))) ≫
        (γ.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (Q.hom.φ.hom.app T z))) =
      (Q.hom.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z))
    rw [hQk, hQ, Category.assoc]
    have htail :
        (v_U.app ⟨T⟩).toFunctor.map
            ((hcomp_v_iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z))) ≫
          (γ.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (Q.hom.φ.hom.app T z))) =
        (k.α T (Q.hom.φ.hom.app T z)).inv := by
      subst hγ_iso
      have hdisc_inv : (hcomp_v_iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)) =
          eqToHom (by
            have hm_app := congrFun (congrArg (fun η => η.app T) hm) (Q.hom.φ.hom.app T z)
            exact congrArg (fun t => ULift.up (Discrete.mk t)) hm_app.symm) :=
        hdisc_sub _ _
      rw [hdisc_inv, eqToHom_map]
      have h_st_eq : (schemeStackMap m).vcomp v_U =
          (CategoryTheory.Pseudofunctor.ofPresheafMap k.φ.hom).vcomp v_U := by
        rw [HodgeAtoms.schemeStackMap_def, hm]
      have hγ_app :
          (((@eqToIso _ (Pseudofunctor.StrongTrans.homCategory) _ _ h_st_eq) ≪≫ k.iso.symm).hom.as.app
            ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (Q.hom.φ.hom.app T z))) =
          eqToHom (by
            have hm_app := congrFun (congrArg (fun η => η.app T) hm) (Q.hom.φ.hom.app T z)
            exact congrArg (fun t => (v_U.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk t))) hm_app) ≫
          (k.α T (Q.hom.φ.hom.app T z)).inv := by
        have hcomp : (((@eqToIso _ (Pseudofunctor.StrongTrans.homCategory) _ _ h_st_eq) ≪≫
              k.iso.symm).hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (Q.hom.φ.hom.app T z))) =
            (((@eqToIso _ (Pseudofunctor.StrongTrans.homCategory) _ _ h_st_eq).hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (Q.hom.φ.hom.app T z)))) ≫
            ((k.iso.symm.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (Q.hom.φ.hom.app T z)))) := rfl
        have h1 : ((@eqToIso _ (Pseudofunctor.StrongTrans.homCategory) _ _ h_st_eq).hom.as.app
              ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (Q.hom.φ.hom.app T z))) =
            eqToHom (by
              have hm_app := congrFun (congrArg (fun η => η.app T) hm) (Q.hom.φ.hom.app T z)
              exact congrArg (fun t => (v_U.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk t))) hm_app) := by
          have h_eq : ∀ {A B : (schemeStack V_W).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
              (hAB : A = B) (w : (schemeStack V_W).toSchPseudofunctor.obj ⟨T⟩),
              ((@eqToIso _ (Pseudofunctor.StrongTrans.homCategory) A B hAB).hom.as.app ⟨T⟩).toNatTrans.app w =
                eqToHom (by rw [hAB]) := by
            rintro A _ rfl w; rfl
          exact h_eq h_st_eq _
        have h2 : (k.iso.symm.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (Q.hom.φ.hom.app T z))) =
            (k.α T (Q.hom.φ.hom.app T z)).inv := by
          change _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp k.iso ⟨T⟩)).inv).app _
          rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
          rfl
        rw [hcomp, h1, h2]
      rw [hγ_app, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [htail, Iso.hom_inv_id, Category.comp_id]
  exact ⟨u, s_U, hsU_hom, hs_comp_eq, htm_eq⟩

/-- Action of the inverse composite-and-two-cell module pullback comparison isomorphism on
`etaleSectionPullback` for a pasted section pair. -/
theorem sliceHomOfPostcomp_compat_mu_inv
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V_U V_W : Scheme.{u}}
    (v_U : StackInGroupoids.Hom (schemeStack V_U) S)
    (v_W : StackInGroupoids.Hom (schemeStack V_W) S)
    (m : V_W ⟶ V_U)
    (γ : Cell(schemeStack V_W, S; (schemeStackMap m).vcomp v_U, v_W))
    (Q_left : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U'_raw : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
    (s_U : (sectionPairPresheaf v_U Q_left hS DM[V_U]).obj (op U'_raw))
    (t_m : (sectionPairPresheaf (schemeStackMap m) U'_raw DM[V_U] DM[V_W]).obj (op W'))
    (p_W : (sectionPairPresheaf v_W Q_left hS DM[V_W]).obj (op W'))
    (hs_comp_eq :
      (⟨(etaleCompositeSectionPair v_U (schemeStackMap m) hS DM[V_U] DM[V_W] Q_left U'_raw W' s_U t_m).1,
        (etaleCompositeSectionPair v_U (schemeStackMap m) hS DM[V_U] DM[V_W] Q_left U'_raw W' s_U t_m).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ⟩ :
        (sectionPairPresheaf v_W Q_left hS DM[V_W]).obj (op W')) = p_W)
    (A : Mod[S]) (a : A.val.obj (op Q_left)) :
    let μ := (etaleModuleCompIso v_U (schemeStackMap m) hS DM[V_U] DM[V_W]).symm ≪≫
      etaleModuleTwoIso γ hS DM[V_W]
    (μ.inv.app A).val.app (op W') (etaleSectionPullback v_W hS DM[V_W] A Q_left W' p_W a) =
      etaleSectionPullback (schemeStackMap m) DM[V_U] DM[V_W]
        ((P(S, schemeStack V_U; E[v_U, hS, DM[V_U]])).obj A) U'_raw W' t_m
        (etaleSectionPullback v_U hS DM[V_U] A Q_left U'_raw s_U a) := by
  intro μ
  let hU : IsDeligneMumford (schemeStack V_U) := DM[V_U]
  let hW : IsDeligneMumford (schemeStack V_W) := DM[V_W]
  let s_raw := etaleCompositeSectionPair v_U (schemeStackMap m) hS hU hW Q_left U'_raw W' s_U t_m
  have hs_pW : (⟨s_raw.1, s_raw.2 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ⟩ :
      (sectionPairPresheaf v_W Q_left hS hW).obj (op W')) = p_W := hs_comp_eq
  have hs_eq : (⟨p_W.1, p_W.2 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ.symm⟩ :
      (sectionPairPresheaf ((schemeStackMap m).vcomp v_U) Q_left hS hW).obj (op W')) = s_raw := by
    rw [← hs_pW]
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom]
    rw [Category.assoc]
    have hcancel :
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ).hom ≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ.symm).hom = 𝟙 _ := by
      change (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ).hom ≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ).inv = 𝟙 _
      exact Iso.hom_inv_id _
    rw [hcancel]
    exact Category.comp_id _
  have htwo := etaleSectionPullback_twoIso hS hW γ A Q_left W' p_W a
  rw [hs_eq] at htwo
  have htwo_inv :
      ((etaleModuleTwoIso γ hS hW).inv.app A).val.app (op W')
          (etaleSectionPullback v_W hS hW A Q_left W' p_W a) =
        etaleSectionPullback ((schemeStackMap m).vcomp v_U) hS hW A Q_left W' s_raw a := by
    rw [← htwo, etaleModuleTwoIso_eq γ hS hW]
    exact sheafOfModules_iso_hom_inv_apply
      ((Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hS hW γ)).app A)
      (op W') _
  have hcomp := etaleSectionPullback_comp v_U (schemeStackMap m) hS hU hW A Q_left U'_raw W' s_U t_m a
  change ((etaleModuleCompIso v_U (schemeStackMap m) hS hU hW).hom.app A).val.app (op W')
    (((etaleModuleTwoIso γ hS hW).inv.app A).val.app (op W')
      (etaleSectionPullback v_W hS hW A Q_left W' p_W a)) = _
  rw [htwo_inv, etaleModuleCompIso_eq v_U (schemeStackMap m) hS hU hW]
  exact hcomp

set_option backward.isDefEq.respectTransparency true in
/-- First half of the diagram chase in `sliceHomOfPostcomp_compat`: if `g_W` at `W'` maps the
section pullback of `x` along `p_W` to the section pullback of `y` along `p_W`, then `g_U` at
`U'_raw` maps the section pullback of `x` along `s_U` to the section pullback of `y` along `s_U`. -/
theorem sliceHomOfPostcomp_compat_gU
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V_U V_W : Scheme.{u}}
    (v_U : StackInGroupoids.Hom (schemeStack V_U) S)
    (v_W : StackInGroupoids.Hom (schemeStack V_W) S)
    (m : V_W ⟶ V_U) (hm_et : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap m))
    (γ : Cell(schemeStack V_W, S; (schemeStackMap m).vcomp v_U, v_W))
    (_hc_m : (etalePostcompFunctor (schemeStackMap m) hm_et).IsContinuous
      (etaleTopology (schemeStack V_W).toSchPseudofunctor)
      (etaleTopology (schemeStack V_U).toSchPseudofunctor))
    (C_m : P(schemeStack V_U, schemeStack V_W; E[schemeStackMap m, DM[V_U], DM[V_W]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor (schemeStackMap m) hm_et)
          (etalePostcompRingCatIso DM[V_U] DM[V_W] (schemeStackMap m) hm_et).hom)
    (hC_m : ∀ (B : Mod[schemeStack V_U])
      (V' : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
      (p : (sectionPairPresheaf (schemeStackMap m) V' DM[V_U] DM[V_W]).obj (op W'))
      (s : B.val.obj (op V')),
      (C_m.hom.app B).val.app (op W')
        (etaleSectionPullback (schemeStackMap m) DM[V_U] DM[V_W] B V' W' p s) =
        B.val.map (etalePostcompSectionPairToHom DM[V_U] DM[V_W] (schemeStackMap m) hm_et p).op s)
    (M N : Mod[S])
    (g_U : (P(S, schemeStack V_U; E[v_U, hS, DM[V_U]])).obj M ⟶
      (P(S, schemeStack V_U; E[v_U, hS, DM[V_U]])).obj N)
    (g_W : (P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])).obj M ⟶
      (P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])).obj N)
    (hcompat :
      let μ := (etaleModuleCompIso v_U (schemeStackMap m) hS DM[V_U] DM[V_W]).symm ≪≫
        etaleModuleTwoIso γ hS DM[V_W]
      μ.inv.app M ≫ (P(schemeStack V_U, schemeStack V_W;
        E[schemeStackMap m, DM[V_U], DM[V_W]])).map g_U ≫ μ.hom.app N = g_W)
    (Q_left : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
    (U'_raw : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor)
    (hU'_obj : (etalePostcompFunctor (schemeStackMap m) hm_et).obj W' = U'_raw)
    (p_W : (sectionPairPresheaf v_W Q_left hS DM[V_W]).obj (op W'))
    (s_U : (sectionPairPresheaf v_U Q_left hS DM[V_U]).obj (op U'_raw))
    (t_m : (sectionPairPresheaf (schemeStackMap m) U'_raw DM[V_U] DM[V_W]).obj (op W'))
    (hs_comp_eq :
      (⟨(etaleCompositeSectionPair v_U (schemeStackMap m) hS DM[V_U] DM[V_W] Q_left U'_raw W' s_U t_m).1,
        (etaleCompositeSectionPair v_U (schemeStackMap m) hS DM[V_U] DM[V_W] Q_left U'_raw W' s_U t_m).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ⟩ :
        (sectionPairPresheaf v_W Q_left hS DM[V_W]).obj (op W')) = p_W)
    (htm_eq : etalePostcompSectionPairToHom DM[V_U] DM[V_W] (schemeStackMap m) hm_et t_m =
      eqToHom hU'_obj)
    (x : M.val.obj (op Q_left)) (y : N.val.obj (op Q_left))
    (hgW_xW : g_W.val.app (op W') (etaleSectionPullback v_W hS DM[V_W] M Q_left W' p_W x) =
      etaleSectionPullback v_W hS DM[V_W] N Q_left W' p_W y) :
    g_U.val.app (op U'_raw) (etaleSectionPullback v_U hS DM[V_U] M Q_left U'_raw s_U x) =
      etaleSectionPullback v_U hS DM[V_U] N Q_left U'_raw s_U y := by
  let P_U := P(S, schemeStack V_U; E[v_U, hS, DM[V_U]])
  let P_W := P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])
  let P_m := P(schemeStack V_U, schemeStack V_W; E[schemeStackMap m, DM[V_U], DM[V_W]])
  let μ := (etaleModuleCompIso v_U (schemeStackMap m) hS DM[V_U] DM[V_W]).symm ≪≫
    etaleModuleTwoIso γ hS DM[V_W]
  let x_U := etaleSectionPullback v_U hS DM[V_U] M Q_left U'_raw s_U x
  let x_W := etaleSectionPullback v_W hS DM[V_W] M Q_left W' p_W x
  let y_U := etaleSectionPullback v_U hS DM[V_U] N Q_left U'_raw s_U y
  have hμ_M := sliceHomOfPostcomp_compat_mu_inv hS v_U v_W m γ Q_left U'_raw W' s_U t_m p_W hs_comp_eq M x
  have hμ_N := sliceHomOfPostcomp_compat_mu_inv hS v_U v_W m γ Q_left U'_raw W' s_U t_m p_W hs_comp_eq N y
  have hiso_hi : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {R : Sheaf J RingCat.{u + 1}} {A B : SheafOfModules.{u + 1} R}
      (f : A ⟶ B) (g : B ⟶ A) (_ : f ≫ g = 𝟙 A) (X : Cᵒᵖ) (a : A.val.obj X),
      g.val.app X (f.val.app X a) = a := by
    intro C _ J R A B f g hfg X a
    have h1 : f.val.app X ≫ g.val.app X = 𝟙 (A.val.obj X) := congrArg (fun k => k.val.app X) hfg
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) a
  have hcomp_app : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {R : Sheaf J RingCat.{u + 1}} {A B C' : SheafOfModules.{u + 1} R}
      (φ : A ⟶ B) (ψ : B ⟶ C') (U : Cᵒᵖ) (a : A.val.obj U),
      (φ ≫ ψ).val.app U a = ψ.val.app U (φ.val.app U a) :=
    fun _ _ _ _ => rfl
  have hstep4 :
      etaleSectionPullback (schemeStackMap m) DM[V_U] DM[V_W]
          (P_U.obj N) U'_raw W' t_m (g_U.val.app (op U'_raw) x_U) =
        etaleSectionPullback (schemeStackMap m) DM[V_U] DM[V_W]
          (P_U.obj N) U'_raw W' t_m y_U := by
    have h1 := congrArg ((μ.inv.app N).val.app (op W')) hgW_xW
    rw [hμ_N] at h1
    have h2 : (μ.inv.app N).val.app (op W') (g_W.val.app (op W') x_W) =
        (P_m.map g_U).val.app (op W') ((μ.inv.app M).val.app (op W') x_W) := by
      have hc_app : (μ.inv.app M ≫ P_m.map g_U ≫ μ.hom.app N).val.app (op W') x_W =
          g_W.val.app (op W') x_W :=
        congrArg (fun f : P_W.obj M ⟶ P_W.obj N => f.val.app (op W') x_W) hcompat
      rw [hcomp_app, hcomp_app] at hc_app
      rw [← hc_app]
      exact hiso_hi (μ.hom.app N) (μ.inv.app N) (μ.hom_inv_id_app N) (op W') _
    rw [h2, hμ_M, ← etaleSectionPullback_naturality (schemeStackMap m) DM[V_U] DM[V_W] g_U U'_raw W' t_m x_U] at h1
    exact h1
  let B := P_U.obj N
  have hC1 := hC_m B U'_raw W' t_m (g_U.val.app (op U'_raw) x_U)
  have hC2 := hC_m B U'_raw W' t_m y_U
  rw [htm_eq] at hC1 hC2
  have hC_eq : B.val.map (eqToHom hU'_obj).op (g_U.val.app (op U'_raw) x_U) =
      B.val.map (eqToHom hU'_obj).op y_U :=
    hC1.symm.trans ((congrArg ((C_m.hom.app B).val.app (op W')) hstep4).trans hC2)
  have heqToHom_cancel : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {R : Sheaf J RingCat.{u + 1}} (B₀ : SheafOfModules.{u + 1} R)
      {X Y : C} (hXY : X = Y) {a b : B₀.val.obj (op Y)},
      B₀.val.map (eqToHom hXY).op a = B₀.val.map (eqToHom hXY).op b → a = b := by
    rintro C _ J R B₀ X _ rfl a b h
    rw [eqToHom_refl, op_id, B₀.val.map_id] at h
    exact h
  exact heqToHom_cancel B hU'_obj hC_eq

set_option backward.isDefEq.respectTransparency true in
/-- Characterization of the `g_W`-image `y` in `sliceHomOfPostcomp_compat`: `g_W` evaluated at
`W'` sends the section pullback of `x` along `p_W` to the section pullback of `y` along `p_W`. -/
theorem sliceHomOfPostcomp_compat_gW
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V_W : Scheme.{u}}
    (v_W : StackInGroupoids.Hom (schemeStack V_W) S)
    (hv_W : IsRepresentableWith (HoldsViaSome @Etale) v_W)
    (_hc_W : (etalePostcompFunctor v_W hv_W).IsContinuous
      (etaleTopology (schemeStack V_W).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor))
    (C_W : P(S, schemeStack V_W; E[v_W, hS, DM[V_W]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor v_W hv_W)
          (etalePostcompRingCatIso hS DM[V_W] v_W hv_W).hom)
    (hC_W : ∀ (M : Mod[S]) (V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
      (p : (sectionPairPresheaf v_W V' hS DM[V_W]).obj (op W')) (s : M.val.obj (op V')),
      (C_W.hom.app M).val.app (op W') (etaleSectionPullback v_W hS DM[V_W] M V' W' p s) =
        M.val.map (etalePostcompSectionPairToHom hS DM[V_W] v_W hv_W p).op s)
    (M N : Mod[S])
    (g_W : (P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])).obj M ⟶
      (P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])).obj N)
    (Q_left : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
    (e_W : (etalePostcompFunctor v_W hv_W).obj W' ≅ Q_left)
    (p_W : (sectionPairPresheaf v_W Q_left hS DM[V_W]).obj (op W'))
    (he_W_eq : e_W.hom = etalePostcompSectionPairToHom hS DM[V_W] v_W hv_W p_W)
    (x : M.val.obj (op Q_left)) :
    let y : N.val.obj (op Q_left) :=
      N.val.map e_W.inv.op
        ((C_W.hom.app N).val.app (op W')
          (g_W.val.app (op W')
            ((C_W.inv.app M).val.app (op W') (M.val.map e_W.hom.op x))))
    g_W.val.app (op W') (etaleSectionPullback v_W hS DM[V_W] M Q_left W' p_W x) =
      etaleSectionPullback v_W hS DM[V_W] N Q_left W' p_W y := by
  intro y
  let x_W := etaleSectionPullback v_W hS DM[V_W] M Q_left W' p_W x
  let y_W := etaleSectionPullback v_W hS DM[V_W] N Q_left W' p_W y
  have hiso_hi : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {R : Sheaf J RingCat.{u + 1}} {A B : SheafOfModules.{u + 1} R}
      (f : A ⟶ B) (g : B ⟶ A) (_ : f ≫ g = 𝟙 A) (X : Cᵒᵖ) (a : A.val.obj X),
      g.val.app X (f.val.app X a) = a := by
    intro C _ J R A B f g hfg X a
    have h1 : f.val.app X ≫ g.val.app X = 𝟙 (A.val.obj X) := congrArg (fun k => k.val.app X) hfg
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) a
  have hCW_M : (C_W.hom.app M).val.app (op W') x_W = M.val.map e_W.hom.op x := by
    rw [he_W_eq]; exact hC_W M Q_left W' p_W x
  have hCW_N : (C_W.hom.app N).val.app (op W') y_W = N.val.map e_W.hom.op y := by
    rw [he_W_eq]; exact hC_W N Q_left W' p_W y
  have hxW_inv : (C_W.inv.app M).val.app (op W') (M.val.map e_W.hom.op x) = x_W := by
    rw [← hCW_M]; exact hiso_hi (C_W.hom.app M) (C_W.inv.app M) (C_W.hom_inv_id_app M) (op W') x_W
  have h1 : (C_W.hom.app N).val.app (op W') (g_W.val.app (op W') x_W) = N.val.map e_W.hom.op y := by
    dsimp only [y]
    rw [hxW_inv]
    have hN_id : ∀ z : N.val.obj (op ((etalePostcompFunctor v_W hv_W).obj W')),
        N.val.map e_W.hom.op (N.val.map e_W.inv.op z) = z := by
      intro z
      have hcomp := PresheafOfModules.map_comp_apply N.val e_W.inv.op e_W.hom.op z
      rw [← op_comp, e_W.hom_inv_id, op_id, N.val.map_id] at hcomp
      exact hcomp.symm
    exact (hN_id _).symm
  have h3 := congrArg ((C_W.inv.app N).val.app (op W')) (h1.trans hCW_N.symm)
  exact (hiso_hi (C_W.hom.app N) (C_W.inv.app N) (C_W.hom_inv_id_app N) (op W') _).symm.trans
    (h3.trans (hiso_hi (C_W.hom.app N) (C_W.inv.app N) (C_W.hom_inv_id_app N) (op W') _))

set_option backward.isDefEq.respectTransparency true in
/-- Diagram chase step of `sliceHomOfPostcomp_compat`: given opaque charts `Q_left`, `W'`, `U'_raw`,
`W_U`, chart isomorphisms `e_W`, `e_U`, `u`, and compatible section pairs `s_U`, `t_m`, `p_W`,
compare the postcomposition-conjugated evaluations of `g_U` and `g_W` on a section `x`. -/
theorem sliceHomOfPostcomp_compat_chase
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V_U V_W : Scheme.{u}}
    (v_U : StackInGroupoids.Hom (schemeStack V_U) S)
    (hv_U : IsRepresentableWith (HoldsViaSome @Etale) v_U)
    (v_W : StackInGroupoids.Hom (schemeStack V_W) S)
    (hv_W : IsRepresentableWith (HoldsViaSome @Etale) v_W)
    (m : V_W ⟶ V_U) (hm_et : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap m))
    (γ : Cell(schemeStack V_W, S; (schemeStackMap m).vcomp v_U, v_W))
    (_hc_U : (etalePostcompFunctor v_U hv_U).IsContinuous
      (etaleTopology (schemeStack V_U).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor))
    (C_U : P(S, schemeStack V_U; E[v_U, hS, DM[V_U]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor v_U hv_U)
          (etalePostcompRingCatIso hS DM[V_U] v_U hv_U).hom)
    (hC_U : ∀ (M : Mod[S]) (V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor)
      (p : (sectionPairPresheaf v_U V' hS DM[V_U]).obj (op W')) (s : M.val.obj (op V')),
      (C_U.hom.app M).val.app (op W') (etaleSectionPullback v_U hS DM[V_U] M V' W' p s) =
        M.val.map (etalePostcompSectionPairToHom hS DM[V_U] v_U hv_U p).op s)
    (hc_W : (etalePostcompFunctor v_W hv_W).IsContinuous
      (etaleTopology (schemeStack V_W).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor))
    (C_W : P(S, schemeStack V_W; E[v_W, hS, DM[V_W]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor v_W hv_W)
          (etalePostcompRingCatIso hS DM[V_W] v_W hv_W).hom)
    (hC_W : ∀ (M : Mod[S]) (V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
      (p : (sectionPairPresheaf v_W V' hS DM[V_W]).obj (op W')) (s : M.val.obj (op V')),
      (C_W.hom.app M).val.app (op W') (etaleSectionPullback v_W hS DM[V_W] M V' W' p s) =
        M.val.map (etalePostcompSectionPairToHom hS DM[V_W] v_W hv_W p).op s)
    (hc_m : (etalePostcompFunctor (schemeStackMap m) hm_et).IsContinuous
      (etaleTopology (schemeStack V_W).toSchPseudofunctor)
      (etaleTopology (schemeStack V_U).toSchPseudofunctor))
    (C_m : P(schemeStack V_U, schemeStack V_W; E[schemeStackMap m, DM[V_U], DM[V_W]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor (schemeStackMap m) hm_et)
          (etalePostcompRingCatIso DM[V_U] DM[V_W] (schemeStackMap m) hm_et).hom)
    (hC_m : ∀ (B : Mod[schemeStack V_U])
      (V' : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
      (p : (sectionPairPresheaf (schemeStackMap m) V' DM[V_U] DM[V_W]).obj (op W'))
      (s : B.val.obj (op V')),
      (C_m.hom.app B).val.app (op W')
        (etaleSectionPullback (schemeStackMap m) DM[V_U] DM[V_W] B V' W' p s) =
        B.val.map (etalePostcompSectionPairToHom DM[V_U] DM[V_W] (schemeStackMap m) hm_et p).op s)
    (M N : Mod[S])
    (g_U : (P(S, schemeStack V_U; E[v_U, hS, DM[V_U]])).obj M ⟶
      (P(S, schemeStack V_U; E[v_U, hS, DM[V_U]])).obj N)
    (g_W : (P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])).obj M ⟶
      (P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])).obj N)
    (hcompat :
      let μ := (etaleModuleCompIso v_U (schemeStackMap m) hS DM[V_U] DM[V_W]).symm ≪≫
        etaleModuleTwoIso γ hS DM[V_W]
      μ.inv.app M ≫ (P(schemeStack V_U, schemeStack V_W;
        E[schemeStackMap m, DM[V_U], DM[V_W]])).map g_U ≫ μ.hom.app N = g_W)
    (Q_left : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
    (U'_raw W_U : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor)
    (hU'_obj : (etalePostcompFunctor (schemeStackMap m) hm_et).obj W' = U'_raw)
    (e_W : (etalePostcompFunctor v_W hv_W).obj W' ≅ Q_left)
    (e_U : (etalePostcompFunctor v_U hv_U).obj W_U ≅ Q_left)
    (u : U'_raw ≅ W_U)
    (p_W : (sectionPairPresheaf v_W Q_left hS DM[V_W]).obj (op W'))
    (s_U : (sectionPairPresheaf v_U Q_left hS DM[V_U]).obj (op U'_raw))
    (t_m : (sectionPairPresheaf (schemeStackMap m) U'_raw DM[V_U] DM[V_W]).obj (op W'))
    (he_W_eq : e_W.hom = etalePostcompSectionPairToHom hS DM[V_W] v_W hv_W p_W)
    (hsU_hom : etalePostcompSectionPairToHom hS DM[V_U] v_U hv_U s_U =
      (etalePostcompFunctor v_U hv_U).map u.hom ≫ e_U.hom)
    (hs_comp_eq :
      (⟨(etaleCompositeSectionPair v_U (schemeStackMap m) hS DM[V_U] DM[V_W] Q_left U'_raw W' s_U t_m).1,
        (etaleCompositeSectionPair v_U (schemeStackMap m) hS DM[V_U] DM[V_W] Q_left U'_raw W' s_U t_m).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v γ⟩ :
        (sectionPairPresheaf v_W Q_left hS DM[V_W]).obj (op W')) = p_W)
    (htm_eq : etalePostcompSectionPairToHom DM[V_U] DM[V_W] (schemeStackMap m) hm_et t_m =
      eqToHom hU'_obj)
    (x : M.val.obj (op Q_left)) :
    N.val.map e_U.inv.op
      ((C_U.hom.app N).val.app (op W_U)
        (g_U.val.app (op W_U)
          ((C_U.inv.app M).val.app (op W_U) (M.val.map e_U.hom.op x)))) =
    N.val.map e_W.inv.op
      ((C_W.hom.app N).val.app (op W')
        (g_W.val.app (op W')
          ((C_W.inv.app M).val.app (op W') (M.val.map e_W.hom.op x)))) := by
  let F_U := etalePostcompFunctor v_U hv_U
  let y : N.val.obj (op Q_left) :=
    N.val.map e_W.inv.op
      ((C_W.hom.app N).val.app (op W')
        (g_W.val.app (op W')
          ((C_W.inv.app M).val.app (op W') (M.val.map e_W.hom.op x))))
  let x_U := etaleSectionPullback v_U hS DM[V_U] M Q_left U'_raw s_U x
  let y_U := etaleSectionPullback v_U hS DM[V_U] N Q_left U'_raw s_U y
  have hgW_xW :=
    sliceHomOfPostcomp_compat_gW hS v_W hv_W hc_W C_W hC_W M N g_W Q_left W' e_W p_W he_W_eq x
  have hgU_xU : g_U.val.app (op U'_raw) x_U = y_U :=
    sliceHomOfPostcomp_compat_gU hS v_U v_W m hm_et γ hc_m C_m hC_m
      M N g_U g_W hcompat Q_left W' U'_raw hU'_obj p_W s_U t_m hs_comp_eq htm_eq x y hgW_xW
  have hiso_hi : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {R : Sheaf J RingCat.{u + 1}} {A B : SheafOfModules.{u + 1} R}
      (f : A ⟶ B) (g : B ⟶ A) (_ : f ≫ g = 𝟙 A) (X : Cᵒᵖ) (a : A.val.obj X),
      g.val.app X (f.val.app X a) = a := by
    intro C _ J R A B f g hfg X a
    have h1 : f.val.app X ≫ g.val.app X = 𝟙 (A.val.obj X) := congrArg (fun k => k.val.app X) hfg
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) a
  have hCU_M : (C_U.hom.app M).val.app (op U'_raw) x_U = M.val.map (F_U.map u.hom ≫ e_U.hom).op x := by
    rw [← hsU_hom]; exact hC_U M Q_left U'_raw s_U x
  have hCU_N : (C_U.hom.app N).val.app (op U'_raw) y_U = N.val.map (F_U.map u.hom ≫ e_U.hom).op y := by
    rw [← hsU_hom]; exact hC_U N Q_left U'_raw s_U y
  have hxU_inv : (C_U.inv.app M).val.app (op U'_raw) (M.val.map (F_U.map u.hom ≫ e_U.hom).op x) = x_U := by
    rw [← hCU_M]; exact hiso_hi (C_U.hom.app M) (C_U.inv.app M) (C_U.hom_inv_id_app M) (op U'_raw) x_U
  let ψ_U := C_U.inv.app M ≫ g_U ≫ C_U.hom.app N
  have hψU_app : ∀ (W₀ : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor)
      (z : M.val.obj (op (F_U.obj W₀))),
      ψ_U.val.app (op W₀) z =
        (C_U.hom.app N).val.app (op W₀) (g_U.val.app (op W₀) ((C_U.inv.app M).val.app (op W₀) z)) :=
    fun _ _ => rfl
  have hψU_U' : ψ_U.val.app (op U'_raw) (M.val.map (F_U.map u.hom ≫ e_U.hom).op x) =
      N.val.map (F_U.map u.hom ≫ e_U.hom).op y := by
    refine (hψU_app U'_raw (M.val.map (F_U.map u.hom ≫ e_U.hom).op x)).trans ?_
    rw [hxU_inv, hgU_xU, hCU_N]
  have hψU_nat : ψ_U.val.app (op U'_raw) (M.val.map (F_U.map u.hom).op (M.val.map e_U.hom.op x)) =
      N.val.map (F_U.map u.hom).op (ψ_U.val.app (op W_U) (M.val.map e_U.hom.op x)) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ_U.val.naturality u.hom.op))
      (M.val.map e_U.hom.op x)
  have hM_comp : M.val.map (F_U.map u.hom ≫ e_U.hom).op x =
      M.val.map (F_U.map u.hom).op (M.val.map e_U.hom.op x) := by
    rw [op_comp, PresheafOfModules.map_comp_apply]
  have hN_comp : N.val.map (F_U.map u.hom ≫ e_U.hom).op y =
      N.val.map (F_U.map u.hom).op (N.val.map e_U.hom.op y) := by
    rw [op_comp, PresheafOfModules.map_comp_apply]
  have hψU_eq : N.val.map (F_U.map u.hom).op (ψ_U.val.app (op W_U) (M.val.map e_U.hom.op x)) =
      N.val.map (F_U.map u.hom).op (N.val.map e_U.hom.op y) :=
    hψU_nat.symm.trans ((congrArg (ψ_U.val.app (op U'_raw)) hM_comp.symm).trans (hψU_U'.trans hN_comp))
  have hN_uinv : ∀ z : N.val.obj (op (F_U.obj W_U)),
      N.val.map (F_U.map u.inv).op (N.val.map (F_U.map u.hom).op z) = z := by
    intro z
    have h1 := PresheafOfModules.map_comp_apply N.val (F_U.map u.hom).op (F_U.map u.inv).op z
    rw [← op_comp, ← F_U.map_comp, u.inv_hom_id, F_U.map_id, op_id, N.val.map_id] at h1
    exact h1.symm
  have hψU_WU : ψ_U.val.app (op W_U) (M.val.map e_U.hom.op x) = N.val.map e_U.hom.op y :=
    (hN_uinv _).symm.trans ((congrArg (N.val.map (F_U.map u.inv).op) hψU_eq).trans (hN_uinv _))
  have hN_idU : ∀ z : N.val.obj (op Q_left),
      N.val.map e_U.inv.op (N.val.map e_U.hom.op z) = z := by
    intro z
    have hcomp := PresheafOfModules.map_comp_apply N.val e_U.hom.op e_U.inv.op z
    rw [← op_comp, e_U.inv_hom_id, op_id, N.val.map_id] at hcomp
    exact hcomp.symm
  exact (congrArg (N.val.map e_U.inv.op) ((hψU_app W_U (M.val.map e_U.hom.op x)).symm.trans hψU_WU)).trans
    (hN_idU y)

/-- Compatibility of module-pullback maps along an étale-site morphism between étale scheme charts
implies compatibility of the corresponding sections of the linear Hom sheaf built via
`sliceHomOfPostcomp`. -/
theorem sliceHomOfPostcomp_compat
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {V_U V_W : Scheme.{u}}
    (v_U : StackInGroupoids.Hom (schemeStack V_U) S)
    (hv_U : IsRepresentableWith (HoldsViaSome @Etale) v_U)
    (v_W : StackInGroupoids.Hom (schemeStack V_W) S)
    (hv_W : IsRepresentableWith (HoldsViaSome @Etale) v_W)
    (k : (⟨AlgSpace.ofScheme.obj V_W, v_W, hv_W⟩ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) ⟶
      ⟨AlgSpace.ofScheme.obj V_U, v_U, hv_U⟩)
    (m : V_W ⟶ V_U) (hm : yoneda.map m = k.φ.hom)
    (γ : Cell(schemeStack V_W, S; (schemeStackMap m).vcomp v_U, v_W))
    (hγ : γ.hom = (eqToIso (by rw [HodgeAtoms.schemeStackMap_def, hm]; rfl) ≪≫ k.iso.symm).hom)
    (hc_U : (etalePostcompFunctor v_U hv_U).IsContinuous
      (etaleTopology (schemeStack V_U).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor))
    (C_U : P(S, schemeStack V_U; E[v_U, hS, DM[V_U]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor v_U hv_U)
          (etalePostcompRingCatIso hS DM[V_U] v_U hv_U).hom)
    (hC_U : ∀ (M : Mod[S]) (V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor)
      (p : (sectionPairPresheaf v_U V' hS DM[V_U]).obj (op W')) (s : M.val.obj (op V')),
      (C_U.hom.app M).val.app (op W') (etaleSectionPullback v_U hS DM[V_U] M V' W' p s) =
        M.val.map (etalePostcompSectionPairToHom hS DM[V_U] v_U hv_U p).op s)
    (hc_W : (etalePostcompFunctor v_W hv_W).IsContinuous
      (etaleTopology (schemeStack V_W).toSchPseudofunctor)
      (etaleTopology S.toSchPseudofunctor))
    (C_W : P(S, schemeStack V_W; E[v_W, hS, DM[V_W]]) ≅
        SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor v_W hv_W)
          (etalePostcompRingCatIso hS DM[V_W] v_W hv_W).hom)
    (hC_W : ∀ (M : Mod[S]) (V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor)
      (p : (sectionPairPresheaf v_W V' hS DM[V_W]).obj (op W')) (s : M.val.obj (op V')),
      (C_W.hom.app M).val.app (op W') (etaleSectionPullback v_W hS DM[V_W] M V' W' p s) =
        M.val.map (etalePostcompSectionPairToHom hS DM[V_W] v_W hv_W p).op s)
    (M N : Mod[S])
    (g_U : (P(S, schemeStack V_U; E[v_U, hS, DM[V_U]])).obj M ⟶
      (P(S, schemeStack V_U; E[v_U, hS, DM[V_U]])).obj N)
    (g_W : (P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])).obj M ⟶
      (P(S, schemeStack V_W; E[v_W, hS, DM[V_W]])).obj N)
    (hcompat :
      let μ := (etaleModuleCompIso v_U (schemeStackMap m) hS DM[V_U] DM[V_W]).symm ≪≫
        etaleModuleTwoIso γ hS DM[V_W]
      μ.inv.app M ≫ (P(schemeStack V_U, schemeStack V_W;
        E[schemeStackMap m, DM[V_U], DM[V_W]])).map g_U ≫ μ.hom.app N = g_W) :
    (M.val.linearHom N).obj.map k.op
        ((M.linearHomObjEquiv N ⟨AlgSpace.ofScheme.obj V_U, v_U, hv_U⟩).symm
          (sliceHomOfPostcomp hS v_U hv_U hc_U C_U M N g_U)) =
      (M.linearHomObjEquiv N ⟨AlgSpace.ofScheme.obj V_W, v_W, hv_W⟩).symm
        (sliceHomOfPostcomp hS v_W hv_W hc_W C_W M N g_W) := by
  let Z_U : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj V_U, v_U, hv_U⟩
  let Z_W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj V_W, v_W, hv_W⟩
  let hU : IsDeligneMumford (schemeStack V_U) := DM[V_U]
  let hW : IsDeligneMumford (schemeStack V_W) := DM[V_W]
  have hm_et : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap m) := by
    have hk_et : IsEtaleSpaceHom k.φ := etaleSiteHom_isEtale S hS k
    rw [isEtaleSpaceHom_iff] at hk_et
    rw [HodgeAtoms.schemeStackMap_def, hm]
    exact hk_et
  have hc_m : (etalePostcompFunctor (schemeStackMap m) hm_et).IsContinuous
      (etaleTopology (schemeStack V_W).toSchPseudofunctor)
      (etaleTopology (schemeStack V_U).toSchPseudofunctor) :=
    etalePostcomp_isContinuous hU hW (schemeStackMap m) hm_et
  obtain ⟨C_m, hC_m⟩ := etalePostcompPullbackIso_exists_evalForm hU hW (schemeStackMap m) hm_et hc_m
  apply (M.linearHomObjEquiv N Z_W).injective
  rw [Equiv.apply_symm_apply]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Qop
  induction Qop with | op Q =>
  ext x
  change ((M.linearHomObjEquiv N Z_W ((M.val.linearHom N).obj.map k.op
      ((M.linearHomObjEquiv N Z_U).symm
        (sliceHomOfPostcomp hS v_U hv_U hc_U C_U M N g_U)))).val.app (op (Over.mk Q.hom))) x =
    ((sliceHomOfPostcomp hS v_W hv_W hc_W C_W M N g_W).val.app (op Q)) x
  rw [SheafOfModules.linearHomObjEquiv_map_app, Equiv.apply_symm_apply]
  obtain ⟨u, s_U, hsU_hom, hs_comp_eq, htm_eq⟩ :=
    sliceHomOfPostcomp_compat_pairs hS v_U hv_U v_W hv_W k m hm hm_et γ hγ Q
  let Q_U : Over Z_U := Over.mk (Q.hom ≫ k)
  let W' : AlgebraicSpaceEtaleObject (schemeStack V_W).toSchPseudofunctor :=
    (sliceForgetFunctor hS Z_W).obj Q
  let U'_raw : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor :=
    ⟨W'.V, W'.v.vcomp (schemeStackMap m),
      compositionRepresentableEtale W'.v (schemeStackMap m) W'.isEtale hm_et⟩
  let W_U : AlgebraicSpaceEtaleObject (schemeStack V_U).toSchPseudofunctor :=
    (sliceForgetFunctor hS Z_U).obj Q_U
  let e_W : (etalePostcompFunctor v_W hv_W).obj W' ≅ Q.left :=
    (sliceForgetPostcompIso hS v_W hv_W).choose.app Q
  let e_U : (etalePostcompFunctor v_U hv_U).obj W_U ≅ Q.left :=
    (sliceForgetPostcompIso hS v_U hv_U).choose.app Q_U
  let idQ : EtaleSiteHom Q.left Q.left := 𝟙 Q.left
  let p_W : (sectionPairPresheaf v_W Q.left hS hW).obj (op W') :=
    ⟨𝟙 Q.left.V, idQ.iso.symm ≪≫ Q.hom.iso⟩
  let idUr : EtaleSiteHom U'_raw U'_raw := 𝟙 U'_raw
  let t_m : (sectionPairPresheaf (schemeStackMap m) U'_raw hU hW).obj (op W') :=
    ⟨𝟙 Q.left.V, idUr.iso.symm⟩
  refine (sliceHomOfPostcomp_apply hS v_U hv_U hc_U C_U M N g_U Q_U x).trans ?_
  refine (sliceHomOfPostcomp_compat_chase hS v_U hv_U v_W hv_W m hm_et γ
    hc_U C_U hC_U hc_W C_W hC_W hc_m C_m hC_m M N g_U g_W hcompat
    Q.left W' U'_raw W_U (etalePostcompFunctor_obj (schemeStackMap m) hm_et W')
    e_W e_U u p_W s_U t_m ((sliceForgetPostcompIso hS v_W hv_W).choose_spec Q)
    hsU_hom hs_comp_eq htm_eq x).trans ?_
  exact (sliceHomOfPostcomp_apply hS v_W hv_W hc_W C_W M N g_W Q x).symm

end HodgeAtoms
