module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_torsor_identification
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private def discreteCat_iso_of_eq' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (h : a.down.as = b.down.as) : a ≅ b :=
  { hom := Discrete.eqToHom h
    inv := Discrete.eqToHom h.symm
    hom_inv_id := Discrete.hom_eq
    inv_hom_id := Discrete.hom_eq }

private lemma functor_map_comp_apply {C : Type*} [Category C] (F : C ⥤ Type u)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    F.map g (F.map f x) = F.map (f ≫ g) x :=
  (ConcreteCategory.congr_hom (F.map_comp f g) x).symm

section SliceRepresentableEquiv

private lemma sliceOfScheme_hom_subsingleton {S : Scheme.{u}} (B : Over S)
    (T : Scheme.{u})
    (a b : (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B))).Fiber T)
    (u v : a ⟶ b) : u = v := by
  let F_B := Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)
  apply SliceExtension.hom_ext
  have : (totalProj F_B).IsHomLift (𝟙 T) u.1 := u.2
  have : (totalProj F_B).IsHomLift (𝟙 T) v.1 := v.2
  have hu := IsHomLift.fac' (totalProj F_B) (𝟙 T) u.1
  have hv := IsHomLift.fac' (totalProj F_B) (𝟙 T) v.1
  refine Pseudofunctor.CoGrothendieck.Hom.ext u.1 v.1 ?_ Discrete.hom_eq
  apply Over.OverMorphism.ext
  exact hu.trans hv.symm

private def ofScheme_to_sliceExtension_obj {S : Scheme.{u}} (B : Over S)
    (T : Scheme.{u}) (g : T ⟶ B.left) :
    (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B))).Fiber T :=
  SliceExtension.mk (g ≫ B.hom) (ULift.up (Discrete.mk (Over.homMk g rfl : Over.mk (g ≫ B.hom) ⟶ B)))

private def discreteULiftFunctor {α : Type u} {C : Type*} [Category C] (F : α → C) :
    ULift.{u + 1} (Discrete α) ⥤ C where
  obj x := F x.down.as
  map φ := eqToHom (congrArg F (Discrete.eq_of_hom φ))
  map_id _ := by simp
  map_comp _ _ := by simp

private def ofScheme_to_sliceExtension_functor {S : Scheme.{u}} (B : Over S) (T : Scheme.{u}) :
    ULift.{u + 1} (Discrete (T ⟶ B.left)) ⥤
      (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B))).Fiber T :=
  discreteULiftFunctor (ofScheme_to_sliceExtension_obj B T)

private lemma ofScheme_to_sliceExtension_natEq {S : Scheme.{u}} (B : Over S)
    {T₁ T₂ : Scheme.{u}} (h : T₂ ⟶ T₁) (g₁ : T₁ ⟶ B.left) :
    ofScheme_to_sliceExtension_obj B T₂ (h ≫ g₁) =
      (SliceExtension.pull (F := Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)) h).obj
        (ofScheme_to_sliceExtension_obj B T₁ g₁) := by
  let F_B := Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)
  have h1 := pullObj_mk (F := F_B)
    (Over.homMk h rfl : Over.mk (h ≫ g₁ ≫ B.hom) ⟶ Over.mk (g₁ ≫ B.hom))
    (ULift.up (Discrete.mk (Over.homMk g₁ rfl : Over.mk (g₁ ≫ B.hom) ⟶ B)))
  have hmk : ∀ (w₁ w₂ : T₂ ⟶ S) (_ : w₁ = w₂)
      (a₁ : Over.mk w₁ ⟶ B) (a₂ : Over.mk w₂ ⟶ B),
      a₁.left = a₂.left →
      (SliceExtension.mk w₁ (ULift.up (Discrete.mk a₁)) : (totalProj F_B).Fiber T₂) =
        SliceExtension.mk w₂ (ULift.up (Discrete.mk a₂)) := by
    rintro w₁ _ rfl a₁ a₂ ha
    have : a₁ = a₂ := Over.OverMorphism.ext ha
    subst this; rfl
  exact (hmk _ _ (Category.assoc h g₁ B.hom) _ _ rfl).trans h1

private lemma sliceExtension_hom_subsingleton {S : Scheme.{u}} (B : Over S)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (a b : (sliceExtension (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B))).obj T)
    (u v : a ⟶ b) : u = v :=
  sliceOfScheme_hom_subsingleton B T.as.unop a b u v

private lemma catHom2_ext_of_subsingleton {C D : Cat.{u, u + 1}}
    (hsub : ∀ (a b : D) (u v : a ⟶ b), u = v)
    {F G : C ⟶ D} (α β : F ⟶ G) : α = β := by
  apply Cat.Hom₂.ext
  ext x
  exact hsub _ _ _ _

private def mkStrongTransOfSubsingleton {C : Type (u + 1)} [Category.{u, u + 1} C]
    (F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hsub : ∀ (T : LocallyDiscrete Cᵒᵖ) (a b : G.obj T) (u v : a ⟶ b), u = v)
    (app : ∀ T, F.obj T ⟶ G.obj T)
    (nat : ∀ {T₁ T₂ : LocallyDiscrete Cᵒᵖ} (f : T₁ ⟶ T₂), F.map f ≫ app T₂ ≅ app T₁ ≫ G.map f) :
    F ⟶ G where
  app := app
  naturality := nat
  naturality_naturality {T₁ T₂ f₁ f₂} k := by
    obtain rfl := LocallyDiscrete.eq_of_hom k
    exact catHom2_ext_of_subsingleton (hsub T₂) _ _
  naturality_id T := catHom2_ext_of_subsingleton (hsub T) _ _
  naturality_comp {T₁ T₂ T₃} _ _ := catHom2_ext_of_subsingleton (hsub T₃) _ _

private def ofScheme_to_sliceExtension {S : Scheme.{u}} (B : Over S) :
    Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B.left) ⟶
      sliceExtension (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)) :=
  mkStrongTransOfSubsingleton
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B.left))
    (sliceExtension (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)))
    (sliceExtension_hom_subsingleton B)
    (fun T => (ofScheme_to_sliceExtension_functor B T.as.unop).toCatHom)
    (fun {_ T₂} f => Cat.Hom.isoMk (NatIso.ofComponents
      (fun g => eqToIso (ofScheme_to_sliceExtension_natEq B f.as.unop g.down.as))
      (fun _ => sliceOfScheme_hom_subsingleton B T₂.as.unop _ _ _ _)))

/-- For a scheme `B : Over S`, the slice extension of `ofPresheaf (yoneda.obj B)` is fibrewise
equivalent over `S` to `hB B.hom = StackOver.ofAlgSpace (B.hom)`. -/
def ofAlgSpace_to_ofSlice {S : Scheme.{u}} (B : Over S)
    (hFB_grp : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).obj ⟨U⟩))
    (hFB_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).IsStack (Scheme.fppfTopology.over S)) :
    StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
      (StackOver.ofSlice (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)) hFB_grp hFB_stack) :=
  let α : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)) hFB_grp hFB_stack).X.toSchPseudofunctor :=
    ofScheme_to_sliceExtension B
  StackOver.Hom.mk' α (fun _ x =>
    (StackOver.ofAlgSpace_str (Over.mk (AlgSpace.ofScheme.map B.hom)) x).symm)

private lemma ofScheme_to_sliceExtension_functor_isEquivalence {S : Scheme.{u}} (B : Over S)
    (T : Scheme.{u}) :
    (ofScheme_to_sliceExtension_functor B T).IsEquivalence := by
  let F_B := Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro g₁ g₂ φ ψ _
    exact Discrete.hom_eq
  · intro g₁ g₂ ψ
    let ψHom : (ofScheme_to_sliceExtension_obj B T g₁.down.as).1 ⟶
        (ofScheme_to_sliceExtension_obj B T g₂.down.as).1 := ψ.1
    have : (totalProj F_B).IsHomLift (𝟙 T) ψHom := ψ.2
    have hbase : ψHom.base.left = 𝟙 T := by
      have h := IsHomLift.fac' (totalProj F_B) (𝟙 T) ψHom
      have h' : ψHom.base.left = eqToHom rfl ≫ 𝟙 T ≫ eqToHom rfl := h
      simpa using h'
    have hfib : ψHom.base ≫ Over.homMk g₂.down.as rfl = Over.homMk g₁.down.as rfl :=
      (Discrete.eq_of_hom ψHom.fiber).symm
    have hge : g₁.down.as = g₂.down.as := by
      have hleft : ψHom.base.left ≫ g₂.down.as = g₁.down.as := congrArg Over.Hom.left hfib
      exact ((Category.id_comp g₂.down.as).symm.trans
        ((congrArg (· ≫ g₂.down.as) hbase.symm).trans hleft)).symm
    exact ⟨Discrete.eqToHom hge, sliceOfScheme_hom_subsingleton B T _ _ _ _⟩
  · intro y
    let yObj : F_B.CoGrothendieck := y.1
    have hy2 : yObj.base.left = T := y.2
    let g : T ⟶ B.left := eqToHom hy2.symm ≫ yObj.fiber.down.as.left
    refine ⟨ULift.up (Discrete.mk g), ⟨?_⟩⟩
    have hgw : g ≫ B.hom = eqToHom hy2.symm ≫ yObj.base.hom := by
      change (eqToHom hy2.symm ≫ yObj.fiber.down.as.left) ≫ B.hom = eqToHom hy2.symm ≫ yObj.base.hom
      rw [Category.assoc, Over.w]
    let u : (Over.mk (g ≫ B.hom) : Over S) ⟶ yObj.base := Over.homMk (eqToHom hy2.symm) hgw.symm
    let uInv : yObj.base ⟶ (Over.mk (g ≫ B.hom) : Over S) :=
      Over.homMk (eqToHom hy2) (by
        change eqToHom hy2 ≫ (g ≫ B.hom) = yObj.base.hom
        rw [hgw, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
    let φ : (ofScheme_to_sliceExtension_obj B T g).1 ⟶ yObj :=
      ⟨u, Discrete.eqToHom (by apply Over.OverMorphism.ext; rfl)⟩
    let φInv : yObj ⟶ (ofScheme_to_sliceExtension_obj B T g).1 :=
      ⟨uInv, Discrete.eqToHom (by
        apply Over.OverMorphism.ext
        change yObj.fiber.down.as.left = eqToHom hy2 ≫ eqToHom hy2.symm ≫ yObj.fiber.down.as.left
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])⟩
    have hφ : (totalProj F_B).IsHomLift (𝟙 T) φ :=
      IsHomLift.of_fac (totalProj F_B) (𝟙 T) φ rfl hy2 (by
        change 𝟙 T = eqToHom rfl ≫ eqToHom hy2.symm ≫ eqToHom hy2
        simp)
    have hφInv : (totalProj F_B).IsHomLift (𝟙 T) φInv :=
      IsHomLift.of_fac (totalProj F_B) (𝟙 T) φInv hy2 rfl (by
        change 𝟙 T = eqToHom hy2.symm ≫ eqToHom hy2 ≫ eqToHom rfl
        simp)
    exact
      { hom := ⟨φ, hφ⟩
        inv := ⟨φInv, hφInv⟩
        hom_inv_id := sliceOfScheme_hom_subsingleton B T _ _ _ _
        inv_hom_id := sliceOfScheme_hom_subsingleton B T _ _ _ _ }

/-- `ofAlgSpace_to_ofSlice` is a fibrewise equivalence. -/
theorem ofAlgSpace_to_ofSlice_isFiberwiseEquiv {S : Scheme.{u}} (B : Over S)
    (hFB_grp : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).obj ⟨U⟩))
    (hFB_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).IsStack (Scheme.fppfTopology.over S)) :
    (ofAlgSpace_to_ofSlice B hFB_grp hFB_stack).left.IsFiberwiseEquiv := by
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  exact ofScheme_to_sliceExtension_functor_isEquivalence B T


end SliceRepresentableEquiv


lemma ofSlice_eq_of_eq {S : Scheme.{u}}
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (h : F₁ = F₂)
    (hG₁ : ∀ W : (Over S)ᵒᵖ, IsGroupoid (F₁.obj ⟨W⟩))
    (hS₁ : F₁.IsStack (Scheme.fppfTopology.over S))
    (hG₂ : ∀ W : (Over S)ᵒᵖ, IsGroupoid (F₂.obj ⟨W⟩))
    (hS₂ : F₂.IsStack (Scheme.fppfTopology.over S)) :
    StackOver.ofSlice F₁ hG₁ hS₁ = StackOver.ofSlice F₂ hG₂ hS₂ := by
  subst h; rfl


lemma ofAlgSpace_to_ofSlice_cast_eval {S : Scheme.{u}} (U : Over S)
    (X_U : FppfSliceStack S)
    (hXU : X_U.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
    {T : Scheme.{u}} (g : T ⟶ U.left) :
    let hFU_grp : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨W⟩) :=
      fun W => hXU ▸ X_U.property.1 W
    let hFU_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).IsStack (Scheme.fppfTopology.over S) :=
      hXU ▸ X_U.property.2
    let eU : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom)))
        (StackOver.ofSlice X_U.val X_U.property.1 X_U.property.2) :=
      (ofSlice_eq_of_eq hXU.symm hFU_grp hFU_stack X_U.property.1 X_U.property.2) ▸
        ofAlgSpace_to_ofSlice U hFU_grp hFU_stack
    (sliceExtensionTotalComparison X_U.val).obj
      ⟨T, (eU.left.app ⟨op T⟩).toFunctor.obj ⟨⟨g⟩⟩⟩ =
      ⟨Over.mk (g ≫ U.hom), hXU.symm ▸ (ULift.up (Discrete.mk (Over.homMk g rfl : Over.mk (g ≫ U.hom) ⟶ U)) :
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op (Over.mk (g ≫ U.hom))⟩)⟩ := by
  cases X_U with | mk valU propU =>
  dsimp at hXU ⊢
  subst hXU
  rfl

lemma ofAlgSpace_to_ofSlice_vcomp_cast_eval {S : Scheme.{u}} {U V : Over S}
    (eps : U ⟶ V)
    (X_V : FppfSliceStack S)
    (hXV : X_V.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)) :
    let hFV_grp : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨W⟩) :=
      fun W => hXV ▸ X_V.property.1 W
    let hFV_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).IsStack (Scheme.fppfTopology.over S) :=
      hXV ▸ X_V.property.2
    let eV : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom)))
        (StackOver.ofSlice X_V.val X_V.property.1 X_V.property.2) :=
      (ofSlice_eq_of_eq hXV.symm hFV_grp hFV_stack X_V.property.1 X_V.property.2) ▸
        ofAlgSpace_to_ofSlice V hFV_grp hFV_stack
    (sliceExtensionTotalComparison X_V.val).obj
      ⟨U.left, (((schemeStackMap eps.left).vcomp eV.left).app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩⟩ =
      ⟨Over.mk ((𝟙 U.left ≫ eps.left) ≫ V.hom), hXV.symm ▸
        (ULift.up (Discrete.mk (Over.homMk (𝟙 U.left ≫ eps.left) rfl :
          Over.mk ((𝟙 U.left ≫ eps.left) ≫ V.hom) ⟶ V)) :
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj
            ⟨op (Over.mk ((𝟙 U.left ≫ eps.left) ≫ V.hom))⟩)⟩ := by
  cases X_V with | mk valV propV =>
  dsimp at hXV ⊢
  subst hXV
  rfl


end HodgeAtoms.Stack
