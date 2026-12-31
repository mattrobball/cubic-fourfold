module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport

import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Section pairs are the restriction of the Yoneda diagram by étale
postcomposition, naturally in both charts. -/
theorem markedEtalePairs {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    let F := etalePostcompFunctor g hg
    ∃ j : sectionPairFunctor g hX hY ⋙ sheafToPresheaf _ (Type (u+1)) ≅
        yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F.op,
      ∀ V W s, (j.hom.app V).app (op W) s = etalePostcompSectionPairToHom hX hY g hg s := by
  intro F
  let j (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ) :
      ((sectionPairFunctor g hX hY).obj V).obj.obj W ≃ (F.obj W.unop ⟶ V) :=
    { toFun := fun s => etalePostcompSectionPairToHom hX hY g hg s
      invFun := fun f => ⟨f.φ, f.iso.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have etaleSiteHom_α_hom : ∀ {Z : SchPseudofunctor.{u}} {U V : AlgebraicSpaceEtaleObject Z}
      (f : U ⟶ V) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
      (f.α T x).hom = (f.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
    intro Z U V f T x
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso ⟨T⟩)).hom.app _ = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hm {W₁ W₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (f : W₁ ⟶ W₂) (T : Scheme.{u}ᵒᵖ) (x : W₁.V.obj.obj T) :
      (F.map f).α T x = (g.app ⟨T⟩).toFunctor.mapIso (f.α T x) := by
    have h := etalePostcompFunctor_map_α_heq g hg f T x
    have h' : (eqToHom (etalePostcompFunctor_obj_underlying g hg W₁)).hom.app T x = x := by
      simp [etalePostcompFunctor]
    rw [h'] at h
    exact eq_of_heq h
  refine ⟨NatIso.ofComponents (fun V => NatIso.ofComponents (fun W => (j V W).toIso) ?_) ?_,
    fun _ _ _ => rfl⟩
  · intro W₁ W₂ a
    ext s
    change j V W₂ (((sectionPairFunctor g hX hY).obj V).obj.map a s) = F.map a.unop ≫ j V W₁ s
    exact EtaleSiteHom.ext_α rfl (fun T x => by
      refine heq_of_eq ?_
      rw [etaleSiteHom_α_comp, Iso.trans_hom, hm, etaleSiteHom_α_hom, etaleSiteHom_α_hom]
      rfl)
  · intro V V' k
    ext W s
    change j V' W (((sectionPairFunctor g hX hY).map k).hom.app W s) = j V W s ≫ k
    exact EtaleSiteHom.ext_α rfl (fun T x => by
      refine heq_of_eq ?_
      rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_hom, etaleSiteHom_α_hom]
      rfl)


set_option backward.isDefEq.respectTransparency false in
/-- An invertible modification of a chart gives an isomorphism over the identity. -/
theorem markedEtaleChartIso {X : SchPseudofunctor.{u}} (V : AlgebraicSpaceEtaleObject X)
    (v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (k : @Iso ((ofAlgSpace V.V).toSchPseudofunctor ⟶ X) _ v V.v) :
    ∃ i : (⟨V.V,v,hv⟩ : AlgebraicSpaceEtaleObject X) ≅ V, i.hom.φ = 𝟙 V.V := by
  let f : (⟨V.V,v,hv⟩ : AlgebraicSpaceEtaleObject X) ⟶ V :=
    ⟨(𝟙 V : V ⟶ V).φ, k ≪≫ (𝟙 V : V ⟶ V).iso⟩
  have : IsIso f.φ := inferInstanceAs (IsIso (𝟙 V.V))
  have := etaleSiteHom_isIso_of_underlying_isIso f
  exact ⟨asIso f,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with an equivalence is essentially surjective on small étale sites. -/
theorem markedEtaleEssential {X Y : StackInGroupoids.{u}}
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    (etalePostcompFunctor (X := X) (Y := Y) e.hom hg).EssSurj := by
  let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
  change F.EssSurj
  constructor
  intro V
  let v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor := V.v
  let u := v ≫ e.inv
  have hu : IsRepresentableWith (HoldsViaSome @Etale) u :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ e.symm v).mp V.isEtale
  let U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V.V,u,hu⟩
  let k : u ≫ e.hom ≅ v :=
    (α_ v e.inv e.hom) ≪≫ Bicategory.whiskerLeftIso v e.counit ≪≫ (ρ_ v)
  obtain ⟨i,_⟩ := markedEtaleChartIso V (u ≫ e.hom) (F.obj U).isEtale k
  exact ⟨U,⟨i⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with an equivalence is an equivalence on small étale sites. -/
theorem markedEtaleEquivalence {X Y : StackInGroupoids.{u}}
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    (etalePostcompFunctor (X := X) (Y := Y) e.hom hg).IsEquivalence := by
  let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
  have hh (A : SchPseudofunctor.{u}) : (Bicategory.postcomp A e.hom).IsEquivalence := by
    have hu (p : A ⟶ Y.toSchPseudofunctor) : IsIso ((e.adj.postcomp A).unit.app p) := by
      rw [Bicategory.Adjunction.postcomp_unit_app]
      have : IsIso e.adj.unit := inferInstanceAs (IsIso e.unit.hom)
      infer_instance
    have hc (q : A ⟶ X.toSchPseudofunctor) : IsIso ((e.adj.postcomp A).counit.app q) := by
      rw [Bicategory.Adjunction.postcomp_counit_app]
      have : IsIso e.adj.counit := inferInstanceAs (IsIso e.counit.hom)
      infer_instance
    exact (e.adj.postcomp A).toEquivalence.isEquivalence_functor
  change F.IsEquivalence
  constructor
  · constructor
    intro U V a b h
    obtain ⟨φ,i⟩ := a
    obtain ⟨ψ,j⟩ := b
    have hφ : φ = ψ := congrArg EtaleSiteHom.φ h
    subst ψ
    let m := HodgeAtoms.Stack.ofPresheafHom φ.hom
    let G := Bicategory.postcomp (ofAlgSpace U.V).toSchPseudofunctor e.hom
    have he : (F.map (⟨φ,i⟩ : U ⟶ V)).iso = (F.map (⟨φ,j⟩ : U ⟶ V)).iso := by
      change (⟨_,_⟩ : F.obj U ⟶ F.obj V) = (⟨_,_⟩ : F.obj U ⟶ F.obj V) at h
      injection h
    have hi : G.map i.hom ≫ (α_ m V.v e.hom).hom =
        G.map j.hom ≫ (α_ m V.v e.hom).hom := congrArg Iso.hom he
    have : i = j := Iso.ext (G.map_injective ((cancel_mono _).mp hi))
    subst j
    rfl
  · constructor
    intro U V f
    let m := HodgeAtoms.Stack.ofPresheafHom f.φ.hom
    let G := Bicategory.postcomp (ofAlgSpace U.V).toSchPseudofunctor e.hom
    let i : G.obj U.v ≅ G.obj (m ≫ V.v) := f.iso ≪≫ (α_ m V.v e.hom).symm
    refine ⟨⟨f.φ, G.preimageIso i⟩, ?_⟩
    have hi : G.map (G.preimageIso i).hom = i.hom := by simp
    have he : G.map (G.preimageIso i).hom ≫ (α_ m V.v e.hom).hom = f.iso.hom := by
      rw [hi]
      simp [i]
    obtain ⟨φ,j⟩ := f
    exact congrArg (fun l => (⟨φ,l⟩ : F.obj U ⟶ F.obj V)) (Iso.ext he)
  · exact markedEtaleEssential (X := X) (Y := Y) e hg

set_option backward.isDefEq.respectTransparency false in
/-- A pair representing the identity pulls back global functions unchanged. -/
theorem markedEtalePairId {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hY).obj ((etalePostcompFunctor g hg).obj A)).obj.obj (op A))
    (hp : etalePostcompSectionPairToHom hX hY g hg p = 𝟙 ((etalePostcompFunctor g hg).obj A))
    (s : globalFunctions A.V.obj) :
    globalFunctionsMap p.1.hom ((eqToHom (etalePostcomp_structurePresheaf_obj g hg A)).hom s) = s := by
  have h : p.1.hom = 𝟙 A.V.obj :=
    congrArg (fun f : (etalePostcompFunctor g hg).obj A ⟶
      (etalePostcompFunctor g hg).obj A => f.φ.hom) hp
  rw [h, globalFunctionsMap_id]
  rfl

set_option quotPrecheck false in
local notation "Charts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition commutes with evaluation of scheme charts at their
tautological sections, on both objects and arrows. -/
theorem markedSchemePostcomp {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    let F := etalePostcompFunctor g hg
    ∃ c : ∀ A : Charts(Y.toSchPseudofunctor), (F.obj A.object).V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A.U,
    (∀ A, HEq (c A) A.chart) ∧
    let T : Charts(Y.toSchPseudofunctor) → Charts(X.toSchPseudofunctor) :=
      fun A => ⟨F.obj A.object, A.U,
        c A⟩
    let P := schemeChartToBigFlatPrefunctor X.toSchPseudofunctor
    let Q := schemeChartToBigFlatPrefunctor Y.toSchPseudofunctor
    let G := Pseudofunctor.CoGrothendieck.map g
    ∃ h : ∀ A, P.obj (T A) = G.obj (Q.obj A),
      ∀ {A B : Charts(Y.toSchPseudofunctor)} (f : A ⟶ B), P.map (InducedCategory.homMk (X := T A) (Y := T B) (F.map f.hom)) =
        eqToHom (h A) ≫ G.map (Q.map f) ≫ eqToHom (h B).symm := by
  intro F
  refine ⟨fun A => A.chart, fun _ => HEq.rfl, ?_⟩
  intro T P Q G
  refine ⟨fun _ => rfl, ?_⟩
  intro A B f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have ha (U : Scheme.{u}ᵒᵖ) (x : A.object.V.obj.obj U) :
      ((F.map f.hom).α U x).hom = (g.app ⟨U⟩).toFunctor.map (f.hom.α U x).hom :=
    congrArg Iso.hom (eq_of_heq (etalePostcompFunctor_map_α_heq g hg f.hom U x))
  ext1
  · rfl
  · rw [eqToHom_refl, Category.comp_id]
    dsimp only [P,Q,G,T,schemeChartToBigFlatPrefunctor,InducedCategory.homMk_hom,
      Pseudofunctor.CoGrothendieck.map]
    erw [ha]
    have aux {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] (L : C ⥤ D)
        {a b c d : C} {e : D} (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) (w : L.obj d ⟶ e) :
        L.map x ≫ L.map y ≫ L.map z ≫ w = L.map (x ≫ y ≫ z) ≫ w := by
      rw [L.map_comp, L.map_comp, Category.assoc, Category.assoc]
    refine Eq.trans ?_ (aux (g.app ⟨op A.U⟩).toFunctor _ _ _ _)
    let k := Spaces.AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.hom.φ ≫ B.chart.hom)
    let y := ULift.up (Discrete.mk (B.chart.inv.hom.app (op B.U) (𝟙 B.U)))
    exact congrArg (fun t => _ ≫ _ ≫ t)
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app B.object.v g k.op.toLoc y)

end HodgeAtoms.Stack
