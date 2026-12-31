module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_morphism_naturality

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack X and a chart U, the specified composition F and forgetful G functors are inverse up to natural isomorphism. The components of the isomorphism from GF to the identity have identity space maps. For a slice object (W,w,φ,α), the component from the identity to FG has identity space map and its modification has precisely the components of α. -/
@[blueprint "etale_slice_functors_are_inverse"]
theorem sliceSiteInverse {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∃ (η : sliceChartFunctor hX U ⋙ sliceForgetFunctor hX U ≅ 𝟭 _)
      (ε : sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U ≅ 𝟭 _),
      (∀ Q, EtaleSiteHom.φ (η.hom.app Q) = 𝟙 Q.V) ∧
        ∀ (Z : Over U),
          let a := (ε.inv.app Z).left
          EtaleSiteHom.φ a = 𝟙 Z.left.V ∧
            ∀ T x, HEq (EtaleSiteHom.α a T x) (EtaleSiteHom.α Z.hom T x) := by
  have hSub : ∀ (T : Scheme.{u}ᵒᵖ)
      (a b : (ofAlgSpace U.V).toSchPseudofunctor.obj ⟨T⟩), Subsingleton (a ⟶ b) := fun T a b =>
    inferInstanceAs (Subsingleton
      ((show ULift (Discrete _) from a).down ⟶ (show ULift (Discrete _) from b).down))
  let η : sliceChartFunctor hX U ⋙ sliceForgetFunctor hX U ≅
      𝟭 (AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor) :=
    NatIso.ofComponents
      (fun Q =>
        { hom := EtaleSiteHom.ofComponents (𝟙 Q.V) (fun _ _ => Iso.refl _)
            (fun {_ T'} _ _ => (hSub T' _ _).elim _ _)
          inv := EtaleSiteHom.ofComponents (𝟙 Q.V) (fun _ _ => Iso.refl _)
            (fun {_ T'} _ _ => (hSub T' _ _).elim _ _)
          hom_inv_id := EtaleSiteHom.ext_α (Category.id_comp _)
            (fun T _ => heq_of_eq ((hSub T _ _).elim _ _))
          inv_hom_id := EtaleSiteHom.ext_α (Category.id_comp _)
            (fun T _ => heq_of_eq ((hSub T _ _).elim _ _)) })
      (fun {Q R} g => EtaleSiteHom.ext_α
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (fun T _ => heq_of_eq ((hSub T _ _).elim _ _)))
  have hInvNat : ∀ {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
      (F : C ⥤ D) {a b : C} {c d : D} (α₁ : a ≅ b) (α₂ : c ≅ d)
      (L : c ⟶ F.obj a) (R : d ⟶ F.obj b),
      L ≫ F.map α₁.hom = α₂.hom ≫ R →
      R ≫ F.map α₁.inv = α₂.inv ≫ L := by
    intro C _ D _ F a b c d α₁ α₂ L R h
    calc R ≫ F.map α₁.inv
        = α₂.inv ≫ (α₂.hom ≫ R) ≫ F.map α₁.inv := by simp
      _ = α₂.inv ≫ (L ≫ F.map α₁.hom) ≫ F.map α₁.inv := by rw [← h]
      _ = α₂.inv ≫ L ≫ (F.map α₁.hom ≫ F.map α₁.inv) := by simp only [Category.assoc]
      _ = α₂.inv ≫ L := by
          rw [← CategoryTheory.Functor.map_comp, α₁.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
  have hα_id : ∀ (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (T : Scheme.{u}ᵒᵖ)
      (x : A.V.obj.obj T), (EtaleSiteHom.α (𝟙 A) T x).hom = 𝟙 _ :=
    fun A T x => congrArg Iso.hom (etaleSiteHom_α_ofComponents (𝟙 A.V) (fun _ _ => Iso.refl _) _ T x)
  have hα_arrow : ∀ (Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
      (T : Scheme.{u}ᵒᵖ) (x : Q.V.obj.obj T),
      ((sliceChartArrow hX U Q).α T x).hom = 𝟙 _ :=
    fun Q T x => congrArg Iso.hom
      (etaleSiteHom_α_ofComponents (U := sliceChartObj U Q) (V := U) (sliceMap Q)
        (fun _ _ => Iso.refl _) (fun {_ _} f y => sliceChartArrowNaturality hX U Q f y) T x)
  have hα_chartMorph : ∀ {Q R : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
      (k : EtaleSiteHom Q R) (T : Scheme.{u}ᵒᵖ) (x : Q.V.obj.obj T),
      ((sliceChartMorphism hX U k).α T x).hom = (U.v.app ⟨T⟩).toFunctor.map (k.α T x).hom :=
    fun {Q R} k T x => congrArg Iso.hom
      (etaleSiteHom_α_ofComponents (U := sliceChartObj U Q) (V := sliceChartObj U R) k.φ
        (fun T' y => (U.v.app ⟨T'⟩).toFunctor.mapIso (k.α T' y))
        (sliceChartMorphismNaturality hX U k) T x)
  let εInvLeft (Z : Over U) :
      Z.left ⟶ ((sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U).obj Z).left :=
    EtaleSiteHom.ofComponents (𝟙 Z.left.V) (fun T x => Z.hom.α T x) (fun {T T'} u x => by
      have h := Z.hom.α_naturality u x
      erw [mapNatTrans_comp_naturality_app (A := Z.left.V) (V := U.V) Z.hom.φ.hom U.v u x]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact h)
  let εHomLeft (Z : Over U) :
      ((sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U).obj Z).left ⟶ Z.left :=
    EtaleSiteHom.ofComponents (𝟙 Z.left.V) (fun T x => (Z.hom.α T x).symm) (fun {T T'} u x => by
      have h := Z.hom.α_naturality u x
      erw [mapNatTrans_comp_naturality_app (A := Z.left.V) (V := U.V) Z.hom.φ.hom U.v u x]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact hInvNat (X.toSchPseudofunctor.map u.toLoc).toFunctor
        (Z.hom.α T x) (Z.hom.α T' (Z.left.V.obj.map u x)) _ _ h)
  have hα_inv : ∀ (Z : Over U) (T : Scheme.{u}ᵒᵖ) (x : Z.left.V.obj.obj T),
      (εInvLeft Z).α T x = Z.hom.α T x :=
    fun Z T x => etaleSiteHom_α_ofComponents (U := Z.left)
      (V := ((sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U).obj Z).left)
      (𝟙 Z.left.V) (fun T' y => Z.hom.α T' y) _ T x
  have hα_hom : ∀ (Z : Over U) (T : Scheme.{u}ᵒᵖ) (x : Z.left.V.obj.obj T),
      (εHomLeft Z).α T x = (Z.hom.α T x).symm :=
    fun Z T x => etaleSiteHom_α_ofComponents
      (U := ((sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U).obj Z).left) (V := Z.left)
      (𝟙 Z.left.V) (fun T' y => (Z.hom.α T' y).symm) _ T x
  let εInvApp (Z : Over U) : Z ⟶ (sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U).obj Z :=
    Over.homMk (εInvLeft Z) (EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => heq_of_eq <|
      (congrArg Iso.hom (etaleSiteHom_α_comp (εInvLeft Z)
        (sliceChartArrow hX U ((sliceForgetFunctor hX U).obj Z)) T x)).trans <|
        (congrArg₂ (· ≫ ·) (congrArg Iso.hom (hα_inv Z T x))
          (hα_arrow ((sliceForgetFunctor hX U).obj Z) T x)).trans
          (Category.comp_id _)))
  let εHomApp (Z : Over U) : (sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U).obj Z ⟶ Z :=
    Over.homMk (εHomLeft Z) (EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => heq_of_eq <|
      (congrArg Iso.hom (etaleSiteHom_α_comp (εHomLeft Z) Z.hom T x)).trans <|
        (congrArg (· ≫ (Z.hom.α T x).hom) (congrArg Iso.hom (hα_hom Z T x))).trans <|
          (Z.hom.α T x).inv_hom_id.trans (hα_arrow ((sliceForgetFunctor hX U).obj Z) T x).symm))
  have hHeqOver : ∀ {A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {k₁ k₂ : A ⟶ U} (hk : k₁ = k₂) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T)
      (m : (ULift.up (Discrete.mk (k₂.φ.hom.app T x))) ⟶
        (ULift.up (Discrete.mk (k₁.φ.hom.app T x)))),
      (k₁.α T x).hom ≍ (k₂.α T x).hom ≫ (U.v.app ⟨T⟩).toFunctor.map m := by
    rintro A k₁ _ rfl T x m
    have hm : m = 𝟙 _ := (hSub T _ _).elim _ _
    refine heq_of_eq ?_
    exact (Category.comp_id _).symm.trans <|
      congrArg ((k₁.α T x).hom ≫ ·) <|
        (CategoryTheory.Functor.map_id ((U.v.app ⟨T⟩).toFunctor) _).symm.trans <|
          congrArg ((U.v.app ⟨T⟩).toFunctor.map) hm.symm
  let εSymm : 𝟭 (Over U) ≅ sliceForgetFunctor hX U ⋙ sliceChartFunctor hX U :=
    NatIso.ofComponents
      (fun Z =>
        { hom := εInvApp Z
          inv := εHomApp Z
          hom_inv_id := by
            apply Over.OverMorphism.ext
            change εInvLeft Z ≫ εHomLeft Z = 𝟙 Z.left
            exact EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => heq_of_eq <|
              (congrArg Iso.hom (etaleSiteHom_α_comp (εInvLeft Z) (εHomLeft Z) T x)).trans <|
                (congrArg₂ (· ≫ ·) (congrArg Iso.hom (hα_inv Z T x))
                  (congrArg Iso.hom (hα_hom Z T x))).trans <|
                  (Z.hom.α T x).hom_inv_id.trans (hα_id Z.left T x).symm)
          inv_hom_id := by
            apply Over.OverMorphism.ext
            change εHomLeft Z ≫ εInvLeft Z = 𝟙 _
            exact EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => heq_of_eq <|
              (congrArg Iso.hom (etaleSiteHom_α_comp (εHomLeft Z) (εInvLeft Z) T x)).trans <|
                (congrArg₂ (· ≫ ·) (congrArg Iso.hom (hα_hom Z T x))
                  (congrArg Iso.hom (hα_inv Z T x))).trans <|
                  (Z.hom.α T x).inv_hom_id.trans (hα_id _ T x).symm) })
      (fun {Z₁ Z₂} g => by
        apply Over.OverMorphism.ext
        change g.left ≫ εInvLeft Z₂ =
          εInvLeft Z₁ ≫ sliceChartMorphism hX U ((sliceForgetFunctor hX U).map g)
        apply EtaleSiteHom.ext_α
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · intro T x
          have hL : ((g.left ≫ εInvLeft Z₂).α T x).hom = ((g.left ≫ Z₂.hom).α T x).hom :=
            (congrArg Iso.hom (etaleSiteHom_α_comp g.left (εInvLeft Z₂) T x)).trans <|
              (congrArg ((g.left.α T x).hom ≫ ·)
                (congrArg Iso.hom (hα_inv Z₂ T (g.left.φ.hom.app T x)))).trans
                (congrArg Iso.hom (etaleSiteHom_α_comp g.left Z₂.hom T x)).symm
          have hR : ((εInvLeft Z₁ ≫
              sliceChartMorphism hX U ((sliceForgetFunctor hX U).map g)).α T x).hom =
              (Z₁.hom.α T x).hom ≫
                (U.v.app ⟨T⟩).toFunctor.map (((sliceForgetFunctor hX U).map g).α T x).hom :=
            (congrArg Iso.hom (etaleSiteHom_α_comp (εInvLeft Z₁)
              (sliceChartMorphism hX U ((sliceForgetFunctor hX U).map g)) T x)).trans <|
              congrArg₂ (· ≫ ·)
                (congrArg Iso.hom (hα_inv Z₁ T x))
                (hα_chartMorph ((sliceForgetFunctor hX U).map g) T x)
          exact (heq_of_eq hL).trans <|
            (hHeqOver (Over.w g) T x (((sliceForgetFunctor hX U).map g).α T x).hom).trans
              (heq_of_eq hR).symm)
  exact ⟨η, εSymm.symm, fun _ => rfl, fun Z => ⟨rfl, fun T x => heq_of_eq (hα_inv Z T x)⟩⟩

end HodgeAtoms.Stack
