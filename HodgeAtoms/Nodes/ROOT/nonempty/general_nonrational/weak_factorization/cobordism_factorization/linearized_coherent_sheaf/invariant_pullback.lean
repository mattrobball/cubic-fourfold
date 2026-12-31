module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_transports

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
  Scheme.Modules
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms.CoherentLinearizationGeneral

/-- The comparison map between pullbacks of `θ^*F` along two morphisms `f` and
`g` whose composites with `θ` agree: the pullback-composition comparisons and
the congruence along the agreement, in that order. -/
private noncomputable def invariantCompareHom {W X Z : Scheme} (θ : X ⟶ Z) {f g : W ⟶ X}
    (hf : f ≫ θ = g ≫ θ) (F : Z.Modules) :
    (pullback f).obj ((pullback θ).obj F) ⟶ (pullback g).obj ((pullback θ).obj F) :=
  (pullbackComp f θ).hom.app F ≫ (pullbackCongr hf).hom.app F ≫
    (pullbackComp g θ).inv.app F

/-- Concatenating two comparison maps along an intermediate morphism gives the
comparison along the concatenated agreement. -/
private theorem invariantCompareHom_trans {W X Z : Scheme} (θ : X ⟶ Z)
    {f g h : W ⟶ X} (hf : f ≫ θ = g ≫ θ) (hg : g ≫ θ = h ≫ θ) (F : Z.Modules) :
    invariantCompareHom θ hf F ≫ invariantCompareHom θ hg F =
      invariantCompareHom θ (hf.trans hg) F := by
  have hcongr : (pullbackCongr hf).hom.app F ≫ (pullbackCongr hg).hom.app F =
      (pullbackCongr (hf.trans hg)).hom.app F := by
    simp [pullbackCongr, eqToHom_trans]
  simp only [invariantCompareHom, Category.assoc]
  rw [reassoc_of% (Iso.inv_hom_id_app (pullbackComp g θ) F), reassoc_of% hcongr]

/-- Pulling a comparison map back along `t` gives, up to the associativity
comparisons, the comparison map for the composite morphisms. -/
private theorem invariantCompareHom_map {W V X Z : Scheme} (θ : X ⟶ Z) (t : W ⟶ V)
    {f g : V ⟶ X} (hf : f ≫ θ = g ≫ θ) (F : Z.Modules) :
    (pullbackComp t f).inv.app ((pullback θ).obj F) ≫
        (pullback t).map (invariantCompareHom θ hf F) ≫
        (pullbackComp t g).hom.app ((pullback θ).obj F) =
      invariantCompareHom θ (f := t ≫ f) (g := t ≫ g)
        (by rw [Category.assoc, Category.assoc, hf]) F := by
  simp only [invariantCompareHom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app,
    reassoc_of% pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app,
    reassoc_of% pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app,
    Iso.inv_hom_id_app]
  simp [pullbackCongr, eqToHom_trans]

/-- Unit law for the comparison map, in the grouped form of the linearization
structure: the congruence proofs are inferred from the original law before the
target law is supplied. -/
private theorem invariantUnitEq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {Z : Scheme} (θ : X ⟶ Z)
    (hθ : (ModObj.smul (M := G) (X := Over.mk p)).left ≫ θ =
      (snd G (Over.mk p)).left ≫ θ)
    (F : Z.Modules) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let u := (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p))
    let hua : u ≫ a = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      rfl
    let huq : u ≫ q = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
        snd G (Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
      rfl
    (φ : (pullback a).obj ((pullback θ).obj F) ⟶ (pullback q).obj ((pullback θ).obj F)) →
      φ = invariantCompareHom θ hθ F →
    (pullbackId X).inv.app ((pullback θ).obj F) ≫
      (pullbackCongr hua.symm).hom.app ((pullback θ).obj F) ≫
      (pullbackComp u a).inv.app ((pullback θ).obj F) ≫
      (pullback u).map φ ≫
      (pullbackComp u q).hom.app ((pullback θ).obj F) ≫
      (pullbackCongr huq).hom.app ((pullback θ).obj F) ≫
      (pullbackId X).hom.app ((pullback θ).obj F) = 𝟙 ((pullback θ).obj F) := by
  intro a q u hua huq φ hφ
  subst hφ
  have hleft : (pullbackId X).inv.app ((pullback θ).obj F) ≫
        (pullbackComp (𝟙 X) θ).hom.app F =
      𝟙 ((pullback θ).obj F) := by
    apply (cancel_epi ((pullbackId X).hom.app ((pullback θ).obj F))).mp
    simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp, Category.comp_id]
    apply (cancel_epi ((pullbackComp (𝟙 X) θ).inv.app F)).mp
    exact (Iso.inv_hom_id_app (pullbackComp (𝟙 X) θ) F).trans
      (pseudofunctor_right_unitality_app θ F).symm
  have hright : (pullbackId X).hom.app ((pullback θ).obj F) =
      (pullbackComp (𝟙 X) θ).hom.app F ≫ eqToHom (by simp) := by
    apply (cancel_epi ((pullbackComp (𝟙 X) θ).inv.app F)).mp
    rw [pseudofunctor_right_unitality_app]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp, eqToHom_trans]
  rw [reassoc_of% (invariantCompareHom_map (f := a) (g := q) θ u hθ F)]
  simp only [invariantCompareHom, Category.assoc]
  rw [reassoc_of% pullbackCongr_hom_app_comp_pullbackComp_hom_app, hright,
    reassoc_of% pullbackCongr_hom_app_comp_pullbackComp_hom_app,
    reassoc_of% hleft,
    reassoc_of% (Iso.inv_hom_id_app (pullbackComp (u ≫ q) θ) F)]
  simp [pullbackCongr, eqToHom_trans]; rfl

/-- Cocycle law for the comparison map over free morphisms: pulling the
comparison map back along multiplication agrees with two successive actions,
by coherence of the pullback comparisons. -/
private theorem invariantCocycleCore {X P V Z : Scheme} (θ : X ⟶ Z)
    {a q : P ⟶ X} {m b r : V ⟶ P}
    ⦃hma : m ≫ a = b ≫ a⦄ ⦃hbq : b ≫ q = r ≫ a⦄ ⦃hmq : m ≫ q = r ≫ q⦄
    {hθ' : a ≫ θ = q ≫ θ} (F : Z.Modules)
    (aY qY : P ⟶ X) (mY bY rY : V ⟶ P)
    (ha : a = aY) (hq : q = qY) (hm : m = mY) (hb : b = bY) (hr : r = rY)
    ⦃hmaY : mY ≫ aY = bY ≫ aY⦄ ⦃hbqY : bY ≫ qY = rY ≫ aY⦄ ⦃hmqY : mY ≫ qY = rY ≫ qY⦄
    {N : X.Modules} (θt : (pullback aY).obj N ⟶ (pullback qY).obj N)
    (hN : N = (pullback θ).obj F)
    (hθ : HEq θt (invariantCompareHom θ hθ' F)) :
    (pullbackComp mY aY).inv.app N ≫
      (pullback mY).map θt ≫
      (pullbackComp mY qY).hom.app N ≫
      (pullbackCongr hmqY).hom.app N =
    (pullbackCongr hmaY).hom.app N ≫
      (pullbackComp bY aY).inv.app N ≫
      (pullback bY).map θt ≫
      (pullbackComp bY qY).hom.app N ≫
      (pullbackCongr hbqY).hom.app N ≫
      (pullbackComp rY aY).inv.app N ≫
      (pullback rY).map θt ≫
      (pullbackComp rY qY).hom.app N := by
  subst ha
  subst hq
  subst hm
  subst hb
  subst hr
  subst hN
  obtain rfl := eq_of_heq hθ
  rw [reassoc_of% (invariantCompareHom_map (f := a) (g := q) θ m hθ' F),
    reassoc_of% (invariantCompareHom_map (f := a) (g := q) θ b hθ' F),
    invariantCompareHom_map (f := a) (g := q) θ r hθ' F]
  simp only [invariantCompareHom, Category.assoc]
  rw [reassoc_of% pullbackCongr_hom_app_comp_pullbackComp_hom_app,
    reassoc_of% pullbackCongr_hom_app_comp_pullbackComp_hom_app,
    reassoc_of% (Iso.inv_hom_id_app (pullbackComp (b ≫ q) θ) F)]
  have hmid : (pullbackComp (m ≫ q) θ).inv.app F ≫
        (pullbackCongr hmq).hom.app ((pullback θ).obj F) ≫
        (pullbackComp (r ≫ q) θ).hom.app F =
      eqToHom (by rw [hmq]) := by
    rw [pullbackCongr_hom_app_comp_pullbackComp_hom_app,
      reassoc_of% (Iso.inv_hom_id_app (pullbackComp (m ≫ q) θ) F)]
  apply (cancel_mono ((pullbackComp (r ≫ q) θ).hom.app F)).mp
  simp only [Category.assoc]
  rw [hmid, Iso.inv_hom_id_app]
  simp only [Category.comp_id, pullbackCongr, eqToHom_trans, eqToIso.hom, eqToHom_app]

/-- Cocycle law for the comparison map, in the grouped form of the
linearization structure: the congruence proofs are inferred from the original
law before the target law is supplied. -/
private theorem invariantCocycleEq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {Z : Scheme} (θ : X ⟶ Z)
    (hθ : (ModObj.smul (M := G) (X := Over.mk p)).left ≫ θ =
      (snd G (Over.mk p)).left ≫ θ)
    (F : Z.Modules) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let m := (Over.forget S).map (μ[G] ▷ (Over.mk p))
    let b := (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
    let r := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))
    ∀ ⦃hma : m ≫ a = b ≫ a⦄ ⦃hbq : b ≫ q = r ≫ a⦄ ⦃hmq : m ≫ q = r ≫ q⦄
      (φ : (pullback a).obj ((pullback θ).obj F) ⟶ (pullback q).obj ((pullback θ).obj F)),
      HEq φ (invariantCompareHom θ hθ F) →
    (pullbackComp m a).inv.app ((pullback θ).obj F) ≫
      (pullback m).map φ ≫
      (pullbackComp m q).hom.app ((pullback θ).obj F) ≫
      (pullbackCongr hmq).hom.app ((pullback θ).obj F) =
    (pullbackCongr hma).hom.app ((pullback θ).obj F) ≫
      (pullbackComp b a).inv.app ((pullback θ).obj F) ≫
      (pullback b).map φ ≫
      (pullbackComp b q).hom.app ((pullback θ).obj F) ≫
      (pullbackCongr hbq).hom.app ((pullback θ).obj F) ≫
      (pullbackComp r a).inv.app ((pullback θ).obj F) ≫
      (pullback r).map φ ≫
      (pullbackComp r q).hom.app ((pullback θ).obj F) := by
  intro a q m b r hma hbq hmq φ hφ
  exact invariantCocycleCore (X := (Over.forget S).obj (Over.mk p))
    (P := (Over.forget S).obj (G ⊗ Over.mk p))
    (V := (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p)) (a := a) (q := q) (m := m) (b := b)
    (r := r) (hma := hma) (hbq := hbq) (hmq := hmq) (hθ' := hθ) θ F a q m b r
    rfl rfl rfl rfl rfl φ rfl hφ

/-- Cocycle law for any map heterogeneously equal to the invariant-pullback
comparison map, in the grouped form of the linearization structure. -/
theorem cocycle_eq_of_heq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {Z : Scheme} (θ : X ⟶ Z)
    (hθ : (ModObj.smul (M := G) (X := Over.mk p)).left ≫ θ =
      (snd G (Over.mk p)).left ≫ θ)
    (F : Z.Modules) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let m := (Over.forget S).map (μ[G] ▷ (Over.mk p))
    let b := (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
    let r := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))
    ∀ ⦃hma : m ≫ a = b ≫ a⦄ ⦃hbq : b ≫ q = r ≫ a⦄ ⦃hmq : m ≫ q = r ≫ q⦄
      (φ : (pullback a).obj ((pullback θ).obj F) ⟶ (pullback q).obj ((pullback θ).obj F)),
      HEq φ ((pullbackComp a θ).hom.app F ≫ (pullbackCongr hθ).hom.app F ≫
        (pullbackComp q θ).inv.app F) →
    (pullbackComp m a).inv.app ((pullback θ).obj F) ≫
      (pullback m).map φ ≫
      (pullbackComp m q).hom.app ((pullback θ).obj F) ≫
      (pullbackCongr hmq).hom.app ((pullback θ).obj F) =
    (pullbackCongr hma).hom.app ((pullback θ).obj F) ≫
      (pullbackComp b a).inv.app ((pullback θ).obj F) ≫
      (pullback b).map φ ≫
      (pullbackComp b q).hom.app ((pullback θ).obj F) ≫
      (pullbackCongr hbq).hom.app ((pullback θ).obj F) ≫
      (pullbackComp r a).inv.app ((pullback θ).obj F) ≫
      (pullback r).map φ ≫
      (pullbackComp r q).hom.app ((pullback θ).obj F) := by
  intro a q m b r hma hbq hmq φ hφ
  exact invariantCocycleCore (X := (Over.forget S).obj (Over.mk p))
    (P := (Over.forget S).obj (G ⊗ Over.mk p))
    (V := (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p)) (a := a) (q := q) (m := m) (b := b)
    (r := r) (hma := hma) (hbq := hbq) (hmq := hmq) (hθ' := hθ) θ F a q m b r
    rfl rfl rfl rfl rfl φ rfl hφ

/-- Canonical linearization of a pullback along an invariant map: if `θ` is
invariant for the action (the action and projection composites with `θ`
agree), then `θ^*F` carries the trivial linearization given by the pullback
comparisons. -/
@[blueprint "linearization_of_invariant_pullback"]
theorem exists_ofInvariant
    {S : Scheme} {G : Over S} [GrpObj G] {X : Scheme} (p : X ⟶ S)
    [ModObj G (Over.mk p)]
    {Z : Scheme} (θ : X ⟶ Z)
    (hθ : (ModObj.smul (M := G) (X := Over.mk p)).left ≫ θ =
      (snd G (Over.mk p)).left ≫ θ)
    (F : Z.Modules) (hF : SheafOfModules.IsCoherent ((Scheme.Modules.pullback θ).obj F)) :
    ∃ lin : CoherentLinearizationGeneral (G := G) p ((Scheme.Modules.pullback θ).obj F),
      lin.pullbackIso.hom =
        (Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := Over.mk p)).left θ).hom.app
    F ≫
              (Scheme.Modules.pullbackCongr hθ).hom.app F ≫
              (Scheme.Modules.pullbackComp (snd G (Over.mk p)).left θ).inv.app F := by
  have hΦhom : ((Scheme.Modules.pullbackComp
          (ModObj.smul (M := G) (X := Over.mk p)).left θ).hom.app F ≫
        (Scheme.Modules.pullbackCongr hθ).hom.app F ≫
        (Scheme.Modules.pullbackComp (snd G (Over.mk p)).left θ).inv.app F) ≫
      ((Scheme.Modules.pullbackComp (snd G (Over.mk p)).left θ).hom.app F ≫
        (Scheme.Modules.pullbackCongr hθ).inv.app F ≫
        (Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := Over.mk p)).left θ).inv.app
          F) = 𝟙 _ := by
    simp only [Category.assoc]
    rw [reassoc_of% (Iso.inv_hom_id_app
        (Scheme.Modules.pullbackComp (snd G (Over.mk p)).left θ) F),
      reassoc_of% (Iso.hom_inv_id_app (Scheme.Modules.pullbackCongr hθ) F),
      Iso.hom_inv_id_app]
  have hΦinv : ((Scheme.Modules.pullbackComp (snd G (Over.mk p)).left θ).hom.app F ≫
        (Scheme.Modules.pullbackCongr hθ).inv.app F ≫
        (Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := Over.mk p)).left θ).inv.app
          F) ≫
      ((Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := Over.mk p)).left θ).hom.app
          F ≫
        (Scheme.Modules.pullbackCongr hθ).hom.app F ≫
        (Scheme.Modules.pullbackComp (snd G (Over.mk p)).left θ).inv.app F) = 𝟙 _ := by
    simp only [Category.assoc]
    rw [reassoc_of% (Iso.inv_hom_id_app
        (Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := Over.mk p)).left θ) F),
      reassoc_of% (Iso.inv_hom_id_app (Scheme.Modules.pullbackCongr hθ) F),
      Iso.hom_inv_id_app]
  refine ⟨{ pullbackIso := Iso.mk _ _ hΦhom hΦinv,
             isCoherent := hF, unit := ?_, cocycle := ?_ }, rfl⟩
  · exact invariantUnitEq p θ hθ F _ rfl
  · exact invariantCocycleEq p θ hθ F _ (HEq.refl _)

end HodgeAtoms.CoherentLinearizationGeneral
