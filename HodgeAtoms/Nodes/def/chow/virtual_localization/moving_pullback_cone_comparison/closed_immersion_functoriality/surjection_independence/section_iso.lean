module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

/-!
# Maps to the total space of a bundle given by the same section are isomorphic
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Components of a composite of cells. -/
private theorem comp_app {A B : StackInGroupoids.{u}} {f₁ f₂ f₃ : StackInGroupoids.Hom A B}
    (e₁ : @Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f₁ f₂)
    (e₂ : @Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f₂ f₃)
    (x : A.toSchPseudofunctor.CoGrothendieck) :
    (coGrothendieckMapIso (e₁ ≪≫ e₂)).hom.app x =
      (coGrothendieckMapIso e₁).hom.app x ≫ (coGrothendieckMapIso e₂).hom.app x := by
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
    Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    CategoryTheory.Cat.Hom.toNatTrans_comp]
  simp only [CategoryTheory.NatTrans.comp_app]
  rw [Functor.map_comp]

/-- Components of an equality cell. -/
private theorem eq_app {F G : SchPseudofunctor.{u}} {f₁ f₂ : Pseudofunctor.StrongTrans F G}
    (h : f₁ = f₂) (x : Pseudofunctor.CoGrothendieck F) :
    (coGrothendieckMapIso (@eqToIso _ Pseudofunctor.StrongTrans.homCategory f₁ f₂ h)).hom.app x =
      eqToHom (congrArg (fun k => (map k).obj x) h) := by
  subst h
  rw [eqToIso_refl, eqToHom_refl, coGrothendieckMapIso_hom_app]
  simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
    CategoryTheory.Cat.Hom₂.id_app]
  exact (Pseudofunctor.CoGrothendieck.ι G x.base).map_id _

/-- Components of the inverse of a cell. -/
private theorem symm_app {A B : StackInGroupoids.{u}} {f₁ f₂ : StackInGroupoids.Hom A B}
    (e : @Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f₁ f₂)
    (x : A.toSchPseudofunctor.CoGrothendieck) :
    (coGrothendieckMapIso e.symm).hom.app x ≫ (coGrothendieckMapIso e).hom.app x = 𝟙 _ := by
  rw [← comp_app, Iso.symm_self_id]
  exact (eq_app rfl x).trans (eqToHom_refl _ _)

/-- **Equal sections give isomorphic maps.** Let `a` and `b` be maps to the total space `V` of a bundle on `X`
over the same map `ζ` to `X`, given by sections `s` and `t`. If `s` and `t` agree at the images of the test
points of `Q` under `g : Q ⟶ Y`, then `a` and `b` are isomorphic after composition with `g`. -/
theorem nonempty_iso_of_eq_sections {Q Y X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {r : ℕ}
    {N : StackFiniteLocallyFreeModule X} (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r N)
    (g : StackInGroupoids.Hom Q Y) (a b : StackInGroupoids.Hom Y V.total)
    (ζ : StackInGroupoids.Hom Y X)
    (χa : @Iso (Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp V.proj) ζ)
    (χb : @Iso (Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (b.vcomp V.proj) ζ)
    (s t : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map ζ).obj y)))
    (ha : ∀ y, V.universal.1 (op ((map a).obj y)) =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso χa).hom.app y).op (s y))
    (hb : ∀ y, V.universal.1 (op ((map b).obj y)) =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso χb).hom.app y).op (t y))
    (h : ∀ q : Q.toSchPseudofunctor.CoGrothendieck, s ((map g).obj q) = t ((map g).obj q)) :
    Nonempty (@Iso (Q.toSchPseudofunctor ⟶ V.total.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp a) (g.vcomp b)) := by
  let F := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let Θ₀ := χa ≪≫ χb.symm
  let W := @Bicategory.whiskerLeftIso SchPseudofunctor _ Q.toSchPseudofunctor Y.toSchPseudofunctor
    X.toSchPseudofunctor g _ _ Θ₀
  let Θ : @Iso (Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((g.vcomp a).vcomp V.proj) ((g.vcomp b).vcomp V.proj) :=
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc g a V.proj)) ≪≫ W ≪≫
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc g b V.proj).symm)
  have hW : ∀ q, (coGrothendieckMapIso W).hom.app q =
      (coGrothendieckMapIso Θ₀).hom.app ((map g).obj q) := by
    intro q
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, Bicategory.whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, CategoryTheory.Cat.whiskerLeft_app]
    rfl
  have hΘ : ∀ q, (coGrothendieckMapIso Θ).hom.app q =
      (coGrothendieckMapIso Θ₀).hom.app ((map g).obj q) := by
    intro q
    dsimp only [Θ]
    rw [comp_app, comp_app, hW, eq_app, eq_app]
    have h1 : ∀ {x y : X.toSchPseudofunctor.CoGrothendieck} (p : x = x) (p' : y = y) (k : x ⟶ y),
        eqToHom p ≫ k ≫ eqToHom p' = k := by
      intro x y p p' k
      simp
    exact h1 rfl rfl _
  have key : ∀ y : Y.toSchPseudofunctor.CoGrothendieck, s y = t y →
      V.universal.1 (op ((map a).obj y)) =
        F.map ((coGrothendieckMapIso Θ₀).hom.app y).op (V.universal.1 (op ((map b).obj y))) := by
    intro y hy
    have h1 := symm_app χb y
    have h2 : (coGrothendieckMapIso Θ₀).hom.app y ≫ (coGrothendieckMapIso χb).hom.app y =
        (coGrothendieckMapIso χa).hom.app y := by
      dsimp only [Θ₀]
      rw [comp_app, Category.assoc, h1, Category.comp_id]
    rw [ha, hb, hy, ← h2]
    exact congrArg (fun k => k (t y)) (F.map_comp ((coGrothendieckMapIso χb).hom.app y).op
      ((coGrothendieckMapIso Θ₀).hom.app y).op)
  obtain ⟨γ, -⟩ := exists_iso_of_bundleTotal_universal_eq_withCell hX N V (g.vcomp a) (g.vcomp b) Θ
    fun q => (key _ (h q)).trans (congrArg (fun k => F.map (Quiver.Hom.op k)
      (V.universal.1 (op ((map b).obj ((map g).obj q))))) (hΘ q).symm)
  exact ⟨γ⟩

/-- The cell of a map over `X` after composition with `g`, with its components. -/
theorem exists_whisker_section_cell {Q Y T X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Q Y)
    (a : StackInGroupoids.Hom Y T) (p : StackInGroupoids.Hom T X) (ζ : StackInGroupoids.Hom Y X)
    (χ : @Iso (Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp p) ζ) :
    ∃ χ' : @Iso (Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((g.vcomp a).vcomp p) (g.vcomp ζ),
      ∀ q, (coGrothendieckMapIso χ').hom.app q = (coGrothendieckMapIso χ).hom.app ((map g).obj q) := by
  let W := @Bicategory.whiskerLeftIso SchPseudofunctor _ Q.toSchPseudofunctor Y.toSchPseudofunctor
    X.toSchPseudofunctor g _ _ χ
  refine ⟨(@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc g a p)) ≪≫ W,
    fun q => ?_⟩
  have hW : (coGrothendieckMapIso W).hom.app q = (coGrothendieckMapIso χ).hom.app ((map g).obj q) := by
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, Bicategory.whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, CategoryTheory.Cat.whiskerLeft_app]
    rfl
  rw [comp_app, hW, eq_app]
  exact Category.id_comp _

end HodgeAtoms.Stack
