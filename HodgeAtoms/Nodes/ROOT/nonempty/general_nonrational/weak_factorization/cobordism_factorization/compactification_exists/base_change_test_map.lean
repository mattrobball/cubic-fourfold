module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules

universe u

namespace HodgeAtoms

/-- **Flat base change as a test for maps.** For a cartesian square `g' ≫ π = k ≫ g` with `g`
flat, a map into `g^* π_* M` is the same as a map `k^* N ⟶ g'^* M`. -/
theorem bijective_pullback_map_comp_counit {X Y X' W : Scheme.{u}} {π : X ⟶ Y} {k : X' ⟶ W}
    {g : W ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' k π g) [QuasiCompact π] [QuasiSeparated π]
    [Flat g] (M : X.Modules) [M.IsQuasicoherent] (N : W.Modules) :
    Function.Bijective fun φ : N ⟶ (pullback g).obj ((pushforward π).obj M) =>
      (pullback k).map φ ≫
        (pullbackCompIsoOfCommSq H.toCommSq).inv.app ((pushforward π).obj M) ≫
        (pullback g').map ((pullbackPushforwardAdjunction π).counit.app M) := by
  have : IsIso ((pushforwardBaseChange H.toCommSq).app M) := isIso_pushforwardBaseChange_app H M
  have hβ : (pushforwardBaseChange H.toCommSq).app M =
      (pullbackPushforwardAdjunction k).homEquiv _ _
        ((pullbackCompIsoOfCommSq H.toCommSq).inv.app ((pushforward π).obj M) ≫
          (pullback g').map ((pullbackPushforwardAdjunction π).counit.app M)) := by
    have h1 := pullback_map_unit_comp_pushforwardBaseChange_app H.toCommSq
      ((pushforward π).obj M)
    have h2 : (pullback g).map ((pushforward π).map
          ((pullbackPushforwardAdjunction π).counit.app M)) ≫
          (pushforwardBaseChange H.toCommSq).app M =
        (pushforwardBaseChange H.toCommSq).app ((pullback π).obj ((pushforward π).obj M)) ≫
          (pushforward k).map ((pullback g').map
            ((pullbackPushforwardAdjunction π).counit.app M)) :=
      (pushforwardBaseChange H.toCommSq).naturality
        ((pullbackPushforwardAdjunction π).counit.app M)
    have h3 := (pullbackPushforwardAdjunction π).right_triangle_components M
    have hc : (pullbackComp k g).hom.app ((pushforward π).obj M) ≫
          (pullbackCongr H.toCommSq.w.symm).hom.app ((pushforward π).obj M) ≫
          (pullbackComp g' π).inv.app ((pushforward π).obj M) =
        (pullbackCompIsoOfCommSq H.toCommSq).inv.app ((pushforward π).obj M) := by
      rw [pullbackCompIsoOfCommSq_inv_app]
      simp [pullbackCongr]
    have h4 : (pullback g).map ((pullbackPushforwardAdjunction π).unit.app
          ((pushforward π).obj M)) ≫
        (pullback g).map ((pushforward π).map
          ((pullbackPushforwardAdjunction π).counit.app M)) = 𝟙 _ := by
      rw [← Functor.map_comp, h3]
      exact (pullback g).map_id _
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← hc]
    calc (pushforwardBaseChange H.toCommSq).app M
        = (pullback g).map ((pullbackPushforwardAdjunction π).unit.app
              ((pushforward π).obj M)) ≫
            (pullback g).map ((pushforward π).map
              ((pullbackPushforwardAdjunction π).counit.app M)) ≫
            (pushforwardBaseChange H.toCommSq).app M := by
          rw [← Category.assoc, h4]
          exact (Category.id_comp _).symm
      _ = ((pullback g).map ((pullbackPushforwardAdjunction π).unit.app
              ((pushforward π).obj M)) ≫
            (pushforwardBaseChange H.toCommSq).app
              ((pullback π).obj ((pushforward π).obj M))) ≫
            (pushforward k).map ((pullback g').map
              ((pullbackPushforwardAdjunction π).counit.app M)) := by
          rw [h2, Category.assoc]
      _ = _ := by
          rw [h1, Category.assoc]
  have key : (fun φ : N ⟶ (pullback g).obj ((pushforward π).obj M) =>
        (pullback k).map φ ≫
          (pullbackCompIsoOfCommSq H.toCommSq).inv.app ((pushforward π).obj M) ≫
          (pullback g').map ((pullbackPushforwardAdjunction π).counit.app M)) =
      fun φ => ((pullbackPushforwardAdjunction k).homEquiv _ _).symm
        ((Iso.refl N).homCongr (asIso ((pushforwardBaseChange H.toCommSq).app M)) φ) := by
    funext φ
    rw [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, asIso_hom,
      Adjunction.homEquiv_naturality_left_symm, hβ]
    exact congrArg ((pullback k).map φ ≫ ·) (Equiv.symm_apply_apply _ _).symm
  rw [key]
  exact ((pullbackPushforwardAdjunction k).homEquiv _ _).symm.bijective.comp
    (Equiv.bijective _)

/-- A map into `g^* π_* M` is determined by any lift of its pullback along the other side of a
flat cartesian square, after composing with the counit. -/
theorem eq_of_baseChange_transport {X Y X' W : Scheme.{u}} {π : X ⟶ Y} {k : X' ⟶ W}
    {g : W ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' k π g) [QuasiCompact π] [QuasiSeparated π]
    [Flat g] (M : X.Modules) [M.IsQuasicoherent] {N : W.Modules} {P : X'.Modules}
    (e : P ≅ (pullback k).obj N) {φ₁ φ₂ : N ⟶ (pullback g).obj ((pushforward π).obj M)}
    {Ψ₁ Ψ₂ : P ⟶ (pullback g').obj ((pullback π).obj ((pushforward π).obj M))}
    (h₁ : Ψ₁ ≫ (pullbackCompIsoOfCommSq H.toCommSq).hom.app ((pushforward π).obj M) =
      e.hom ≫ (pullback k).map φ₁)
    (h₂ : Ψ₂ ≫ (pullbackCompIsoOfCommSq H.toCommSq).hom.app ((pushforward π).obj M) =
      e.hom ≫ (pullback k).map φ₂)
    (h : Ψ₁ ≫ (pullback g').map ((pullbackPushforwardAdjunction π).counit.app M) =
      Ψ₂ ≫ (pullback g').map ((pullbackPushforwardAdjunction π).counit.app M)) :
    φ₁ = φ₂ := by
  have test : ∀ (φ : N ⟶ (pullback g).obj ((pushforward π).obj M))
      (Ψ : P ⟶ (pullback g').obj ((pullback π).obj ((pushforward π).obj M))),
      Ψ ≫ (pullbackCompIsoOfCommSq H.toCommSq).hom.app ((pushforward π).obj M) =
        e.hom ≫ (pullback k).map φ →
      (pullback k).map φ ≫
          (pullbackCompIsoOfCommSq H.toCommSq).inv.app ((pushforward π).obj M) ≫
          (pullback g').map ((pullbackPushforwardAdjunction π).counit.app M) =
        e.inv ≫ Ψ ≫ (pullback g').map ((pullbackPushforwardAdjunction π).counit.app M) := by
    intro φ Ψ hΨ
    rw [← cancel_epi e.hom, e.hom_inv_id_assoc, ← reassoc_of% hΨ, Iso.hom_inv_id_app_assoc]
  apply (bijective_pullback_map_comp_counit H M N).injective
  change (pullback k).map φ₁ ≫ _ = (pullback k).map φ₂ ≫ _
  rw [test φ₁ Ψ₁ h₁, test φ₂ Ψ₂ h₂, h]

/-- **Flat base change of an isomorphism.** An isomorphism `a'^* M ≅ q'^* M` over two cartesian
squares with the same left side and flat bases `a`, `q` descends to an isomorphism
`a^* π_* M ≅ q^* π_* M` compatible with the counit. -/
theorem exists_iso_of_baseChange {X Y P Q : Scheme.{u}} {π : X ⟶ Y} {k : Q ⟶ P}
    {a q : P ⟶ Y} {a' q' : Q ⟶ X} (HA : IsPullback a' k π a) (HQ : IsPullback q' k π q)
    [QuasiCompact π] [QuasiSeparated π] [Flat a] [Flat q] (M : X.Modules) [M.IsQuasicoherent]
    (φ : (pullback a').obj M ≅ (pullback q').obj M) :
    ∃ θ : (pullback a).obj ((pushforward π).obj M) ≅ (pullback q).obj ((pushforward π).obj M),
      ((pullbackCompIsoOfCommSq HA.toCommSq).hom.app ((pushforward π).obj M) ≫
          (pullback k).map θ.hom ≫
          (pullbackCompIsoOfCommSq HQ.toCommSq).inv.app ((pushforward π).obj M)) ≫
        (pullback q').map ((pullbackPushforwardAdjunction π).counit.app M) =
      (pullback a').map ((pullbackPushforwardAdjunction π).counit.app M) ≫ φ.hom := by
  obtain ⟨θ, hθ⟩ := (bijective_pullback_map_comp_counit HQ M
    ((pullback a).obj ((pushforward π).obj M))).surjective
    ((pullbackCompIsoOfCommSq HA.toCommSq).inv.app ((pushforward π).obj M) ≫
      (pullback a').map ((pullbackPushforwardAdjunction π).counit.app M) ≫ φ.hom)
  obtain ⟨θ', hθ'⟩ := (bijective_pullback_map_comp_counit HA M
    ((pullback q).obj ((pushforward π).obj M))).surjective
    ((pullbackCompIsoOfCommSq HQ.toCommSq).inv.app ((pushforward π).obj M) ≫
      (pullback q').map ((pullbackPushforwardAdjunction π).counit.app M) ≫ φ.inv)
  dsimp only at hθ hθ'
  have h₁ : θ ≫ θ' = 𝟙 _ := by
    apply (bijective_pullback_map_comp_counit HA M _).injective
    dsimp only
    rw [Functor.map_comp, Category.assoc, hθ', reassoc_of% hθ, φ.hom_inv_id, Category.comp_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂ : θ' ≫ θ = 𝟙 _ := by
    apply (bijective_pullback_map_comp_counit HQ M _).injective
    dsimp only
    rw [Functor.map_comp, Category.assoc, hθ, reassoc_of% hθ', φ.inv_hom_id, Category.comp_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  refine ⟨⟨θ, θ', h₁, h₂⟩, ?_⟩
  simp only [Category.assoc]
  rw [hθ, Iso.hom_inv_id_app_assoc]

end HodgeAtoms
