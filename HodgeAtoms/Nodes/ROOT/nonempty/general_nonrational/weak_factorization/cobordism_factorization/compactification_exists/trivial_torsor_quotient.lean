module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
import Mathlib.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.BaseChangeSection
import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange

public section

open CategoryTheory Opposite Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- A trivial `G`-torsor over `D` has `p : P ⟶ D` as an affine good quotient:
if `p` is invariant, `sigma` is a section of `p`, the shear map
`(G ◁ sigma) ≫ γ[G, P] : G ⊗ D ⟶ P` is an isomorphism, and `G` is affine over
the base, then `p` is an affine good quotient. The shear identity gives
`θ ≫ p = snd G D`, so `p` is affine since the second projection from
`G ⊗ D` is the base change of the affine morphism `G.hom`; `p` is surjective
since `sigma` is a section; and a section `s` over `p ⁻¹ O` invariant under
the action equals `p^* (sigma^* s)`, by pulling back along the isomorphism
`θ` and using invariance. -/
theorem affineGoodQuotient_of_trivialTorsor {S : Scheme.{u}} (G P D : Over S)
    [GrpObj G] [ModObj G P] [IsAffineHom G.hom]
    (p : P ⟶ D) (hp : γ[G, P] ≫ p = snd G P ≫ p)
    (sigma : D ⟶ P) (hsigma : sigma ≫ p = 𝟙 D)
    (hθ : IsIso ((G ◁ sigma) ≫ γ[G, P])) :
    affineGoodQuotient G P D inferInstance p hp := by
  haveI := hθ
  -- The shear identity `θ ≫ p = snd G D` in `Over S`.
  have hθp : ((G ◁ sigma) ≫ γ[G, P]) ≫ p = snd G D := by
    rw [Category.assoc, hp, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hsigma,
      Category.comp_id]
  have hinvL : (γ[G, P]).left ≫ p.left = (snd G P).left ≫ p.left :=
    congrArg Over.Hom.left hp
  have hσL : sigma.left ≫ p.left = 𝟙 D.left :=
    congrArg Over.Hom.left hsigma
  have hθL : ((G ◁ sigma) ≫ γ[G, P]).left ≫ p.left = (snd G D).left :=
    congrArg Over.Hom.left hθp
  have hθL' : ((G ◁ sigma) ≫ γ[G, P]).left
      = (G ◁ sigma).left ≫ (γ[G, P]).left :=
    Over.comp_left _ _
  have hinvθL : (inv ((G ◁ sigma) ≫ γ[G, P])).left
      ≫ ((G ◁ sigma) ≫ γ[G, P]).left = 𝟙 P.left :=
    congrArg Over.Hom.left (IsIso.inv_hom_id _)
  have hθφL : ((G ◁ sigma) ≫ γ[G, P]).left
      ≫ (inv ((G ◁ sigma) ≫ γ[G, P])).left = 𝟙 (G ⊗ D).left :=
    congrArg Over.Hom.left (IsIso.hom_inv_id _)
  haveI : IsIso ((G ◁ sigma) ≫ γ[G, P]).left :=
    ⟨⟨(inv ((G ◁ sigma) ≫ γ[G, P])).left, hθφL, hinvθL⟩⟩
  haveI : IsIso (inv ((G ◁ sigma) ≫ γ[G, P])).left :=
    ⟨⟨((G ◁ sigma) ≫ γ[G, P]).left, hinvθL, hθφL⟩⟩
  have hwhisk : (G ◁ sigma).left ≫ (snd G P).left
      = (snd G D).left ≫ sigma.left :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G sigma)
  -- `appLE` only depends on the morphism `f`, not on the proof `V ≤ f ⁻¹ᵁ U`.
  have appLE_eq_of_hom_eq : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
      (U : Y.Opens) (V : X.Opens) (e₁ : V ≤ f ⁻¹ᵁ U) (e₂ : V ≤ g ⁻¹ᵁ U),
      f.appLE U V e₁ = g.appLE U V e₂ := by
    intro X Y f g h U V e₁ e₂
    subst h
    rfl
  -- Affine: `p.left` is the composite of the inverse shear with `snd`.
  have hAffSnd : IsAffineHom (snd G D).left := by
    haveI : MorphismProperty.IsStableUnderBaseChangeAlong
        (@AlgebraicGeometry.IsAffineHom) D.hom :=
      { of_isPullback := fun h hg =>
          isAffineHom_isStableUnderBaseChange.of_isPullback h hg }
    exact MorphismProperty.pullback_snd
      (P := @AlgebraicGeometry.IsAffineHom)
      G.hom D.hom inferInstance
  have hAffP : IsAffineHom p.left := by
    have hp_eq : p.left
        = (inv ((G ◁ sigma) ≫ γ[G, P])).left ≫ (snd G D).left := by
      rw [← hθL, ← Category.assoc, hinvθL, Category.id_comp]
    rw [hp_eq]
    haveI := hAffSnd
    infer_instance
  -- Surjective: `sigma.left` is a section.
  have hSurj : Surjective p.left := by
    rw [AlgebraicGeometry.surjective_iff]
    refine fun y => ⟨sigma.left y, ?_⟩
    simp [← Scheme.Hom.comp_apply, hσL]
  refine affineGoodQuotient_of_sectionwise G P D p hinvL hAffP hSurj ?_
  intro O
  have hσO : O ≤ sigma.left ⁻¹ᵁ (p.left ⁻¹ᵁ O) :=
    (TauCeti.AlgebraicGeometry.preimage_preimage_of_comp_eq_id
      p.left hσL O).ge
  have hVeq : ((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)
      = (snd G D).left ⁻¹ᵁ O := by
    rw [← Scheme.Hom.comp_preimage, hθL]
  have hle : ((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)
      ≤ ((snd G D).left ≫ sigma.left) ⁻¹ᵁ (p.left ⁻¹ᵁ O) := by
    rw [Scheme.Hom.comp_preimage,
      TauCeti.AlgebraicGeometry.preimage_preimage_of_comp_eq_id
        p.left hσL O]
    exact le_of_eq hVeq
  have hle' : ((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)
      ≤ (snd G D).left ⁻¹ᵁ O :=
    le_of_eq hVeq
  have hle₁ : ((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)
      ≤ (G ◁ sigma).left ⁻¹ᵁ ((γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) := by
    apply le_of_eq
    rw [hθL', Scheme.Hom.comp_preimage]
  -- Injectivity of `p.left.app O`: `sigma` is a section.
  have hinj : Function.Injective (p.left.app O) := by
    have h := TauCeti.AlgebraicGeometry.app_comp_appLE_of_comp_eq_id
      p.left hσL O
    intro a b hab
    have ha : sigma.left.appLE (p.left ⁻¹ᵁ O) O hσO
        (p.left.app O a) = a := by
      have h2 := CategoryTheory.ConcreteCategory.congr_hom h a
      simpa using h2
    have hb : sigma.left.appLE (p.left ⁻¹ᵁ O) O hσO
        (p.left.app O b) = b := by
      have h2 := CategoryTheory.ConcreteCategory.congr_hom h b
      simpa using h2
    rw [← ha, ← hb, hab]
  -- Injectivity of the shear pullback: the shear is an isomorphism.
  have hθO : (p.left ⁻¹ᵁ O)
      ≤ (inv ((G ◁ sigma) ≫ γ[G, P])).left ⁻¹ᵁ
        (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) :=
    (TauCeti.AlgebraicGeometry.preimage_preimage_of_comp_eq_id
      ((G ◁ sigma) ≫ γ[G, P]).left hinvθL (p.left ⁻¹ᵁ O)).ge
  have hθinj : Function.Injective
      (((G ◁ sigma) ≫ γ[G, P]).left.app (p.left ⁻¹ᵁ O)) := by
    have h := TauCeti.AlgebraicGeometry.app_comp_appLE_of_comp_eq_id
      ((G ◁ sigma) ≫ γ[G, P]).left hinvθL (p.left ⁻¹ᵁ O)
    intro a b hab
    have ha : (inv ((G ◁ sigma) ≫ γ[G, P])).left.appLE
        (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) (p.left ⁻¹ᵁ O) hθO
        (((G ◁ sigma) ≫ γ[G, P]).left.app (p.left ⁻¹ᵁ O) a) = a := by
      have h2 := CategoryTheory.ConcreteCategory.congr_hom h a
      simpa only [CategoryTheory.comp_apply, CategoryTheory.ConcreteCategory.id_apply] using h2
    have hb : (inv ((G ◁ sigma) ≫ γ[G, P])).left.appLE
        (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) (p.left ⁻¹ᵁ O) hθO
        (((G ◁ sigma) ≫ γ[G, P]).left.app (p.left ⁻¹ᵁ O) b) = b := by
      have h2 := CategoryTheory.ConcreteCategory.congr_hom h b
      simpa only [CategoryTheory.comp_apply, CategoryTheory.ConcreteCategory.id_apply] using h2
    rw [← ha, ← hb, hab]
  refine ⟨hinj, ?_⟩
  intro s hs
  refine ⟨sigma.left.appLE (p.left ⁻¹ᵁ O) O hσO s, ?_⟩
  -- Pull both sides back along the shear isomorphism `θ`.
  have e1 : ((G ◁ sigma) ≫ γ[G, P]).left.appLE (p.left ⁻¹ᵁ O)
        (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) le_rfl
        (p.left.app O (sigma.left.appLE (p.left ⁻¹ᵁ O) O hσO s))
      = ((snd G D).left ≫ sigma.left).appLE (p.left ⁻¹ᵁ O)
        (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hle s := by
    calc ((G ◁ sigma) ≫ γ[G, P]).left.appLE (p.left ⁻¹ᵁ O)
          (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) le_rfl
          (p.left.app O (sigma.left.appLE (p.left ⁻¹ᵁ O) O hσO s))
        = (((G ◁ sigma) ≫ γ[G, P]).left ≫ p.left).appLE O
          (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) _
          (sigma.left.appLE (p.left ⁻¹ᵁ O) O hσO s) := by
          have h := CategoryTheory.ConcreteCategory.congr_hom
            (Scheme.Hom.appLE_comp_appLE ((G ◁ sigma) ≫ γ[G, P]).left p.left O
              (p.left ⁻¹ᵁ O)
              (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) le_rfl le_rfl)
            (sigma.left.appLE (p.left ⁻¹ᵁ O) O hσO s)
          simpa only [CategoryTheory.comp_apply,
            ← Scheme.Hom.app_eq_appLE] using h
      _ = (snd G D).left.appLE O
          (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hle'
          (sigma.left.appLE (p.left ⁻¹ᵁ O) O hσO s) :=
          CategoryTheory.ConcreteCategory.congr_hom
            (appLE_eq_of_hom_eq hθL O _ _ hle') _
      _ = ((snd G D).left ≫ sigma.left).appLE (p.left ⁻¹ᵁ O)
          (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hle s :=
          CategoryTheory.ConcreteCategory.congr_hom
            (Scheme.Hom.appLE_comp_appLE (snd G D).left sigma.left
              (p.left ⁻¹ᵁ O) O
              (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hσO hle') s
  have hle₂' : ((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)
      ≤ ((G ◁ sigma).left ≫ (γ[G, P]).left) ⁻¹ᵁ (p.left ⁻¹ᵁ O) :=
    le_of_eq (congrArg (fun f : (G ⊗ D).left ⟶ P.left =>
      f ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hθL')
  have hle₃ : ((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)
      ≤ ((G ◁ sigma).left ≫ (snd G P).left) ⁻¹ᵁ (p.left ⁻¹ᵁ O) := by
    apply le_of_eq
    rw [hVeq, hwhisk, Scheme.Hom.comp_preimage,
      TauCeti.AlgebraicGeometry.preimage_preimage_of_comp_eq_id
        p.left hσL O]
  have e2 : ((G ◁ sigma) ≫ γ[G, P]).left.appLE (p.left ⁻¹ᵁ O)
        (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) le_rfl s
      = ((snd G D).left ≫ sigma.left).appLE (p.left ⁻¹ᵁ O)
        (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hle s := by
    trans ((G ◁ sigma).left ≫ (γ[G, P]).left).appLE (p.left ⁻¹ᵁ O)
      (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hle₂' s
    · exact CategoryTheory.ConcreteCategory.congr_hom
        (appLE_eq_of_hom_eq hθL' _ _ _ _) s
    · trans (G ◁ sigma).left.appLE
        ((γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O))
        (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hle₁
        ((γ[G, P]).left.app (p.left ⁻¹ᵁ O) s)
      · have h := CategoryTheory.ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE (G ◁ sigma).left (γ[G, P]).left
            (p.left ⁻¹ᵁ O) ((γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O))
            (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) le_rfl hle₁) s
        simpa only [CategoryTheory.comp_apply,
          ← Scheme.Hom.app_eq_appLE] using h.symm
      · rw [hs]
        trans ((G ◁ sigma).left ≫ (snd G P).left).appLE (p.left ⁻¹ᵁ O)
          (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O)) hle₃ s
        · exact CategoryTheory.ConcreteCategory.congr_hom
            (Scheme.Hom.appLE_comp_appLE (G ◁ sigma).left (snd G P).left
              (p.left ⁻¹ᵁ O) ((γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O))
              (((G ◁ sigma) ≫ γ[G, P]).left ⁻¹ᵁ (p.left ⁻¹ᵁ O))
              (le_of_eq (congrArg
                (fun h : (G ⊗ P).left ⟶ D.left => h ⁻¹ᵁ O) hinvL)) hle₁) s
        · exact CategoryTheory.ConcreteCategory.congr_hom
            (appLE_eq_of_hom_eq hwhisk _ _ _ hle) s
  apply hθinj
  rw [Scheme.Hom.app_eq_appLE, e1, e2]

end HodgeAtoms
