module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Pullback along an affine good quotient is injective on global functions, and the
pullback of an invariant morphism to an affine scheme factors through it. -/
@[blueprint "def.affine_good_quotient_gm.good_quotient_factorization.c.global_invariants"]
theorem goodQuotientGlobalInvariants
    {S : Scheme.{u}} (G : Over S) [GrpObj G] (Y Q : Over S)
    (act : ModObj G Y) (q : Y ⟶ Q)
    (hq : act.smul ≫ q = snd G Y ≫ q)
    (hgood : affineGoodQuotient G Y Q act q hq) :
    Function.Injective q.left.appTop ∧
      ∀ (Z : Over S) [IsAffine Z.left] (f : Y ⟶ Z),
        act.smul ≫ f = snd G Y ≫ f →
        ∃ φ : CommRingCat.of Γ(Z.left, ⊤) ⟶ CommRingCat.of Γ(Q.left, ⊤),
          φ ≫ q.left.appTop = f.left.appTop := by
  letI := act
  have hinv_left : (γ[G, Y]).left ≫ q.left = (snd G Y).left ≫ q.left :=
    congrArg Over.Hom.left hq
  have hgood' : affineGoodQuotient G Y Q inferInstance q (by
      ext
      exact hinv_left) := hgood
  obtain ⟨hinj_app, hsurj_top⟩ :=
    affineGoodQuotient_sectionwise G Y Q q hinv_left hgood' ⊤
  have hinj : Function.Injective q.left.appTop := hinj_app
  refine ⟨hinj, ?_⟩
  intro Z _ f hf
  have hf_left : (γ[G, Y]).left ≫ f.left = (snd G Y).left ≫ f.left :=
    congrArg Over.Hom.left hf
  -- The pullback of a global function on `Z` along the invariant map `f` is an invariant
  -- section, hence comes from `Q` by the sectionwise form of the good quotient.
  have hζ : ∀ ζ : Γ(Z.left, ⊤), ∃ t : Γ(Q.left, ⊤),
      q.left.appTop.hom t = f.left.appTop.hom ζ := by
    intro ζ
    have h1 : ∀ (φ : (G ⊗ Y).left ⟶ Y.left) (W : (G ⊗ Y).left.Opens)
        (e : W ≤ φ ⁻¹ᵁ (q.left ⁻¹ᵁ ⊤)),
        φ.appLE (q.left ⁻¹ᵁ ⊤) W e (f.left.appTop.hom ζ) =
          (φ ≫ f.left).appLE ⊤ W (le_trans e (Scheme.Hom.preimage_mono φ le_rfl)) ζ := by
      intro φ W e
      have hζ' : f.left.appLE ⊤ ⊤ (Scheme.Hom.preimage_top f.left).ge ζ =
          f.left.appTop.hom ζ := by
        simpa using congrArg (fun φ : Γ(Z.left, ⊤) ⟶ Γ(Y.left, ⊤) => φ.hom ζ)
          (Scheme.Hom.app_eq_appLE f.left).symm
      have hcomp := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE φ f.left ⊤ ⊤ W (Scheme.Hom.preimage_top f.left).ge e) ζ
      rw [ConcreteCategory.comp_apply] at hcomp
      rw [← hζ']
      exact hcomp
    have happ : ((γ[G, Y]).left.app (q.left ⁻¹ᵁ ⊤)) (f.left.appTop.hom ζ) =
        (γ[G, Y]).left.appLE (q.left ⁻¹ᵁ ⊤) ((γ[G, Y]).left ⁻¹ᵁ (q.left ⁻¹ᵁ ⊤)) le_rfl
          (f.left.appTop.hom ζ) := by
      rw [Scheme.Hom.app_eq_appLE]
    have hσ := h1 (γ[G, Y]).left ((γ[G, Y]).left ⁻¹ᵁ (q.left ⁻¹ᵁ ⊤)) le_rfl
    have hπ := h1 (snd G Y).left ((snd G Y).left ⁻¹ᵁ (q.left ⁻¹ᵁ ⊤)) le_rfl
    have hsTop : ((γ[G, Y]).left.app (q.left ⁻¹ᵁ ⊤)) (f.left.appTop.hom ζ) =
        ((snd G Y).left.appLE (q.left ⁻¹ᵁ ⊤) _
          (le_of_eq (congrArg (fun h : (G ⊗ Y).left ⟶ Q.left => h ⁻¹ᵁ ⊤) hinv_left)))
          (f.left.appTop.hom ζ) := by
      rw [happ, hσ, hf_left]
      exact hπ.symm
    obtain ⟨t, ht⟩ := hsurj_top _ hsTop
    exact ⟨t, ht⟩
  choose t ht using hζ
  let ψ : Γ(Z.left, ⊤) →+* Γ(Q.left, ⊤) :=
    { toFun := t
      map_one' := by
        apply hinj
        show q.left.appTop.hom (t 1) = q.left.appTop.hom 1
        rw [ht 1, map_one, map_one]
      map_mul' := by
        intro x y
        apply hinj
        show q.left.appTop.hom (t (x * y)) = q.left.appTop.hom (t x * t y)
        simp only [ht, map_mul]
      map_zero' := by
        apply hinj
        show q.left.appTop.hom (t 0) = q.left.appTop.hom 0
        rw [ht 0, map_zero, map_zero]
      map_add' := by
        intro x y
        apply hinj
        show q.left.appTop.hom (t (x + y)) = q.left.appTop.hom (t x + t y)
        simp only [ht, map_add] }
  refine ⟨CommRingCat.ofHom ψ, ?_⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro ζ
  show q.left.appTop.hom (ψ ζ) = f.left.appTop.hom ζ
  exact ht ζ

end HodgeAtoms
