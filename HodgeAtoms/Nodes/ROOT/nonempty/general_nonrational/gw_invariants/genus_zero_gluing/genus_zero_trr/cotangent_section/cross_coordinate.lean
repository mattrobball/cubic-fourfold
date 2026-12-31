module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

public section
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
/-- A regular function on a complex scheme gives a map to the affine line
with the prescribed structure morphism. -/
theorem exists_crossCoordinate {N : Scheme.{0}} (r : N ⟶ Spec (CommRingCat.of ℂ)) (w : Γ(N, ⊤)) :
    ∃ a : N ⟶ Spec (CommRingCat.of (Polynomial ℂ)),
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) = r ∧
      a.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X) = w := by
  -- The coefficient map `ℂ → Γ(N, ⊤)` induced by `r`.
  let φ : ℂ →+* Γ(N, ⊤) :=
    r.appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  -- The ring hom `ℂ[X] → Γ(N, ⊤)` evaluating `X` at `w`.
  let ψ : CommRingCat.of (Polynomial ℂ) ⟶ Γ(N, ⊤) :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom φ w)
  -- The corresponding map to the affine line, via the `Γ ⊣ Spec` adjunction.
  let a : N ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
    (ΓSpec.adjunction.homEquiv N (op (.of (Polynomial ℂ)))) ψ.op
  have ha : a.appTop = (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom ≫ ψ :=
    ΓSpec_adjunction_homEquiv_eq ψ
  have hmap : (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))).appTop
      = (Scheme.ΓSpecIso (.of ℂ)).hom
        ≫ CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))
        ≫ (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv := by
    have h := ΓSpec_adjunction_homEquiv_eq
      (X := Spec (CommRingCat.of (Polynomial ℂ))) (B := CommRingCat.of ℂ)
      (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))
        ≫ (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv)
    have heq : Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
        = (ΓSpec.adjunction.homEquiv (Spec (CommRingCat.of (Polynomial ℂ))) (op (.of ℂ)))
            (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))
              ≫ (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv).op := by
      rw [Adjunction.homEquiv_apply]
      simp only [Scheme.Spec_map, Quiver.Hom.unop_op, ΓSpec.adjunction_unit_app,
        ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
      congr 1
      simp
    calc (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))).appTop
        = ((ΓSpec.adjunction.homEquiv (Spec (CommRingCat.of (Polynomial ℂ))) (op (.of ℂ)))
            (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))
              ≫ (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv).op).appTop :=
          congrArg Scheme.Hom.appTop heq
      _ = (Scheme.ΓSpecIso (.of ℂ)).hom
          ≫ CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))
          ≫ (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv := h
  refine ⟨a, ?_, ?_⟩
  · -- Compatibility: maps `N → Spec ℂ` are determined by `inv ≫ appTop`.
    have hinj : ∀ f g : N ⟶ Spec (CommRingCat.of ℂ),
        (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop
          = (Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appTop → f = g := by
      intro f g hfg
      obtain ⟨φf, hf⟩ := (ΓSpec.adjunction.homEquiv N (op (.of ℂ))).surjective f
      obtain ⟨φg, hg⟩ := (ΓSpec.adjunction.homEquiv N (op (.of ℂ))).surjective g
      have hf' : (ΓSpec.adjunction.homEquiv N (op (.of ℂ))) φf.unop.op = f := hf
      have hg' : (ΓSpec.adjunction.homEquiv N (op (.of ℂ))) φg.unop.op = g := hg
      have e1 := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := N) (B := CommRingCat.of ℂ) φf.unop
      have e2 := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := N) (B := CommRingCat.of ℂ) φg.unop
      have hφ : φf.unop = φg.unop := by
        calc φf.unop = (Scheme.ΓSpecIso (.of ℂ)).inv
              ≫ ((ΓSpec.adjunction.homEquiv N (op (.of ℂ))) φf.unop.op).appTop := e1.symm
          _ = (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop := by rw [hf']
          _ = (Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appTop := hfg
          _ = φg.unop := by rw [← hg']; exact e2
      rw [← hf', ← hg', hφ]
    apply hinj
    rw [Scheme.Hom.comp_appTop, hmap, ha]
    -- Now both sides are ring homs out of `ℂ`; compare elements.
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp [ψ, φ]
  · -- The coordinate pulls back to `w`.
    have h2 : a.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)
        = ψ.hom Polynomial.X := by
      rw [ha]
      simp
    rw [h2]
    simp [ψ, Polynomial.coe_eval₂RingHom]
end HodgeAtoms
