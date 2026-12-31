module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme

public section
open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- If the open immersion `j : C ⟶ P` has image the preimage of `U`, the sections over `U` of the
direct image of `M` are the global sections of the restriction of `M` to `C`, compatibly with
scalars from `U`. -/
theorem exists_addEquiv_sections_pushforward {P B C : Scheme.{u}} (q : P ⟶ B) (j : C ⟶ P)
    [IsOpenImmersion j] (U : B.Opens) (hj : q ⁻¹ᵁ U = j.opensRange) (M : P.Modules)
    (N : C.Modules) (τ : (Scheme.Modules.restrictFunctor j).obj M ≅ N)
    (h : ⊤ ≤ (j ≫ q) ⁻¹ᵁ U) :
    ∃ Ψ : Γ((Scheme.Modules.pushforward q).obj M, U) ≃+ Γ(N, ⊤),
      ∀ (c : Γ(B, U)) (s : Γ((Scheme.Modules.pushforward q).obj M, U)),
        Ψ (c • s) = (j ≫ q).appLE U ⊤ h c • Ψ s := by
  have himg : j ''ᵁ ⊤ = q ⁻¹ᵁ U := (Scheme.Hom.image_top_eq_opensRange j).trans hj.symm
  let i : j ''ᵁ ⊤ ⟶ q ⁻¹ᵁ U := homOfLE himg.le
  have hi : IsIso i := ⟨homOfLE himg.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let φ : Γ(M, q ⁻¹ᵁ U) ⟶ Γ(N, ⊤) :=
    M.presheaf.map i.op ≫ (Scheme.Modules.restrictAppIso j M ⊤).inv ≫ τ.hom.app ⊤
  have hφ : IsIso φ := inferInstance
  have h2 : ∀ (r : Γ(P, j ''ᵁ ⊤)) (y : Γ(M, j ''ᵁ ⊤)),
      (Scheme.Modules.restrictAppIso j M ⊤).inv (r • y) =
        (j.appIso ⊤).hom r • (Scheme.Modules.restrictAppIso j M ⊤).inv y := fun r y =>
    ConcreteCategory.congr_hom (Scheme.Modules.smul_restrictAppIso_inv j M ⊤ r) y
  have hsmul : ∀ (r : Γ(P, q ⁻¹ᵁ U)) (x : Γ(M, q ⁻¹ᵁ U)),
      φ (r • x) = (j.appIso ⊤).hom (P.presheaf.map i.op r) • φ x := by
    intro r x
    have h1 := Scheme.Modules.map_smul M i r x
    have h3 := h2 (P.presheaf.map i.op r) (M.presheaf.map i.op x)
    have h4 := Scheme.Modules.Hom.app_smul τ.hom ((j.appIso ⊤).hom (P.presheaf.map i.op r))
      ((Scheme.Modules.restrictAppIso j M ⊤).inv (M.presheaf.map i.op x))
    exact (congrArg (fun z => τ.hom.app ⊤ ((Scheme.Modules.restrictAppIso j M ⊤).inv z)) h1).trans
      ((congrArg (τ.hom.app ⊤) h3).trans h4)
  have e : q.app U ≫ P.presheaf.map i.op ≫ (j.appIso ⊤).hom = (j ≫ q).appLE U ⊤ h := by
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  refine ⟨AddEquiv.ofBijective φ.hom (ConcreteCategory.bijective_of_isIso φ), fun c s => ?_⟩
  exact (hsmul (q.app U c) s).trans
    (congrArg (fun z : Γ(C, ⊤) => z • φ s) (ConcreteCategory.congr_hom e c))

/-- The action on functions over an affine open `U` of a morphism which factors through the
spectrum of the ring of functions on `U`. -/
theorem appLE_eq_of_eq_comp_fromSpec {B C : Scheme.{u}} {U : B.Opens} (hU : IsAffineOpen U)
    (π : C ⟶ Spec Γ(B, U)) (f : C ⟶ B) (hf : f = π ≫ hU.fromSpec) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    f.appLE U ⊤ h = (Scheme.ΓSpecIso Γ(B, U)).inv ≫ π.appTop := by
  subst hf
  have h' : ⊤ ≤ π ⁻¹ᵁ hU.fromSpec ⁻¹ᵁ U := h
  have h1 : (Spec Γ(B, U)).presheaf.map (eqToHom hU.fromSpec_preimage_self).op ≫
      π.appLE (hU.fromSpec ⁻¹ᵁ U) ⊤ h' = π.appTop :=
    (Scheme.Hom.map_appLE π h' _).trans (Scheme.Hom.appLE_eq_app π)
  rw [Scheme.Hom.comp_appLE, hU.fromSpec_app_self, Category.assoc]
  exact congrArg (fun z => (Scheme.ΓSpecIso Γ(B, U)).inv ≫ z) h1

end HodgeAtoms.HilbertGraph
