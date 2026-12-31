module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Smooth.EtaleCoordinates
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Basic.Complex.Basic

/-!
# A differential frame restricts along an inclusion of affine opens

For affine opens `V ⊆ U` of a scheme `X` over `Spec ℂ`, the restriction map
`Γ(X, U) → Γ(X, V)` is formally étale (the open immersion `V ↪ U` is étale, and
`Etale.appLE` computes it on sections).  Hence the module of Kähler differentials
of `Γ(X, V)` over `ℂ` is the base change of that of `Γ(X, U)` along the
restriction (`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`), and a
basis of the form `d g_j` transports to the basis `d (g_j|_V)`.
-/

public section

open CategoryTheory AlgebraicGeometry KaehlerDifferential TensorProduct

/-- A basis of the relative Kähler differentials of `Γ(X, U)` over `ℂ` whose
elements are the universal differentials of a finite family `G` of sections over
`U` restricts, with the same restricted sections, to a basis of the relative
Kähler differentials of `Γ(X, V)` over `ℂ`, for every affine open `V ⊆ U`. -/
@[blueprint "kaehler_frame_restrict_affine"]
theorem kaehler_frame_restrict_affine
    (X : Scheme) (f : X ⟶ Spec (.of ℂ))
    {U V : X.Opens} (hVU : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {ι : Type} [Finite ι] (G : ι → Γ(X, U)) :
    ((letI := f.hironaka_sectionsAlgebra U;
      (letI := f.hironaka_sectionsAlgebra V;
      ∀ (b : Module.Basis ι Γ(X, U) Ω[Γ(X, U)⁄ℂ]),
        (∀ j, b j = D ℂ Γ(X, U) (G j)) →
        ∃ b' : Module.Basis ι Γ(X, V) Ω[Γ(X, V)⁄ℂ],
          ∀ j, b' j = D ℂ Γ(X, V)
            (X.presheaf.map (homOfLE hVU).op (G j))))) := by
  classical
  intro b hb
  letI := f.hironaka_sectionsAlgebra U
  letI := f.hironaka_sectionsAlgebra V
  letI := restrictAlgebra (X := X) hVU
  have hST : IsScalarTower ℂ Γ(X, U) Γ(X, V) :=
    isScalarTower_sectionsAlgebra_restrict f hVU
  -- The restriction map between the section rings of affine opens is formally étale.
  have hFE : Algebra.FormallyEtale Γ(X, U) Γ(X, V) := by
    haveI : IsAffine (V.toScheme) := hV
    have haffV : IsAffineOpen (⊤ : (V.toScheme).Opens) := isAffineOpen_top V.toScheme
    have eTop : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ U := by
      intro x _
      exact hVU x.2
    have key := Etale.etale_appLE (f := V.ι) hU haffV eTop
    -- The appLE map factors as the section restriction followed by the canonical
    -- identification `Γ(X, V) ≅ Γ(V.toScheme, ⊤)`, which is an isomorphism.
    have hfac : (V.ι).appLE U ⊤ eTop =
        (X.presheaf.map (homOfLE hVU).op) ≫ ((V.ι).appLE V ⊤ V.ι_preimage_self.ge) := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.ι_appLE]
      refine Eq.trans ?_ (X.presheaf.map_comp _ _)
      rfl
    rw [hfac, CommRingCat.hom_comp] at key
    exact (RingHom.Etale.toAlgebra
      ((RingHom.Etale.respectsIso.cancel_right_isIso
        (X.presheaf.map (homOfLE hVU).op)
        ((V.ι).appLE V ⊤ V.ι_preimage_self.ge)).mp key)).formallyEtale
  let e : Γ(X, V) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄ℂ] ≃ₗ[Γ(X, V)] Ω[Γ(X, V)⁄ℂ] :=
    tensorKaehlerEquivOfFormallyEtale ℂ Γ(X, U) Γ(X, V)
  refine ⟨(b.baseChange Γ(X, V)).map e, fun j => ?_⟩
  have h1 : e.symm (D ℂ Γ(X, V) (X.presheaf.map (homOfLE hVU).op (G j)))
      = 1 ⊗ₜ[Γ(X, U)] b j := by
    have h2 : X.presheaf.map (homOfLE hVU).op (G j) = algebraMap Γ(X, U) Γ(X, V) (G j) := rfl
    rw [h2, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, ← hb j]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, ← h1,
    LinearEquiv.apply_symm_apply]
