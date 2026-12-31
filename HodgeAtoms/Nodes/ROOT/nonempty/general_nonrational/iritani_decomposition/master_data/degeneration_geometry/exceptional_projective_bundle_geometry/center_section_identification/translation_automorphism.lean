module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.translation_shear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.translation_normalization

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Translation of a section in a projective bundle: a section of `P(N ⊕ O_Z)` avoiding
the infinity divisor `P(N)` is the image of the trivial-summand section under an
automorphism of `P(N ⊕ O_Z)` over `Z` fixing the infinity divisor. Step 2 of
`HodgeAtoms.center_section_identification` (assessment #188). -/
@[blueprint "iritani_center_section_translation_automorphism"]
theorem HodgeAtoms.centerSectionTranslationAutomorphism
    {Z : Scheme.{0}} (N : Z.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z N)
    (hF : (SheafOfModules.dual N).IsQuasicoherent)
    (hL : (SheafOfModules.dual (𝟙_ Z.Modules)).IsQuasicoherent)
    (hG : (SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules)).IsQuasicoherent) :
    let F : Scheme.Modules _ := SheafOfModules.dual N
    let L : Scheme.Modules _ := SheafOfModules.dual (𝟙_ Z.Modules)
    let G : Scheme.Modules _ := SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules)
    letI := hF
    letI := hL
    letI := hG
    ∀ (j : F.projectiveBundle ⟶ G.projectiveBundle),
      (∀ U : Z.affineOpens,
        let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
        let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(F, U.1) :=
          (q.val.app (Opposite.op U.1)).hom
        ∃ hq : Submodule.span Γ(Z, U) (Set.range qU) = ⊤,
          colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
            affineProjectiveBundle.map (RingHom.id Γ(Z, U)) qU hq ≫
              colimit.ι (projectiveBundleGluingData G).functor U) →
      j ≫ G.projectiveBundleπ = F.projectiveBundleπ →
      IsClosedImmersion j →
      ∀ (k : L.projectiveBundle ⟶ G.projectiveBundle),
        (∀ U : Z.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
          let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(L, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(Z, U) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData L).functor U ≫ k =
              affineProjectiveBundle.map (RingHom.id Γ(Z, U)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U) →
        k ≫ G.projectiveBundleπ = L.projectiveBundleπ →
        (hπL : IsIso L.projectiveBundleπ) →
        ∀ (a : Z ⟶ G.projectiveBundle),
          a ≫ G.projectiveBundleπ = 𝟙 Z →
          j.ker.comap a = ⊤ →
          ∃ u : G.projectiveBundle ≅ G.projectiveBundle,
            u.hom ≫ G.projectiveBundleπ = G.projectiveBundleπ ∧
            j ≫ u.hom = j ∧
            (inv L.projectiveBundleπ ≫ k) ≫ u.hom = a := by
  extract_lets F L G
  letI := hF
  letI := hL
  letI := hG
  intro j hj _hjπ _hjclosed k hk _hkπ hπL a haπ hker
  obtain ⟨v, kv, hkvchart, hkv⟩ :=
    HodgeAtoms.centerSectionTranslationNormalization N hN hF hL hG j hj hπL a haπ hker
  obtain ⟨u, huπ, hfix, kv', hkv'chart, hsend⟩ :=
    HodgeAtoms.centerSectionTranslationShear N hF hL hG j hj k hk hπL v
  have hkv'eq : kv' = kv := by
    apply colimit.hom_ext
    intro U
    obtain ⟨hq1, h1⟩ := hkv'chart U
    obtain ⟨hq2, h2⟩ := hkvchart U
    exact h1.trans h2.symm
  refine ⟨u, huπ, hfix, ?_⟩
  exact hsend.trans
    ((congrArg (fun t => inv L.projectiveBundleπ ≫ t) hkv'eq).trans hkv)
