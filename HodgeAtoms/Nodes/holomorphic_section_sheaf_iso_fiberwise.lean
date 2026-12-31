module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.holomorphic_section_sheaf_morphism_fiberwise
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- An isomorphism of holomorphic section sheaves is induced by a fibrewise
linear equivalence of the underlying vector bundles, holomorphic in both
directions, and its forward action on sections is the fibrewise map. -/
@[blueprint "holomorphic_section_sheaf_iso_fiberwise"]
theorem holomorphicSectionSheaf_iso_fiberwise
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    [T2Space M] [SecondCountableTopology M]
    (F F' : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    (ι ι' : Type) (Z : VectorBundleCore ℂ M F ι) (Z' : VectorBundleCore ℂ M F' ι')
    [ContMDiffVectorBundle ω F Z.Fiber 𝓘(ℂ, Fin d → ℂ)]
    [ContMDiffVectorBundle ω F' Z'.Fiber 𝓘(ℂ, Fin d → ℂ)]
    (Φ : holomorphicSectionSheaf d M F ι Z ≅ holomorphicSectionSheaf d M F' ι' Z') :
    ∃ g : ∀ x : M, Z'.Fiber x ≃ₗ[ℂ] Z.Fiber x,
      ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F'))
        ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F)) ω
        (fun p : TotalSpace F' Z'.Fiber => (⟨p.proj, g p.proj p.2⟩ : TotalSpace F Z.Fiber)) ∧
      ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F))
        ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F')) ω
        (fun p : TotalSpace F Z.Fiber => (⟨p.proj, (g p.proj).symm p.2⟩ : TotalSpace F' Z'.Fiber)) ∧
      ∀ (U : Opens M) (s : (holomorphicSectionSheaf d M F ι Z).val.obj (op U)) (x : U),
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F' Z'.Fiber
          (Φ.hom.val.app (op U) s) x =
        (g x.1).symm (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F Z.Fiber s x) := by
  obtain ⟨f, ⟨hf, hact⟩, -⟩ := holomorphicSectionSheaf_morphism_fiberwise
    d M F F' ι ι' Z Z' Φ.hom
  obtain ⟨g0, ⟨hg, hback⟩, -⟩ := holomorphicSectionSheaf_morphism_fiberwise
    d M F' F ι' ι Z' Z Φ.inv
  let gf : ∀ x : M, Z.Fiber x →ₗ[ℂ] Z.Fiber x :=
    fun x => (g0 x).comp (f x)
  let fg : ∀ x : M, Z'.Fiber x →ₗ[ℂ] Z'.Fiber x :=
    fun x => (f x).comp (g0 x)
  have hgf_smooth : ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F)) ω
      (fun p : TotalSpace F Z.Fiber => (⟨p.proj, gf p.proj p.2⟩ : TotalSpace F Z.Fiber)) := by
    convert hg.comp hf using 1
    funext p
    rfl
  have hfg_smooth : ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F'))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F')) ω
      (fun p : TotalSpace F' Z'.Fiber => (⟨p.proj, fg p.proj p.2⟩ : TotalSpace F' Z'.Fiber)) := by
    convert hf.comp hg using 1
    funext p
    rfl
  have hgf_act : ∀ (U : Opens M) (s : (holomorphicSectionSheaf d M F ι Z).val.obj (op U)) (x : U),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F Z.Fiber
        ((Φ.hom ≫ Φ.inv).val.app (op U) s) x =
      gf x.1 (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F Z.Fiber s x) := by
    intro U s x
    change TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F Z.Fiber
      (Φ.inv.val.app (op U) (Φ.hom.val.app (op U) s)) x = _
    rw [hback U (Φ.hom.val.app (op U) s) x, hact U s x]
    rfl
  have hfg_act : ∀ (U : Opens M) (s : (holomorphicSectionSheaf d M F' ι' Z').val.obj (op U)) (x : U),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F' Z'.Fiber
        ((Φ.inv ≫ Φ.hom).val.app (op U) s) x =
      fg x.1 (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F' Z'.Fiber s x) := by
    intro U s x
    change TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F' Z'.Fiber
      (Φ.hom.val.app (op U) (Φ.inv.val.app (op U) s)) x = _
    rw [hact U (Φ.inv.val.app (op U) s) x, hback U s x]
    rfl
  obtain ⟨qZ, ⟨-, -⟩, hqZuniq⟩ := holomorphicSectionSheaf_morphism_fiberwise
    d M F F ι ι Z Z (Φ.hom ≫ Φ.inv)
  obtain ⟨qZ', ⟨-, -⟩, hqZ'uniq⟩ := holomorphicSectionSheaf_morphism_fiberwise
    d M F' F' ι' ι' Z' Z' (Φ.inv ≫ Φ.hom)
  let idZ : ∀ x : M, Z.Fiber x →ₗ[ℂ] Z.Fiber x :=
    fun _ => LinearMap.id
  let idZ' : ∀ x : M, Z'.Fiber x →ₗ[ℂ] Z'.Fiber x :=
    fun _ => LinearMap.id
  have hidZ_smooth : ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F)) ω
      (fun p : TotalSpace F Z.Fiber => (⟨p.proj, p.2⟩ : TotalSpace F Z.Fiber)) := by
    convert (contMDiff_id : ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F)) ω (fun p : TotalSpace F Z.Fiber => p)) using 1
    funext p
    rfl
  have hidZ'_smooth : ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F'))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F')) ω
      (fun p : TotalSpace F' Z'.Fiber => (⟨p.proj, p.2⟩ : TotalSpace F' Z'.Fiber)) := by
    convert (contMDiff_id : ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F'))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F')) ω (fun p : TotalSpace F' Z'.Fiber => p)) using 1
    funext p
    rfl
  have hidZ_act : ∀ (U : Opens M) (s : (holomorphicSectionSheaf d M F ι Z).val.obj (op U)) (x : U),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F Z.Fiber
        ((Φ.hom ≫ Φ.inv).val.app (op U) s) x =
      idZ x.1 (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F Z.Fiber s x) := by
    intro U s x
    simp [Φ.hom_inv_id, idZ]
  have hidZ'_act : ∀ (U : Opens M) (s : (holomorphicSectionSheaf d M F' ι' Z').val.obj (op U)) (x : U),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F' Z'.Fiber
        ((Φ.inv ≫ Φ.hom).val.app (op U) s) x =
      idZ' x.1 (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F' Z'.Fiber s x) := by
    intro U s x
    simp [Φ.inv_hom_id, idZ']
  have hgf_id : gf = idZ :=
    (hqZuniq gf ⟨hgf_smooth, hgf_act⟩).trans (hqZuniq idZ ⟨hidZ_smooth, hidZ_act⟩).symm
  have hfg_id : fg = idZ' :=
    (hqZ'uniq fg ⟨hfg_smooth, hfg_act⟩).trans (hqZ'uniq idZ' ⟨hidZ'_smooth, hidZ'_act⟩).symm
  let e : ∀ x : M, Z.Fiber x ≃ₗ[ℂ] Z'.Fiber x :=
    fun x => LinearEquiv.ofLinearMap (f x) (g0 x)
      (by simpa [fg] using congrFun hfg_id x)
      (by simpa [gf] using congrFun hgf_id x)
  refine ⟨fun x => (e x).symm, ?_, ?_, ?_⟩
  · simpa [e] using hg
  · simpa [e] using hf
  · intro U s x
    simpa [e] using hact U s x

end HodgeAtoms
