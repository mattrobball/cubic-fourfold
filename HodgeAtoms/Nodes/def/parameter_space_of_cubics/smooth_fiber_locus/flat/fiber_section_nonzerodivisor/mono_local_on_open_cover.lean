module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.Grp.EpiMono

@[expose] public section

open CategoryTheory AlgebraicGeometry

/-- A morphism of O_X-modules is a monomorphism if its restriction along every member of an
arbitrary open cover of X is a monomorphism. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.mono_local_on_open_cover"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.mono_local_on_open_cover»
    {X : Scheme} (F G : X.Modules) (f : F ⟶ G) (𝒰 : X.OpenCover)
    (hlocal : ∀ j : 𝒰.I₀,
      Mono ((Scheme.Modules.restrictFunctor (𝒰.f j)).map f)) :
    Mono f := by
  have hj : ∀ (j : 𝒰.I₀) (V : (𝒰.X j).Opens),
      Function.Injective (f.app ((𝒰.f j) ''ᵁ V)) := by
    intro j V
    have h1 : Mono ((Scheme.Modules.toPresheaf _).map
        ((Scheme.Modules.restrictFunctor (𝒰.f j)).map f)) := inferInstance
    have h2 := (NatTrans.mono_iff_mono_app _).mp h1 (Opposite.op V)
    exact (AddCommGrpCat.mono_iff_injective _).mp h2
  have happ : ∀ U : X.Opens, Function.Injective (f.app U) := by
    intro U a b hab
    let W : 𝒰.I₀ → X.Opens := fun j => (𝒰.f j) ''ᵁ ((𝒰.f j) ⁻¹ᵁ U)
    have hWU : ∀ j, W j ≤ U := fun j => by
      change (𝒰.f j ''ᵁ ((𝒰.f j) ⁻¹ᵁ U)) ≤ U
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
      exact inf_le_right
    have hcover : U ≤ iSup W := by
      intro x hx
      obtain ⟨y, hy⟩ := 𝒰.covers x
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨𝒰.idx x, ?_⟩
      change x ∈ 𝒰.f (𝒰.idx x) ''ᵁ ((𝒰.f (𝒰.idx x)) ⁻¹ᵁ U)
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
      exact ⟨⟨y, hy⟩, hx⟩
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ W U
      (fun j => homOfLE (hWU j)) hcover a b (fun j => ?_)
    apply hj j ((𝒰.f j) ⁻¹ᵁ U)
    have hn := fun s => ConcreteCategory.congr_hom
      (f.mapPresheaf.naturality (homOfLE (hWU j)).op) s
    simp only [Scheme.Modules.mapPresheaf_app] at hn
    simp only [ConcreteCategory.comp_apply] at hn
    calc
      _ = (G.presheaf.map (homOfLE (hWU j)).op) ((f.app U) a) := hn a
      _ = (G.presheaf.map (homOfLE (hWU j)).op) ((f.app U) b) :=
        congrArg (G.presheaf.map (homOfLE (hWU j)).op) hab
      _ = _ := (hn b).symm
  have hpre : Mono ((Scheme.Modules.toPresheaf X).map f) := by
    rw [NatTrans.mono_iff_mono_app]
    intro U
    exact (AddCommGrpCat.mono_iff_injective _).mpr (happ U.unop)
  exact (Scheme.Modules.toPresheaf X).mono_of_mono_map hpre
