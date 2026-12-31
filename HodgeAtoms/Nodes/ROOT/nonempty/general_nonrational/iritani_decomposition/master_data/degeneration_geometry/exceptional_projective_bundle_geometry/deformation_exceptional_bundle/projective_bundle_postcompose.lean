module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A projective-bundle map given on affine charts followed contravariantly by a
quotient on the source base is the canonical map of the composite module map. -/
@[blueprint "HodgeAtoms.projectiveBundleMap_postcompose_chart"]
theorem HodgeAtoms.projectiveBundleMap_postcompose_chart
    {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (G F : Y.Modules)
    [E.IsQuasicoherent] [G.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ G) (q : G ⟶ F)
    (τ : (Scheme.Modules.pullback f).obj E ⟶ F) [Epi τ] (hτ : τ = φ ≫ q)
    (a : G.projectiveBundle ⟶ E.projectiveBundle)
    (j : F.projectiveBundle ⟶ G.projectiveBundle)
    (ha : ∀ (U : X.affineOpens) (V : Y.affineOpens)
        (h : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      ∃ m : Γ(E, (U : X.Opens)) →ₛₗ[
          (Y.presheaf.map (homOfLE h).op).hom.comp (f.app (U : X.Opens)).hom]
          Γ(G, (V : Y.Opens)),
        (∀ s, m s = φ.app (V : Y.Opens)
          (((Scheme.Modules.pullback f).obj E).presheaf.map (homOfLE h).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
              (U : X.Opens) s))) ∧
        ∃ hs : Submodule.span Γ(Y, (V : Y.Opens)) (Set.range m) = ⊤,
          colimit.ι (projectiveBundleGluingData G).functor V ≫ a =
            affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE h).op).hom.comp (f.app (U : X.Opens)).hom))
              m hs ≫ colimit.ι (projectiveBundleGluingData E).functor U)
    (hj : ∀ V : Y.affineOpens,
      let qV : Γ(G, V.1) →ₗ[Γ(Y, V.1)] Γ(F, V.1) :=
        (q.val.app (Opposite.op V.1)).hom
      ∃ hq : Submodule.span Γ(Y, V) (Set.range qV) = ⊤,
        colimit.ι (projectiveBundleGluingData F).functor V ≫ j =
          affineProjectiveBundle.map (RingHom.id Γ(Y, V)) qV hq ≫
            colimit.ι (projectiveBundleGluingData G).functor V) :
    j ≫ a = Scheme.Modules.projectiveBundleMap f E F τ := by
  let 𝒰 : Scheme.OpenCover F.projectiveBundle :=
    { I₀ := {p : X.affineOpens × Y.affineOpens // (p.2 : Y.Opens) ≤ f ⁻¹ᵁ (p.1 : X.Opens)}
      X := fun p => (projectiveBundleFunctor F).obj p.1.2
      f := fun p => Limits.colimit.ι
        (projectiveBundleGluingData F).functor p.1.2
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i =>
          (projectiveBundleGluingData F).cover.map_prop
            i.1.2⟩
        obtain ⟨U, hUaff, hfxU, -⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
            (TopologicalSpace.Opens.mem_top
              (f (F.projectiveBundleπ x)))
        obtain ⟨V, hVaff, hxV, hVU⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
            (show F.projectiveBundleπ x ∈
              f ⁻¹ᵁ (U : X.Opens) from hfxU)
        refine ⟨⟨(⟨U, hUaff⟩, ⟨V, hVaff⟩), hVU⟩, ?_⟩
        have hxrange : x ∈
            (projectiveBundleGluingData F).toBase ⁻¹'
              Set.range (Y.directedAffineCover.f ⟨V, hVaff⟩) :=
          ⟨⟨F.projectiveBundleπ x, hxV⟩, rfl⟩
        rwa [(projectiveBundleGluingData F).preimage_toBase_eq_range_ι
          ⟨V, hVaff⟩] at hxrange }
  apply 𝒰.hom_ext
  rintro ⟨⟨U, V⟩, hVU⟩
  change colimit.ι (projectiveBundleGluingData F).functor V ≫ j ≫ a =
    colimit.ι (projectiveBundleGluingData F).functor V ≫ Scheme.Modules.projectiveBundleMap f E F τ
  obtain ⟨m, hm, hs, ha'⟩ := ha U V hVU
  obtain ⟨hq, hj'⟩ := hj V
  obtain ⟨k, hk, ht, hcan⟩ := Scheme.Modules.projectiveBundleMap_chart f E F τ U V hVU
  let qV : Γ(G, V.1) →ₗ[Γ(Y, V.1)] Γ(F, V.1) := (q.val.app (Opposite.op V.1)).hom
  have heq : ∀ s, k s = qV (m s) := by
    intro s
    rw [hk, hm, hτ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rfl
  rw [← Category.assoc, hj', Category.assoc, ha', hcan, ← Category.assoc]
  exact congrArg (fun z => z ≫ colimit.ι (projectiveBundleGluingData E).functor U)
    (affineProjectiveBundle.map_eq_comp (ψ := RingHom.id Γ(Y, V))
      (φ := (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)
      (χ := (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)
      rfl m qV k heq hs hq ht).symm
