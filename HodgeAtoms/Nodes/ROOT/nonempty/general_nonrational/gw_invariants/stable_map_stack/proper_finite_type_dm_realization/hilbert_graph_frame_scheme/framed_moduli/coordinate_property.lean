module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

universe u

variable {Q B : Scheme.{u}} {R I : Type u} [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒯" => Proj.twistingSheaf 𝒜 1
local notation "coord" => Proj.polynomialCoordinateSection (R := R) (I := I)

/-- A morphism to an affine scheme is the map given by its action on global functions. -/
private theorem toSpec_eq {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    f = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom) := by
  rw [CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Sections of a line bundle on projective space which correspond to the coordinates in a chart
have no common zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_cover"]
theorem iSup_nonvanishingLocus_of_chart (c : Proj 𝒜 ⟶ Q) [IsIso c] (O : InvertibleSheaf Q)
    (twist : (Scheme.Modules.pullback c).obj O.obj ≅ 𝒯) (x : I → Γ(O.obj, ⊤))
    (hx : ∀ i, twist.hom.app ⊤ (c.pullbackSectionsLE O.obj ⊤ ⊤ c.preimage_top.ge (x i)) =
      coord ⊤ i) :
    ⨆ i, O.obj.nonvanishingLocus (x i) = ⊤ := by
  have h (i : I) : c ⁻¹ᵁ O.obj.nonvanishingLocus (x i) =
      Proj.basicOpen 𝒜 (MvPolynomial.X i) := by
    have h1 := congrArg (fun z => (Proj.twistingSheaf 𝒜 1).nonvanishingLocus z) (hx i)
    simp only [Scheme.Modules.nonvanishingLocus_hom_app, c.nonvanishingLocus_pullbackSectionsLE,
      Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq] at h1
    exact h1
  have h2 : c ⁻¹ᵁ (⨆ i, O.obj.nonvanishingLocus (x i)) = ⊤ := by
    rw [Scheme.Hom.preimage_iSup]
    simp only [h]
    exact Proj.iSup_basicOpen_X_eq_top R I
  apply eq_top_iff.mpr
  intro q _
  obtain ⟨p, rfl⟩ := c.surjective q
  have hp : p ∈ c ⁻¹ᵁ (⨆ i, O.obj.nonvanishingLocus (x i)) := by rw [h2]; trivial
  exact hp

/-- A map out of the pullback of a line bundle is determined by its values on the pullbacks of
sections without common zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_coordinate_ext"]
theorem pullback_hom_ext_of_cover {X : Scheme.{u}} (O : InvertibleSheaf Q) (x : I → Γ(O.obj, ⊤))
    (hcover : ⨆ i, O.obj.nonvanishingLocus (x i) = ⊤) (g : X ⟶ Q) {N : X.Modules}
    (p q : (Scheme.Modules.pullback g).obj O.obj ⟶ N)
    (h : ∀ i, p.app ⊤ (g.pullbackSectionsLE O.obj ⊤ ⊤ g.preimage_top.ge (x i)) =
      q.app ⊤ (g.pullbackSectionsLE O.obj ⊤ ⊤ g.preimage_top.ge (x i))) : p = q :=
  TauCeti.AlgebraicGeometry.hom_ext_of_iSup_nonvanishingLocus_eq_top
    (M := ((InvertibleSheaf.pullback g).obj O).obj)
    (O.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top x hcover g) p q h

/-- Generating sections of a line bundle define a map to projective space which pulls the
coordinate sections back to them. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_map_exists"]
theorem exists_map_of_chart (c : Proj 𝒜 ⟶ Q) (q : Q ⟶ B) (β : Spec (.of R) ≅ B)
    (hq : c ≫ q = Proj.toSpecCoeff 𝒜 ≫ β.hom) (O : InvertibleSheaf Q)
    (twist : (Scheme.Modules.pullback c).obj O.obj ≅ 𝒯) (x : I → Γ(O.obj, ⊤))
    (hx : ∀ i, twist.hom.app ⊤ (c.pullbackSectionsLE O.obj ⊤ ⊤ c.preimage_top.ge (x i)) =
      coord ⊤ i)
    {X : Scheme.{u}} (b : X ⟶ B) (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    ∃ (g : X ⟶ Q) (_ : g ≫ q = b) (ψ : (Scheme.Modules.pullback g).obj O.obj ≅ L.obj),
      ∀ i, ψ.hom.app ⊤ (g.pullbackSectionsLE O.obj ⊤ ⊤ g.preimage_top.ge (x i)) = s i := by
  obtain ⟨g, ⟨hg, e, he, -⟩, -⟩ := L.existsUnique_projectiveMap s
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (b ≫ β.inv).appTop).hom hs
  obtain ⟨d, hd⟩ := c.exists_pullbackIso_comp_of_pullback O.obj ⊤ g ⊤ c.preimage_top.ge twist x
    (coord ⊤) hx (W := ⊤) g.preimage_top.ge
  refine ⟨g ≫ c, ?_, d ≪≫ e, fun i => ?_⟩
  · rw [Category.assoc, hq, ← Category.assoc, hg, ← toSpec_eq, Category.assoc, β.inv_hom_id,
      Category.comp_id]
  · rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact (congrArg (e.hom.app ⊤) (hd i)).trans (he i)

/-- A map to projective space over the base is determined by the line bundle and the sections to
which it pulls back the coordinate sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_map_unique"]
theorem map_eq_of_chart (c : Proj 𝒜 ⟶ Q) [IsIso c] (q : Q ⟶ B) (β : Spec (.of R) ≅ B)
    (hq : c ≫ q = Proj.toSpecCoeff 𝒜 ≫ β.hom) (O : InvertibleSheaf Q)
    (twist : (Scheme.Modules.pullback c).obj O.obj ≅ 𝒯) (x : I → Γ(O.obj, ⊤))
    (hx : ∀ i, twist.hom.app ⊤ (c.pullbackSectionsLE O.obj ⊤ ⊤ c.preimage_top.ge (x i)) =
      coord ⊤ i)
    {X : Scheme.{u}} (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤))
    (g₁ g₂ : X ⟶ Q) (hb : g₁ ≫ q = g₂ ≫ q)
    (ψ₁ : (Scheme.Modules.pullback g₁).obj O.obj ≅ L.obj)
    (ψ₂ : (Scheme.Modules.pullback g₂).obj O.obj ≅ L.obj)
    (h₁ : ∀ i, ψ₁.hom.app ⊤ (g₁.pullbackSectionsLE O.obj ⊤ ⊤ g₁.preimage_top.ge (x i)) = s i)
    (h₂ : ∀ i, ψ₂.hom.app ⊤ (g₂.pullbackSectionsLE O.obj ⊤ ⊤ g₂.preimage_top.ge (x i)) = s i) :
    g₁ = g₂ := by
  -- Both maps, read in the chart, are the projective map of the sections `s`.
  have key : ∀ (g : X ⟶ Q) (ψ : (Scheme.Modules.pullback g).obj O.obj ≅ L.obj),
      (∀ i, ψ.hom.app ⊤ (g.pullbackSectionsLE O.obj ⊤ ⊤ g.preimage_top.ge (x i)) = s i) →
      ∃ (h : X ⟶ Proj 𝒜) (_ : h ≫ c = g) (e : (Scheme.Modules.pullback h).obj 𝒯 ≅ L.obj),
        ∀ i, e.hom.app ⊤ (h.pullbackSectionsLE 𝒯 ⊤ ⊤ h.preimage_top.ge (coord ⊤ i)) = s i := by
    intro g ψ hψ
    obtain ⟨h, rfl⟩ : ∃ h : X ⟶ Proj 𝒜, h ≫ c = g := ⟨g ≫ inv c, by simp⟩
    obtain ⟨d, hd⟩ := c.exists_pullbackIso_comp_of_pullback O.obj ⊤ h ⊤ c.preimage_top.ge twist x
      (coord ⊤) hx (W := ⊤) h.preimage_top.ge
    refine ⟨h, rfl, d.symm ≪≫ ψ, fun i => ?_⟩
    rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ← hd i]
    have h3 : d.symm.hom.app ⊤ (d.hom.app ⊤
        ((h ≫ c).pullbackSectionsLE O.obj ⊤ ⊤ (h ≫ c).preimage_top.ge (x i))) =
        (h ≫ c).pullbackSectionsLE O.obj ⊤ ⊤ (h ≫ c).preimage_top.ge (x i) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.symm_hom,
        d.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    exact (congrArg (ψ.hom.app ⊤) h3).trans (hψ i)
  obtain ⟨f₁, rfl, e₁, he₁⟩ := key g₁ ψ₁ h₁
  obtain ⟨f₂, rfl, e₂, he₂⟩ := key g₂ ψ₂ h₂
  have hc : f₁ ≫ Proj.toSpecCoeff 𝒜 = f₂ ≫ Proj.toSpecCoeff 𝒜 := by
    rw [← cancel_mono β.hom]
    simpa only [Category.assoc, hq] using hb
  rw [L.eq_projectiveMap_of_pullback s _ f₁ (toSpec_eq _) e₁ he₁,
    L.eq_projectiveMap_of_pullback s _ f₂ (hc.symm.trans (toSpec_eq _)) e₂ he₂]

end HodgeAtoms.HilbertGraph
