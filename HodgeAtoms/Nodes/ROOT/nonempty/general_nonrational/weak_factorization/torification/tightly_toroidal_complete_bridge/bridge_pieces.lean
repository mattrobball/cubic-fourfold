module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism.to_over_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring.api

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

universe u

/-- The composite of the rational map of a dominant morphism with a partial map is the rational
map of a morphism as soon as the two agree where the composite is defined. -/
theorem toRationalMap_comp_eq_of_restrict {Z X Y : Scheme.{u}} [IsIntegral Z] [IsIntegral X]
    (z : Z ⟶ X) [IsDominant z] [z.toRationalMap.IsDominant] (g : X.PartialMap Y) (w : Z ⟶ Y)
    (h : (z ⁻¹ᵁ g.domain).ι ≫ w = z ∣_ g.domain ≫ g.hom) :
    z.toRationalMap.comp g.toRationalMap = w.toRationalMap := by
  have h1 : z.toRationalMap.comp g.toRationalMap = (z.toPartialMap.comp g).toRationalMap :=
    Scheme.RationalMap.toRationalMap_comp z.toPartialMap g
  rw [h1]
  change _ = w.toPartialMap.toRationalMap
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨(z.toPartialMap.comp g).domain, (z.toPartialMap.comp g).dense_domain, le_rfl, le_top,
    ?_⟩
  set f := z.toPartialMap with hf
  simp only [Scheme.PartialMap.restrict_hom, Scheme.homOfLE_rfl, Category.id_comp]
  have key : (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ f.hom ∣_ g.domain ≫ g.hom =
      (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).ι ≫ w := by
    refine (Iso.inv_comp_eq (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain))).2 ?_
    have he : (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).hom ≫ (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).ι =
        (f.hom ⁻¹ᵁ g.domain).ι ≫ f.domain.ι := Scheme.Hom.isoImage_hom_ι _ _
    rw [reassoc_of% he]
    have hr : Set.range ((f.hom ⁻¹ᵁ g.domain).ι ≫ f.domain.ι) ⊆
        Set.range (z ⁻¹ᵁ g.domain).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact x.2
    let k := IsOpenImmersion.lift (z ⁻¹ᵁ g.domain).ι _ hr
    have hk : k ≫ (z ⁻¹ᵁ g.domain).ι = (f.hom ⁻¹ᵁ g.domain).ι ≫ f.domain.ι :=
      IsOpenImmersion.lift_fac _ _ _
    have hkz : k ≫ z ∣_ g.domain = f.hom ∣_ g.domain := by
      rw [← cancel_mono g.domain.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
        ← Category.assoc, hk, Category.assoc]
      rfl
    rw [← reassoc_of% hk, h, reassoc_of% hkz]

  refine key.trans ?_
  change (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).ι ≫ w =
    Z.homOfLE (le_top : f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain ≤ ⊤) ≫ (⊤ : Z.Opens).ι ≫ w
  exact (Z.homOfLE_ι_assoc _ _).symm

/-- Being an isomorphism over an open can be checked on a neighbourhood of each of its points. -/
theorem isIso_morphismRestrict_of_forall_mem {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
    (h : ∀ y ∈ U, ∃ N : Y.Opens, y ∈ N ∧ N ≤ U ∧ IsIso (g ∣_ N)) : IsIso (g ∣_ U) := by
  choose N hy hNU hN using h
  change (MorphismProperty.isomorphisms Scheme) (g ∣_ U)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun y : U ↦ U.ι ⁻¹ᵁ N y.1 y.2) ?_ fun y ↦ ?_
  · refine top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨y, ?_⟩
    exact hy y.1 y.2
  · have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ N y.1 y.2) = N y.1 y.2 := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_of_le_right (hNU y.1 y.2)
    rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict g U _), e]
    exact hN y.1 y.2

/-- A base change of a morphism that is an isomorphism over an open `E` is an isomorphism over
the preimage of `E`. -/
theorem isIso_morphismRestrict_of_isPullback {X Y X₁ X₀ : Scheme.{u}} (g : X ⟶ Y)
    (V : Y.Opens) {a : (g ⁻¹ᵁ V).toScheme ⟶ X₁} {t : X₁ ⟶ X₀} {κ : V.toScheme ⟶ X₀}
    (sq : IsPullback a (g ∣_ V) t κ) (E : X₀.Opens) [IsIso (t ∣_ E)] :
    IsIso (g ∣_ (V.ι ''ᵁ (κ ⁻¹ᵁ E))) := by
  have h2 := (isPullback_morphismRestrict (g ∣_ V) (κ ⁻¹ᵁ E)).paste_vert sq.flip
  rw [← morphismRestrict_ι κ E] at h2
  have h3 := isPullback_morphismRestrict t E
  let l := h3.lift (((g ∣_ V) ∣_ (κ ⁻¹ᵁ E)) ≫ κ ∣_ E) _ ((Category.assoc _ _ _).trans h2.w)
  have h4 : IsPullback ((g ∣_ V) ∣_ (κ ⁻¹ᵁ E)) l (κ ∣_ E) (t ∣_ E) := by
    refine IsPullback.of_bot (h₃₁ := t) (v₂₁ := (t ⁻¹ᵁ E).ι) (v₂₂ := E.ι) ?_
      (h3.lift_fst _ _ _).symm h3
    rw [h3.lift_snd]
    exact h2
  have h5 : (MorphismProperty.isomorphisms Scheme) ((g ∣_ V) ∣_ (κ ⁻¹ᵁ E)) :=
    MorphismProperty.of_isPullback h4.flip (inferInstanceAs (IsIso (t ∣_ E)))
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict g V (κ ⁻¹ᵁ E))).1 h5

/-- A proper birational morphism with local toric charts, cartesian over charts of its target,
is a toroidal morphism. -/
theorem isToroidalMorphism_of_charts {Z W : Over 𝐒}
    [IsIntegral Z.left] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    (UZ : Z.left.Opens) (UW : W.left.Opens) (z : Z ⟶ W)
    (hW : IsToroidalEmbedding W UW) (hz : IsProper z.left)
    (hi : ∃ i : Scheme.PartialIso Z.left W.left,
      i.IsOver Z.hom W.hom ∧ z.left.toRationalMap = i.toRationalMap)
    (h : ∀ p : Z.left, IsClosed ({p} : Set Z.left) →
      ∃ (N : W.left.Opens) (_ : z.left p ∈ N) (Xq : ToricVariety) (a : N.toScheme ⟶ Xq.X.left)
        (X : ToricVariety) (s : X.X ⟶ Xq.X) (eta : (z.left ⁻¹ᵁ N).toScheme ⟶ X.X.left),
        Etale a ∧ a ≫ Xq.X.hom = N.ι ≫ W.hom ∧
        (∀ w : N.toScheme, w.1 ∈ UW ↔ a w ∈ Set.range Xq.embedding.left) ∧
        IsToricMorphism s ∧ Etale eta ∧ eta ≫ X.X.hom = (z.left ⁻¹ᵁ N).ι ≫ Z.hom ∧
        (∀ x : (z.left ⁻¹ᵁ N).toScheme, x.1 ∈ UZ ↔ eta x ∈ Set.range X.embedding.left) ∧
        IsPullback eta (z.left ∣_ N) s.left a) :
    IsToroidalMorphism UZ UW z := by
  have hZ : IsToroidalEmbedding Z UZ := by
    intro p hp
    obtain ⟨N, hN, Xq, a, X, s, eta, -, -, -, -, he, hover, htor, -⟩ := h p hp
    refine ⟨{ chart := { V := z.left ⁻¹ᵁ N, p_mem_V := hN, X := X.toToricVarietyOver,
                         eta := eta, eta_over_base := hover, eta_etale := he }
              torus_preimage := fun x ↦ ?_ }⟩
    refine (htor x).trans ?_
    rw [range_embedding_toToricVarietyOver]
    rfl
  obtain ⟨i, hover', hrat⟩ := hi
  refine ⟨hZ, hW, hz, i, hover', hrat, fun q _ p hp hpq ↦ ?_⟩
  obtain ⟨N, hN, Xq, a, X, s, eta, hae, hao, hat, hs, he, hover, htor, sq⟩ := h p hp
  have hq : q ∈ N := by
    rw [← hpq]
    exact hN
  refine ⟨{ chart := { V := N, p_mem_V := hq, X := Xq.toToricVarietyOver, eta := a,
                       eta_over_base := hao, eta_etale := hae }
            torus_preimage := fun x ↦ ?_ },
    { chart := { V := z.left ⁻¹ᵁ N, p_mem_V := hN, X := X.toToricVarietyOver, eta := eta,
                 eta_over_base := hover, eta_etale := he }
      torus_preimage := fun x ↦ ?_ },
    s, z.left ∣_ N, rfl, (morphismRestrict_ι _ _).symm, hs.toToricVarietyOver, sq.w, sq⟩
  · refine (hat x).trans ?_
    rw [range_embedding_toToricVarietyOver]
    rfl
  · refine (htor x).trans ?_
    rw [range_embedding_toToricVarietyOver]
    rfl

end HodgeAtoms
