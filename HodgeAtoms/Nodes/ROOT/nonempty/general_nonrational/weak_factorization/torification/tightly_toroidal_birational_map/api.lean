module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map
import StacksFrontier.AlgebraicGeometry.LimitMorphismAt.Dominant

/-!
# Tightly toroidal birational maps from a common toroidal target
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A scheme with two proper morphisms to a separated scheme `Y`: the closure of the image of a
morphism to the product that equalizes the two composites to `Y` is proper over both factors. -/
private theorem isProper_imageι_of_equalizes {X₁ X₂ Y S : Scheme.{0}} [Y.IsSeparated] (g₁ : X₁ ⟶ Y)
    (g₂ : X₂ ⟶ Y) [IsProper g₁] [IsProper g₂] (γ : S ⟶ X₁ ⨯ X₂)
    (h : γ ≫ prod.fst ≫ g₁ = γ ≫ prod.snd ≫ g₂) :
    IsProper (γ.imageι ≫ prod.fst) ∧ IsProper (γ.imageι ≫ prod.snd) := by
  let e : equalizer (prod.fst ≫ g₁ : X₁ ⨯ X₂ ⟶ Y) (prod.snd ≫ g₂) ⟶ X₁ ⨯ X₂ := equalizer.ι _ _
  have he : e ≫ prod.fst ≫ g₁ = e ≫ prod.snd ≫ g₂ := equalizer.condition _ _
  have hP : IsPullback (e ≫ prod.fst) (e ≫ prod.snd) g₁ g₂ := by
    refine ⟨⟨by rw [Category.assoc, he, Category.assoc]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => equalizer.lift (prod.lift s.fst s.snd) (by
        rw [prod.lift_fst_assoc, prod.lift_snd_assoc, s.condition])) (fun s => ?_) (fun s => ?_)
      fun s m h₁ h₂ => ?_⟩⟩
    · rw [equalizer.lift_ι_assoc, prod.lift_fst]
    · rw [equalizer.lift_ι_assoc, prod.lift_snd]
    · refine equalizer.hom_ext (Limits.prod.hom_ext ?_ ?_)
      · rw [equalizer.lift_ι, prod.lift_fst, ← h₁, Category.assoc]
      · rw [equalizer.lift_ι, prod.lift_snd, ← h₂, Category.assoc]
  have hk : e.ker ≤ γ.imageι.ker := by
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.ker_imageι, ← equalizer.lift_ι γ h]
    exact Scheme.Hom.le_ker_comp _ _
  let l := IsClosedImmersion.lift e γ.imageι hk
  have hl : l ≫ e = γ.imageι := IsClosedImmersion.lift_fac _ _ _
  have hle : IsClosedImmersion (l ≫ e) := by
    rw [hl]
    infer_instance
  have : IsClosedImmersion l := .of_comp l e
  have p₁ : IsProper (e ≫ prod.fst) := MorphismProperty.of_isPullback hP.flip inferInstance
  have p₂ : IsProper (e ≫ prod.snd) := MorphismProperty.of_isPullback hP inferInstance
  rw [← hl, Category.assoc, Category.assoc]
  exact ⟨inferInstance, inferInstance⟩

/-- A partial isomorphism composed with a morphism, as a rational map. -/
private theorem toRationalMap_comp_eq {X₁ X₂ Y : Scheme.{0}} [PreirreducibleSpace X₁] [Nonempty X₂]
    (i : Scheme.PartialIso X₁ X₂) [i.toRationalMap.IsDominant] (g₁ : X₁ ⟶ Y) (g₂ : X₂ ⟶ Y)
    (h : i.iso.hom ≫ i.target.ι ≫ g₂ = i.source.ι ≫ g₁) :
    i.toRationalMap.comp g₂.toRationalMap = g₁.toRationalMap := by
  refine (Scheme.RationalMap.toRationalMap_comp i.toPartialMap g₂.toPartialMap).trans ?_
  rw [Scheme.PartialMap.comp_toPartialMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨i.source, i.dense_source, le_rfl, le_top, ?_⟩
  refine (Scheme.PartialMap.restrict_hom _ _ _ _).trans
    (Eq.trans ?_ (Scheme.PartialMap.restrict_hom _ _ _ _).symm)
  change X₁.homOfLE le_rfl ≫ (i.iso.hom ≫ i.target.ι) ≫ g₂ =
    X₁.homOfLE le_top ≫ (Scheme.topIso X₁).hom ≫ g₁
  rw [Scheme.topIso_hom]
  rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_rfl, Category.id_comp, Category.assoc, h]

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Let `i` be a partial isomorphism over `ℂ` between two toroidal embeddings which both have a
toroidal morphism to the toroidal embedding `Y`. If `i` commutes with these morphisms, then it
defines a tightly toroidal birational map. -/
theorem isTightlyToroidalBirationalMap_of_target {W₁ W₂ Y : Over 𝐒} [IsIntegral W₁.left]
    [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom] [IsIntegral W₂.left]
    [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom] [IsIntegral Y.left]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] {U₁ : W₁.left.Opens}
    {U₂ : W₂.left.Opens} {U_Y : Y.left.Opens} {g₁ : W₁ ⟶ Y} {g₂ : W₂ ⟶ Y}
    (h₁ : IsToroidalMorphism U₁ U_Y g₁) (h₂ : IsToroidalMorphism U₂ U_Y g₂)
    (i : Scheme.PartialIso W₁.left W₂.left) (hi : i.IsOver W₁.hom W₂.hom)
    (h : i.iso.hom ≫ i.target.ι ≫ g₂.left = i.source.ι ≫ g₁.left) :
    IsTightlyToroidalBirationalMap U₁ U₂ i.toRationalMap := by
  have hYs : Y.left.IsSeparated := by
    have h1 : IsSeparated (Y.hom ≫ terminal.from 𝐒) := inferInstance
    exact ⟨by rwa [Subsingleton.elim (terminal.from Y.left) (Y.hom ≫ terminal.from 𝐒)]⟩
  have p₁ : IsProper g₁.left := h₁.2.2.1
  have p₂ : IsProper g₂.left := h₂.2.2.1
  obtain ⟨q₁, q₂⟩ := isProper_imageι_of_equalizes g₁.left g₂.left
    (Limits.prod.lift i.source.ι (i.iso.hom ≫ i.target.ι)) (by
      rw [prod.lift_fst_assoc, prod.lift_snd_assoc, Category.assoc, h])
  exact ⟨i, hi, rfl, q₁, q₂, Y, inferInstance, inferInstance, inferInstance, inferInstance, U_Y, g₁,
    g₂, h₁, h₂, toRationalMap_comp_eq i g₁.left g₂.left h⟩

/-- A tightly toroidal birational map is given by a partial isomorphism over `ℂ` and has a common
toroidal target whose two toroidal morphisms agree through that partial isomorphism. -/
theorem exists_target_of_isTightlyToroidalBirationalMap {W₁ W₂ : Over 𝐒} [IsIntegral W₁.left]
    [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom] [IsIntegral W₂.left]
    [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom] {U₁ : W₁.left.Opens}
    {U₂ : W₂.left.Opens} {ψ : W₁.left.RationalMap W₂.left}
    (hT : IsTightlyToroidalBirationalMap U₁ U₂ ψ) :
    ∃ i : Scheme.PartialIso W₁.left W₂.left, i.IsOver W₁.hom W₂.hom ∧ ψ = i.toRationalMap ∧
      ∃ (Y : Over 𝐒) (_ : IsIntegral Y.left) (_ : IsSeparated Y.hom)
        (_ : LocallyOfFiniteType Y.hom) (_ : QuasiCompact Y.hom) (UY : Y.left.Opens)
        (g₁ : W₁ ⟶ Y) (g₂ : W₂ ⟶ Y),
        IsToroidalMorphism U₁ UY g₁ ∧ IsToroidalMorphism U₂ UY g₂ ∧
          i.iso.hom ≫ i.target.ι ≫ g₂.left = i.source.ι ≫ g₁.left := by
  obtain ⟨i, hover, hψ, -, -, Y, hY₁, hY₂, hY₃, hY₄, UY, g₁, g₂, h₁, h₂, hcomp⟩ := hT
  refine ⟨i, hover, hψ, Y, hY₁, hY₂, hY₃, hY₄, UY, g₁, g₂, h₁, h₂, ?_⟩
  subst hψ
  have h0 : (i.toPartialMap.compHom g₂.left).toRationalMap =
      g₁.left.toPartialMap.toRationalMap := by
    have : i.toRationalMap.IsDominant := by
      apply (i.toPartialMap.isDominant_toRationalMap_iff).2
      change IsDominant (i.iso.hom ≫ i.target.ι)
      have h_iso : IsDominant i.iso.hom := by infer_instance
      have h_target : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
      infer_instance
    exact (Scheme.RationalMap.comp_toRationalMap i.toRationalMap g₂.left).symm.trans hcomp
  rw [Scheme.PartialMap.toRationalMap_eq_iff] at h0
  obtain ⟨M, hM, hMl, hMr, e⟩ := h0
  change M ≤ i.source at hMl
  have hdom : IsDominant (W₁.left.homOfLE hMl) := by
    refine ⟨?_⟩
    have hd := hM.preimage i.source.ι.isOpenEmbedding.isOpenMap
    refine hd.mono fun x hx ↦ ⟨⟨x.1, hx⟩, i.source.ι.isOpenEmbedding.injective ?_⟩
    change (W₁.left.homOfLE hMl ≫ i.source.ι) ⟨x.1, hx⟩ = i.source.ι x
    rw [Scheme.homOfLE_ι]
    rfl
  have e' : W₁.left.homOfLE hMl ≫ i.iso.hom ≫ i.target.ι ≫ g₂.left =
      W₁.left.homOfLE hMl ≫ i.source.ι ≫ g₁.left := by
    have e1 : W₁.left.homOfLE hMl ≫ (i.iso.hom ≫ i.target.ι) ≫ g₂.left =
        W₁.left.homOfLE hMr ≫ (⊤ : W₁.left.Opens).ι ≫ g₁.left := e
    have e2 : W₁.left.homOfLE hMr ≫ (⊤ : W₁.left.Opens).ι ≫ g₁.left = M.ι ≫ g₁.left :=
      W₁.left.homOfLE_ι_assoc hMr g₁.left
    exact ((congrArg (W₁.left.homOfLE hMl ≫ ·) (Category.assoc _ _ _)).symm.trans e1).trans
      (e2.trans (W₁.left.homOfLE_ι_assoc hMl g₁.left).symm)
  refine ext_of_isDominant_of_isSeparated Y.hom ?_ (W₁.left.homOfLE hMl) e'
  simp only [Category.assoc, Over.w]
  exact hover

end HodgeAtoms
