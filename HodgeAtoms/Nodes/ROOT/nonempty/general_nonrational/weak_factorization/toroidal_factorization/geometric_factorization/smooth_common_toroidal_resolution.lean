module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.toroidal_morphism_preimage_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toroidal_iso_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toroidal_resolution_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.blowup_last_integral
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A toroidal birational map between smooth complete varieties admits a smooth complete
common toroidal refinement whose two toroidal morphisms identify `U_Z` with `U₁` and `U₂`:
`U_Z` is the preimage of `Uᵢ` under `zᵢ` and the restriction `zᵢ ∣_ Uᵢ` is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution"]
theorem HodgeAtoms.smoothCommonToroidalResolution
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left]
    [IsSeparated W₁.hom]
    [LocallyOfFiniteType W₁.hom]
    [QuasiCompact W₁.hom]
    [IsIntegral W₂.left]
    [IsSeparated W₂.hom]
    [LocallyOfFiniteType W₂.hom]
    [QuasiCompact W₂.hom]
    (U₁ : W₁.left.Opens)
    (U₂ : W₂.left.Opens)
    (hW₁ : Smooth W₁.hom)
    (hW₂ : Smooth W₂.hom)
    (ψ : {ψ : W₁.left.RationalMap W₂.left // HodgeAtoms.IsToroidalBirationalMap U₁ U₂ ψ}) :
    ∃ (Z : Over 𝐒),
      IsProper Z.hom ∧
        Smooth Z.hom ∧
          ∃ (hZ_integral : IsIntegral Z.left)
            (hZ_separated : IsSeparated Z.hom)
            (hZ_finiteType : LocallyOfFiniteType Z.hom)
            (hZ_quasiCompact : QuasiCompact Z.hom),
            ∃ U_Z : Z.left.Opens,
              @HodgeAtoms.IsToroidalEmbedding Z hZ_integral hZ_separated
                hZ_finiteType hZ_quasiCompact U_Z ∧
                ∃ (z₁ : Z ⟶ W₁) (z₂ : Z ⟶ W₂),
                  ∃ (h_z₁_dominant : (z₁.left.toRationalMap).IsDominant),
                    @HodgeAtoms.IsToroidalMorphism Z W₁
                      hZ_integral hZ_separated hZ_finiteType hZ_quasiCompact
                      inferInstance inferInstance inferInstance inferInstance
                      U_Z U₁ z₁ ∧
                    @HodgeAtoms.IsToroidalMorphism Z W₂
                      hZ_integral hZ_separated hZ_finiteType hZ_quasiCompact
                      inferInstance inferInstance inferInstance inferInstance
                      U_Z U₂ z₂ ∧
                    z₁.left ⁻¹ᵁ U₁ = U_Z ∧
                    IsIso (z₁.left ∣_ U₁) ∧
                    z₂.left ⁻¹ᵁ U₂ = U_Z ∧
                    IsIso (z₂.left ∣_ U₂) ∧
                    @Scheme.RationalMap.comp Z.left W₁.left W₂.left
                      inferInstance inferInstance
                      (z₁.left.toRationalMap) h_z₁_dominant ψ.val =
                        z₂.left.toRationalMap := by
  obtain ⟨hP₁, hP₂, -, Y, _, _, _, _, hYprop, U_Y, y₁, y₂, h₁, h₂, hcomp⟩ := ψ.2
  let : Y.left.Over 𝐒 := ⟨Y.hom⟩
  have : LocallyOfFiniteType (Y.left ↘ 𝐒) := inferInstanceAs (LocallyOfFiniteType Y.hom)
  have : QuasiCompact (Y.left ↘ 𝐒) := inferInstanceAs (QuasiCompact Y.hom)
  have : IsSeparated (Y.left ↘ 𝐒) := inferInstanceAs (IsSeparated Y.hom)
  have : CompactSpace Y.left := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian Y.hom }
  have hYre : Y.left.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral _
  set S := (Hironaka.Resolution.BRFunctor ℂ).seq Y.left with hS
  have hproj : IsGrothendieckProjective S.composite :=
    Scheme.BlowUpSequence.isProjective_composite S
  have hSprop : IsProper S.composite := inferInstance
  have hsm : Smooth (S.composite ≫ Y.hom) :=
    Hironaka.Resolution.BR_smooth_last_of_class Y.left hYre
  set T := (Y.left ↘ 𝐒).smoothLocus
  have hiso : IsIso (S.composite ∣_ T) :=
    Hironaka.Resolution.BR_isIso_over_smoothLocus_of_class Y.left hYre
  have hη : genericPoint Y.left ∈ T := (Y.left ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
  have hne : Nonempty S.last := ⟨((inv (S.composite ∣_ T)) ⟨_, hη⟩).1⟩
  have hint : AlgebraicGeometry.IsIntegral S.last :=
    HodgeAtoms.isIntegral_blowUpSequence_last _ S inferInstance inferInstance hne
  have : IsDominant S.composite := by
    refine ⟨(T.isOpen.dense ⟨_, hη⟩).mono fun y hy => ?_⟩
    refine ⟨((inv (S.composite ∣_ T)) ⟨y, hy⟩).1, ?_⟩
    have h : ((inv (S.composite ∣_ T)) ≫ (S.composite ∣_ T) ≫ T.ι) ⟨y, hy⟩ = y := by
      rw [IsIso.inv_hom_id_assoc]
      rfl
    rwa [morphismRestrict_ι] at h
  let Z : Over 𝐒 := Over.mk (S.composite ≫ Y.hom)
  let r : Z ⟶ Y := Over.homMk S.composite rfl
  have hZint : AlgebraicGeometry.IsIntegral Z.left := hint
  have hZprop : IsProper Z.hom := inferInstanceAs (IsProper (S.composite ≫ Y.hom))
  have hZsm : Smooth Z.hom := hsm
  have hr : ∃ i : Z.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq Y.left).last,
      r.left = i.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq Y.left).composite :=
    ⟨Iso.refl _, (Category.id_comp _).symm⟩
  have k₁ := HodgeAtoms.IsToroidalMorphism.resolution_comp h₁ r hr
  have k₂ := HodgeAtoms.IsToroidalMorphism.resolution_comp h₂ r hr
  have : Smooth W₁.hom := hW₁
  have : Smooth W₂.hom := hW₂
  have e₁ := HodgeAtoms.toroidalMorphism_preimage_eq _ _ (r ≫ y₁) k₁
  have e₂ := HodgeAtoms.toroidalMorphism_preimage_eq _ _ (r ≫ y₂) k₂
  have hdom : ((r ≫ y₁).left.toRationalMap).IsDominant := by
    obtain ⟨j, -, hj, -⟩ := k₁.2.2.2
    rw [hj]
    refine (j.toPartialMap.isDominant_toRationalMap_iff).2 ?_
    change IsDominant (j.iso.hom ≫ j.target.ι)
    have : IsDominant j.target.ι := AlgebraicGeometry.Opens.isDominant_ι j.dense_target
    infer_instance
  refine ⟨Z, hZprop, hZsm, hZint, inferInstance, inferInstance, inferInstance,
    r.left ⁻¹ᵁ U_Y, k₁.1, r ≫ y₁, r ≫ y₂, hdom, k₁, k₂, e₁.symm,
    HodgeAtoms.toroidalMorphism_isIso_restrict _ _ (r ≫ y₁) k₁ e₁, e₂.symm,
    HodgeAtoms.toroidalMorphism_isIso_restrict _ _ (r ≫ y₂) k₂ e₂, ?_⟩
  have : IsDominant r.left := inferInstanceAs (IsDominant S.composite)
  have : (y₁.left.toRationalMap).IsDominant := by
    obtain ⟨j, -, hj, -⟩ := h₁.2.2.2
    rw [hj]
    refine (j.toPartialMap.isDominant_toRationalMap_iff).2 ?_
    change IsDominant (j.iso.hom ≫ j.target.ι)
    have : IsDominant j.target.ι := AlgebraicGeometry.Opens.isDominant_ι j.dense_target
    infer_instance
  have hfac : ∀ {X : Scheme} (g : Y.left ⟶ X),
      (r.left ≫ g).toRationalMap = r.left.toRationalMap.comp g.toRationalMap := by
    intro X g
    rw [Scheme.RationalMap.comp_toRationalMap]
    rfl
  have h3 : (r.left.toRationalMap.comp y₁.left.toRationalMap).comp ψ.val =
      (r.left ≫ y₂.left).toRationalMap := by
    rw [Scheme.RationalMap.comp_assoc, hcomp, hfac]
  simp only [← hfac] at h3
  exact h3
