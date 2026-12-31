module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Hironaka.Algebra.SymmetricAlgebra.Lift
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LocalEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_map
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.affine_segre

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite SymmetricAlgebra
open scoped TensorProduct DirectSum

namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The product of the two projective-bundle pieces over an affine open of the base. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_product_chart"]
noncomputable def relativeProductChart (U : S.affineOpens) : Scheme.{u} :=
  pullback ((projectiveBundleNatTrans F).app U) ((projectiveBundleNatTrans G).app U)

end HodgeAtoms.RelativeSegre



namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The affine-base Segre morphism transported to an affine piece of Hironaka projective bundles. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_chart_segre"]
noncomputable def relativeChartSegre (U : S.affineOpens) :
    relativeProductChart S F G U ⟶ (F ⊗ G).projectiveBundle := by
  let p := affineProjectiveBundle.π Γ(S, U) Γ(F, U)
  let q := affineProjectiveBundle.π Γ(S, U) Γ(G, U)
  let e := (IsPullback.of_isLimit
    (pullbackIsPullbackOfCompMono p q (affineOpens_isAffineOpen U).isoSpec.inv)).isoPullback
  let t := LinearEquiv.ofBijective (sectionsTensorMap S F G U)
    (sections_tensor_bijective S F G U)
  have ht : Submodule.span Γ(S, U) (Set.range t.symm.toLinearMap) = ⊤ := by
    have hr : Set.range t.symm.toLinearMap = Set.univ :=
      Set.range_eq_univ.mpr t.symm.surjective
    rw [hr]
    exact Submodule.span_univ
  exact e.inv ≫ affineSegreMorphism Γ(S, U) Γ(F, U) Γ(G, U) ≫
    affineProjectiveBundle.map (RingHom.id Γ(S, U)) t.symm.toLinearMap ht ≫
      (projectiveBundleGluingData (F ⊗ G)).cover.f U

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The canonical inclusion of the product chart into the fibre product of projective bundles. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_product_chart_inclusion"]
noncomputable def relativeProductChartInclusion (U : S.affineOpens) :
    relativeProductChart S F G U ⟶ pullback F.projectiveBundleπ G.projectiveBundleπ :=
  pullback.map _ _ _ _ ((projectiveBundleGluingData F).cover.f U)
    ((projectiveBundleGluingData G).cover.f U) (S.directedAffineCover.f U)
    ((projectiveBundleGluingData F).ι_toBase U).symm
    ((projectiveBundleGluingData G).ι_toBase U).symm

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The product pieces over the affine opens of S jointly cover the product of projective bundles. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_product_chart_covering"]
theorem relative_product_chart_covering
    (x : (pullback F.projectiveBundleπ G.projectiveBundleπ : Scheme.{u})) :
    ∃ U y, relativeProductChartInclusion S F G U y = x := by
  classical
  let p := pullback.fst F.projectiveBundleπ G.projectiveBundleπ
  let q := pullback.snd F.projectiveBundleπ G.projectiveBundleπ
  obtain ⟨U, u, hu⟩ :=
    S.directedAffineCover.exists_eq ((p ≫ F.projectiveBundleπ) x)
  have : Mono (S.directedAffineCover.f U) := by
    change Mono U.1.ι
    infer_instance
  refine ⟨U, ?_⟩
  change x ∈ Set.range (relativeProductChartInclusion S F G U)
  have hr : Set.range (relativeProductChartInclusion S F G U) =
      pullback.fst F.projectiveBundleπ G.projectiveBundleπ ⁻¹'
          Set.range ((projectiveBundleGluingData F).cover.f U) ∩
        pullback.snd F.projectiveBundleπ G.projectiveBundleπ ⁻¹'
          Set.range ((projectiveBundleGluingData G).cover.f U) :=
    Scheme.Pullback.range_map _ _ _ _ _ _ (S.directedAffineCover.f U)
      ((projectiveBundleGluingData F).ι_toBase U).symm
      ((projectiveBundleGluingData G).ι_toBase U).symm
  rw [hr]
  constructor
  · change p x ∈ Set.range (colimit.ι (projectiveBundleGluingData F).functor U)
    rw [← (projectiveBundleGluingData F).preimage_toBase_eq_range_ι U]
    exact ⟨u, hu⟩
  · change q x ∈ Set.range (colimit.ι (projectiveBundleGluingData G).functor U)
    rw [← (projectiveBundleGluingData G).preimage_toBase_eq_range_ι U]
    refine ⟨u, ?_⟩
    calc
      S.directedAffineCover.f U u = (p ≫ F.projectiveBundleπ) x := hu
      _ = (q ≫ G.projectiveBundleπ) x :=
        congrArg (fun k => k x)
          (pullback.condition (f := F.projectiveBundleπ) (g := G.projectiveBundleπ))

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The open cover of the fibre product by the product pieces over affine opens of S. -/
@[expose, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_product_cover"]
noncomputable def relativeProductCover :
    (pullback F.projectiveBundleπ G.projectiveBundleπ).OpenCover :=
  Scheme.Cover.mkOfCovers S.affineOpens (relativeProductChart S F G)
    (relativeProductChartInclusion S F G) (relative_product_chart_covering S F G)
    (fun U => by
      dsimp only [relativeProductChartInclusion]
      have : Mono (S.directedAffineCover.f U) := by
        change Mono U.1.ι
        infer_instance
      exact @Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        ((projectiveBundleGluingData F).cover.map_prop U)
        ((projectiveBundleGluingData G).cover.map_prop U) this)

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- Segre maps over affine opens agree on the overlaps of the product chart cover. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_chart_compatibility"]
theorem relative_chart_compatibility
    (U V : (relativeProductCover S F G).I₀) :
    pullback.fst ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫
        relativeChartSegre S F G U =
      pullback.snd ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫
        relativeChartSegre S F G V := by
  have hmain : ∀ (U V : S.affineOpens),
      pullback.fst ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫
          relativeChartSegre S F G U =
        pullback.snd ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫
          relativeChartSegre S F G V := by
    intro U V
    have hf_fst : ∀ (R' M' N' : Type u) [CommRing R'] [AddCommGroup M'] [Module R' M']
        [AddCommGroup N'] [Module R' N'] (m : M') (n : N'),
        ((affineProductCover R' M' N').f ⟨m, n⟩ :
          pullback
            (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
              affineProjectiveBundle.π R' M')
            (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
              affineProjectiveBundle.π R' N') ⟶
            pullback (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N')) ≫
          pullback.fst (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') =
        pullback.fst
          (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R' M')
          (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R' N') ≫
          Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one := by
      intro R' M' N' _ _ _ _ _ m n
      dsimp only [affineProductCover]
      change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
        pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.fst _ _ = _
      simp
      rfl
    have hf_snd : ∀ (R' M' N' : Type u) [CommRing R'] [AddCommGroup M'] [Module R' M']
        [AddCommGroup N'] [Module R' N'] (m : M') (n : N'),
        ((affineProductCover R' M' N').f ⟨m, n⟩ :
          pullback
            (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
              affineProjectiveBundle.π R' M')
            (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
              affineProjectiveBundle.π R' N') ⟶
            pullback (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N')) ≫
          pullback.snd (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') =
        pullback.snd
          (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R' M')
          (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R' N') ≫
          Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one := by
      intro R' M' N' _ _ _ _ _ m n
      dsimp only [affineProductCover]
      change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
        pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.snd _ _ = _
      simp
      rfl
    have haff_nat : ∀ {R₁ R₂ M₁ M₂ N₁ N₂ : Type u} [CommRing R₁] [CommRing R₂]
        [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
        [AddCommGroup N₁] [Module R₁ N₁] [AddCommGroup N₂] [Module R₂ N₂]
        (φ : R₁ →+* R₂)
        (fM : M₁ →ₛₗ[φ] M₂) (hM : Submodule.span R₂ (Set.range fM) = ⊤)
        (fN : N₁ →ₛₗ[φ] N₂) (hN : Submodule.span R₂ (Set.range fN) = ⊤)
        (fMN : (M₁ ⊗[R₁] N₁) →ₛₗ[φ] (M₂ ⊗[R₂] N₂))
        (hfMN : ∀ m n, fMN (m ⊗ₜ[R₁] n) = fM m ⊗ₜ[R₂] fN n)
        (hMN : Submodule.span R₂ (Set.range fMN) = ⊤),
        pullback.map (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂)
            (affineProjectiveBundle.π R₁ M₁) (affineProjectiveBundle.π R₁ N₁)
            (affineProjectiveBundle.map φ fM hM) (affineProjectiveBundle.map φ fN hN)
            (Spec.map (CommRingCat.ofHom φ))
            (affineProjectiveBundle.map_π φ fM hM).symm (affineProjectiveBundle.map_π φ fN hN).symm ≫
          affineSegreMorphism R₁ M₁ N₁ =
        affineSegreMorphism R₂ M₂ N₂ ≫ affineProjectiveBundle.map φ fMN hMN := by
      intro R₁ R₂ M₁ M₂ N₁ N₂ _ _ _ _ _ _ _ _ _ _ φ fM hM fN hN fMN hfMN hMN
      -- Cover `P(M₂) ×_{R₂} P(N₂)` by the charts `D₊(fM m) × D₊(fN n)` for `(m, n) : M₁ × N₁`.
      have hcov_pts : ∀ x : (pullback (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂) : Scheme.{u}),
          ∃ p : M₁ × N₁, ∃ y, (affineProductCover R₂ M₂ N₂).f ⟨fM p.1, fN p.2⟩ y = x := by
        intro x
        let x₁ := pullback.fst (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂) x
        let x₂ := pullback.snd (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂) x
        obtain ⟨m₀, ym, hym⟩ :=
          (affineProjectiveBundle.chartCover (R := R₁) (M := M₁)).openCover.exists_eq
            (affineProjectiveBundle.map φ fM hM x₁)
        obtain ⟨n₀, yn, hyn⟩ :=
          (affineProjectiveBundle.chartCover (R := R₁) (M := N₁)).openCover.exists_eq
            (affineProjectiveBundle.map φ fN hN x₂)
        let m : M₁ := m₀
        let n : N₁ := n₀
        have hx₁ : x₁ ∈ Set.range (Proj.awayι (grading R₂ M₂) (ι R₂ M₂ (fM m))
            (SymmetricAlgebra.ι_mem_grading_one (fM m)) Nat.zero_lt_one) := by
          have hm1 : affineProjectiveBundle.map φ fM hM x₁ ∈
              Proj.basicOpen (grading R₁ M₁) (ι R₁ M₁ m) := by
            rw [← Proj.opensRange_awayι (grading R₁ M₁) (ι R₁ M₁ m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one]
            exact ⟨ym, hym⟩
          have hm2 : x₁ ∈ (affineProjectiveBundle.map φ fM hM) ⁻¹ᵁ
              Proj.basicOpen (grading R₁ M₁) (ι R₁ M₁ m) := hm1
          rw [affineProjectiveBundle.map, Proj.map_preimage_basicOpen,
            SymmetricAlgebra.gradedMap_ι,
            ← Proj.opensRange_awayι (grading R₂ M₂) (ι R₂ M₂ (fM m)) (SymmetricAlgebra.ι_mem_grading_one (fM m)) Nat.zero_lt_one] at hm2
          exact hm2
        have hx₂ : x₂ ∈ Set.range (Proj.awayι (grading R₂ N₂) (ι R₂ N₂ (fN n))
            (SymmetricAlgebra.ι_mem_grading_one (fN n)) Nat.zero_lt_one) := by
          have hn1 : affineProjectiveBundle.map φ fN hN x₂ ∈
              Proj.basicOpen (grading R₁ N₁) (ι R₁ N₁ n) := by
            rw [← Proj.opensRange_awayι (grading R₁ N₁) (ι R₁ N₁ n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one]
            exact ⟨yn, hyn⟩
          have hn2 : x₂ ∈ (affineProjectiveBundle.map φ fN hN) ⁻¹ᵁ
              Proj.basicOpen (grading R₁ N₁) (ι R₁ N₁ n) := hn1
          rw [affineProjectiveBundle.map, Proj.map_preimage_basicOpen,
            SymmetricAlgebra.gradedMap_ι,
            ← Proj.opensRange_awayι (grading R₂ N₂) (ι R₂ N₂ (fN n)) (SymmetricAlgebra.ι_mem_grading_one (fN n)) Nat.zero_lt_one] at hn2
          exact hn2
        refine ⟨(m, n), ?_⟩
        let p₂ := Proj.awayι (grading R₂ M₂) (ι R₂ M₂ (fM m)) (SymmetricAlgebra.ι_mem_grading_one (fM m)) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R₂ M₂
        let q₂ := Proj.awayι (grading R₂ N₂) (ι R₂ N₂ (fN n)) (SymmetricAlgebra.ι_mem_grading_one (fN n)) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R₂ N₂
        let f_mn : pullback p₂ q₂ ⟶ pullback (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂) :=
          (affineProductCover R₂ M₂ N₂).f ⟨fM m, fN n⟩
        have hfeq : f_mn =
            pullback.map p₂ q₂
              (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂)
              (Proj.awayι (grading R₂ M₂) (ι R₂ M₂ (fM m)) (SymmetricAlgebra.ι_mem_grading_one (fM m)) Nat.zero_lt_one)
              (Proj.awayι (grading R₂ N₂) (ι R₂ N₂ (fN n)) (SymmetricAlgebra.ι_mem_grading_one (fN n)) Nat.zero_lt_one)
              (𝟙 _) (by simp [p₂]) (by simp [q₂]) := by
          apply pullback.hom_ext
          · exact (hf_fst R₂ M₂ N₂ (fM m) (fN n)).trans (pullback.lift_fst _ _ _).symm
          · exact (hf_snd R₂ M₂ N₂ (fM m) (fN n)).trans (pullback.lift_snd _ _ _).symm
        change x ∈ Set.range f_mn
        rw [hfeq]
        have hr := Scheme.Pullback.range_map p₂ q₂
          (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂)
          (Proj.awayι (grading R₂ M₂) (ι R₂ M₂ (fM m)) (SymmetricAlgebra.ι_mem_grading_one (fM m)) Nat.zero_lt_one)
          (Proj.awayι (grading R₂ N₂) (ι R₂ N₂ (fN n)) (SymmetricAlgebra.ι_mem_grading_one (fN n)) Nat.zero_lt_one)
          (𝟙 _) (by simp [p₂]) (by simp [q₂])
        rw [hr]
        exact ⟨hx₁, hx₂⟩
      let 𝒰 : (pullback (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂)).OpenCover :=
        Scheme.Cover.mkOfCovers (M₁ × N₁)
          (fun p => (affineProductCover R₂ M₂ N₂).X ⟨fM p.1, fN p.2⟩)
          (fun p => (affineProductCover R₂ M₂ N₂).f ⟨fM p.1, fN p.2⟩)
          hcov_pts
          (fun p => (affineProductCover R₂ M₂ N₂).map_prop ⟨fM p.1, fN p.2⟩)
      refine 𝒰.hom_ext _ _ fun ⟨m, n⟩ => ?_
      let p₂ := Proj.awayι (grading R₂ M₂) (ι R₂ M₂ (fM m)) (SymmetricAlgebra.ι_mem_grading_one (fM m)) Nat.zero_lt_one ≫
        affineProjectiveBundle.π R₂ M₂
      let q₂ := Proj.awayι (grading R₂ N₂) (ι R₂ N₂ (fN n)) (SymmetricAlgebra.ι_mem_grading_one (fN n)) Nat.zero_lt_one ≫
        affineProjectiveBundle.π R₂ N₂
      let p₁ := Proj.awayι (grading R₁ M₁) (ι R₁ M₁ m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
        affineProjectiveBundle.π R₁ M₁
      let q₁ := Proj.awayι (grading R₁ N₁) (ι R₁ N₁ n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
        affineProjectiveBundle.π R₁ N₁
      let f₂_mn : pullback p₂ q₂ ⟶ pullback (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂) :=
        (affineProductCover R₂ M₂ N₂).f ⟨fM m, fN n⟩
      let f₁_mn : pullback p₁ q₁ ⟶ pullback (affineProjectiveBundle.π R₁ M₁) (affineProjectiveBundle.π R₁ N₁) :=
        (affineProductCover R₁ M₁ N₁).f ⟨m, n⟩
      change f₂_mn ≫ _ = f₂_mn ≫ _
      have hglue2 : f₂_mn ≫ affineSegreMorphism R₂ M₂ N₂ =
          affineChartSegre R₂ M₂ N₂ (fM m) (fN n) :=
        (affineProductCover R₂ M₂ N₂).ι_glueMorphisms _ _ ⟨fM m, fN n⟩
      have hglue1 : f₁_mn ≫ affineSegreMorphism R₁ M₁ N₁ =
          affineChartSegre R₁ M₁ N₁ m n :=
        (affineProductCover R₁ M₁ N₁).ι_glueMorphisms _ _ ⟨m, n⟩
      rw [← Category.assoc f₂_mn (affineSegreMorphism R₂ M₂ N₂), hglue2]
      have haway_factor : ∀ {K₁ K₂ : Type u} [AddCommGroup K₁] [Module R₁ K₁]
          [AddCommGroup K₂] [Module R₂ K₂]
          (fK : K₁ →ₛₗ[φ] K₂) (hK : Submodule.span R₂ (Set.range fK) = ⊤) (k : K₁),
          ∃ α : HomogeneousLocalization.Away (grading R₁ K₁) (ι R₁ K₁ k) →+*
              HomogeneousLocalization.Away (grading R₂ K₂) (ι R₂ K₂ (fK k)),
            (Spec.map (CommRingCat.ofHom α) ≫
              Proj.awayι (grading R₁ K₁) (ι R₁ K₁ k) (SymmetricAlgebra.ι_mem_grading_one k) Nat.zero_lt_one =
              Proj.awayι (grading R₂ K₂) (ι R₂ K₂ (fK k)) (SymmetricAlgebra.ι_mem_grading_one (fK k)) Nat.zero_lt_one ≫
                affineProjectiveBundle.map φ fK hK) ∧
            (∀ a : SymmetricAlgebra R₁ K₁,
              α (dehom (ι R₁ K₁ k) k rfl a) =
                dehom (ι R₂ K₂ (fK k)) (fK k) rfl (hironakaGradedMap φ fK a)) := by
        intro K₁ K₂ _ _ _ _ fK hK k
        have hgen : ∀ (e : SymmetricAlgebra R₂ K₂) (he : hironakaGradedMap φ fK (ι R₁ K₁ k) = e),
            ∃ α : HomogeneousLocalization.Away (grading R₁ K₁) (ι R₁ K₁ k) →+*
                HomogeneousLocalization.Away (grading R₂ K₂) e,
              (∀ he1 : e ∈ grading R₂ K₂ 1,
                Spec.map (CommRingCat.ofHom α) ≫
                  Proj.awayι (grading R₁ K₁) (ι R₁ K₁ k) (SymmetricAlgebra.ι_mem_grading_one k) Nat.zero_lt_one =
                  Proj.awayι (grading R₂ K₂) e he1 Nat.zero_lt_one ≫
                    affineProjectiveBundle.map φ fK hK) ∧
              (∀ (he' : ι R₂ K₂ (fK k) = e) (a : SymmetricAlgebra R₁ K₁),
                α (dehom (ι R₁ K₁ k) k rfl a) =
                  dehom e (fK k) he' (hironakaGradedMap φ fK a)) := by
          intro e he
          cases he
          refine ⟨HomogeneousLocalization.Away.map (hironakaGradedMap φ fK) (ι R₁ K₁ k), ?_, ?_⟩
          · intro he1
            exact (Proj.awayι_comp_map (hironakaGradedMap φ fK)
              (irrelevant_le_map_gradedMap φ fK hK) Nat.zero_lt_one (ι R₁ K₁ k)
              (SymmetricAlgebra.ι_mem_grading_one k)).symm
          · intro he' a
            exact SymmetricAlgebra.awayMap_dehom φ fK k a
        obtain ⟨α, hα1, hα2⟩ := hgen (ι R₂ K₂ (fK k)) (SymmetricAlgebra.gradedMap_ι φ fK k)
        exact ⟨α, hα1 (SymmetricAlgebra.ι_mem_grading_one (fK k)), hα2 rfl⟩
      obtain ⟨αM, hαM_sch, hαM_dehom⟩ := haway_factor fM hM m
      obtain ⟨αN, hαN_sch, hαN_dehom⟩ := haway_factor fN hN n
      have hαM_pi : p₂ ≫ Spec.map (CommRingCat.ofHom φ) =
          Spec.map (CommRingCat.ofHom αM) ≫ p₁ := by
        dsimp only [p₁, p₂]
        rw [Category.assoc, ← affineProjectiveBundle.map_π φ fM hM, ← Category.assoc, ← hαM_sch,
          Category.assoc]
      have hαN_pi : q₂ ≫ Spec.map (CommRingCat.ofHom φ) =
          Spec.map (CommRingCat.ofHom αN) ≫ q₁ := by
        dsimp only [q₁, q₂]
        rw [Category.assoc, ← affineProjectiveBundle.map_π φ fN hN, ← Category.assoc, ← hαN_sch,
          Category.assoc]
      let g_pb : pullback p₂ q₂ ⟶ pullback p₁ q₁ :=
        pullback.map p₂ q₂ p₁ q₁
          (Spec.map (CommRingCat.ofHom αM)) (Spec.map (CommRingCat.ofHom αN))
          (Spec.map (CommRingCat.ofHom φ)) hαM_pi hαN_pi
      let g_mn : (affineProductCover R₂ M₂ N₂).X ⟨fM m, fN n⟩ ⟶ (affineProductCover R₁ M₁ N₁).X ⟨m, n⟩ :=
        g_pb
      have hg_sq : f₂_mn ≫
          pullback.map (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂)
            (affineProjectiveBundle.π R₁ M₁) (affineProjectiveBundle.π R₁ N₁)
            (affineProjectiveBundle.map φ fM hM) (affineProjectiveBundle.map φ fN hN)
            (Spec.map (CommRingCat.ofHom φ))
            (affineProjectiveBundle.map_π φ fM hM).symm (affineProjectiveBundle.map_π φ fN hN).symm =
          g_pb ≫ f₁_mn := by
        apply pullback.hom_ext
        · have hf2 : f₂_mn ≫ pullback.fst (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂) =
              pullback.fst p₂ q₂ ≫
                Proj.awayι (grading R₂ M₂) (ι R₂ M₂ (fM m)) (SymmetricAlgebra.ι_mem_grading_one (fM m)) Nat.zero_lt_one :=
            hf_fst R₂ M₂ N₂ (fM m) (fN n)
          have hf1 : f₁_mn ≫ pullback.fst (affineProjectiveBundle.π R₁ M₁) (affineProjectiveBundle.π R₁ N₁) =
              pullback.fst p₁ q₁ ≫
                Proj.awayι (grading R₁ M₁) (ι R₁ M₁ m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one :=
            hf_fst R₁ M₁ N₁ m n
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc f₂_mn, hf2, Category.assoc,
            ← hαM_sch, Category.assoc g_pb, hf1, ← Category.assoc g_pb]
          dsimp only [g_pb, pullback.map]
          rw [pullback.lift_fst, Category.assoc]
        · have hf2 : f₂_mn ≫ pullback.snd (affineProjectiveBundle.π R₂ M₂) (affineProjectiveBundle.π R₂ N₂) =
              pullback.snd p₂ q₂ ≫
                Proj.awayι (grading R₂ N₂) (ι R₂ N₂ (fN n)) (SymmetricAlgebra.ι_mem_grading_one (fN n)) Nat.zero_lt_one :=
            hf_snd R₂ M₂ N₂ (fM m) (fN n)
          have hf1 : f₁_mn ≫ pullback.snd (affineProjectiveBundle.π R₁ M₁) (affineProjectiveBundle.π R₁ N₁) =
              pullback.snd p₁ q₁ ≫
                Proj.awayι (grading R₁ N₁) (ι R₁ N₁ n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one :=
            hf_snd R₁ M₁ N₁ m n
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc f₂_mn, hf2, Category.assoc,
            ← hαN_sch, Category.assoc g_pb, hf1, ← Category.assoc g_pb]
          dsimp only [g_pb, pullback.map]
          rw [pullback.lift_snd, Category.assoc]
      rw [← Category.assoc, hg_sq, Category.assoc, hglue1]
      change g_mn ≫ affineChartSegre R₁ M₁ N₁ m n =
        affineChartSegre R₂ M₂ N₂ (fM m) (fN n) ≫ affineProjectiveBundle.map φ fMN hMN
      dsimp only [affineChartSegre, affineProjectiveBundle.map]
      rw [Proj.fromOfGlobalSections_naturality, Proj.fromOfGlobalSections_map]
      have hring : g_mn.appTop.hom.comp (chartRingMap R₁ M₁ N₁ m n) =
          (chartRingMap R₂ M₂ N₂ (fM m) (fN n)).comp (hironakaGradedMap φ fMN).toRingHom := by
        apply SymmetricAlgebra.ringHom_ext_of_algebraMap
        · intro r
          simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom,
            SymmetricAlgebra.gradedMap_algebraMap]
          have halg1 : chartRingMap R₁ M₁ N₁ m n (algebraMap R₁ _ r) =
              (chartCoordinateMaps R₁ M₁ N₁ m n).1 (algebraMap R₁ _ r) := by
            simp only [chartRingMap, RingHom.comp_apply]
            have h1 : (gradedSegreMap R₁ M₁ N₁).toRingHom (algebraMap R₁ _ r) = algebraMap R₁ _ r :=
              (gradedSegreMap R₁ M₁ N₁).toAlgHom.commutes r
            rw [h1]
            have h2 : (diagonalAlgebra R₁ M₁ N₁).val.toRingHom (algebraMap R₁ _ r) =
                (algebraMap R₁ _ r) ⊗ₜ[R₁] (1 : SymmetricAlgebra R₁ N₁) := rfl
            rw [h2]
            change (chartCoordinateMaps R₁ M₁ N₁ m n).1 (algebraMap R₁ _ r) *
              (chartCoordinateMaps R₁ M₁ N₁ m n).2 1 = _
            rw [map_one, mul_one]
          have halg2 : chartRingMap R₂ M₂ N₂ (fM m) (fN n) (algebraMap R₂ _ (φ r)) =
              (chartCoordinateMaps R₂ M₂ N₂ (fM m) (fN n)).1 (algebraMap R₂ _ (φ r)) := by
            simp only [chartRingMap, RingHom.comp_apply]
            have h1 : (gradedSegreMap R₂ M₂ N₂).toRingHom (algebraMap R₂ _ (φ r)) =
                algebraMap R₂ _ (φ r) := (gradedSegreMap R₂ M₂ N₂).toAlgHom.commutes (φ r)
            rw [h1]
            have h2 : (diagonalAlgebra R₂ M₂ N₂).val.toRingHom (algebraMap R₂ _ (φ r)) =
                (algebraMap R₂ _ (φ r)) ⊗ₜ[R₂] (1 : SymmetricAlgebra R₂ N₂) := rfl
            rw [h2]
            change (chartCoordinateMaps R₂ M₂ N₂ (fM m) (fN n)).1 (algebraMap R₂ _ (φ r)) *
              (chartCoordinateMaps R₂ M₂ N₂ (fM m) (fN n)).2 1 = _
            rw [map_one, mul_one]
          rw [halg1, halg2]
          have hnat1 : g_pb ≫ pullback.fst p₁ q₁ =
              pullback.fst p₂ q₂ ≫ Spec.map (CommRingCat.ofHom αM) := pullback.lift_fst _ _ _
          have hstep := congrArg (fun k => k.appTop.hom
            ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ M₁ m) m rfl (algebraMap R₁ _ r)))) hnat1
          rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hstep
          have hspec := congrArg (fun k => k.hom (dehom (ι R₁ M₁ m) m rfl (algebraMap R₁ _ r)))
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom αM))
          change g_pb.appTop.hom ((pullback.fst p₁ q₁).appTop.hom
            ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ M₁ m) m rfl (algebraMap R₁ _ r)))) =
            (pullback.fst p₂ q₂).appTop.hom
              ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₂ M₂ (fM m)) (fM m) rfl (algebraMap R₂ _ (φ r))))
          refine hstep.trans ?_
          change (pullback.fst p₂ q₂).appTop.hom
            ((Spec.map (CommRingCat.ofHom αM)).appTop.hom
              ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ M₁ m) m rfl (algebraMap R₁ _ r)))) = _
          rw [show (Spec.map (CommRingCat.ofHom αM)).appTop.hom
              ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ M₁ m) m rfl (algebraMap R₁ _ r))) =
              (Scheme.ΓSpecIso _).inv.hom (αM (dehom (ι R₁ M₁ m) m rfl (algebraMap R₁ _ r))) from
            hspec.symm, hαM_dehom, SymmetricAlgebra.gradedMap_algebraMap]
        · intro z
          simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom,
            SymmetricAlgebra.gradedMap_ι]
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [map_add, hz₁, hz₂]
          | tmul a b =>
            rw [hfMN a b]
            have hcm1 : chartRingMap R₁ M₁ N₁ m n (ι R₁ (M₁ ⊗[R₁] N₁) (a ⊗ₜ[R₁] b)) =
                (chartCoordinateMaps R₁ M₁ N₁ m n).1 (ι R₁ M₁ a) *
                  (chartCoordinateMaps R₁ M₁ N₁ m n).2 (ι R₁ N₁ b) := by
              simp only [chartRingMap, RingHom.comp_apply]
              have hgen : (gradedSegreMap R₁ M₁ N₁).toAlgHom (ι R₁ (M₁ ⊗[R₁] N₁) (a ⊗ₜ[R₁] b)) =
                  tensorGenerators R₁ M₁ N₁ (a ⊗ₜ[R₁] b) := SymmetricAlgebra.lift_ι_apply _ _
              have him : (diagonalAlgebra R₁ M₁ N₁).val.toRingHom
                  ((gradedSegreMap R₁ M₁ N₁).toRingHom (ι R₁ (M₁ ⊗[R₁] N₁) (a ⊗ₜ[R₁] b))) =
                  (ι R₁ M₁ a) ⊗ₜ[R₁] (ι R₁ N₁ b) := by
                change (diagonalAlgebra R₁ M₁ N₁).val
                  ((gradedSegreMap R₁ M₁ N₁).toAlgHom (ι R₁ (M₁ ⊗[R₁] N₁) (a ⊗ₜ[R₁] b))) = _
                rw [hgen]; change TensorProduct.map (ι R₁ M₁) (ι R₁ N₁) (a ⊗ₜ[R₁] b) = _; simp
              rw [him]; rfl
            have hcm2 : chartRingMap R₂ M₂ N₂ (fM m) (fN n) (ι R₂ (M₂ ⊗[R₂] N₂) (fM a ⊗ₜ[R₂] fN b)) =
                (chartCoordinateMaps R₂ M₂ N₂ (fM m) (fN n)).1 (ι R₂ M₂ (fM a)) *
                  (chartCoordinateMaps R₂ M₂ N₂ (fM m) (fN n)).2 (ι R₂ N₂ (fN b)) := by
              simp only [chartRingMap, RingHom.comp_apply]
              have hgen : (gradedSegreMap R₂ M₂ N₂).toAlgHom (ι R₂ (M₂ ⊗[R₂] N₂) (fM a ⊗ₜ[R₂] fN b)) =
                  tensorGenerators R₂ M₂ N₂ (fM a ⊗ₜ[R₂] fN b) := SymmetricAlgebra.lift_ι_apply _ _
              have him : (diagonalAlgebra R₂ M₂ N₂).val.toRingHom
                  ((gradedSegreMap R₂ M₂ N₂).toRingHom (ι R₂ (M₂ ⊗[R₂] N₂) (fM a ⊗ₜ[R₂] fN b))) =
                  (ι R₂ M₂ (fM a)) ⊗ₜ[R₂] (ι R₂ N₂ (fN b)) := by
                change (diagonalAlgebra R₂ M₂ N₂).val
                  ((gradedSegreMap R₂ M₂ N₂).toAlgHom (ι R₂ (M₂ ⊗[R₂] N₂) (fM a ⊗ₜ[R₂] fN b))) = _
                rw [hgen]; change TensorProduct.map (ι R₂ M₂) (ι R₂ N₂) (fM a ⊗ₜ[R₂] fN b) = _; simp
              rw [him]; rfl
            rw [hcm1, hcm2, map_mul]
            congr 1
            · have hnat1 : g_pb ≫ pullback.fst p₁ q₁ =
                  pullback.fst p₂ q₂ ≫ Spec.map (CommRingCat.ofHom αM) := pullback.lift_fst _ _ _
              have hstep := congrArg (fun k => k.appTop.hom
                ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ M₁ m) m rfl (ι R₁ M₁ a)))) hnat1
              rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hstep
              have hspec := congrArg (fun k => k.hom (dehom (ι R₁ M₁ m) m rfl (ι R₁ M₁ a)))
                (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom αM))
              change g_pb.appTop.hom ((pullback.fst p₁ q₁).appTop.hom
                ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ M₁ m) m rfl (ι R₁ M₁ a)))) =
                (pullback.fst p₂ q₂).appTop.hom
                  ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₂ M₂ (fM m)) (fM m) rfl (ι R₂ M₂ (fM a))))
              refine hstep.trans ?_
              change (pullback.fst p₂ q₂).appTop.hom
                ((Spec.map (CommRingCat.ofHom αM)).appTop.hom
                  ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ M₁ m) m rfl (ι R₁ M₁ a)))) = _
              rw [show (Spec.map (CommRingCat.ofHom αM)).appTop.hom
                  ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ M₁ m) m rfl (ι R₁ M₁ a))) =
                  (Scheme.ΓSpecIso _).inv.hom (αM (dehom (ι R₁ M₁ m) m rfl (ι R₁ M₁ a))) from
                hspec.symm, hαM_dehom, SymmetricAlgebra.gradedMap_ι]
            · have hnat2 : g_pb ≫ pullback.snd p₁ q₁ =
                  pullback.snd p₂ q₂ ≫ Spec.map (CommRingCat.ofHom αN) := pullback.lift_snd _ _ _
              have hstep := congrArg (fun k => k.appTop.hom
                ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ N₁ n) n rfl (ι R₁ N₁ b)))) hnat2
              rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hstep
              have hspec := congrArg (fun k => k.hom (dehom (ι R₁ N₁ n) n rfl (ι R₁ N₁ b)))
                (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom αN))
              change g_pb.appTop.hom ((pullback.snd p₁ q₁).appTop.hom
                ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ N₁ n) n rfl (ι R₁ N₁ b)))) =
                (pullback.snd p₂ q₂).appTop.hom
                  ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₂ N₂ (fN n)) (fN n) rfl (ι R₂ N₂ (fN b))))
              refine hstep.trans ?_
              change (pullback.snd p₂ q₂).appTop.hom
                ((Spec.map (CommRingCat.ofHom αN)).appTop.hom
                  ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ N₁ n) n rfl (ι R₁ N₁ b)))) = _
              rw [show (Spec.map (CommRingCat.ofHom αN)).appTop.hom
                  ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R₁ N₁ n) n rfl (ι R₁ N₁ b))) =
                  (Scheme.ΓSpecIso _).inv.hom (αN (dehom (ι R₁ N₁ n) n rfl (ι R₁ N₁ b))) from
                hspec.symm, hαN_dehom, SymmetricAlgebra.gradedMap_ι]
      exact Proj.fromOfGlobalSections.congr_simp (grading R₁ (M₁ ⊗[R₁] N₁)) _ _ hring _
    -- Restriction functoriality for `W ≤ U'` in `S.affineOpens`.
    have htrans : ∀ (W U' : S.affineOpens) (hWU : W ≤ U'),
        let h : W ⟶ U' := homOfLE hWU
        let τ : relativeProductChart S F G W ⟶ relativeProductChart S F G U' :=
          pullback.map _ _ _ _ ((projectiveBundleFunctor F).map h) ((projectiveBundleFunctor G).map h)
            (S.homOfLE hWU) ((projectiveBundleNatTrans F).naturality h).symm
            ((projectiveBundleNatTrans G).naturality h).symm
        τ ≫ relativeProductChartInclusion S F G U' = relativeProductChartInclusion S F G W ∧
          τ ≫ relativeChartSegre S F G U' = relativeChartSegre S F G W := by
      intro W U' hWU
      dsimp only
      let h : W ⟶ U' := homOfLE hWU
      let τ : relativeProductChart S F G W ⟶ relativeProductChart S F G U' :=
        pullback.map _ _ _ _ ((projectiveBundleFunctor F).map h) ((projectiveBundleFunctor G).map h)
          (S.homOfLE hWU) ((projectiveBundleNatTrans F).naturality h).symm
          ((projectiveBundleNatTrans G).naturality h).symm
      constructor
      · apply pullback.hom_ext
        · have h1U : relativeProductChartInclusion S F G U' ≫
              pullback.fst F.projectiveBundleπ G.projectiveBundleπ =
              pullback.fst ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') ≫
                (projectiveBundleGluingData F).cover.f U' := pullback.lift_fst _ _ _
          have h1W : relativeProductChartInclusion S F G W ≫
              pullback.fst F.projectiveBundleπ G.projectiveBundleπ =
              pullback.fst ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) ≫
                (projectiveBundleGluingData F).cover.f W := pullback.lift_fst _ _ _
          have h2 : τ ≫ pullback.fst ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') =
              pullback.fst ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) ≫
                (projectiveBundleFunctor F).map h := pullback.lift_fst _ _ _
          exact (Category.assoc _ _ _).trans
            ((congrArg (τ ≫ ·) h1U).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) h2).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) (colimit.w (projectiveBundleGluingData F).functor h)).trans
                      h1W.symm)))))
        · have h1U : relativeProductChartInclusion S F G U' ≫
              pullback.snd F.projectiveBundleπ G.projectiveBundleπ =
              pullback.snd ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') ≫
                (projectiveBundleGluingData G).cover.f U' := pullback.lift_snd _ _ _
          have h1W : relativeProductChartInclusion S F G W ≫
              pullback.snd F.projectiveBundleπ G.projectiveBundleπ =
              pullback.snd ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) ≫
                (projectiveBundleGluingData G).cover.f W := pullback.lift_snd _ _ _
          have h2 : τ ≫ pullback.snd ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') =
              pullback.snd ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) ≫
                (projectiveBundleFunctor G).map h := pullback.lift_snd _ _ _
          exact (Category.assoc _ _ _).trans
            ((congrArg (τ ≫ ·) h1U).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) h2).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) (colimit.w (projectiveBundleGluingData G).functor h)).trans
                      h1W.symm)))))
      · let φ : Γ(S, U') →+* Γ(S, W) := (S.presheaf.map (homOfLE (X := S.Opens) hWU).op).hom
        let tU := LinearEquiv.ofBijective (sectionsTensorMap S F G U')
          (sections_tensor_bijective S F G U')
        let tW := LinearEquiv.ofBijective (sectionsTensorMap S F G W)
          (sections_tensor_bijective S F G W)
        have hsec_nat : ∀ (m : Γ(F, U')) (n : Γ(G, U')),
            sectionsTensorMap S F G W (F.restrictionMap hWU m ⊗ₜ[Γ(S, W)] G.restrictionMap hWU n) =
              (F ⊗ G).restrictionMap hWU (sectionsTensorMap S F G U' (m ⊗ₜ[Γ(S, U')] n)) :=
          fun m n => sectionsTensorMap_restriction S F G hWU m n
        let fMN : (Γ(F, U') ⊗[Γ(S, U')] Γ(G, U')) →ₛₗ[φ] (Γ(F, W) ⊗[Γ(S, W)] Γ(G, W)) :=
          { toFun := fun z => tW.symm ((F ⊗ G).restrictionMap hWU (tU z))
            map_add' := fun x y => by simp [map_add]
            map_smul' := fun r x => by
              have h1 : tU (r • x) = r • tU x := tU.map_smul r x
              rw [h1]
              change tW.symm (((F ⊗ G).restrictionMap hWU) (r • tU x)) =
                φ r • tW.symm (((F ⊗ G).restrictionMap hWU) (tU x))
              rw [LinearMap.map_smulₛₗ, map_smul] }
        have hfMN : ∀ m n, fMN (m ⊗ₜ[Γ(S, U')] n) =
            F.restrictionMap hWU m ⊗ₜ[Γ(S, W)] G.restrictionMap hWU n := by
          intro m n
          apply tW.injective
          change tW (tW.symm ((F ⊗ G).restrictionMap hWU (tU (m ⊗ₜ[Γ(S, U')] n)))) =
            sectionsTensorMap S F G W (F.restrictionMap hWU m ⊗ₜ[Γ(S, W)] G.restrictionMap hWU n)
          rw [tW.apply_symm_apply]
          exact (hsec_nat m n).symm
        have hMN_span : Submodule.span Γ(S, W) (Set.range fMN) = ⊤ := by
          have hfg := Scheme.Modules.span_range_restrictionMap_eq_top (F ⊗ G)
            (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U') hWU
          rw [eq_top_iff]
          intro z _
          have hz : tW z ∈ Submodule.span Γ(S, W) (Set.range ((F ⊗ G).restrictionMap hWU)) :=
            hfg ▸ Submodule.mem_top
          have him : Submodule.map tW.symm.toLinearMap
              (Submodule.span Γ(S, W) (Set.range ((F ⊗ G).restrictionMap hWU))) ≤
              Submodule.span Γ(S, W) (Set.range fMN) := by
            rw [Submodule.map_span, Submodule.span_le]
            rintro _ ⟨y, ⟨w, rfl⟩, rfl⟩
            exact Submodule.subset_span ⟨tU.symm w, by
              change tW.symm ((F ⊗ G).restrictionMap hWU (tU (tU.symm w))) = _
              rw [tU.apply_symm_apply]
              rfl⟩
          have hmem : tW.symm (tW z) ∈ Submodule.span Γ(S, W) (Set.range fMN) :=
            him ⟨tW z, hz, rfl⟩
          simpa only [LinearEquiv.symm_apply_apply] using hmem
        have hF_span := Scheme.Modules.span_range_restrictionMap_eq_top F
          (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U') hWU
        have hG_span := Scheme.Modules.span_range_restrictionMap_eq_top G
          (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U') hWU
        let pU := affineProjectiveBundle.π Γ(S, U') Γ(F, U')
        let qU := affineProjectiveBundle.π Γ(S, U') Γ(G, U')
        let eU := (IsPullback.of_isLimit
          (pullbackIsPullbackOfCompMono pU qU (affineOpens_isAffineOpen U').isoSpec.inv)).isoPullback
        let pW := affineProjectiveBundle.π Γ(S, W) Γ(F, W)
        let qW := affineProjectiveBundle.π Γ(S, W) Γ(G, W)
        let eW := (IsPullback.of_isLimit
          (pullbackIsPullbackOfCompMono pW qW (affineOpens_isAffineOpen W).isoSpec.inv)).isoPullback
        let τ_pb : pullback ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) ⟶
            pullback ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') := τ
        have hτe : (τ_pb ≫ eU.inv : _ ⟶ pullback pU qU) =
            eW.inv ≫ pullback.map pW qW pU qU
              (affineProjectiveBundle.map φ (F.restrictionMap hWU) hF_span)
              (affineProjectiveBundle.map φ (G.restrictionMap hWU) hG_span)
              (Spec.map (CommRingCat.ofHom φ))
              (affineProjectiveBundle.map_π φ (F.restrictionMap hWU) hF_span).symm
              (affineProjectiveBundle.map_π φ (G.restrictionMap hWU) hG_span).symm := by
          apply pullback.hom_ext
          · have h1 : eU.inv ≫ pullback.fst pU qU =
                pullback.fst ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') :=
              IsPullback.isoPullback_inv_fst _
            have h2 : eW.inv ≫ pullback.fst pW qW =
                pullback.fst ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) :=
              IsPullback.isoPullback_inv_fst _
            have h3 : pullback.map pW qW pU qU
                (affineProjectiveBundle.map φ (F.restrictionMap hWU) hF_span)
                (affineProjectiveBundle.map φ (G.restrictionMap hWU) hG_span)
                (Spec.map (CommRingCat.ofHom φ))
                (affineProjectiveBundle.map_π φ (F.restrictionMap hWU) hF_span).symm
                (affineProjectiveBundle.map_π φ (G.restrictionMap hWU) hG_span).symm ≫
                pullback.fst pU qU =
                pullback.fst pW qW ≫ affineProjectiveBundle.map φ (F.restrictionMap hWU) hF_span :=
              pullback.lift_fst _ _ _
            have h4 : τ_pb ≫ pullback.fst ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') =
                pullback.fst ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) ≫
                  (projectiveBundleFunctor F).map h := pullback.lift_fst _ _ _
            exact (Category.assoc _ _ _).trans
              ((congrArg (τ_pb ≫ ·) h1).trans
                (h4.trans
                  ((congrArg (· ≫ _) h2.symm).trans
                    ((Category.assoc _ _ _).trans
                      ((congrArg (eW.inv ≫ ·) h3.symm).trans
                        (Category.assoc _ _ _).symm)))))
          · have h1 : eU.inv ≫ pullback.snd pU qU =
                pullback.snd ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') :=
              IsPullback.isoPullback_inv_snd _
            have h2 : eW.inv ≫ pullback.snd pW qW =
                pullback.snd ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) :=
              IsPullback.isoPullback_inv_snd _
            have h3 : pullback.map pW qW pU qU
                (affineProjectiveBundle.map φ (F.restrictionMap hWU) hF_span)
                (affineProjectiveBundle.map φ (G.restrictionMap hWU) hG_span)
                (Spec.map (CommRingCat.ofHom φ))
                (affineProjectiveBundle.map_π φ (F.restrictionMap hWU) hF_span).symm
                (affineProjectiveBundle.map_π φ (G.restrictionMap hWU) hG_span).symm ≫
                pullback.snd pU qU =
                pullback.snd pW qW ≫ affineProjectiveBundle.map φ (G.restrictionMap hWU) hG_span :=
              pullback.lift_snd _ _ _
            have h4 : τ_pb ≫ pullback.snd ((projectiveBundleNatTrans F).app U') ((projectiveBundleNatTrans G).app U') =
                pullback.snd ((projectiveBundleNatTrans F).app W) ((projectiveBundleNatTrans G).app W) ≫
                  (projectiveBundleFunctor G).map h := pullback.lift_snd _ _ _
            exact (Category.assoc _ _ _).trans
              ((congrArg (τ_pb ≫ ·) h1).trans
                (h4.trans
                  ((congrArg (· ≫ _) h2.symm).trans
                    ((Category.assoc _ _ _).trans
                      ((congrArg (eW.inv ≫ ·) h3.symm).trans
                        (Category.assoc _ _ _).symm)))))
        have hcomp_span : Submodule.span Γ(S, W) (Set.range (fMN.comp tU.symm.toLinearMap)) = ⊤ := by
          have hfg := Scheme.Modules.span_range_restrictionMap_eq_top (F ⊗ G)
            (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U') hWU
          rw [eq_top_iff]
          intro z _
          have hz : tW z ∈ Submodule.span Γ(S, W) (Set.range ((F ⊗ G).restrictionMap hWU)) :=
            hfg ▸ Submodule.mem_top
          have him : Submodule.map tW.symm.toLinearMap
              (Submodule.span Γ(S, W) (Set.range ((F ⊗ G).restrictionMap hWU))) ≤
              Submodule.span Γ(S, W) (Set.range (fMN.comp tU.symm.toLinearMap)) := by
            rw [Submodule.map_span, Submodule.span_le]
            rintro _ ⟨y, ⟨w, rfl⟩, rfl⟩
            exact Submodule.subset_span ⟨w, by
              change tW.symm ((F ⊗ G).restrictionMap hWU (tU (tU.symm w))) = _
              rw [tU.apply_symm_apply]
              rfl⟩
          simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using
            him ⟨tW z, hz, rfl⟩
        have htU_span : Submodule.span Γ(S, U') (Set.range tU.symm.toLinearMap) = ⊤ := by
          have hr : Set.range tU.symm.toLinearMap = Set.univ :=
            Set.range_eq_univ.mpr tU.symm.surjective
          rw [hr]; exact Submodule.span_univ
        have htW_span : Submodule.span Γ(S, W) (Set.range tW.symm.toLinearMap) = ⊤ := by
          have hr : Set.range tW.symm.toLinearMap = Set.univ :=
            Set.range_eq_univ.mpr tW.symm.surjective
          rw [hr]; exact Submodule.span_univ
        have hmap_comm :
            affineProjectiveBundle.map φ fMN hMN_span ≫
              affineProjectiveBundle.map (RingHom.id Γ(S, U')) tU.symm.toLinearMap htU_span =
            affineProjectiveBundle.map (RingHom.id Γ(S, W)) tW.symm.toLinearMap htW_span ≫
              (projectiveBundleFunctor (F ⊗ G)).map h := by
          have hL := affineProjectiveBundle.map_eq_comp (φ := RingHom.id Γ(S, U')) (ψ := φ) (χ := φ)
            rfl tU.symm.toLinearMap fMN
            (fMN.comp tU.symm.toLinearMap) (fun _ => rfl) htU_span hMN_span hcomp_span
          have hR := affineProjectiveBundle.map_eq_comp (φ := φ) (ψ := RingHom.id Γ(S, W)) (χ := φ)
            rfl ((F ⊗ G).restrictionMap hWU) tW.symm.toLinearMap
            (fMN.comp tU.symm.toLinearMap) (fun w => by
              change tW.symm ((F ⊗ G).restrictionMap hWU (tU (tU.symm w))) = _
              rw [tU.apply_symm_apply]
              rfl)
            (Scheme.Modules.span_range_restrictionMap_eq_top (F ⊗ G)
              (affineOpens_isAffineOpen W) (affineOpens_isAffineOpen U') hWU) htW_span hcomp_span
          exact hL.symm.trans hR
        have hw : (projectiveBundleFunctor (F ⊗ G)).map h ≫
            (projectiveBundleGluingData (F ⊗ G)).cover.f U' =
            (projectiveBundleGluingData (F ⊗ G)).cover.f W :=
          colimit.w (projectiveBundleGluingData (F ⊗ G)).functor h
        let gW : pullback pW qW ⟶ pullback pU qU :=
          pullback.map pW qW pU qU
            (affineProjectiveBundle.map φ (F.restrictionMap hWU) hF_span)
            (affineProjectiveBundle.map φ (G.restrictionMap hWU) hG_span)
            (Spec.map (CommRingCat.ofHom φ))
            (affineProjectiveBundle.map_π φ (F.restrictionMap hWU) hF_span).symm
            (affineProjectiveBundle.map_π φ (G.restrictionMap hWU) hG_span).symm
        have hnat_aff : gW ≫ affineSegreMorphism Γ(S, U') Γ(F, U') Γ(G, U') =
            affineSegreMorphism Γ(S, W) Γ(F, W) Γ(G, W) ≫
              affineProjectiveBundle.map φ fMN hMN_span :=
          haff_nat φ (F.restrictionMap hWU) hF_span
            (G.restrictionMap hWU) hG_span fMN hfMN hMN_span
        let segU := affineSegreMorphism Γ(S, U') Γ(F, U') Γ(G, U')
        let segW := affineSegreMorphism Γ(S, W) Γ(F, W) Γ(G, W)
        let mU := affineProjectiveBundle.map (RingHom.id Γ(S, U')) tU.symm.toLinearMap htU_span
        let mW := affineProjectiveBundle.map (RingHom.id Γ(S, W)) tW.symm.toLinearMap htW_span
        let mMN := affineProjectiveBundle.map φ fMN hMN_span
        let iU : affineProjectiveBundle Γ(S, U') Γ(F ⊗ G, U') ⟶ (F ⊗ G).projectiveBundle :=
          (projectiveBundleGluingData (F ⊗ G)).cover.f U'
        let iW : affineProjectiveBundle Γ(S, W) Γ(F ⊗ G, W) ⟶ (F ⊗ G).projectiveBundle :=
          (projectiveBundleGluingData (F ⊗ G)).cover.f W
        change τ_pb ≫ (eU.inv ≫ segU ≫ mU ≫ iU) = eW.inv ≫ segW ≫ mW ≫ iW
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hτe).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (eW.inv ≫ ·) (Category.assoc _ _ _).symm).trans
                ((congrArg (fun k => eW.inv ≫ (k ≫ (mU ≫ iU))) hnat_aff).trans
                  ((congrArg (eW.inv ≫ ·) (Category.assoc _ _ _)).trans
                    ((congrArg (fun k => eW.inv ≫ (segW ≫ k)) (Category.assoc _ _ _).symm).trans
                      ((congrArg (fun k => eW.inv ≫ (segW ≫ (k ≫ iU))) hmap_comm).trans
                        ((congrArg (fun k => eW.inv ≫ (segW ≫ k)) (Category.assoc _ _ _)).trans
                          (congrArg (fun k => eW.inv ≫ (segW ≫ (mW ≫ k))) hw)))))))))
    -- Cover `pullback (f U) (f V)` by `relativeProductChart S F G W` for `W ≤ U` and `W ≤ V`.
    let I := { W : S.affineOpens // W ≤ U ∧ W ≤ V }
    let τU (w : I) : relativeProductChart S F G w.1 ⟶ (relativeProductCover S F G).X U :=
      pullback.map _ _ _ _
        ((projectiveBundleFunctor F).map (homOfLE w.2.1))
        ((projectiveBundleFunctor G).map (homOfLE w.2.1))
        (S.homOfLE w.2.1)
        ((projectiveBundleNatTrans F).naturality (homOfLE w.2.1)).symm
        ((projectiveBundleNatTrans G).naturality (homOfLE w.2.1)).symm
    let τV (w : I) : relativeProductChart S F G w.1 ⟶ (relativeProductCover S F G).X V :=
      pullback.map _ _ _ _
        ((projectiveBundleFunctor F).map (homOfLE w.2.2))
        ((projectiveBundleFunctor G).map (homOfLE w.2.2))
        (S.homOfLE w.2.2)
        ((projectiveBundleNatTrans F).naturality (homOfLE w.2.2)).symm
        ((projectiveBundleNatTrans G).naturality (homOfLE w.2.2)).symm
    let ιW (w : I) : relativeProductChart S F G w.1 ⟶
        pullback ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) :=
      pullback.lift (τU w) (τV w) (by
        change τU w ≫ relativeProductChartInclusion S F G U =
          τV w ≫ relativeProductChartInclusion S F G V
        exact (htrans w.1 U w.2.1).1.trans (htrans w.1 V w.2.2).1.symm)
    have hιW_comp : ∀ w : I,
        ιW w ≫ pullback.fst ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫
          (relativeProductCover S F G).f U = relativeProductChartInclusion S F G w.1 := by
      intro w
      rw [← Category.assoc]
      dsimp only [ιW]
      rw [pullback.lift_fst]
      exact (htrans w.1 U w.2.1).1
    have hcov : ∀ z : (pullback ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) : Scheme.{u}),
        ∃ w : I, ∃ y, ιW w y = z := by
      intro z
      let pUV := pullback.fst ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V)
      let qUV := pullback.snd ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V)
      let x := ((pUV ≫ (relativeProductCover S F G).f U) z)
      let s := (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ) x
      have hsU : s ∈ (U : S.Opens) := by
        have h1 : (relativeProductCover S F G).f U ≫
            pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ =
            pullback.fst ((projectiveBundleNatTrans F).app U) ((projectiveBundleNatTrans G).app U) ≫
              (projectiveBundleNatTrans F).app U ≫ S.directedAffineCover.f U := by
          have hfst : relativeProductChartInclusion S F G U ≫
              pullback.fst F.projectiveBundleπ G.projectiveBundleπ =
              pullback.fst ((projectiveBundleNatTrans F).app U) ((projectiveBundleNatTrans G).app U) ≫
                (projectiveBundleGluingData F).cover.f U := pullback.lift_fst _ _ _
          change relativeProductChartInclusion S F G U ≫ _ = _
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hfst).trans
              ((Category.assoc _ _ _).trans
                (congrArg (_ ≫ ·) ((projectiveBundleGluingData F).ι_toBase U))))
        have h2 := congrArg (fun k => k (pUV z)) h1
        change (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ)
          ((relativeProductCover S F G).f U (pUV z)) = _ at h2
        rw [show s = (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ)
          ((relativeProductCover S F G).f U (pUV z)) from rfl, h2]
        exact (pullback.fst ((projectiveBundleNatTrans F).app U) ((projectiveBundleNatTrans G).app U) ≫
          (projectiveBundleNatTrans F).app U) (pUV z) |>.2
      have hsV : s ∈ (V : S.Opens) := by
        have h1 : (relativeProductCover S F G).f V ≫
            pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ =
            pullback.fst ((projectiveBundleNatTrans F).app V) ((projectiveBundleNatTrans G).app V) ≫
              (projectiveBundleNatTrans F).app V ≫ S.directedAffineCover.f V := by
          have hfst : relativeProductChartInclusion S F G V ≫
              pullback.fst F.projectiveBundleπ G.projectiveBundleπ =
              pullback.fst ((projectiveBundleNatTrans F).app V) ((projectiveBundleNatTrans G).app V) ≫
                (projectiveBundleGluingData F).cover.f V := pullback.lift_fst _ _ _
          change relativeProductChartInclusion S F G V ≫ _ = _
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hfst).trans
              ((Category.assoc _ _ _).trans
                (congrArg (_ ≫ ·) ((projectiveBundleGluingData F).ι_toBase V))))
        have h2 := congrArg (fun k => k (qUV z)) h1
        change (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ)
          ((relativeProductCover S F G).f V (qUV z)) = _ at h2
        have hcond : (relativeProductCover S F G).f U (pUV z) =
            (relativeProductCover S F G).f V (qUV z) :=
          congrArg (fun k => k z)
            (pullback.condition (f := (relativeProductCover S F G).f U)
              (g := (relativeProductCover S F G).f V))
        rw [show s = (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ)
          ((relativeProductCover S F G).f V (qUV z)) from by simp [s, x, ← hcond], h2]
        exact (pullback.fst ((projectiveBundleNatTrans F).app V) ((projectiveBundleNatTrans G).app V) ≫
          (projectiveBundleNatTrans F).app V) (qUV z) |>.2
      obtain ⟨_, ⟨W, hW_aff, rfl⟩, hsW, hW_le⟩ :=
        (Scheme.isBasis_affineOpens S).exists_subset_of_mem_open
          (show s ∈ ((U : S.Opens) ⊓ (V : S.Opens) : Set S) from ⟨hsU, hsV⟩)
          ((U : S.Opens) ⊓ (V : S.Opens)).isOpen
      let W' : S.affineOpens := ⟨W, hW_aff⟩
      have hWU : W' ≤ U := fun t ht => (hW_le ht).1
      have hWV : W' ≤ V := fun t ht => (hW_le ht).2
      let w : I := ⟨W', hWU, hWV⟩
      have hx_range : x ∈ Set.range (relativeProductChartInclusion S F G W') := by
        let fW' : (Scheme.Cover.functorOfLocallyDirected S.directedAffineCover).obj W' ⟶ S :=
          S.directedAffineCover.f W'
        have : Mono fW' := by change Mono W'.1.ι; infer_instance
        have hr := Scheme.Pullback.range_map
          ((projectiveBundleNatTrans F).app W') ((projectiveBundleNatTrans G).app W')
          F.projectiveBundleπ G.projectiveBundleπ
          ((projectiveBundleGluingData F).cover.f W') ((projectiveBundleGluingData G).cover.f W')
          fW'
          ((projectiveBundleGluingData F).ι_toBase W').symm
          ((projectiveBundleGluingData G).ι_toBase W').symm
        refine (Set.ext_iff.mp hr x).mpr ⟨?_, ?_⟩
        · change pullback.fst F.projectiveBundleπ G.projectiveBundleπ x ∈
            Set.range (colimit.ι (projectiveBundleGluingData F).functor W')
          rw [← (projectiveBundleGluingData F).preimage_toBase_eq_range_ι W']
          exact ⟨⟨s, hsW⟩, rfl⟩
        · change pullback.snd F.projectiveBundleπ G.projectiveBundleπ x ∈
            Set.range (colimit.ι (projectiveBundleGluingData G).functor W')
          rw [← (projectiveBundleGluingData G).preimage_toBase_eq_range_ι W']
          refine ⟨⟨s, hsW⟩, ?_⟩
          change s = (pullback.snd F.projectiveBundleπ G.projectiveBundleπ ≫ G.projectiveBundleπ) x
          exact congrArg (fun k => k x)
            (pullback.condition (f := F.projectiveBundleπ) (g := G.projectiveBundleπ))
      obtain ⟨y, hy⟩ := hx_range
      refine ⟨w, y, ?_⟩
      have : IsOpenImmersion ((relativeProductCover S F G).f U) := (relativeProductCover S F G).map_prop U
      have : IsOpenImmersion ((relativeProductCover S F G).f V) := (relativeProductCover S F G).map_prop V
      have hinj : Function.Injective ((pUV ≫ (relativeProductCover S F G).f U).base) :=
        (pUV ≫ (relativeProductCover S F G).f U).isOpenEmbedding.injective
      apply hinj
      have hcomp := congrArg (fun k => k y) (hιW_comp w)
      exact hcomp.trans hy
    let 𝒲 : (pullback ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V)).OpenCover :=
      Scheme.Cover.mkOfCovers I (fun w => relativeProductChart S F G w.1) ιW hcov (fun w => by
        have : IsOpenImmersion ((relativeProductCover S F G).f U) := (relativeProductCover S F G).map_prop U
        have : IsOpenImmersion ((relativeProductCover S F G).f V) := (relativeProductCover S F G).map_prop V
        have : IsOpenImmersion (pullback.fst ((relativeProductCover S F G).f U)
            ((relativeProductCover S F G).f V) ≫ (relativeProductCover S F G).f U) := inferInstance
        have : IsOpenImmersion (ιW w ≫
            (pullback.fst ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫
              (relativeProductCover S F G).f U)) := by
          rw [hιW_comp w]
          exact (relativeProductCover S F G).map_prop w.1
        exact IsOpenImmersion.of_comp (ιW w)
          (pullback.fst ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫
            (relativeProductCover S F G).f U))
    refine 𝒲.hom_ext _ _ fun w₀ => ?_
    let w : I := w₀
    let rU : (relativeProductCover S F G).X U ⟶ (F ⊗ G).projectiveBundle := relativeChartSegre S F G U
    let rV : (relativeProductCover S F G).X V ⟶ (F ⊗ G).projectiveBundle := relativeChartSegre S F G V
    change ιW w ≫
        (pullback.fst ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫ rU) =
      ιW w ≫
        (pullback.snd ((relativeProductCover S F G).f U) ((relativeProductCover S F G).f V) ≫ rV)
    rw [← Category.assoc, ← Category.assoc]
    dsimp only [ιW]
    rw [pullback.lift_fst, pullback.lift_snd]
    exact (htrans w.1 U w.2.1).2.trans (htrans w.1 V w.2.2).2.symm
  exact hmain U V

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The relative Segre morphism, glued from the affine Segre maps of the section modules. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_segre_morphism"]
noncomputable def relativeSegreMorphism :
    pullback F.projectiveBundleπ G.projectiveBundleπ ⟶ (F ⊗ G).projectiveBundle :=
  (relativeProductCover S F G).glueMorphisms
    (relativeChartSegre S F G) (relative_chart_compatibility S F G)

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The relative Segre morphism is a morphism over the base S. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_segre_over"]
theorem relative_segre_over :
    relativeSegreMorphism S F G ≫ (F ⊗ G).projectiveBundleπ =
      pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ := by
  refine (relativeProductCover S F G).hom_ext _ _ fun U₀ => ?_
  let U : S.affineOpens := U₀
  change (relativeProductCover S F G).f U ≫ relativeSegreMorphism S F G ≫ (F ⊗ G).projectiveBundleπ =
    (relativeProductCover S F G).f U ≫ pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ
  have hglue : (relativeProductCover S F G).f U ≫ relativeSegreMorphism S F G =
      relativeChartSegre S F G U :=
    (relativeProductCover S F G).ι_glueMorphisms _ _ U
  rw [← Category.assoc, hglue]
  have haff : ∀ (R' M' N' : Type u) [CommRing R'] [AddCommGroup M'] [Module R' M']
      [AddCommGroup N'] [Module R' N'],
      affineSegreMorphism R' M' N' ≫ affineProjectiveBundle.π R' (M' ⊗[R'] N') =
        pullback.fst (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') ≫
          affineProjectiveBundle.π R' M' := by
    intro R' M' N' _ _ _ _ _
    refine (affineProductCover R' M' N').hom_ext _ _ fun z => ?_
    let m : M' := z.1
    let n : N' := z.2
    let p := Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
      affineProjectiveBundle.π R' M'
    let q := Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
      affineProjectiveBundle.π R' N'
    let f_mn : pullback p q ⟶ pullback (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') :=
      (affineProductCover R' M' N').f ⟨m, n⟩
    change f_mn ≫ affineSegreMorphism R' M' N' ≫ affineProjectiveBundle.π R' (M' ⊗[R'] N') =
      f_mn ≫ pullback.fst (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') ≫
        affineProjectiveBundle.π R' M'
    have hglueA : f_mn ≫ affineSegreMorphism R' M' N' =
        affineChartSegre R' M' N' m n :=
      (affineProductCover R' M' N').ι_glueMorphisms _ _ ⟨m, n⟩
    have hf_fst : f_mn ≫
          pullback.fst (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') =
        pullback.fst p q ≫
          Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one := by
      dsimp only [f_mn, affineProductCover]
      change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
        pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.fst _ _ = _
      simp
      rfl
    rw [← Category.assoc, hglueA, ← Category.assoc, hf_fst, Category.assoc]
    change Proj.fromOfGlobalSections (grading R' (M' ⊗[R'] N')) (chartRingMap R' M' N' m n) _ ≫
        (Proj.toSpecZero (grading R' (M' ⊗[R'] N')) ≫
          Spec.map (gradingZeroEquiv R' (M' ⊗[R'] N')).toCommRingCatIso.hom) =
      pullback.fst p q ≫
        Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R' M'
    rw [Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp]
    have hring :
        (gradingZeroEquiv R' (M' ⊗[R'] N')).toCommRingCatIso.hom ≫
          CommRingCat.ofHom ((chartRingMap R' M' N' m n).comp
            (algebraMap (grading R' (M' ⊗[R'] N') 0) (SymmetricAlgebra R' (M' ⊗[R'] N')))) =
        CommRingCat.ofHom (toAway (ι R' M' m)) ≫
          (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' M') (ι R' M' m)))).inv ≫
          (pullback.fst p q).appTop := by
      apply CommRingCat.hom_ext
      ext r
      change chartRingMap R' M' N' m n (algebraMap R' (SymmetricAlgebra R' (M' ⊗[R'] N')) r) =
        (pullback.fst p q).appTop.hom
          ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' M') (ι R' M' m)))).inv.hom
            (toAway (ι R' M' m) r))
      have halg : chartRingMap R' M' N' m n (algebraMap R' (SymmetricAlgebra R' (M' ⊗[R'] N')) r) =
          (chartCoordinateMaps R' M' N' m n).1 (algebraMap R' (SymmetricAlgebra R' M') r) := by
        simp only [chartRingMap, RingHom.comp_apply]
        have h1 : (gradedSegreMap R' M' N').toRingHom (algebraMap R' _ r) = algebraMap R' _ r :=
          (gradedSegreMap R' M' N').toAlgHom.commutes r
        rw [h1]
        have h2 : (diagonalAlgebra R' M' N').val.toRingHom (algebraMap R' _ r) =
            (algebraMap R' (SymmetricAlgebra R' M') r) ⊗ₜ[R'] (1 : SymmetricAlgebra R' N') := rfl
        rw [h2]
        change (chartCoordinateMaps R' M' N' m n).1 (algebraMap R' _ r) *
          (chartCoordinateMaps R' M' N' m n).2 1 = _
        rw [map_one, mul_one]
      rw [halg]
      change (pullback.fst p q).appTop.hom
        ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R' M' m) m rfl (algebraMap R' _ r))) = _
      rw [SymmetricAlgebra.dehom_algebraMap]
    let f1 : CommRingCat.of R' ⟶
        CommRingCat.of (HomogeneousLocalization.Away (grading R' M') (ι R' M' m)) :=
      CommRingCat.ofHom (toAway (ι R' M' m))
    let f2 := (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' M') (ι R' M' m)))).inv
    let f3 := (pullback.fst p q).appTop
    have hs1 : Spec.map (f1 ≫ f2 ≫ f3) = (Spec.map f3 ≫ Spec.map f2) ≫ Spec.map f1 := by
      rw [Spec.map_comp, Spec.map_comp]
    have hstep : (pullback p q).toSpecΓ ≫ Spec.map
        ((gradingZeroEquiv R' (M' ⊗[R'] N')).toCommRingCatIso.hom ≫
          CommRingCat.ofHom ((chartRingMap R' M' N' m n).comp
            (algebraMap (grading R' (M' ⊗[R'] N') 0) (SymmetricAlgebra R' (M' ⊗[R'] N'))))) =
        (pullback p q).toSpecΓ ≫ (Spec.map f3 ≫ Spec.map f2) ≫ Spec.map f1 :=
      (congrArg ((pullback p q).toSpecΓ ≫ Spec.map ·) hring).trans
        (congrArg ((pullback p q).toSpecΓ ≫ ·) hs1)
    refine hstep.trans ?_
    rw [← Category.assoc, ← Category.assoc, ← Scheme.toSpecΓ_naturality (pullback.fst p q),
      Category.assoc, ← Scheme.isoSpec_Spec_inv, Category.assoc, Scheme.toSpecΓ_isoSpec_inv_assoc,
      ← affineProjectiveBundle.awayι_π (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m)]
  let p := affineProjectiveBundle.π Γ(S, U) Γ(F, U)
  let q := affineProjectiveBundle.π Γ(S, U) Γ(G, U)
  let e := (IsPullback.of_isLimit
    (pullbackIsPullbackOfCompMono p q (affineOpens_isAffineOpen U).isoSpec.inv)).isoPullback
  let t := LinearEquiv.ofBijective (sectionsTensorMap S F G U)
    (sections_tensor_bijective S F G U)
  have ht : Submodule.span Γ(S, U) (Set.range t.symm.toLinearMap) = ⊤ := by
    have hr : Set.range t.symm.toLinearMap = Set.univ :=
      Set.range_eq_univ.mpr t.symm.surjective
    rw [hr]
    exact Submodule.span_univ
  let segU := affineSegreMorphism Γ(S, U) Γ(F, U) Γ(G, U)
  let mU := affineProjectiveBundle.map (RingHom.id Γ(S, U)) t.symm.toLinearMap ht
  let iFG : affineProjectiveBundle Γ(S, U) Γ(F ⊗ G, U) ⟶ (F ⊗ G).projectiveBundle :=
    (projectiveBundleGluingData (F ⊗ G)).cover.f U
  let πFG := (F ⊗ G).projectiveBundleπ
  let πFG_U := affineProjectiveBundle.π Γ(S, U) Γ(F ⊗ G, U)
  let R_U : Type u := Γ(S, U)
  let πTen_U := affineProjectiveBundle.π R_U (Γ(F, U) ⊗[R_U] Γ(G, U))
  let isoU : Spec Γ(S, (U : S.Opens)) ⟶ S := (affineOpens_isAffineOpen U).isoSpec.inv ≫ S.directedAffineCover.f U
  have hbase : iFG ≫ πFG = πFG_U ≫ isoU :=
    ((projectiveBundleGluingData (F ⊗ G)).ι_toBase U).trans (Category.assoc _ _ _)
  have hmU_pi : mU ≫ πFG_U = πTen_U := by
    have h := affineProjectiveBundle.map_π (RingHom.id Γ(S, U)) t.symm.toLinearMap ht
    have hid : Spec.map (CommRingCat.ofHom (RingHom.id Γ(S, U))) = 𝟙 (Spec Γ(S, (U : S.Opens))) := Spec.map_id _
    exact h.trans ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _))
  have he_fst : e.inv ≫ pullback.fst p q =
      pullback.fst ((projectiveBundleNatTrans F).app U) ((projectiveBundleNatTrans G).app U) :=
    IsPullback.isoPullback_inv_fst _
  have hFbase : (projectiveBundleGluingData F).cover.f U ≫ F.projectiveBundleπ = p ≫ isoU :=
    ((projectiveBundleGluingData F).ι_toBase U).trans (Category.assoc _ _ _)
  have hcov : relativeProductChartInclusion S F G U ≫
      pullback.fst F.projectiveBundleπ G.projectiveBundleπ =
      pullback.fst ((projectiveBundleNatTrans F).app U) ((projectiveBundleNatTrans G).app U) ≫
        (projectiveBundleGluingData F).cover.f U := pullback.lift_fst _ _ _
  change (e.inv ≫ segU ≫ mU ≫ iFG) ≫ πFG =
    relativeProductChartInclusion S F G U ≫
      pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ
  exact (Category.assoc _ _ _).trans
    ((congrArg (e.inv ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (fun k => e.inv ≫ (segU ≫ k)) (Category.assoc _ _ _)).trans
        ((congrArg (fun k => e.inv ≫ (segU ≫ (mU ≫ k))) hbase).trans
          ((congrArg (fun k => e.inv ≫ (segU ≫ k)) (Category.assoc _ _ _).symm).trans
            ((congrArg (fun k => e.inv ≫ (segU ≫ (k ≫ isoU))) hmU_pi).trans
              ((congrArg (e.inv ≫ ·) (Category.assoc _ _ _).symm).trans
                ((congrArg (fun k => e.inv ≫ (k ≫ isoU)) (haff Γ(S, U) Γ(F, U) Γ(G, U))).trans
                  ((congrArg (e.inv ≫ ·) (Category.assoc _ _ _)).trans
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ _) he_fst).trans
                        ((congrArg (_ ≫ ·) hFbase.symm).trans
                          ((Category.assoc _ _ _).symm.trans
                            ((congrArg (· ≫ _) hcov.symm).trans
                              (Category.assoc _ _ _))))))))))))))

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- Over every affine open of the target, the Segre preimage is affine and the map on sections is surjective. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.affine_sections"]
theorem relative_segre_affine_sections
    [SheafOfModules.IsFiniteType.{u} F] [SheafOfModules.IsFiniteType.{u} G]
    (U : (F ⊗ G).projectiveBundle.affineOpens) :
    IsAffine ((relativeSegreMorphism S F G) ⁻¹ᵁ (U : (F ⊗ G).projectiveBundle.Opens)).toScheme ∧
      Function.Surjective ((relativeSegreMorphism S F G) ∣_
        (U : (F ⊗ G).projectiveBundle.Opens)).appTop.hom := by
  have hf_fst : ∀ (R' M' N' : Type u) [CommRing R'] [AddCommGroup M'] [Module R' M']
      [AddCommGroup N'] [Module R' N'] (m : M') (n : N'),
      ((affineProductCover R' M' N').f ⟨m, n⟩ :
        pullback
          (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R' M')
          (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R' N') ⟶
          pullback (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N')) ≫
        pullback.fst (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') =
      pullback.fst
        (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R' M')
        (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R' N') ≫
        Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one := by
    intro R' M' N' _ _ _ _ _ m n
    dsimp only [affineProductCover]
    change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
      pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.fst _ _ = _
    simp
    rfl
  have hf_snd : ∀ (R' M' N' : Type u) [CommRing R'] [AddCommGroup M'] [Module R' M']
      [AddCommGroup N'] [Module R' N'] (m : M') (n : N'),
      ((affineProductCover R' M' N').f ⟨m, n⟩ :
        pullback
          (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R' M')
          (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R' N') ⟶
          pullback (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N')) ≫
        pullback.snd (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') =
      pullback.snd
        (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R' M')
        (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R' N') ≫
        Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one := by
    intro R' M' N' _ _ _ _ _ m n
    dsimp only [affineProductCover]
    change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
      pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.snd _ _ = _
    simp
    rfl
  -- Step 1: Every affine Segre morphism is a closed immersion.
  have haff_closed : ∀ (R' M' N' : Type u) [CommRing R'] [AddCommGroup M'] [Module R' M']
      [AddCommGroup N'] [Module R' N'],
      IsClosedImmersion (affineSegreMorphism R' M' N') := by
    intro R' M' N' _ _ _ _ _
    -- The standard opens `D₊(ι (m ⊗ n))` cover `Proj (Sym (M' ⊗ N'))`.
    have hirr : (HomogeneousIdeal.irrelevant (grading R' (M' ⊗[R'] N'))).toIdeal ≤
        Ideal.span (Set.range fun p : M' × N' => ι R' (M' ⊗[R'] N') (p.1 ⊗ₜ[R'] p.2)) := by
      refine (SymmetricAlgebra.irrelevant_le_span_ι (R := R') (M := M' ⊗[R'] N')).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add]
        exact Ideal.add_mem _ hz₁ hz₂
      | tmul m n =>
        exact Ideal.subset_span ⟨(m, n), rfl⟩
    have hcov_mn : ⨆ p : M' × N',
        Proj.basicOpen (grading R' (M' ⊗[R'] N')) (ι R' (M' ⊗[R'] N') (p.1 ⊗ₜ[R'] p.2)) = ⊤ :=
      Proj.iSup_basicOpen_eq_top (grading R' (M' ⊗[R'] N')) _ hirr
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
      (fun p : M' × N' =>
        Proj.basicOpen (grading R' (M' ⊗[R'] N')) (ι R' (M' ⊗[R'] N') (p.1 ⊗ₜ[R'] p.2)))
      hcov_mn fun ⟨m, n⟩ => ?_
    let z_mn : M' ⊗[R'] N' := m ⊗ₜ[R'] n
    let U_mn := Proj.basicOpen (grading R' (M' ⊗[R'] N')) (ι R' (M' ⊗[R'] N') z_mn)
    let pm := Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
      affineProjectiveBundle.π R' M'
    let qn := Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
      affineProjectiveBundle.π R' N'
    let X_mn : Scheme.{u} := pullback pm qn
    let f_mn : X_mn ⟶ pullback (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') :=
      (affineProductCover R' M' N').f ⟨m, n⟩
    have : IsOpenImmersion f_mn := (affineProductCover R' M' N').map_prop ⟨m, n⟩
    -- Preimage of `D₊(ι (m ⊗ n))` under `affineSegreMorphism` is the chart `D₊(ι m) × D₊(ι n)`.
    have hpre : (affineSegreMorphism R' M' N') ⁻¹ᵁ U_mn = f_mn.opensRange := by
      ext x
      obtain ⟨z', y, rfl⟩ := (affineProductCover R' M' N').exists_eq x
      let m' : M' := z'.1
      let n' : N' := z'.2
      let p' := Proj.awayι (grading R' M') (ι R' M' m') (SymmetricAlgebra.ι_mem_grading_one m') Nat.zero_lt_one ≫
        affineProjectiveBundle.π R' M'
      let q' := Proj.awayι (grading R' N') (ι R' N' n') (SymmetricAlgebra.ι_mem_grading_one n') Nat.zero_lt_one ≫
        affineProjectiveBundle.π R' N'
      let X' : Scheme.{u} := pullback p' q'
      let f' : X' ⟶ pullback (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') :=
        (affineProductCover R' M' N').f ⟨m', n'⟩
      let y' : X' := y
      have hglue' : f' ≫ affineSegreMorphism R' M' N' =
          affineChartSegre R' M' N' m' n' :=
        (affineProductCover R' M' N').ι_glueMorphisms _ _ ⟨m', n'⟩
      have hLHS : f' y' ∈ (affineSegreMorphism R' M' N') ⁻¹ᵁ U_mn ↔
          y' ∈ X'.basicOpen ((chartCoordinateMaps R' M' N' m' n').1 (ι R' M' m)) ∧
          y' ∈ X'.basicOpen ((chartCoordinateMaps R' M' N' m' n').2 (ι R' N' n)) := by
        have h1 : f' y' ∈ (affineSegreMorphism R' M' N') ⁻¹ᵁ U_mn ↔
            y' ∈ (affineChartSegre R' M' N' m' n') ⁻¹ᵁ U_mn := by
          rw [← hglue']
          rfl
        rw [h1]
        dsimp only [affineChartSegre, U_mn]
        rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos (SymmetricAlgebra.ι_mem_grading_one z_mn)]
        have hcm : chartRingMap R' M' N' m' n' (ι R' (M' ⊗[R'] N') z_mn) =
            (chartCoordinateMaps R' M' N' m' n').1 (ι R' M' m) *
              (chartCoordinateMaps R' M' N' m' n').2 (ι R' N' n) := by
          simp only [chartRingMap, RingHom.comp_apply]
          have hgen : (gradedSegreMap R' M' N').toAlgHom (ι R' (M' ⊗[R'] N') z_mn) =
              tensorGenerators R' M' N' z_mn := SymmetricAlgebra.lift_ι_apply _ _
          have him : (diagonalAlgebra R' M' N').val.toRingHom
              ((gradedSegreMap R' M' N').toRingHom (ι R' (M' ⊗[R'] N') z_mn)) =
              (ι R' M' m) ⊗ₜ[R'] (ι R' N' n) := by
            change (diagonalAlgebra R' M' N').val
              ((gradedSegreMap R' M' N').toAlgHom (ι R' (M' ⊗[R'] N') z_mn)) = _
            rw [hgen]; change TensorProduct.map (ι R' M') (ι R' N') (m ⊗ₜ[R'] n) = _; simp
          rw [him]; rfl
        rw [hcm, Scheme.basicOpen_mul]
        rfl
      have hfactor_bo : ∀ (K : Type u) [AddCommGroup K] [Module R' K] (k k' : K)
          {Z : Scheme.{u}} (g : Z ⟶ Spec (.of (HomogeneousLocalization.Away (grading R' K) (ι R' K k')))),
          Z.basicOpen (g.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R' K k') k' rfl (ι R' K k)))) =
            (g ≫ Proj.awayι (grading R' K) (ι R' K k') (SymmetricAlgebra.ι_mem_grading_one k') Nat.zero_lt_one) ⁻¹ᵁ
              (Proj.awayι (grading R' K) (ι R' K k) (SymmetricAlgebra.ι_mem_grading_one k) Nat.zero_lt_one).opensRange := by
        intro K _ _ k k' Z g
        rw [Scheme.Hom.comp_preimage,
          Proj.opensRange_awayι (grading R' K) (ι R' K k) (SymmetricAlgebra.ι_mem_grading_one k) Nat.zero_lt_one,
          Proj.awayι_preimage_basicOpen (grading R' K) (SymmetricAlgebra.ι_mem_grading_one k') Nat.zero_lt_one
            (SymmetricAlgebra.ι_mem_grading_one k) Nat.zero_lt_one]
        have helem : HomogeneousLocalization.Away.isLocalizationElem
            (SymmetricAlgebra.ι_mem_grading_one (R := R') k') (SymmetricAlgebra.ι_mem_grading_one (R := R') k) =
            dehom (ι R' K k') k' rfl (ι R' K k) := by
          apply HomogeneousLocalization.val_injective
          rw [dehom_ι, val_frac, HomogeneousLocalization.Away.val_mk,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp
        rw [helem]
        have hspec_bo :
            (Spec (.of (HomogeneousLocalization.Away (grading R' K) (ι R' K k')))).basicOpen
              ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' K) (ι R' K k')))).inv.hom
                (dehom (ι R' K k') k' rfl (ι R' K k))) =
            PrimeSpectrum.basicOpen (dehom (ι R' K k') k' rfl (ι R' K k)) := by
          rw [← Scheme.toSpecΓ_preimage_basicOpen]
          have hts : (Spec (.of (HomogeneousLocalization.Away (grading R' K) (ι R' K k')))).toSpecΓ =
              Spec.map (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' K) (ι R' K k')))).hom :=
            Scheme.isoSpec_Spec_hom _
          rw [hts, SpecMap_preimage_basicOpen]
          change PrimeSpectrum.basicOpen
            (((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' K) (ι R' K k')))).inv ≫
              (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' K) (ι R' K k')))).hom).hom
              (dehom (ι R' K k') k' rfl (ι R' K k))) = _
          rw [Iso.inv_hom_id]
          rfl
        rw [← hspec_bo]
        exact (Scheme.preimage_basicOpen g _).symm
      change f' y' ∈ (affineSegreMorphism R' M' N') ⁻¹ᵁ U_mn ↔ f' y' ∈ Set.range f_mn
      rw [hLHS]
      have hM_bo := hfactor_bo M' m m' (pullback.fst p' q')
      have hN_bo := hfactor_bo N' n n' (pullback.snd p' q')
      have hfeq_mn : f_mn =
          pullback.map pm qn
            (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N')
            (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one)
            (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one)
            (𝟙 _) (by simp [pm]) (by simp [qn]) := by
        apply pullback.hom_ext
        · exact (hf_fst R' M' N' m n).trans (pullback.lift_fst _ _ _).symm
        · exact (hf_snd R' M' N' m n).trans (pullback.lift_snd _ _ _).symm
      change (y' ∈ X'.basicOpen ((pullback.fst p' q').appTop.hom
            ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R' M' m') m' rfl (ι R' M' m)))) ∧
          y' ∈ X'.basicOpen ((pullback.snd p' q').appTop.hom
            ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R' N' n') n' rfl (ι R' N' n))))) ↔
        f' y' ∈ Set.range f_mn
      rw [hM_bo, hN_bo, hfeq_mn]
      have hr := Scheme.Pullback.range_map pm qn
        (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N')
        (Proj.awayι (grading R' M') (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one)
        (Proj.awayι (grading R' N') (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one)
        (𝟙 _) (by simp [pm]) (by simp [qn])
      rw [hr]
      have hf1 : f' ≫ pullback.fst (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') =
          pullback.fst p' q' ≫ Proj.awayι (grading R' M') (ι R' M' m') (SymmetricAlgebra.ι_mem_grading_one m') Nat.zero_lt_one :=
        hf_fst R' M' N' m' n'
      have hf2 : f' ≫ pullback.snd (affineProjectiveBundle.π R' M') (affineProjectiveBundle.π R' N') =
          pullback.snd p' q' ≫ Proj.awayι (grading R' N') (ι R' N' n') (SymmetricAlgebra.ι_mem_grading_one n') Nat.zero_lt_one :=
        hf_snd R' M' N' m' n'
      rw [← hf1, ← hf2]
      rfl
    -- Identify `affineSegreMorphism ∣_ U_mn` with `X_mn.toSpecΓ ≫ Spec.map (Away.lift (chartRingMap m n))`.
    have hval1 : chartRingMap R' M' N' m n (ι R' (M' ⊗[R'] N') z_mn) = 1 := by
      have hm : (chartCoordinateMaps R' M' N' m n).1 (ι R' M' m) = 1 := by
        change (pullback.fst pm qn).appTop.hom
          ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' M') (ι R' M' m)))).inv.hom
            (dehom (ι R' M' m) m rfl (ι R' M' m))) = 1
        rw [SymmetricAlgebra.dehom_e]; simp
      have hn : (chartCoordinateMaps R' M' N' m n).2 (ι R' N' n) = 1 := by
        change (pullback.snd pm qn).appTop.hom
          ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R' N') (ι R' N' n)))).inv.hom
            (dehom (ι R' N' n) n rfl (ι R' N' n))) = 1
        rw [SymmetricAlgebra.dehom_e]; simp
      simp only [chartRingMap, RingHom.comp_apply]
      have hgen : (gradedSegreMap R' M' N').toAlgHom (ι R' (M' ⊗[R'] N') z_mn) =
          tensorGenerators R' M' N' z_mn := SymmetricAlgebra.lift_ι_apply _ _
      have him : (diagonalAlgebra R' M' N').val.toRingHom
          ((gradedSegreMap R' M' N').toRingHom (ι R' (M' ⊗[R'] N') z_mn)) =
          (ι R' M' m) ⊗ₜ[R'] (ι R' N' n) := by
        change (diagonalAlgebra R' M' N').val
          ((gradedSegreMap R' M' N').toAlgHom (ι R' (M' ⊗[R'] N') z_mn)) = _
        rw [hgen]; change TensorProduct.map (ι R' M') (ι R' N') (m ⊗ₜ[R'] n) = _; simp
      rw [him]
      change (chartCoordinateMaps R' M' N' m n).1 (ι R' M' m) *
        (chartCoordinateMaps R' M' N' m n).2 (ι R' N' n) = 1
      rw [hm, hn, mul_one]
    have hu : IsUnit (chartRingMap R' M' N' m n (ι R' (M' ⊗[R'] N') z_mn)) := by
      rw [hval1]; exact isUnit_one
    let e₁ : X_mn ≅ ((affineSegreMorphism R' M' N') ⁻¹ᵁ U_mn).toScheme :=
      f_mn.isoOpensRange ≪≫ Scheme.isoOfEq _ hpre.symm
    let e₂ : U_mn.toScheme ≅
        Spec (.of (HomogeneousLocalization.Away (grading R' (M' ⊗[R'] N')) (ι R' (M' ⊗[R'] N') z_mn))) :=
      Proj.basicOpenIsoSpec (grading R' (M' ⊗[R'] N')) (ι R' (M' ⊗[R'] N') z_mn)
        (SymmetricAlgebra.ι_mem_grading_one z_mn) one_pos
    have hkey : e₁.hom ≫ (affineSegreMorphism R' M' N' ∣_ U_mn) ≫ e₂.hom =
        X_mn.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.lift (grading R' (M' ⊗[R'] N'))
            (chartRingMap R' M' N' m n) hu)) := by
      rw [← cancel_mono (Proj.awayι (grading R' (M' ⊗[R'] N')) (ι R' (M' ⊗[R'] N') z_mn)
        (SymmetricAlgebra.ι_mem_grading_one z_mn) one_pos)]
      simp only [Category.assoc]
      have he2 : e₂.hom ≫ Proj.awayι (grading R' (M' ⊗[R'] N')) (ι R' (M' ⊗[R'] N') z_mn)
          (SymmetricAlgebra.ι_mem_grading_one z_mn) one_pos = U_mn.ι := by
        rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
      rw [he2, AlgebraicGeometry.morphismRestrict_ι]
      have he1 : e₁.hom ≫ ((affineSegreMorphism R' M' N') ⁻¹ᵁ U_mn).ι = f_mn := by
        dsimp only [e₁]
        rw [Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.isoOpensRange_hom_ι]
      rw [← Category.assoc e₁.hom, he1]
      have hglue : f_mn ≫ affineSegreMorphism R' M' N' =
          affineChartSegre R' M' N' m n :=
        (affineProductCover R' M' N').ι_glueMorphisms _ _ ⟨m, n⟩
      rw [hglue]
      exact Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift
        (chartRingMap R' M' N' m n) (chart_irrelevant_image R' M' N' m n) one_pos
        (SymmetricAlgebra.ι_mem_grading_one z_mn) hu
    -- Show `X_mn` is affine and `Away.lift (chartRingMap m n)` is surjective.
    let A := HomogeneousLocalization.Away (grading R' M') (ι R' M' m)
    let B := HomogeneousLocalization.Away (grading R' N') (ι R' N' n)
    let _ : Algebra R' A := (toAway (ι R' M' m)).toAlgebra
    let _ : Algebra R' B := (toAway (ι R' N' n)).toAlgebra
    have hpm : pm = Spec.map (CommRingCat.ofHom (algebraMap R' A)) :=
      affineProjectiveBundle.awayι_π (ι R' M' m) (SymmetricAlgebra.ι_mem_grading_one m)
    have hqn : qn = Spec.map (CommRingCat.ofHom (algebraMap R' B)) :=
      affineProjectiveBundle.awayι_π (ι R' N' n) (SymmetricAlgebra.ι_mem_grading_one n)
    let iso_pb : X_mn ≅ Spec (.of (A ⊗[R'] B)) :=
      pullback.congrHom hpm hqn ≪≫ pullbackSpecIso R' A B
    have : IsAffine X_mn := inferInstance
    have hchart_surj : Function.Surjective (chartRingMap R' M' N' m n) := by
      have hm1 : (chartCoordinateMaps R' M' N' m n).1 (ι R' M' m) = 1 := by
        change (pullback.fst pm qn).appTop.hom
          ((Scheme.ΓSpecIso (.of A)).inv.hom (dehom (ι R' M' m) m rfl (ι R' M' m))) = 1
        rw [SymmetricAlgebra.dehom_e]; simp
      have hn1 : (chartCoordinateMaps R' M' N' m n).2 (ι R' N' n) = 1 := by
        change (pullback.snd pm qn).appTop.hom
          ((Scheme.ΓSpecIso (.of B)).inv.hom (dehom (ι R' N' n) n rfl (ι R' N' n))) = 1
        rw [SymmetricAlgebra.dehom_e]; simp
      have hcm_all : ∀ (a : M') (b : N'),
          chartRingMap R' M' N' m n (ι R' (M' ⊗[R'] N') (a ⊗ₜ[R'] b)) =
            (chartCoordinateMaps R' M' N' m n).1 (ι R' M' a) *
              (chartCoordinateMaps R' M' N' m n).2 (ι R' N' b) := by
        intro a b
        simp only [chartRingMap, RingHom.comp_apply]
        have hgen : (gradedSegreMap R' M' N').toAlgHom (ι R' (M' ⊗[R'] N') (a ⊗ₜ[R'] b)) =
            tensorGenerators R' M' N' (a ⊗ₜ[R'] b) := SymmetricAlgebra.lift_ι_apply _ _
        have him : (diagonalAlgebra R' M' N').val.toRingHom
            ((gradedSegreMap R' M' N').toRingHom (ι R' (M' ⊗[R'] N') (a ⊗ₜ[R'] b))) =
            (ι R' M' a) ⊗ₜ[R'] (ι R' N' b) := by
          change (diagonalAlgebra R' M' N').val
            ((gradedSegreMap R' M' N').toAlgHom (ι R' (M' ⊗[R'] N') (a ⊗ₜ[R'] b))) = _
          rw [hgen]; change TensorProduct.map (ι R' M') (ι R' N') (a ⊗ₜ[R'] b) = _; simp
        rw [him]; rfl
      have halg_all : ∀ r : R',
          chartRingMap R' M' N' m n (algebraMap R' _ r) =
            (chartCoordinateMaps R' M' N' m n).1 (algebraMap R' _ r) := by
        intro r
        simp only [chartRingMap, RingHom.comp_apply]
        have h1 : (gradedSegreMap R' M' N').toRingHom (algebraMap R' _ r) = algebraMap R' _ r :=
          (gradedSegreMap R' M' N').toAlgHom.commutes r
        rw [h1]
        have h2 : (diagonalAlgebra R' M' N').val.toRingHom (algebraMap R' _ r) =
            (algebraMap R' _ r) ⊗ₜ[R'] (1 : SymmetricAlgebra R' N') := rfl
        rw [h2]
        change (chartCoordinateMaps R' M' N' m n).1 (algebraMap R' _ r) *
          (chartCoordinateMaps R' M' N' m n).2 1 = _
        rw [map_one, mul_one]
      have hM_in_range : ∀ a : A,
          (pullback.fst pm qn).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a) ∈
            (chartRingMap R' M' N' m n).range := by
        intro a
        obtain ⟨s, rfl⟩ := SymmetricAlgebra.dehom_surjective (ι R' M' m) m rfl a
        change (chartCoordinateMaps R' M' N' m n).1 s ∈ (chartRingMap R' M' N' m n).range
        induction s using SymmetricAlgebra.induction with
        | algebraMap r =>
          exact ⟨algebraMap R' _ r, halg_all r⟩
        | ι x =>
          refine ⟨ι R' (M' ⊗[R'] N') (x ⊗ₜ[R'] n), ?_⟩
          rw [hcm_all x n, hn1, mul_one]
        | mul s₁ s₂ hs₁ hs₂ =>
          rw [map_mul]
          exact Subring.mul_mem _ hs₁ hs₂
        | add s₁ s₂ hs₁ hs₂ =>
          rw [map_add]
          exact Subring.add_mem _ hs₁ hs₂
      have hN_in_range : ∀ b : B,
          (pullback.snd pm qn).appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom b) ∈
            (chartRingMap R' M' N' m n).range := by
        intro b
        obtain ⟨s, rfl⟩ := SymmetricAlgebra.dehom_surjective (ι R' N' n) n rfl b
        change (chartCoordinateMaps R' M' N' m n).2 s ∈ (chartRingMap R' M' N' m n).range
        induction s using SymmetricAlgebra.induction with
        | algebraMap r =>
          exact ⟨algebraMap R' _ r, (halg_all r).trans (chart_scalars_agree R' M' N' m n r)⟩
        | ι y =>
          refine ⟨ι R' (M' ⊗[R'] N') (m ⊗ₜ[R'] y), ?_⟩
          rw [hcm_all m y, hm1, one_mul]
        | mul s₁ s₂ hs₁ hs₂ =>
          rw [map_mul]
          exact Subring.mul_mem _ hs₁ hs₂
        | add s₁ s₂ hs₁ hs₂ =>
          rw [map_add]
          exact Subring.add_mem _ hs₁ hs₂
      let φ_iso : CommRingCat.of (A ⊗[R'] B) ≅ Γ(X_mn, ⊤) :=
        (Scheme.ΓSpecIso (.of (A ⊗[R'] B))).symm ≪≫
          (Scheme.Γ.mapIso iso_pb.op)
      have hφ_in_range : ∀ w : A ⊗[R'] B, φ_iso.hom.hom w ∈ (chartRingMap R' M' N' m n).range := by
        intro w
        have hinv_iso : IsIso iso_pb.inv.appTop := (Scheme.Γ.mapIso iso_pb.symm.op).isIso_hom
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ hw₁ hw₂ =>
          rw [map_add]
          exact Subring.add_mem _ hw₁ hw₂
        | tmul a b =>
          let iL : A →+* A ⊗[R'] B :=
            Algebra.TensorProduct.includeLeftRingHom (R := R') (A := A) (B := B)
          let iR : B →+* A ⊗[R'] B :=
            (Algebra.TensorProduct.includeRight (R := R') (A := A) (B := B)).toRingHom
          have htmul : a ⊗ₜ[R'] b = iL a * iR b := by
            simp [iL, iR, Algebra.TensorProduct.includeLeftRingHom_apply,
              Algebra.TensorProduct.includeRight_apply]
          rw [htmul, map_mul]
          refine Subring.mul_mem _ ?_ ?_
          · have hfst : iso_pb.inv ≫ pullback.fst pm qn = Spec.map (CommRingCat.ofHom iL) := by
              dsimp only [iso_pb, iL]
              rw [Iso.trans_inv, Category.assoc, pullback.congrHom_inv]
              simp [pullbackSpecIso_inv_fst]
            have hstep := congrArg (fun k => k.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) hfst
            rw [Scheme.Hom.comp_appTop] at hstep
            have hspec := congrArg (fun k => k.hom a)
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom iL))
            have heq : φ_iso.hom.hom (iL a) =
                (pullback.fst pm qn).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a) := by
              have hinv : iso_pb.inv.appTop.hom (φ_iso.hom.hom (iL a)) =
                  iso_pb.inv.appTop.hom ((pullback.fst pm qn).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) := by
                have hstep' : iso_pb.inv.appTop.hom
                    ((pullback.fst pm qn).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) =
                    (Spec.map (CommRingCat.ofHom iL)).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a) := hstep
                rw [hstep']
                change iso_pb.inv.appTop.hom (iso_pb.hom.appTop.hom
                  ((Scheme.ΓSpecIso (.of (A ⊗[R'] B))).inv.hom (iL a))) = _
                rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
                  Iso.inv_hom_id, Scheme.Hom.id_appTop]
                exact hspec
              exact (ConcreteCategory.bijective_of_isIso iso_pb.inv.appTop).1 hinv
            rw [heq]
            exact hM_in_range a
          · have hsnd : iso_pb.inv ≫ pullback.snd pm qn = Spec.map (CommRingCat.ofHom iR) := by
              dsimp only [iso_pb, iR]
              rw [Iso.trans_inv, Category.assoc, pullback.congrHom_inv]
              simp [pullbackSpecIso_inv_snd]
            have hstep := congrArg (fun k => k.appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom b)) hsnd
            rw [Scheme.Hom.comp_appTop] at hstep
            have hspec := congrArg (fun k => k.hom b)
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom iR))
            have heq : φ_iso.hom.hom (iR b) =
                (pullback.snd pm qn).appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom b) := by
              have hinv : iso_pb.inv.appTop.hom (φ_iso.hom.hom (iR b)) =
                  iso_pb.inv.appTop.hom ((pullback.snd pm qn).appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom b)) := by
                have hstep' : iso_pb.inv.appTop.hom
                    ((pullback.snd pm qn).appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom b)) =
                    (Spec.map (CommRingCat.ofHom iR)).appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom b) := hstep
                rw [hstep']
                change iso_pb.inv.appTop.hom (iso_pb.hom.appTop.hom
                  ((Scheme.ΓSpecIso (.of (A ⊗[R'] B))).inv.hom (iR b))) = _
                rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
                  Iso.inv_hom_id, Scheme.Hom.id_appTop]
                exact hspec
              exact (ConcreteCategory.bijective_of_isIso iso_pb.inv.appTop).1 hinv
            rw [heq]
            exact hN_in_range b
      intro y
      have hbij : Function.Bijective φ_iso.hom.hom :=
        ConcreteCategory.bijective_of_isIso φ_iso.hom
      obtain ⟨w, rfl⟩ := hbij.2 y
      exact hφ_in_range w
    have hlift_surj : Function.Surjective
        (HomogeneousLocalization.Away.lift (grading R' (M' ⊗[R'] N'))
          (chartRingMap R' M' N' m n) hu) := by
      intro y
      obtain ⟨s, rfl⟩ := hchart_surj y
      refine ⟨dehom (ι R' (M' ⊗[R'] N') z_mn) z_mn rfl s, ?_⟩
      refine RingHom.congr_fun (SymmetricAlgebra.ringHom_ext_of_algebraMap
        (F := (HomogeneousLocalization.Away.lift (grading R' (M' ⊗[R'] N'))
          (chartRingMap R' M' N' m n) hu).comp (dehom (ι R' (M' ⊗[R'] N') z_mn) z_mn rfl))
        (G := chartRingMap R' M' N' m n) (fun r => ?_) (fun z => ?_)) s
      · simp only [RingHom.comp_apply, dehom_algebraMap]
        have hto : toAway (ι R' (M' ⊗[R'] N') z_mn) r =
            HomogeneousLocalization.Away.mk (grading R' (M' ⊗[R'] N'))
              (SymmetricAlgebra.ι_mem_grading_one z_mn) 0 (algebraMap R' _ r)
              (by simpa using algebraMap_mem_grading_zero (R := R') (M := M' ⊗[R'] N') r) := by
          apply HomogeneousLocalization.val_injective
          rw [val_toAway, HomogeneousLocalization.Away.val_mk]
          congr 1
          exact Subtype.ext (pow_zero _).symm
        rw [hto, HomogeneousLocalization.Away.lift_mk]
        simp
      · simp only [RingHom.comp_apply, dehom_ι, frac]
        rw [HomogeneousLocalization.Away.lift_mk]
        have hu1 : hu.unit = 1 := Units.ext hval1
        simp [hu1]
    have hci_spec : IsClosedImmersion
        (Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.lift (grading R' (M' ⊗[R'] N'))
            (chartRingMap R' M' N' m n) hu))) :=
      IsClosedImmersion.spec_of_surjective _ hlift_surj
    have hci_rhs : IsClosedImmersion
        (X_mn.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.lift (grading R' (M' ⊗[R'] N'))
            (chartRingMap R' M' N' m n) hu))) :=
      @IsClosedImmersion.comp _ _ _ _ _ inferInstance hci_spec
    rw [← hkey, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
      MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] at hci_rhs
    exact hci_rhs
  -- Step 2: `relativeSegreMorphism S F G` is a closed immersion (local on the base cover of `P(F ⊗ G)`).
  have hrel_closed : IsClosedImmersion (relativeSegreMorphism S F G) := by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
      (projectiveBundleGluingData (F ⊗ G)).cover fun V₀ => ?_
    let V : S.affineOpens := V₀
    change IsClosedImmersion ((projectiveBundleGluingData (F ⊗ G)).cover.pullbackHom
      (relativeSegreMorphism S F G) V)
    let p := affineProjectiveBundle.π Γ(S, V) Γ(F, V)
    let q := affineProjectiveBundle.π Γ(S, V) Γ(G, V)
    let e := (IsPullback.of_isLimit
      (pullbackIsPullbackOfCompMono p q (affineOpens_isAffineOpen V).isoSpec.inv)).isoPullback
    let t := LinearEquiv.ofBijective (sectionsTensorMap S F G V)
      (sections_tensor_bijective S F G V)
    have ht : Submodule.span Γ(S, V) (Set.range t.symm.toLinearMap) = ⊤ := by
      have hr : Set.range t.symm.toLinearMap = Set.univ :=
        Set.range_eq_univ.mpr t.symm.surjective
      rw [hr]; exact Submodule.span_univ
    have ht' : Submodule.span Γ(S, V) (Set.range t.toLinearMap) = ⊤ := by
      have hr : Set.range t.toLinearMap = Set.univ :=
        Set.range_eq_univ.mpr t.surjective
      rw [hr]; exact Submodule.span_univ
    let jV : relativeProductChart S F G V ⟶ (projectiveBundleGluingData (F ⊗ G)).cover.X V :=
      e.inv ≫ affineSegreMorphism Γ(S, V) Γ(F, V) Γ(G, V) ≫
        affineProjectiveBundle.map (RingHom.id Γ(S, V)) t.symm.toLinearMap ht
    have hpb : IsPullback ((relativeProductCover S F G).f V) jV
        (relativeSegreMorphism S F G) ((projectiveBundleGluingData (F ⊗ G)).cover.f V) := by
      refine (@IsOpenImmersion.isPullback _ _ _ _ jV ((relativeProductCover S F G).f V)
        ((projectiveBundleGluingData (F ⊗ G)).cover.f V) (relativeSegreMorphism S F G)
        ((relativeProductCover S F G).map_prop V)
        ((projectiveBundleGluingData (F ⊗ G)).cover.map_prop V) ?_ ?_).flip
      · have hglue : (relativeProductCover S F G).f V ≫ relativeSegreMorphism S F G =
            relativeChartSegre S F G V :=
          (relativeProductCover S F G).ι_glueMorphisms _ _ V
        have hassoc : jV ≫ (projectiveBundleGluingData (F ⊗ G)).cover.f V =
            relativeChartSegre S F G V := by
          dsimp only [jV, relativeChartSegre]
          exact (Category.assoc _ _ _).trans (congrArg (e.inv ≫ ·) (Category.assoc _ _ _))
        exact hglue.trans hassoc.symm
      · have : IsOpenImmersion ((relativeProductCover S F G).f V) :=
          (relativeProductCover S F G).map_prop V
        have : IsOpenImmersion ((projectiveBundleGluingData (F ⊗ G)).cover.f V) :=
          (projectiveBundleGluingData (F ⊗ G)).cover.map_prop V
        ext x
        let fV : (Scheme.Cover.functorOfLocallyDirected S.directedAffineCover).obj V ⟶ S :=
          S.directedAffineCover.f V
        have : Mono fV := by change Mono V.1.ι; infer_instance
        have hLHS : x ∈ ((relativeProductCover S F G).f V).opensRange ↔
            (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ) x ∈
              Set.range (S.directedAffineCover.f V) := by
          have hr := Scheme.Pullback.range_map
            ((projectiveBundleNatTrans F).app V) ((projectiveBundleNatTrans G).app V)
            F.projectiveBundleπ G.projectiveBundleπ
            ((projectiveBundleGluingData F).cover.f V) ((projectiveBundleGluingData G).cover.f V)
            fV
            ((projectiveBundleGluingData F).ι_toBase V).symm
            ((projectiveBundleGluingData G).ι_toBase V).symm
          have hF : pullback.fst F.projectiveBundleπ G.projectiveBundleπ x ∈
                Set.range ((projectiveBundleGluingData F).cover.f V) ↔
              (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ) x ∈
                Set.range (S.directedAffineCover.f V) := by
            change pullback.fst F.projectiveBundleπ G.projectiveBundleπ x ∈
              Set.range (colimit.ι (projectiveBundleGluingData F).functor V) ↔ _
            rw [← (projectiveBundleGluingData F).preimage_toBase_eq_range_ι V]
            rfl
          have hG : pullback.snd F.projectiveBundleπ G.projectiveBundleπ x ∈
                Set.range ((projectiveBundleGluingData G).cover.f V) ↔
              (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ) x ∈
                Set.range (S.directedAffineCover.f V) := by
            change pullback.snd F.projectiveBundleπ G.projectiveBundleπ x ∈
              Set.range (colimit.ι (projectiveBundleGluingData G).functor V) ↔ _
            rw [← (projectiveBundleGluingData G).preimage_toBase_eq_range_ι V]
            have hcond : (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ) x =
                (pullback.snd F.projectiveBundleπ G.projectiveBundleπ ≫ G.projectiveBundleπ) x :=
              congrArg (fun k => k x)
                (pullback.condition (f := F.projectiveBundleπ) (g := G.projectiveBundleπ))
            change (pullback.snd F.projectiveBundleπ G.projectiveBundleπ ≫ G.projectiveBundleπ) x ∈
              Set.range (S.directedAffineCover.f V) ↔ _
            rw [← hcond]
          have hx_iff : x ∈ ((relativeProductCover S F G).f V).opensRange ↔
              (pullback.fst F.projectiveBundleπ G.projectiveBundleπ x ∈
                  Set.range ((projectiveBundleGluingData F).cover.f V) ∧
                pullback.snd F.projectiveBundleπ G.projectiveBundleπ x ∈
                  Set.range ((projectiveBundleGluingData G).cover.f V)) :=
            Set.ext_iff.mp hr x
          exact hx_iff.trans (by rw [hF, hG, and_self])
        have hRHS : x ∈ (relativeSegreMorphism S F G) ⁻¹ᵁ
              ((projectiveBundleGluingData (F ⊗ G)).cover.f V).opensRange ↔
            (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ) x ∈
              Set.range (S.directedAffineCover.f V) := by
          change relativeSegreMorphism S F G x ∈
            Set.range (colimit.ι (projectiveBundleGluingData (F ⊗ G)).functor V) ↔ _
          rw [← (projectiveBundleGluingData (F ⊗ G)).preimage_toBase_eq_range_ι V]
          have hcomp : (F ⊗ G).projectiveBundleπ (relativeSegreMorphism S F G x) =
              (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ) x :=
            congrArg (fun k => k x) (relative_segre_over S F G)
          change (F ⊗ G).projectiveBundleπ (relativeSegreMorphism S F G x) ∈
            Set.range (S.directedAffineCover.f V) ↔ _
          rw [hcomp]
        exact hRHS.trans hLHS.symm
    have hmap_iso : IsIso (affineProjectiveBundle.map (RingHom.id Γ(S, V)) t.symm.toLinearMap ht) := by
      refine ⟨affineProjectiveBundle.map (RingHom.id Γ(S, V)) t.toLinearMap ht', ?_, ?_⟩
      · rw [← affineProjectiveBundle.map_eq_comp (φ := RingHom.id Γ(S, V)) (ψ := RingHom.id Γ(S, V))
          (χ := RingHom.id Γ(S, V)) rfl t.toLinearMap t.symm.toLinearMap LinearMap.id
          (fun x => (t.symm_apply_apply x).symm) ht' ht (by simp)]
        exact affineProjectiveBundle.map_eq_id rfl LinearMap.id (fun _ => rfl) (by simp)
      · rw [← affineProjectiveBundle.map_eq_comp (φ := RingHom.id Γ(S, V)) (ψ := RingHom.id Γ(S, V))
          (χ := RingHom.id Γ(S, V)) rfl t.symm.toLinearMap t.toLinearMap LinearMap.id
          (fun x => (t.apply_symm_apply x).symm) ht ht' (by simp)]
        exact affineProjectiveBundle.map_eq_id rfl LinearMap.id (fun _ => rfl) (by simp)
    have hci_jV : IsClosedImmersion jV := by
      dsimp only [jV]
      exact @IsClosedImmersion.comp _ _ _ _ _
        (@IsClosedImmersion.instOfIsIsoScheme _ _ _ ⟨e.hom, e.inv_hom_id, e.hom_inv_id⟩)
        (@IsClosedImmersion.comp _ _ _ _ _ (haff_closed Γ(S, V) Γ(F, V) Γ(G, V))
          (@IsClosedImmersion.instOfIsIsoScheme _ _ _ hmap_iso))
    let iso_pb := hpb.isoPullback
    have heq : iso_pb.inv ≫ jV = (projectiveBundleGluingData (F ⊗ G)).cover.pullbackHom
        (relativeSegreMorphism S F G) V :=
      hpb.isoPullback_inv_snd
    rw [← heq]
    exact @IsClosedImmersion.comp _ _ _ _ _
      (@IsClosedImmersion.instOfIsIsoScheme _ _ _ ⟨iso_pb.hom, iso_pb.inv_hom_id, iso_pb.hom_inv_id⟩)
      hci_jV
  -- Step 3: Conclude on any affine open `U` of `(F ⊗ G).projectiveBundle`.
  have : IsAffine (U : (F ⊗ G).projectiveBundle.Opens).toScheme := U.property
  have : IsClosedImmersion ((relativeSegreMorphism S F G) ∣_
      (U : (F ⊗ G).projectiveBundle.Opens)) :=
    IsZariskiLocalAtTarget.restrict hrel_closed (U : (F ⊗ G).projectiveBundle.Opens)
  exact IsClosedImmersion.isAffine_surjective_of_isAffine _

end HodgeAtoms.RelativeSegre

