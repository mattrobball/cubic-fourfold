module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.projective_closure.projectiveExtensionWeights

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐁" => MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))

/-- The underlying scheme of the one-dimensional split torus over `Spec ℂ` is the spectrum
of its coordinate ring `ℂ[t, t⁻¹]`. -/
theorem groupLeft_eq : 𝐆.left = Spec (CommRingCat.of 𝐁) := by
  change (Grp.X (TauCeti.DiagonalizableGroup.groupScheme ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).left = Spec (CommRingCat.of 𝐁)
  rw [TauCeti.DiagonalizableGroup.groupScheme_def]
  exact TauCeti.hopfSpec_obj_X_left ℂ _

/-- The structure morphism of the one-dimensional split torus over `Spec ℂ` is the spectrum
of the algebra map `ℂ → ℂ[t, t⁻¹]`, transported along `groupLeft_eq`. -/
theorem groupHom_eq :
    𝐆.hom = (eqToIso groupLeft_eq).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁)) := by
  have key := (conj_eqToHom_iff_heq 𝐆.hom
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁))) groupLeft_eq rfl).mpr (by
      have eobj : 𝐆 = (AlgebraicGeometry.algSpec (CommRingCat.of ℂ)).obj
          (Opposite.op (CommAlgCat.of ℂ 𝐁)) := by
        change Grp.X (TauCeti.DiagonalizableGroup.groupScheme ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))) = _
        rw [TauCeti.DiagonalizableGroup.groupScheme_def]
        rfl
      rw [eobj]
      exact heq_of_eq (AlgebraicGeometry.algSpec_obj_hom _))
  simpa using key

/-- The diagonal graded ring homomorphism `ℂ[X₀, …, Xₙ] → 𝐁[X₀, …, Xₙ]` sending `Xⱼ` to
`cⱼ Xⱼ`, where `cⱼ` is the character `t^(-eⱼ)` of the torus coordinate ring and
`e = projectiveExtensionWeights n weights` (so `e₀ = 0`). -/
noncomputable def diagProjGradedHom (n : ℕ) (weights : Fin n → ℤ) :
    homogeneousSubmodule (Fin (n + 1)) ℂ →+*ᵍ homogeneousSubmodule (Fin (n + 1)) 𝐁 where
  toRingHom := (MvPolynomial.aeval (fun j => C (MonoidAlgebra.single
    (Multiplicative.ofAdd (Finsupp.single 0 (-(projectiveExtensionWeights n weights j)))) 1)
    * X j)).toRingHom
  map_mem := by
    intro d p hp
    rw [mem_homogeneousSubmodule] at hp ⊢
    simp only [AlgHom.toRingHom_eq_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    apply MvPolynomial.IsHomogeneous.sum
    intro s hs
    have hdeg : ∑ j ∈ s.support, s j = d := by
      have h := hp (MvPolynomial.mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum] at h
      simpa using h
    rw [← hdeg, ← zero_add (∑ j ∈ s.support, s j)]
    apply MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_C _ _)
    dsimp only [Finsupp.prod]
    apply MvPolynomial.IsHomogeneous.prod
    intro j _
    have h1 : (C (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1)
          (-(projectiveExtensionWeights n weights j)))) (1 : ℂ))
        * X j).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul
        (MvPolynomial.isHomogeneous_X _ _)
    simpa using h1.pow (s j)

/-- The diagonal graded homomorphism on a variable. -/
theorem diagProjGradedHom_X (n : ℕ) (weights : Fin n → ℤ) (j : Fin (n + 1)) :
    diagProjGradedHom n weights (X j) =
      C (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single 0 (-(projectiveExtensionWeights n weights j)))) 1)
        * X j := by
  simp [diagProjGradedHom]

/-- The diagonal graded homomorphism maps the irrelevant ideal of `ℂ[X₀, …, Xₙ]` onto a
homogenous ideal containing the irrelevant ideal over `𝐁`: each variable `Xⱼ` over `𝐁` is a
unit scalar times the image of `Xⱼ`. -/
theorem diagProjGradedHom_irrelevant (n : ℕ) (weights : Fin n → ℤ) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) 𝐁) ≤
      HomogeneousIdeal.map (diagProjGradedHom n weights)
        (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) ℂ)) := by
  intro p hp
  have hle : (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) 𝐁)).toIdeal ≤
      Ideal.map (diagProjGradedHom n weights).toRingHom
        (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) ℂ)).toIdeal := by
    refine (Proj.irrelevant_le_span_range_X (Fin (n + 1)) 𝐁).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    have hXmem : X j ∈
        (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) ℂ)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (Proj.X_mem_one ℂ j)
    have hmem : diagProjGradedHom n weights (X j) ∈
        Ideal.map (diagProjGradedHom n weights).toRingHom
          (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) ℂ)).toIdeal :=
      Ideal.mem_map_of_mem _ hXmem
    have heq : (X j : MvPolynomial (Fin (n + 1)) 𝐁) =
        C (MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1)
            (projectiveExtensionWeights n weights j))) (1 : ℂ)) *
          diagProjGradedHom n weights (X j) := by
      rw [diagProjGradedHom_X]
      simp [← mul_assoc, ← MvPolynomial.C_mul, MonoidAlgebra.single_mul_single]
      show C (1 : 𝐁) = 1
      exact map_one C
    rw [heq]
    exact Ideal.mul_mem_left _ _ hmem
  have hp' : p ∈ Ideal.map (diagProjGradedHom n weights).toRingHom
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) ℂ)).toIdeal :=
    hle hp
  change p ∈ (HomogeneousIdeal.map (diagProjGradedHom n weights)
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) ℂ))).toIdeal
  rw [HomogeneousIdeal.toIdeal_map]
  exact hp'

/-- The diagonal graded homomorphism on constants. -/
theorem diagProjGradedHom_C (n : ℕ) (weights : Fin n → ℤ) (c : ℂ) :
    diagProjGradedHom n weights (C c) = C (algebraMap ℂ 𝐁 c) := by
  show (MvPolynomial.aeval (fun j => C (MonoidAlgebra.single
    (Multiplicative.ofAdd (Finsupp.single 0
      (-(projectiveExtensionWeights n weights j)))) 1) * X j)) (C c) =
    C (algebraMap ℂ 𝐁 c)
  rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ 𝐁,
    MvPolynomial.algebraMap_apply]
  simp

/-- The base-change identification of `𝐆 × ℙⁿ` with `Proj 𝐁[X₀, …, Xₙ]`: the fibre product
of `𝐆` and `Proj ℂ[X₀, …, Xₙ]` over `Spec ℂ` is the projective spectrum over `𝐁`. -/
noncomputable def diagBaseChangeIso (n : ℕ) :
    pullback 𝐆.hom (Proj.projToSpec (Fin (n + 1)) ℂ) ≅
      Proj (homogeneousSubmodule (Fin (n + 1)) 𝐁) where
  hom := pullback.map 𝐆.hom (Proj.projToSpec (Fin (n + 1)) ℂ)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁))) (Proj.projToSpec (Fin (n + 1)) ℂ)
      (eqToIso groupLeft_eq).hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact groupHom_eq)
      (by simp) ≫ (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv
  inv := (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).hom ≫
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁)))
      (Proj.projToSpec (Fin (n + 1)) ℂ) 𝐆.hom (Proj.projToSpec (Fin (n + 1)) ℂ)
      (eqToIso groupLeft_eq).inv (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, groupHom_eq, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext <;> simp [Category.assoc, pullback.map]
  inv_hom_id := by
    have key_fst : (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv ≫
        Proj.projToSpec (Fin (n + 1)) 𝐁 =
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁)))
          (Proj.projToSpec (Fin (n + 1)) ℂ) := by
      have h := congrArg (fun f => (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv ≫ f)
            (Proj.projBaseChangeIso_hom_fst (Fin (n + 1)) ℂ 𝐁).symm
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
      exact h
    have key_snd : (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv ≫
        Proj.projMap (Fin (n + 1)) ℂ 𝐁 =
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁)))
          (Proj.projToSpec (Fin (n + 1)) ℂ) := by
      have h := congrArg (fun f => (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv ≫ f)
            (Proj.projBaseChangeIso_hom_snd (Fin (n + 1)) ℂ 𝐁).symm
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
      exact h
    apply (cancel_mono (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).hom).mp
    apply pullback.hom_ext <;>
      simp [Category.assoc, pullback.map, key_fst, key_snd,
        Proj.projBaseChangeIso_hom_fst, Proj.projBaseChangeIso_hom_snd]

/-- The base-change identification over the torus: projection to `Proj 𝐁[X₀, …, Xₙ]`. -/
theorem diagBaseChangeIso_hom_fst (n : ℕ) :
    (diagBaseChangeIso n).hom ≫ Proj.projToSpec (Fin (n + 1)) 𝐁 =
      pullback.fst 𝐆.hom (Proj.projToSpec (Fin (n + 1)) ℂ) ≫ (eqToIso groupLeft_eq).hom := by
  have key : (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv ≫
      Proj.projToSpec (Fin (n + 1)) 𝐁 =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁)))
        (Proj.projToSpec (Fin (n + 1)) ℂ) := by
    have h := congrArg (fun f => (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv ≫ f)
          (Proj.projBaseChangeIso_hom_fst (Fin (n + 1)) ℂ 𝐁).symm
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
    exact h
  show ((pullback.map 𝐆.hom (Proj.projToSpec (Fin (n + 1)) ℂ)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁))) (Proj.projToSpec (Fin (n + 1)) ℂ)
      (eqToIso groupLeft_eq).hom (𝟙 _) (𝟙 _) _ _) ≫
      (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv) ≫
      Proj.projToSpec (Fin (n + 1)) 𝐁 = _
  rw [Category.assoc, key]
  exact pullback.lift_fst _ _ _

/-- The base-change identification over `Proj ℂ[X₀, …, Xₙ]`. -/
theorem diagBaseChangeIso_hom_snd (n : ℕ) :
    (diagBaseChangeIso n).hom ≫ Proj.projMap (Fin (n + 1)) ℂ 𝐁 =
      pullback.snd 𝐆.hom (Proj.projToSpec (Fin (n + 1)) ℂ) := by
  have key : (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv ≫
      Proj.projMap (Fin (n + 1)) ℂ 𝐁 =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁)))
        (Proj.projToSpec (Fin (n + 1)) ℂ) := by
    have h := congrArg (fun f => (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv ≫ f)
          (Proj.projBaseChangeIso_hom_snd (Fin (n + 1)) ℂ 𝐁).symm
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
    exact h
  show ((pullback.map 𝐆.hom (Proj.projToSpec (Fin (n + 1)) ℂ)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁))) (Proj.projToSpec (Fin (n + 1)) ℂ)
      (eqToIso groupLeft_eq).hom (𝟙 _) (𝟙 _) _ _) ≫
      (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv) ≫
      Proj.projMap (Fin (n + 1)) ℂ 𝐁 = _
  rw [Category.assoc, key]
  simp only [pullback.map, pullback.lift_snd, Category.comp_id]

/-- For every `n`, the underlying morphism of the base-change identification over `ℂ` with
torus coordinate ring `ℂ[t, t⁻¹]` equals the pullback map along the torus group isomorphism
followed by the inverse of the `Proj` base-change isomorphism. -/
theorem diagBaseChangeIso_hom_eq (n : ℕ) :
    (diagBaseChangeIso n).hom =
      pullback.map 𝐆.hom (Proj.projToSpec (Fin (n + 1)) ℂ)
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁)))
        (Proj.projToSpec (Fin (n + 1)) ℂ)
        (eqToIso groupLeft_eq).hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact groupHom_eq) (by simp) ≫
        (Proj.projBaseChangeIso (Fin (n + 1)) ℂ 𝐁).inv := by
  rfl

/-- The standard comparison isomorphism lies over `Spec ℂ`: its composite with the
projective-space structure morphism is the `Proj` structure morphism. -/
theorem standardProjectiveComparison_hom_toBase (n : ℕ) :
    (standardProjectiveComparison n).hom ≫
        ProjectiveSpace.toBase (Fin (n + 1)) 𝐒 =
      Proj.projToSpec (Fin (n + 1)) ℂ :=
  IsPullback.isoPullback_hom_fst _

/-- The standard comparison isomorphism as an isomorphism in `Over (Spec ℂ)`, between
`Proj ℂ[X₀, …, Xₙ]` and projective space over `Spec ℂ`. -/
noncomputable def projComparisonOver (n : ℕ) :
    Over.mk (Proj.projToSpec (Fin (n + 1)) ℂ) ≅
      Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) 𝐒) :=
  Over.isoMk (f := Over.mk (Proj.projToSpec (Fin (n + 1)) ℂ))
    (g := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) 𝐒))
    (standardProjectiveComparison n) (by
      delta standardProjectiveComparison
      dsimp
      exact IsPullback.isoPullback_hom_fst _)

/-- The underlying morphism of the comparison isomorphism in `Over (Spec ℂ)` is the
standard comparison isomorphism. -/
theorem projComparisonOver_hom_left (n : ℕ) :
    (projComparisonOver n).hom.left = (standardProjectiveComparison n).hom := by
  unfold projComparisonOver
  exact Over.isoMk_hom_left _ _

/-- The comparison isomorphism in `Over (Spec ℂ)` lies over `Spec ℂ` at the level of
underlying scheme morphisms. -/
theorem projComparisonOver_hom_left_toBase (n : ℕ) :
    (projComparisonOver n).hom.left ≫ ProjectiveSpace.toBase (Fin (n + 1)) 𝐒 =
      Proj.projToSpec (Fin (n + 1)) ℂ := by
  simp only [projComparisonOver, Over.isoMk_hom_left]
  exact standardProjectiveComparison_hom_toBase n

/-- The diagonal torus action morphism `𝐆 × ℙⁿ ⟶ ℙⁿ` over `Spec ℂ`: base change to `Proj`
over the torus coordinate ring, apply the diagonal graded automorphism
`Xⱼ ↦ t^(-eⱼ) Xⱼ`, and project to `ℙⁿ`. -/
noncomputable def diagProjActionMorphism (n : ℕ) (weights : Fin n → ℤ) :
    𝐆 ⊗ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) 𝐒) ⟶
      Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) 𝐒) := by
  have hmap : Proj.map (diagProjGradedHom n weights) (diagProjGradedHom_irrelevant n weights) ≫
        Proj.projToSpec (Fin (n + 1)) ℂ =
      Proj.projToSpec (Fin (n + 1)) 𝐁 ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁)) := by
    rw [Proj.projToSpec, Proj.projToSpec, Proj.map_toSpecZero_assoc, ← Spec.map_comp,
      Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
    simp [diagProjGradedHom, ProjectiveSpace.degreeZeroEquiv]
  refine Over.homMk ((MonoidalCategory.tensorIso (Iso.refl 𝐆)
      (projComparisonOver n)).inv.left ≫
      (diagBaseChangeIso n).hom ≫
        Proj.map (diagProjGradedHom n weights) (diagProjGradedHom_irrelevant n weights) ≫
          (projComparisonOver n).hom.left) ?_
  simp only [Category.assoc, Over.mk_hom]
  rw [projComparisonOver_hom_left_toBase n, hmap,
    ← Category.assoc ((diagBaseChangeIso n).hom) (Proj.projToSpec (Fin (n + 1)) 𝐁)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝐁))),
    diagBaseChangeIso_hom_fst, Category.assoc, ← groupHom_eq]
  simp [Category.assoc, pullback.map]
  rw [← Category.assoc]
  exact congrArg (· ≫ 𝐆.hom) (Over.whiskerLeft_left_fst (projComparisonOver n).inv)

/-- The underlying scheme morphism of the diagonal torus action morphism. -/
theorem diagProjActionMorphism_left (n : ℕ) (weights : Fin n → ℤ) :
    (diagProjActionMorphism n weights).left =
      (MonoidalCategory.tensorIso (Iso.refl 𝐆)
        (projComparisonOver n)).inv.left ≫
        (diagBaseChangeIso n).hom ≫
          Proj.map (diagProjGradedHom n weights) (diagProjGradedHom_irrelevant n weights) ≫
            (projComparisonOver n).hom.left := by
  simp [diagProjActionMorphism]

end HodgeAtoms
