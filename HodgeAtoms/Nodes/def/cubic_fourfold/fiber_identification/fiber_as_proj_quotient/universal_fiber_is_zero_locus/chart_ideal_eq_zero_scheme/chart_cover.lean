module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion

public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The product charts `Spec (A_k ⊗ B_i)` are open immersions into `P(V) ×_{Spec C} P^5_C`,
and together they cover it. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_cover"]
theorem universalCubicChartImmersion_isOpenImmersion_and_cover :
    (∀ (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6),
      IsOpenImmersion (universalCubicChartImmersion k i)) ∧
    ∀ x : ↥(pullback («def.parameter_space_of_cubics.projective_space_of_forms»).hom
        (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom),
      ∃ (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6),
        x ∈ Set.range (universalCubicChartImmersion k i) := by
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let _ : GradedRing (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual) :=
    TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  constructor
  · intro k i
    rw [universalCubicChartImmersion_eq_pullback_map]
    dsimp only
    refine @IsOpenImmersion.comp _ _ _ _ _ inferInstance ?_
    refine MorphismProperty.pullbackMap (P := @IsOpenImmersion) ?_ ?_ ?_ ?_
    · exact Proj.instIsOpenImmersionAwayι _ _ _ _
    · exact Proj.instIsOpenImmersionAwayι _ _ _ _
    · exact (TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ _ _ Nat.one_pos).symm
    · dsimp [relativeProjOverComplex]
      exact (Proj.awayι_toSpecCoeff _ _ Nat.one_pos).symm
  · intro x
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    let E := {d : Fin 6 →₀ ℕ // d.degree = 3}
    let _ : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
    have memS1 (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
      exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
    let mon (e : E) : V := ⟨MvPolynomial.monomial e.1 1,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_monomial 1 e.2)⟩
    -- every cubic form is the sum of its monomial terms
    have hv (v : V) : v = ∑ e : E, v.1.coeff e.1 • mon e := by
      have hc (e : E) : ((v.1.coeff e.1 • mon e : V) : MvPolynomial (Fin 6) ℂ) =
          MvPolynomial.monomial e.1 (v.1.coeff e.1) := by
        change _ • MvPolynomial.monomial e.1 1 = _
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [hc]
      rw [← Finset.sum_subtype (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).toFinset
        (p := fun d => d.degree = 3) (fun d => by simp)
        (fun d => MvPolynomial.monomial d (v.1.coeff d))]
      conv_lhs => rw [v.1.as_sum]
      refine Finset.sum_subset (fun d hd => ?_) (fun d _ hd => ?_)
      · have := v.2 (MvPolynomial.mem_support_iff.mp hd)
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_eq_weight_one]
        exact this
      · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
    -- the coefficient functionals span the dual space
    have hψ (ψ : Vdual) : ψ = ∑ e : E, ψ (mon e) • dualForm e.1 := by
      refine LinearMap.ext fun v => ?_
      conv_lhs => rw [hv v]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      have hcoeff : ∀ (d : Fin 6 →₀ ℕ) (p : V), (dualForm d) p = ((p : MvPolynomial (Fin 6) ℂ)).coeff d := by
        intro d p
        exact TauCeti.homogeneousCoeffCLM_apply d p
      rw [hcoeff]
    have hadjS : Algebra.adjoin (𝒜 0) (Set.range fun e : E => ιS (dualForm e.1)) = ⊤ := by
      rw [eq_top_iff]
      intro s hs
      clear hs
      induction s using SymmetricAlgebra.induction with
      | algebraMap r =>
        exact Subalgebra.algebraMap_mem _ (⟨algebraMap ℂ S r, SetLike.algebraMap_mem_graded 𝒜 r⟩ :
          𝒜 0)
      | ι ψ =>
        rw [hψ ψ, map_sum]
        refine Subalgebra.sum_mem _ fun e _ => ?_
        rw [map_smul, Algebra.smul_def]
        exact Subalgebra.mul_mem _
          (Subalgebra.algebraMap_mem _ (⟨algebraMap ℂ S _, SetLike.algebraMap_mem_graded 𝒜 _⟩ :
            𝒜 0))
          (Algebra.subset_adjoin ⟨e, rfl⟩)
      | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb
      | add a b ha hb => exact Subalgebra.add_mem _ ha hb
    have hadjR : Algebra.adjoin (ℬ 0) (Set.range (MvPolynomial.X (R := ℂ) (σ := Fin 6))) = ⊤ := by
      rw [eq_top_iff]
      intro p hp
      clear hp
      induction p using MvPolynomial.induction_on with
      | C a =>
        exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_C (Fin 6) a)⟩ : ℬ 0)
      | add p q hp hq => exact Subalgebra.add_mem _ hp hq
      | mul_X p n hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨n, rfl⟩)
    have hPV := Proj.iSup_basicOpen_eq_top' 𝒜 (fun e : E => ιS (dualForm e.1))
      (fun e => ⟨1, memS1 _⟩) hadjS
    have hP5 := Proj.iSup_basicOpen_eq_top' ℬ (MvPolynomial.X (R := ℂ) (σ := Fin 6))
      (fun i => ⟨1, MvPolynomial.isHomogeneous_X _ _⟩) hadjR
    let PVh := («def.parameter_space_of_cubics.projective_space_of_forms»).hom
    let P5h := (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom
    have hcovS (y : Proj 𝒜) : ∃ e : E, y ∈ Proj.basicOpen 𝒜 (ιS (dualForm e.1)) :=
      TopologicalSpace.Opens.mem_iSup.mp (by rw [hPV]; trivial)
    have hcovR (y : Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) :
        ∃ i, y ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i) :=
      TopologicalSpace.Opens.mem_iSup.mp (by rw [hP5]; trivial)
    let p1 : pullback PVh P5h ⟶ Proj 𝒜 := pullback.fst PVh P5h
    let p2 : pullback PVh P5h ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
      pullback.snd PVh P5h
    let x' : ↥(pullback PVh P5h) := x
    let z : ↥(Proj 𝒜) := p1 x'
    have hk := (hcovS z).choose_spec
    have hi := (hcovR (p2 x')).choose_spec
    refine ⟨(hcovS z).choose, (hcovR (p2 x')).choose, ?_⟩
    rw [universalCubicChartImmersion_eq_pullback_map]
    dsimp only
    have aux : ∀ {X Y Z : Scheme} (e : X ≅ Y) (m : X ⟶ Z) (w : Z),
        w ∈ Set.range m → w ∈ Set.range (e.inv ≫ m) := by
      rintro _ _ _ e m w ⟨y, rfl⟩
      exact ⟨e.hom y, by rw [← Scheme.Hom.comp_apply, e.hom_inv_id_assoc]⟩
    have aux2 : ∀ {X Y S X' Y' : Scheme} (f : X ⟶ S) (g : Y ⟶ S) (f' : X' ⟶ S) (g' : Y' ⟶ S)
        (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (e₁ : f ≫ 𝟙 S = i₁ ≫ f') (e₂ : g ≫ 𝟙 S = i₂ ≫ g')
        (w : ↥(pullback f' g')), pullback.fst f' g' w ∈ Set.range i₁ →
          pullback.snd f' g' w ∈ Set.range i₂ →
          w ∈ Set.range (pullback.map f g f' g' i₁ i₂ (𝟙 S) e₁ e₂) := by
      intro X Y S X' Y' f g f' g' i₁ i₂ e₁ e₂ w h₁ h₂
      rw [Scheme.Pullback.range_map]
      exact ⟨h₁, h₂⟩
    refine aux _ _ _ (aux2 _ _ _ _ _ _ _ _ _ ?_ ?_)
    · change z ∈ ((Proj.awayι 𝒜 _ (memS1 _) Nat.one_pos).opensRange : Set _)
      rw [Proj.opensRange_awayι]
      exact hk
    · change p2 x' ∈ ((Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (MvPolynomial.X (hcovR (p2 x')).choose)
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ _))
        Nat.one_pos).opensRange : Set _)
      rw [Proj.opensRange_awayι]
      exact hi
