module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper

@[expose] public section

open AlgebraicGeometry CategoryTheory Module.Grassmannian Module.Grassmannian.ChartAlgebra

namespace HodgeAtoms

/-- The Grassmannian of two-dimensional subspaces of a six-dimensional complex vector space is
smooth of relative dimension eight over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.grassmannian_relative_dimension_eight"]
theorem grassmannian_relative_dimension_eight
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by rw [hV]; decide)
    SmoothOfRelativeDimension 8
      (Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)) := by
  have : Module.Finite ℂ V := Module.finite_of_finrank_pos (by rw [hV]; decide)
  change SmoothOfRelativeDimension 8
    (Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2))
  rw [hV]
  change SmoothOfRelativeDimension 8 (toSpec ℂ V 4)
  let b : Module.Basis (Fin 6) ℂ V := Module.finBasisOfFinrankEq ℂ V hV
  let J := {y : Fin 4 → Fin 6 // Function.Injective y}
  let 𝒰 : (scheme ℂ V 4).OpenCover :=
    Scheme.Cover.mkOfCovers J _
      (fun σ ↦ chartι ℂ (fun j ↦ b (σ.1 j)))
      (by
        intro z
        obtain ⟨y, hy⟩ := exists_mem_range_chartι_comp (⇑b) b.span_eq z
        have hinj : Function.Injective y := by
          intro i j hij
          by_contra hne
          let xdeg : Fin 4 → V := fun t ↦ b (y t)
          have hxij : xdeg i = xdeg j := congrArg b hij
          have hi : universalLinearMap ℂ xdeg (xdeg i) i = 1 := by
            simp [universalLinearMap_apply_self, Pi.single_eq_same]
          have hne' : j ≠ i := fun h ↦ hne h.symm
          have hj : universalLinearMap ℂ xdeg (xdeg j) i = 0 := by
            simp [universalLinearMap_apply_self]
            intro hij
            exact (hne hij).elim
          have h10 : (1 : ChartAlgebra ℂ xdeg) = 0 := by
            have hsame : universalLinearMap ℂ xdeg (xdeg i) i =
                universalLinearMap ℂ xdeg (xdeg j) i := by rw [hxij]
            rw [hi, hj] at hsame
            exact hsame
          have hsub : Subsingleton (ChartAlgebra ℂ xdeg) := by
            refine ⟨fun a c ↦ ?_⟩
            have ha : a = 0 := by rw [← mul_one a, h10, mul_zero]
            have hc : c = 0 := by rw [← mul_one c, h10, mul_zero]
            rw [ha, hc]
          have hempty : IsEmpty (PrimeSpectrum (ChartAlgebra ℂ xdeg)) :=
            (PrimeSpectrum.isEmpty_iff_subsingleton).2 hsub
          obtain ⟨p, _⟩ := hy
          exact IsEmpty.elim hempty p
        obtain ⟨p, hp⟩ := hy
        exact ⟨⟨y, hinj⟩, p, hp⟩)
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 8) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 8))
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 8) 𝒰]
  intro σ
  dsimp [𝒰, Scheme.Cover.mkOfCovers]
  rw [chartι_toSpec, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 8)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  set_option backward.isDefEq.respectTransparency false in
    change RingHom.IsStandardSmoothOfRelativeDimension 8
      (algebraMap ℂ (ChartAlgebra ℂ (fun j ↦ b (σ.1 j))))
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let y : Fin 4 → Fin 6 := σ.1
  have hy : Function.Injective y := σ.2
  let s : Finset (Fin 6) := Finset.image y Finset.univ
  have hs : s.card = 4 := by
    rw [show s = Finset.image y Finset.univ from rfl, Finset.card_image_of_injective _ hy,
      Finset.card_univ, Fintype.card_fin]
  have hc : (Finset.univ \ s).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hs]
  let eR : Fin 4 ≃ {a // a ∈ s} :=
    (Equiv.ofInjective y hy).trans
      { toFun := fun z ↦ ⟨z.1, by
          obtain ⟨i, hi⟩ := z.2
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩⟩
        invFun := fun a ↦ ⟨a.1, by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.1 a.2
          exact ⟨i, hi⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  let eC : Fin 2 ≃ {a // a ∈ Finset.univ \ s} := (Finset.equivFinOfCardEq hc).symm
  let eNot : {a // a ∈ Finset.univ \ s} ≃ {a // ¬ a ∈ s} :=
    Equiv.subtypeEquivRight fun a ↦ by simp [Finset.mem_sdiff, Finset.mem_univ]
  let eqv : Fin 2 ⊕ Fin 4 ≃ Fin 6 :=
    ((eC.sumCongr eR).trans (Equiv.sumComm _ _)).trans
      (((Equiv.refl _).sumCongr eNot).trans (Equiv.sumCompl (fun a ↦ a ∈ s)))
  let b' : Module.Basis (Fin 2 ⊕ Fin 4) ℂ V := b.reindex eqv.symm
  let x : Fin 4 → V := fun j ↦ b (y j)
  have hb'r (j : Fin 4) : b' (Sum.inr j) = x j := by
    simp only [b', Module.Basis.reindex_apply, x]
    congr 1
  let P := MvPolynomial (Fin 2 × Fin 4) ℂ
  let coeff : Fin 2 ⊕ Fin 4 → Fin 4 → P := fun
    | Sum.inl l => fun j ↦ MvPolynomial.X (l, j)
    | Sum.inr t => Pi.single t 1
  let ψ : V →ₗ[ℂ] Fin 4 → P := b'.constr ℂ coeff
  have hψr (j : Fin 4) : ψ (x j) = Pi.single j 1 := by
    rw [← hb'r]
    simp [ψ, coeff]
  let toP : ChartAlgebra ℂ x →ₐ[ℂ] P := (homEquiv ℂ x).symm ⟨ψ, hψr⟩
  let toC : P →ₐ[ℂ] ChartAlgebra ℂ x :=
    MvPolynomial.aeval fun pq ↦ universalLinearMap ℂ x (b' (Sum.inl pq.1)) pq.2
  have hPC : toP.comp toC = AlgHom.id ℂ P := by
    refine MvPolynomial.algHom_ext fun q ↦ ?_
    obtain ⟨l, j⟩ := q
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    have hX : toC (MvPolynomial.X (l, j)) =
        universalLinearMap ℂ x (b' (Sum.inl l)) j := by
      dsimp only [toC]
      rw [MvPolynomial.aeval_X]
    rw [hX, homEquiv_symm_apply_universalLinearMap]
    rw [show ψ (b' (Sum.inl l)) = coeff (Sum.inl l) from b'.constr_basis ℂ coeff (Sum.inl l)]
  have hCP : toC.comp toP = AlgHom.id ℂ (ChartAlgebra ℂ x) := by
    refine hom_ext ℂ x fun m j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, homEquiv_symm_apply_universalLinearMap]
    let L1 : V →ₗ[ℂ] ChartAlgebra ℂ x :=
      (LinearMap.proj j).comp (universalLinearMap ℂ x)
    let L2 : V →ₗ[ℂ] ChartAlgebra ℂ x :=
      toC.toLinearMap.comp ((LinearMap.proj j).comp ψ)
    have hL : L1 = L2 := by
      refine b'.ext fun t ↦ ?_
      cases t with
      | inl l =>
          simp only [L1, L2, LinearMap.comp_apply, LinearMap.proj_apply]
          rw [show ψ (b' (Sum.inl l)) = coeff (Sum.inl l) from
            b'.constr_basis ℂ coeff (Sum.inl l)]
          have hcoeff : coeff (Sum.inl l) j = MvPolynomial.X (l, j) := rfl
          rw [hcoeff, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X]
      | inr t =>
          simp only [L1, L2, LinearMap.comp_apply, LinearMap.proj_apply]
          rw [show ψ (b' (Sum.inr t)) = coeff (Sum.inr t) from
            b'.constr_basis ℂ coeff (Sum.inr t)]
          dsimp only [coeff]
          rw [hb'r, universalLinearMap_apply_self]
          by_cases ht : t = j
          · subst ht
            rw [Pi.single_eq_same, Pi.single_eq_same, AlgHom.toLinearMap_apply, map_one]
          · rw [Pi.single_eq_of_ne (Ne.symm ht), Pi.single_eq_of_ne (Ne.symm ht),
              AlgHom.toLinearMap_apply, map_zero]
    exact (DFunLike.congr_fun hL m).symm
  let e : P ≃ₐ[ℂ] ChartAlgebra ℂ x := AlgEquiv.ofAlgHom toC toP hCP hPC
  have : Algebra.IsStandardSmoothOfRelativeDimension 8 ℂ P := by
    have hcard : Nat.card (Fin 2 × Fin 4) = 8 := by
      simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    exact hcard ▸ Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ (Fin 2 × Fin 4)
  simpa [x, y] using
    (Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 8) e)

end HodgeAtoms
