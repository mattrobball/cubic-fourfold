module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.symmetric_algebra_restriction_eval_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.symmetric_algebra_rank_two_eval_line_eq_zero_iff
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

public section

namespace HodgeAtoms

universe u

/-- For a homogeneous form `F` of degree `d`, its coordinate polynomial evaluated along
`x + T y` vanishes if and only if the restriction of `F` to `W` (the symmetric-algebra lift
over `𝕜` of the generators composed with `L`) vanishes, assuming moreover that `W` is free
of rank two with basis `e` and `X = e 0`, `Y = e 1`. -/
@[blueprint "symmetric_algebra_restriction_eval_line_eq_zero_iff"]
theorem symmetricAlgebraRestrictionEvalLineEqZeroIff
    {𝕜 : Type u} [CommRing 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 V)
    (d : ℕ)
    (F : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 (Module.Dual 𝕜 V) d)
    {A : Type u} [CommRing A] [Algebra 𝕜 A]
    {W : Type u} [AddCommGroup W] [Module A W]
    (L : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual A W)
    (X Y : W) (x y : ι → A)
    (hX : ∀ i, L (b.dualBasis i) X = x i)
    (hY : ∀ i, L (b.dualBasis i) Y = y i)
    (e : Module.Basis (Fin 2) A W) (hXe : X = e 0) (hYe : Y = e 1) :
    MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 A))
        (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis F) = 0 ↔
      SymmetricAlgebra.lift (R := 𝕜)
        ((SymmetricAlgebra.ι A (Module.Dual A W)).restrictScalars 𝕜 ∘ₗ L) F = 0 := by
  subst hXe
  subst hYe
  have hRhom : SymmetricAlgebra.lift (R := 𝕜)
        ((SymmetricAlgebra.ι A (Module.Dual A W)).restrictScalars 𝕜 ∘ₗ L) F ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Module.Dual A W) d := by
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hF
    induction hF using Submodule.span_induction with
    | mem p hp =>
        obtain ⟨l, hl, rfl⟩ := hp
        have hprod : SymmetricAlgebra.lift (R := 𝕜)
              ((SymmetricAlgebra.ι A (Module.Dual A W)).restrictScalars 𝕜 ∘ₗ L)
              ((l.map (SymmetricAlgebra.ι 𝕜 (Module.Dual 𝕜 V))).prod) =
            ((l.map L).map (SymmetricAlgebra.ι A (Module.Dual A W))).prod := by
          simp only [map_list_prod, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
            LinearMap.restrictScalars_apply, List.map_map, Function.comp_def]
        rw [hprod]
        have hmem := TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule A
          (Module.Dual A W) (l.map L)
        rwa [List.length_map, hl] at hmem
    | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
    | add x y _ _ ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
    | smul r x _ ih =>
        rw [map_smul]
        exact ((TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Module.Dual A W) d).restrictScalars
          𝕜).smul_mem r ih
  have h1 := symmetricAlgebraRestrictionEvalLine b F L (e 0) (e 1) x y hX hY
  have h2 := symmetricAlgebraRankTwoEvalLineEqZeroIff e d
    (SymmetricAlgebra.lift (R := 𝕜)
      ((SymmetricAlgebra.ι A (Module.Dual A W)).restrictScalars 𝕜 ∘ₗ L) F) hRhom
  rw [← h1]
  exact h2

end HodgeAtoms
