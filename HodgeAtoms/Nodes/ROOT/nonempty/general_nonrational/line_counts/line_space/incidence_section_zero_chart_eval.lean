module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.affine_pullback_form_section_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.symmetric_algebra_restriction_eval_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.tautological_chart_point_pullback_square
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffinePullbackSections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u

/-- If the pulled-back section vanishes at a chart point whose tautological submodule contains
the coordinate vectors `x` and `y`, then the polynomial restriction to `x + T y` vanishes. -/
@[blueprint "incidence_section_zero_chart_eval"]
theorem incidenceSection_zero_chartEval
    {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]
    (hV : 2 ≤ Module.finrank 𝕜 V)
    (d : ℕ)
    (F : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 (Module.Dual 𝕜 V) d)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 V)
    (Fpoly : MvPolynomial ι 𝕜)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F)
    {B : Type u} [CommRing B] [Algebra 𝕜 B] (x y : ι → B)
    (N' : Module.Grassmannian B (B ⊗[𝕜] V) (Module.finrank 𝕜 V - 2))
    {a : Fin (Module.finrank 𝕜 V - 2) → V}
    (hmem : N' ∈ Module.Grassmannian.chart B (fun i ↦ (1 : B) ⊗ₜ[𝕜] a i))
    (hx : (∑ i, x i ⊗ₜ[𝕜] b i) ∈ N'.toSubmodule)
    (hy : (∑ i, y i ⊗ₜ[𝕜] b i) ∈ N'.toSubmodule)
    (hvan :
      letI : Module.Finite 𝕜 V := Module.finite_of_finrank_pos (by omega)
      (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N')).map
        (formSection (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)) V
          (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV)
          (SheafOfModules.Submodule.ι _) d F hF) = 0) :
    MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 B))
      (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly = 0 := by
  have : Module.Finite 𝕜 V := Module.finite_of_finrank_pos (by omega)
  have : Module.Free 𝕜 V := Module.Free.of_basis b
  have : Module.Projective 𝕜 V := Module.Projective.of_free
  have : Module.Finite B (B ⊗[𝕜] V) := Module.Finite.base_change 𝕜 B V
  have : Module.Projective B (B ⊗[𝕜] V) := Module.Projective.tensorProduct
  set G := Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)
  set S := Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV
  have hS : Scheme.Modules.isFiniteLocallyFree G S :=
    (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
      𝕜 V hV _ (fun _ => rfl)).choose_spec.1.choose
  set E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf G := ⟨S, hS⟩
  set structureMap := Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)
  set inc : S ⟶ (Scheme.Modules.pullback structureMap).obj
      (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)) :=
    SheafOfModules.Submodule.ι _
  obtain ⟨eS, eT, hsq, heT⟩ :=
    tautologicalRankTwo_chartPoint_pullback_square hV N' hmem
  have : Module.Finite B N'.toSubmodule := Module.Grassmannian.finite_toSubmodule N'
  have : Module.Projective B N'.toSubmodule := Module.Grassmannian.projective_toSubmodule N'
  have heval :=
    affinePullbackFormSectionEval structureMap E inc d F hF
      N'.toSchemeHom (Module.Grassmannian.toSchemeHom_toSpec N') N'.toSubmodule eS eT hsq heT
  rw [hvan] at heval
  set DualW : ModuleCat.{u} (CommRingCat.of B) :=
    ModuleCat.of (CommRingCat.of B) (Module.Dual B N'.toSubmodule)
  set L : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual B N'.toSubmodule :=
    { toFun := fun ℓ => (Module.Dual.baseChange B ℓ).comp N'.toSubmodule.subtype
      map_add' := fun ℓ μ => by ext z; simp
      map_smul' := fun c ℓ => by
        ext z
        simp }
  set restrF : SymmetricAlgebra B (Module.Dual B N'.toSubmodule) :=
    SymmetricAlgebra.lift (R := 𝕜)
      ((SymmetricAlgebra.ι B (Module.Dual B N'.toSubmodule)).restrictScalars 𝕜 ∘ₗ L) F with hrestrF
  have hrestr_mem :
      ∀ G : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 V),
        G ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 (Module.Dual 𝕜 V) d →
        SymmetricAlgebra.lift (R := 𝕜)
            ((SymmetricAlgebra.ι B (Module.Dual B N'.toSubmodule)).restrictScalars 𝕜 ∘ₗ L) G ∈
          TauCeti.SymmetricAlgebra.homogeneousSubmodule B (Module.Dual B N'.toSubmodule) d := by
    intro G hG
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hG
    induction hG using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨l, hl, rfl⟩ := ht
      rw [map_list_prod]
      subst hl
      simp only [List.map_map, Function.comp_def, SymmetricAlgebra.lift_ι_apply,
        LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      have hmem' := TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule B
        (Module.Dual B N'.toSubmodule) (l.map L)
      simpa only [List.map_map, Function.comp_def, List.length_map] using hmem'
    | zero => simp
    | add t₁ t₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r t _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ ih
  set SB := Spec (CommRingCat.of B)
  set sec := (tilde.toOpen (DualW.symmetricPower d) ⊤).hom ⟨restrF, hrestr_mem F hF⟩
  set eIso := TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d DualW
  -- Absorb a zero arrow in any category with zero morphisms.
  have comp_zero_comp {C : Type (u + 1)} [Category.{u} C] [HasZeroMorphisms C]
      {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
      f ≫ (0 : X ⟶ Y) ≫ g = 0 := by
    rw [CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
  -- RHS of `heval` vanishes because its LHS is `inv ≫ 0 ≫ rest`.
  have hR0 :
      (Scheme.Modules.unitHomEquivTop
          (tilde (DualW.symmetricPower d))).symm sec ≫ eIso.hom = 0 :=
    heval.symm.trans (comp_zero_comp _ _)
  -- Cancel the final affine iso.
  have hunit :
      (Scheme.Modules.unitHomEquivTop
          (tilde (DualW.symmetricPower d))).symm sec =
        (0 : (show SB.Modules from SheafOfModules.unit SB.ringCatSheaf) ⟶
          tilde (DualW.symmetricPower d)) := by
    refine (Iso.cancel_iso_hom_right _ _ eIso).1 ?_
    exact hR0.trans (CategoryTheory.Limits.zero_comp (f := eIso.hom)).symm
  have hsec0 : sec = 0 := by
    refine Eq.trans (Equiv.apply_symm_apply
        (Scheme.Modules.unitHomEquivTop
          (tilde (DualW.symmetricPower d))) sec).symm ?_
    refine Eq.trans (congrArg
        (Scheme.Modules.unitHomEquivTop
          (tilde (DualW.symmetricPower d))) hunit) ?_
    exact AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero _
  have hlift0 : restrF = 0 := by
    have h := congrArg (tilde.isoTop (DualW.symmetricPower d)).inv.hom hsec0
    have h' :=
      (Stacks.AlgebraicGeometry.tilde.isoTop_inv_toOpen (DualW.symmetricPower d) ⟨restrF, hrestr_mem F hF⟩).symm.trans h
    simpa [map_zero, sec] using congrArg Subtype.val h'
  set X : N'.toSubmodule := ⟨∑ i, x i ⊗ₜ[𝕜] b i, hx⟩
  set Y : N'.toSubmodule := ⟨∑ i, y i ⊗ₜ[𝕜] b i, hy⟩
  have hX : ∀ i, L (b.dualBasis i) X = x i := by
    intro i
    change (Module.Dual.baseChange B (b.dualBasis i)).comp N'.toSubmodule.subtype X = x i
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, X]
    simp only [map_sum]
    simp only [Module.Dual.baseChange_apply_tmul, Module.Basis.dualBasis_apply_self]
    simp [Finset.sum_ite_eq']
  have hY : ∀ i, L (b.dualBasis i) Y = y i := by
    intro i
    change (Module.Dual.baseChange B (b.dualBasis i)).comp N'.toSubmodule.subtype Y = y i
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, Y]
    simp only [map_sum]
    simp only [Module.Dual.baseChange_apply_tmul, Module.Basis.dualBasis_apply_self]
    simp [Finset.sum_ite_eq']
  have hline :=
    symmetricAlgebraRestrictionEvalLine b F L X Y x y hX hY
  -- hline : lift (ev) (lift L F) = eval Fpoly; rewrite via restrF = 0.
  have hline0 :
      SymmetricAlgebra.lift (R := B)
          ({ toFun := fun φ ↦ Polynomial.C (φ X) + Polynomial.C (φ Y) * Polynomial.X,
              map_add' := by
                intro φ μ
                simp only [LinearMap.add_apply, map_add]
                ring,
              map_smul' := by
                intro c φ
                simp only [LinearMap.smul_apply, smul_eq_mul, map_mul,
                  Polynomial.smul_eq_C_mul, mul_add, mul_assoc, RingHom.id_apply] } :
            Module.Dual B N'.toSubmodule →ₗ[B] Polynomial B)
          restrF =
        MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 B))
          (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)
          (SymmetricAlgebra.equivMvPolynomial b.dualBasis F) := by
    simpa [restrF] using hline
  rw [hlift0, map_zero] at hline0
  rw [hFpoly, ← hline0]

end HodgeAtoms
