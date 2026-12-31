module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_hom
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_line_twist_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_class_compare
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.eulerFactorComparison
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import TauCeti.Data.Finset.Sort
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct BigOperators
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- For any smooth projective complex variety `F` and rank-`r` vector bundle `N` on `F`, the
canonical localization homomorphism sends the equivariant Euler class of `N` in weight `-1` plus
the trivial line in weight `1` to the product of the weight `-1` algebraic Chern factor at zero
with the image of the weight `1` trivial line Euler class. -/
theorem laurentTensorHom_equivariantEulerClass_neg_pos_trivial
    (F : SmoothProjectiveComplexVariety) (r : ℕ)
    (N : FiniteLocallyFreeSheaf.FixedRank F.scheme r) :
    let : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    let VZ : ({-1, 1} : Finset ℤ) → FiniteLocallyFreeSheaf F.scheme := fun α =>
      if α.1 = -1 then N.1 else FiniteLocallyFreeSheaf.free F.scheme PUnit
    let Vpos : ({1} : Finset ℤ) → FiniteLocallyFreeSheaf F.scheme := fun _ =>
      FiniteLocallyFreeSheaf.free F.scheme PUnit
    laurentTensorHom (ComplexPoint F.over) (equivariantEulerClass F (by decide) VZ) =
      masterNormalFactorZNeg (ComplexPoint F.over) r
        (fun i => algebraicBundleChernClass F.over r N ℂ
          (i.cast (congrArg (· + 1) (Module.finrank_fin_fun (R := ℂ) (n := r)).symm))) 0 *
      laurentTensorHom (ComplexPoint F.over)
        (equivariantEulerClass F (by decide) Vpos) := by
  dsimp only
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  let VZ : ({-1, 1} : Finset ℤ) → FiniteLocallyFreeSheaf F.scheme := fun α =>
    if α.1 = -1 then N.1 else FiniteLocallyFreeSheaf.free F.scheme PUnit
  let Vpos : ({1} : Finset ℤ) → FiniteLocallyFreeSheaf F.scheme := fun _ =>
    FiniteLocallyFreeSheaf.free F.scheme PUnit
  have hW : (0 : ℤ) ∉ ({-1, 1} : Finset ℤ) := by decide
  have hWpos : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  let rN : ℕ := N.1.rank (genericPoint F.scheme)
  let N' : FiniteLocallyFreeSheaf.FixedRank F.over.left rN :=
    ⟨N.1, isConstantRank_rank_genericPoint N.1⟩
  let H : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let c : ℕ → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ := fun i =>
    DirectSum.of H (2 * i)
      ((algebraicBundleSingularChernCharacter F.over rN N' ℂ).1 i)
  let negTensor : LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing (ComplexPoint F.over) ℂ :=
    ∑ i ∈ Finset.range (rN + 1),
      LaurentPolynomial.T ((rN - i : ℕ) : ℤ) ⊗ₜ[ℂ] ((((-1 : ℤ) : ℂ) ^ (rN - i)) • c i)
  let posTensor : LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing (ComplexPoint F.over) ℂ :=
    equivariantEulerClass F hWpos Vpos
  have hpos_eq :
      posTensor =
        LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
    change equivariantEulerClass F hWpos Vpos = _
    rw [equivariantEulerClass_free_singleton F 1 hWpos, QRR.equivariantEulerFactor_def]
    simp
  have hpos_laurent :
      gradedBundleEquivariantEulerClass F {1} Vpos =
        (LaurentPolynomial.T 1 :
          LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) := by
    apply LaurentPolynomial.ext
    intro p
    rw [← laurentTensorCoeff_equivariantEulerClass F hWpos Vpos p]
    change TauCeti.laurentTensorCoeff ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
      posTensor p = _
    rw [hpos_eq, TauCeti.laurentTensorCoeff_T_tmul, Finsupp.single_apply]
    have hT :
        (LaurentPolynomial.T 1 :
            LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) =
          LaurentPolynomial.C (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) *
            LaurentPolynomial.T 1 := by
      rw [map_one, one_mul]
    rw [hT, LaurentPolynomial.coeff_C_mul_T]
  have hsort :
      (Finset.univ : Finset ({-1, 1} : Finset ℤ)).sort (· ≤ ·) =
        [⟨-1, by decide⟩, ⟨1, by decide⟩] := by
    have huniv : (Finset.univ : Finset ({-1, 1} : Finset ℤ)) =
        {⟨-1, by decide⟩, ⟨1, by decide⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, true_iff]
      exact (Finset.mem_insert.mp hx).imp id Finset.mem_singleton.mp
    rw [huniv]
    exact Finset.sort_pair (r := (· ≤ ·)) (by decide) (by decide)
  have hgraded_eq :
      gradedBundleEquivariantEulerClass F {-1, 1} VZ =
        (∑ i ∈ Finset.range (rN + 1),
          LaurentPolynomial.C ((((-1 : ℤ) : ℂ) ^ (rN - i)) • c i) *
            LaurentPolynomial.T ((rN - i : ℕ) : ℤ)) *
        (LaurentPolynomial.T 1 :
          LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) := by
    rw [gradedBundleEquivariantEulerClass_list_prod, hsort]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h1 : VZ ⟨-1, by decide⟩ = N.1 := by simp [VZ]
    have h2 : VZ ⟨1, by decide⟩ = FiniteLocallyFreeSheaf.free F.scheme PUnit := by simp [VZ]
    rw [h1, h2]
    congr 1
    rw [← hpos_laurent, gradedBundleEquivariantEulerClass_singleton_one]
  have hcoeff_add :
      ∀ (x y : LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) (m : ℤ),
        (x + y).coeff m = x.coeff m + y.coeff m := fun _ _ _ => rfl
  have hcoeff_sum :
      ∀ (s : Finset ℕ)
        (f : ℕ → LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) (m : ℤ),
        (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
    intro s f m
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hcoeff_add, ih]
  have heuler_eq : equivariantEulerClass F hW VZ = negTensor * posTensor := by
    apply (TauCeti.laurentTensorCoeff ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)).injective
    apply Finsupp.ext
    intro p
    rw [laurentTensorCoeff_equivariantEulerClass F hW VZ p, hgraded_eq, Finset.sum_mul,
      hcoeff_sum]
    rw [hpos_eq]
    dsimp only [negTensor]
    have hcoeff_tensor_sum :
        ∀ (s : Finset ℕ)
          (f : ℕ → LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
          TauCeti.laurentTensorCoeff ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
              (∑ i ∈ s, f i) p =
            ∑ i ∈ s, TauCeti.laurentTensorCoeff ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
              (f i) p := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, Finsupp.add_apply, ih]
    rw [Finset.sum_mul, hcoeff_tensor_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← LaurentPolynomial.T_add, LaurentPolynomial.coeff_C_mul_T]
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add, mul_one,
      TauCeti.laurentTensorCoeff_T_tmul, Finsupp.single_apply]
  have hneg_map :
      laurentTensorHom (ComplexPoint F.over) negTensor =
        masterNormalFactorZNeg (ComplexPoint F.over) rN
          (fun i : Fin (rN + 1) => c i.1) 0 := by
    dsimp only [negTensor]
    rw [map_sum]
    rw [(embedOrdinaryToLocalized_spec).2.1 (ComplexPoint F.over) rN
      (fun i : Fin (rN + 1) => c i.1) 0]
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range.mp hi, ↓reduceDIte]
    have hsplit :
        (LaurentPolynomial.T ((rN - i : ℕ) : ℤ) : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
            (((((-1 : ℤ) : ℂ) ^ (rN - i)) • c i)) =
          ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] c i) *
            (((-LaurentPolynomial.T 1 : LaurentPolynomial ℂ) ^ (rN - i)) ⊗ₜ[ℂ]
              (1 : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      have hpow : (-LaurentPolynomial.T 1 : LaurentPolynomial ℂ) ^ (rN - i) =
          (((-1 : ℤ) : ℂ) ^ (rN - i)) • LaurentPolynomial.T ((rN - i : ℕ) : ℤ) := by
        rw [show (-LaurentPolynomial.T 1 : LaurentPolynomial ℂ) =
            ((-1 : ℤ) : ℂ) • LaurentPolynomial.T 1 by simp]
        rw [smul_pow, LaurentPolynomial.T_pow, mul_one]
      rw [hpow, TensorProduct.smul_tmul]
    rw [hsplit, map_mul, laurentTensorHom_ordinary, laurentTensorHom_tmul,
      map_one, mul_one, map_pow, map_neg, laurentLambdaHom_T_one]
    simp only [Int.cast_zero, zero_smul, add_zero]
  have hrN : rN = r :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff N.1 r).mp N.2 (genericPoint F.scheme)
  have hrank_eq : ∀ {r₁ r₂ : ℕ} (h : r₁ = r₂)
      (E₁ : FiniteLocallyFreeSheaf.FixedRank F.over.left r₁)
      (E₂ : FiniteLocallyFreeSheaf.FixedRank F.over.left r₂),
      E₁.1 = E₂.1 →
      masterNormalFactorZNeg (ComplexPoint F.over) r₁
        (fun i => DirectSum.of H (2 * i.1)
          ((algebraicBundleSingularChernCharacter F.over r₁ E₁ ℂ).1 i.1)) 0 =
      masterNormalFactorZNeg (ComplexPoint F.over) r₂
        (fun i => DirectSum.of H (2 * i.1)
          ((algebraicBundleSingularChernCharacter F.over r₂ E₂ ℂ).1 i.1)) 0 := by
    intro r₁ r₂ h E₁ E₂ hE
    subst h
    cases E₁
    cases E₂
    dsimp at hE
    subst hE
    rfl
  rw [heuler_eq, map_mul, hneg_map]
  congr 1
  exact (hrank_eq hrN N' N rfl).trans (masterNormalFactorZNeg_singular_eq_algebraic F r N 0)

/-- For a smooth integral centre Z of codimension r at least two in a smooth projective complex
variety X, the equivariant Euler class of N(Z/X) of weight −1 plus the trivial line of weight 1
localizes to the product of the negative and positive master centre Chern factors at zero. -/
theorem masterCenterLocalizedEuler_proof :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
      [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
      (r : ℕ) (hr : 2 ≤ r)
      (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)),
      let centre := masterCenterNormalData X I r hr hcodim
      let Z : SmoothProjectiveComplexVariety := centre.1
      let VZ : ({-1, 1} : Finset ℤ) → FiniteLocallyFreeSheaf Z.scheme := fun α =>
        if α.1 = -1 then centre.2.2.2.2.2.2.1.1 else FiniteLocallyFreeSheaf.free Z.scheme PUnit
      IsLocalizedLaurentClass (ComplexPoint Z[X.over, I])
          (equivariantEulerClass Z (by decide) VZ)
          (masterNormalFactorZNeg (ComplexPoint Z[X.over, I]) r
            (centerNormalChernClass X I r hcodim) 0 * masterNormalFactorZPos X.over I 0) := by
  intro X I _ _ r hr hcodim
  dsimp only
  let : MulAction ℂˣ (ComplexPoint Z[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over, I])
  refine (isLocalizedLaurentClass_iff_eq (ComplexPoint Z[X.over, I])
    (equivariantEulerClass (masterCenterNormalData X I r hr hcodim).1 (by decide)
      (fun α : ({-1, 1} : Finset ℤ) =>
        if α.1 = -1 then (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.1.1
        else FiniteLocallyFreeSheaf.free (masterCenterNormalData X I r hr hcodim).1.scheme PUnit))
    (masterNormalFactorZNeg (ComplexPoint Z[X.over, I]) r
      (centerNormalChernClass X I r hcodim) 0 * masterNormalFactorZPos X.over I 0)).mpr ?_
  have hmain := laurentTensorHom_equivariantEulerClass_neg_pos_trivial
    (masterCenterNormalData X I r hr hcodim).1 r
    (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.1
  have hpos_map :
      laurentTensorHom (ComplexPoint Z[X.over, I])
          (equivariantEulerClass (masterCenterNormalData X I r hr hcodim).1 (by decide)
            (fun _ : ({1} : Finset ℤ) =>
              FiniteLocallyFreeSheaf.free (masterCenterNormalData X I r hr hcodim).1.scheme PUnit)) =
        masterNormalFactorZPos X.over I 0 :=
    (isLocalizedLaurentClass_iff_eq (ComplexPoint Z[X.over, I])
      (equivariantEulerClass (masterCenterNormalData X I r hr hcodim).1 (by decide)
        (fun _ : ({1} : Finset ℤ) =>
          FiniteLocallyFreeSheaf.free (masterCenterNormalData X I r hr hcodim).1.scheme PUnit))
      (masterNormalFactorZPos X.over I 0)).mp
      (isLocalizedLaurentClass_masterNormalFactorZPos X I r hr hcodim)
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Z[X.over, I] r
    (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.1
  have hchern := centerNormalChernClass_eq_algebraicBundleChernClass X I r hr hcodim
    (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.1
    (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.2.1 a
  have hneg_eq :
      masterNormalFactorZNeg (ComplexPoint Z[X.over, I]) r
          (fun i => algebraicBundleChernClass Z[X.over, I] r
            (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.1 ℂ
            (i.cast (congrArg (· + 1) (Module.finrank_fin_fun (R := ℂ) (n := r)).symm))) 0 =
        masterNormalFactorZNeg (ComplexPoint Z[X.over, I]) r
          (centerNormalChernClass X I r hcodim) 0 :=
    congrArg (fun ch => masterNormalFactorZNeg (ComplexPoint Z[X.over, I]) r ch 0) hchern.symm
  exact hmain.trans (congrArg₂ (· * ·) hneg_eq hpos_map)

end HodgeAtoms
