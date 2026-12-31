module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.RestrictMeromorphic
public import StacksFrontier.RingTheory.Flat.HenselianFlatFiniteColimit
public import Oka.Topology.Sheaves.Stalks
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.graph_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.minor_pair_of_linearIndependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_algebra_lift_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_algebra_lift_coordinates_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_power_three_basis_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.chart_vertical_submodule_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.chart_form_section_coefficients_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.basis_of_ringEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.basis_stalk_repr_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.dual_number_eval_coeff_snd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.closed_point_residue_field_equiv_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.closed_point_residue_field_equiv_base_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.lift_mem_homogeneousSubmodule_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_power_three_map_eq_zero

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

local notation "BinaryPolynomial" => MvPolynomial (Fin 2) ℂ


/-- Coordinate polynomial package for the lifted homogeneous cubic on a fixed chart. -/
structure FanoSectionPrep
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 6) ℂ V)
    (Fpoly : MvPolynomial (Fin 6) ℂ)
    {A : Type} [CommRing A] [Algebra ℂ A]
    {M : Type} [AddCommGroup M] [Module A M]
    (wA : Module.Basis (Fin 2) A M)
    (LA : Module.Dual ℂ V →ₗ[ℂ] Module.Dual A M)
    (restrFA : SymmetricAlgebra A (Module.Dual A M))
    (gℂ : A →+* ℂ) where
  P : MvPolynomial (Fin 2) A
  hP_hom : P.IsHomogeneous 3
  linPoly : Fin 6 → MvPolynomial (Fin 2) A
  hP_eval : P = MvPolynomial.aeval linPoly Fpoly
  hlinPoly_C : ∀ k : Fin 6,
    MvPolynomial.map gℂ (linPoly k) =
      ∑ j : Fin 2, MvPolynomial.C (gℂ (LA (b.dualBasis k) (wA j))) *
        MvPolynomial.X j
  hlinPoly_dual : ∀ (g : A →+* DualNumber ℂ) (k : Fin 6),
    MvPolynomial.map g (linPoly k) =
      ∑ j : Fin 2, MvPolynomial.C (g (LA (b.dualBasis k) (wA j))) *
        MvPolynomial.X j
  hP_def : P = SymmetricAlgebra.equivMvPolynomial wA.dualBasis restrFA

/-- Coordinate polynomial package for the lifted homogeneous cubic on a fixed chart. -/
@[blueprint "fano_graph_section_prepare"]
noncomputable def fano_graph_section_prepare
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 6) ℂ V)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (Fpoly : MvPolynomial (Fin 6) ℂ)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F)
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3)
    {A : Type} [CommRing A] [Algebra ℂ A]
    {M : Type} [AddCommGroup M] [Module A M]
    (wA : Module.Basis (Fin 2) A M)
    (LA : Module.Dual ℂ V →ₗ[ℂ] Module.Dual A M)
    (gℂ : A →+* ℂ)
    (restrFA : SymmetricAlgebra A (Module.Dual A M))
    (hrestrFA_def : restrFA = SymmetricAlgebra.lift (R := ℂ)
      ((SymmetricAlgebra.ι A (Module.Dual A M)).restrictScalars ℂ ∘ₗ LA) F) :
    FanoSectionPrep b Fpoly wA LA restrFA gℂ := by
  classical
  let P : MvPolynomial (Fin 2) A :=
    SymmetricAlgebra.equivMvPolynomial wA.dualBasis restrFA
  let linPoly : Fin 6 → MvPolynomial (Fin 2) A := fun k =>
    SymmetricAlgebra.equivMvPolynomial wA.dualBasis
      (SymmetricAlgebra.ι A (Module.Dual A M) (LA (b.dualBasis k)))
  have hlin_gen : ∀ {S : Type} [CommRing S] (g : A →+* S) (k : Fin 6),
      MvPolynomial.map g (linPoly k) =
        ∑ j : Fin 2, MvPolynomial.C (g (LA (b.dualBasis k) (wA j))) *
          MvPolynomial.X j := by
    intro S _ g k
    change MvPolynomial.map g
      (SymmetricAlgebra.equivMvPolynomial wA.dualBasis
        (SymmetricAlgebra.ι A (Module.Dual A M) (LA (b.dualBasis k)))) = _
    rw [equivMvPolynomial_ι_eq_sum wA (LA (b.dualBasis k))]
    simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  have hrestr_hom : restrFA ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A
      (Module.Dual A M) 3 := by
    rw [hrestrFA_def]
    exact lift_mem_homogeneousSubmodule_base LA 3 hF
  have hP_hom : P.IsHomogeneous 3 :=
    (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff A (Module.Dual A M)
      wA.dualBasis 3 restrFA).mpr hrestr_hom
  have hP_eval : P = MvPolynomial.aeval linPoly Fpoly := by
    have h := symmetric_algebra_lift_coordinates_base b (D := A) (W := M) wA LA F
    rw [hFpoly]
    change SymmetricAlgebra.equivMvPolynomial wA.dualBasis restrFA =
      MvPolynomial.aeval linPoly
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis F)
    rw [hrestrFA_def]
    simpa only [linPoly] using h
  exact {
    P := P
    hP_hom := hP_hom
    linPoly := linPoly
    hP_eval := hP_eval
    hlinPoly_C := hlin_gen (gℂ : A →+* ℂ)
    hlinPoly_dual := fun g k => hlin_gen g k
    hP_def := rfl }
/-- Remaining polynomial and dual-number deformation step of
`fano_graph_form_section_coefficients` on a fixed Grassmannian chart. -/
@[blueprint "fano_graph_section_finish"]
theorem fano_graph_section_finish
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 6) ℂ V)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (Fpoly : MvPolynomial (Fin 6) ℂ)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F)
    (hn : Module.finrank ℂ V - 2 = 4)
    (eC : Fin 2 ⊕ Fin (Module.finrank ℂ V - 2) ≃ Fin 6)
    (aC : Fin (Module.finrank ℂ V - 2) → Fin 2 → ℂ)
    (x_chart : Fin (Module.finrank ℂ V - 2) → V)
    (hx_chart : ∀ i : Fin (Module.finrank ℂ V - 2),
      x_chart i = b (eC (Sum.inr i)))
    (A : Type) [CommRing A] [Algebra ℂ A]
    (eA : Module.Grassmannian.ChartAlgebra ℂ x_chart ≃ₐ[ℂ] A)
    {M : Type} [AddCommGroup M]
    [instModuleM : Module A M]
    (wA : Module.Basis (Fin 2) A M)
    (LA : Module.Dual ℂ V →ₗ[ℂ] Module.Dual A M)
    (hLA_eval_horiz : ∀ (l j : Fin 2),
      LA (b.dualBasis (eC (Sum.inl l))) (wA j) = if j = l then 1 else 0)
    (hLA_eval_vert : ∀ (r0 : Fin (Module.finrank ℂ V - 2)) (j : Fin 2),
      LA (b.dualBasis (eC (Sum.inr r0))) (wA j) =
        -(eA (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart
          (b (eC (Sum.inl j))) r0)))
    (restrFA : SymmetricAlgebra A (Module.Dual A M))
    (gℂ : A →ₐ[ℂ] ℂ)
    (prep : FanoSectionPrep b Fpoly wA LA restrFA (gℂ : A →+* ℂ))
    (coeff : Fin 4 → A)
    (hbmA_coeff : ∀ i : Fin 4,
      coeff i = prep.P.coeff (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val))
    (ψ : V →ₗ[ℂ] (Fin (Module.finrank ℂ V - 2) → ℂ))
    (hψ_inl : ∀ j : Fin 2,
      ψ (b (eC (Sum.inl j))) = fun i => -(aC i j))
    (hψ_inr : ∀ i : Fin (Module.finrank ℂ V - 2),
      ψ (b (eC (Sum.inr i))) = Pi.single i 1)
    (hgℂ_apply : ∀ (m : V) (i : Fin (Module.finrank ℂ V - 2)),
      gℂ (eA (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i)) = ψ m i)
    (hgℂ_coeff : ∀ i : Fin 4,
      gℂ (coeff i) = 0)
    (G : Scheme) (x : G)
    (c : Fin 4 → G.presheaf.stalk x)
    (r : IsLocalRing.ResidueField (G.presheaf.stalk x) ≃+* ℂ)
    (χA : A →+* G.presheaf.stalk x)
    (hframe_germ : ∀ i : Fin 4,
      c i = χA (coeff i))
    (Dloc : Type*) [CommRing Dloc]
    [instAlgebraDloc : Algebra A Dloc]
    (y : PrimeSpectrum A)
    [instLocDloc : IsLocalization y.asIdeal.primeCompl Dloc]
    (hy_asIdeal : y.asIdeal = RingHom.ker (gℂ : A →+* ℂ))
    (toDlocEquiv : G.presheaf.stalk x ≃+* Dloc)
    (htoDloc_χ : ∀ a : A, toDlocEquiv (χA a) = algebraMap A Dloc a)
    (hχ_eval : ∀ a : A,
      r (IsLocalRing.residue (G.presheaf.stalk x) (χA a)) = gℂ a) :
    let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 :=
      (Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr hn.symm)).trans eC
    let a : Fin 4 → Fin 2 → ℂ := fun i => aC (finCongr hn.symm i)
    let v : Fin 6 → BinaryPolynomial :=
      Sum.elim MvPolynomial.X (Matrix.toMvPolynomial (Matrix.of a)) ∘ e.symm
    MvPolynomial.aeval v Fpoly = 0 ∧
    ∀ w : Fin 4 → Fin 2 → ℂ,
      let δ : Fin 6 → BinaryPolynomial :=
        Sum.elim (fun _ => 0) (Matrix.toMvPolynomial (Matrix.of w)) ∘ e.symm
      ∃ φ : G.presheaf.stalk x →+* DualNumber ℂ,
        (∀ z, (φ z).fst =
          r (IsLocalRing.residue (G.presheaf.stalk x) z)) ∧
        ∀ i : Fin 4, (φ (c i)).snd =
          ((MvPolynomial.aeval
            (fun k => (TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k) :
              TrivSqZeroExt BinaryPolynomial BinaryPolynomial))
            (MvPolynomial.map (MvPolynomial.C : ℂ →+* BinaryPolynomial)
              Fpoly)).snd).coeff
            (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) := by
  classical
  obtain ⟨P, hP_hom, linPoly, hP_eval, hlinPoly_C, hlinPoly_dual, hP_def⟩ := prep
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr hn.symm)).trans eC
  let a : Fin 4 → Fin 2 → ℂ := fun i => aC (finCongr hn.symm i)
  let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (gℂ : A →+* ℂ) P
  have hQzero : Q = 0 := by
    change MvPolynomial.map (gℂ : A →+* ℂ) P = 0
    apply MvPolynomial.eq_zero_iff.mpr
    intro d
    have hQ_hom : Q.IsHomogeneous 3 := by
      have := MvPolynomial.IsHomogeneous.map hP_hom (gℂ : A →+* ℂ)
      simpa [Q] using this
    by_cases hdeg : d.degree = 3
    · have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
        apply Finsupp.ext
        intro k
        fin_cases k <;> simp
      have hsum : d 0 + d 1 = 3 := by
        have hdeg' : d.degree = d 0 + d 1 := by
          conv_lhs => rw [hd]
          simp [map_add, Finsupp.degree_single]
        omega
      let i : Fin 4 := ⟨d 1, by omega⟩
      have hdi : d = Finsupp.single (0 : Fin 2) (3 - i.val) +
          Finsupp.single (1 : Fin 2) i.val := by
        have h0 : d 0 = 3 - d 1 := by omega
        have hi : i.val = d 1 := rfl
        calc d = Finsupp.single (0 : Fin 2) (d 0) +
              Finsupp.single (1 : Fin 2) (d 1) := hd
          _ = Finsupp.single (0 : Fin 2) (3 - i.val) +
              Finsupp.single (1 : Fin 2) i.val := by
                rw [h0, hi]
      rw [hdi, MvPolynomial.coeff_map]
      change gℂ (P.coeff (Finsupp.single 0 (3 - i.val) +
        Finsupp.single 1 i.val)) = 0
      rw [← hbmA_coeff i]
      exact hgℂ_coeff i
    · exact hQ_hom.coeff_eq_zero hdeg
  have hLA_gℂ_inl : ∀ (l j : Fin 2),
      (gℂ : A →+* ℂ) (LA (b.dualBasis (eC (Sum.inl l))) (wA j)) =
        if j = l then (1 : ℂ) else 0 := by
    intro l j
    rw [hLA_eval_horiz l j]
    split_ifs <;> simp
  have hLA_gℂ_inr : ∀ (r : Fin (Module.finrank ℂ V - 2)) (j : Fin 2),
      (gℂ : A →+* ℂ) (LA (b.dualBasis (eC (Sum.inr r))) (wA j)) = aC r j := by
    intro r j
    rw [hLA_eval_vert r j]
    have hu : (gℂ : A →+* ℂ)
        (eA (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart
          (b (eC (Sum.inl j))) r)) = -(aC r j) := by
      have h := hgℂ_apply (b (eC (Sum.inl j))) r
      exact h.trans (congrFun (hψ_inl j) r)
    rw [map_neg, hu, neg_neg]
  let vC : Fin 6 → MvPolynomial (Fin 2) ℂ :=
    Sum.elim MvPolynomial.X (Matrix.toMvPolynomial (Matrix.of aC)) ∘ eC.symm
  have hcoeff_toMvPolynomial : ∀ {m : Type} [Fintype m]
      (M : Matrix m (Fin 2) ℂ) (r : m) (j : Fin 2),
      (Matrix.toMvPolynomial M r).coeff (Finsupp.single j 1) = M r j := by
    intro m _ M r j
    simp only [Matrix.toMvPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      have hneq : Finsupp.single j' 1 ≠ Finsupp.single j 1 := by
        intro h
        exact hne ((Finsupp.single_left_inj (a := j') (a' := j)
          (b := (1 : ℕ)) (by norm_num)).mp h)
      simp [hneq]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hvC_coeff_inl : ∀ (l j : Fin 2),
      (vC (eC (Sum.inl l))).coeff (Finsupp.single j 1) =
        if j = l then (1 : ℂ) else 0 := by
    intro l j
    have hX : vC (eC (Sum.inl l)) = MvPolynomial.X l := by simp [vC]
    rw [hX, MvPolynomial.coeff_X]
    have h : Finsupp.single l 1 = Finsupp.single j 1 ↔ j = l := by
      rw [Finsupp.single_left_inj (by norm_num)]
      exact eq_comm
    simp [h]
  have hvC_coeff_inr : ∀ (r : Fin (Module.finrank ℂ V - 2)) (j : Fin 2),
      (vC (eC (Sum.inr r))).coeff (Finsupp.single j 1) = aC r j := by
    intro r j
    have hM : vC (eC (Sum.inr r)) =
        Matrix.toMvPolynomial (Matrix.of aC) r := by simp [vC]
    rw [hM]
    exact hcoeff_toMvPolynomial (Matrix.of aC) r j
  have hvC_rep : vC = fun k => ∑ j : Fin 2,
      MvPolynomial.C ((vC k).coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
    funext k
    obtain ⟨s, rfl⟩ := eC.surjective k
    cases s with
    | inl l =>
        have hR : vC (eC (Sum.inl l)) = MvPolynomial.X l := by simp [vC]
        rw [hR]
        apply Eq.symm
        rw [Finset.sum_eq_single l]
        · simp
        · intro j _ hne
          have hcoeff : (MvPolynomial.X l : MvPolynomial (Fin 2) ℂ).coeff
              (Finsupp.single j 1) = 0 := by
            rw [MvPolynomial.coeff_X]
            have hneq : ¬ Finsupp.single l 1 = Finsupp.single j 1 := by
              intro h
              exact hne ((Finsupp.single_left_inj (by norm_num)).mp h.symm)
            simp [hneq]
          simp [hcoeff]
        · intro h
          exact (h (Finset.mem_univ l)).elim
    | inr r =>
        have hR : vC (eC (Sum.inr r)) =
            ∑ j : Fin 2, MvPolynomial.C (aC r j) * MvPolynomial.X j := by
          simp only [vC, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
            Matrix.toMvPolynomial]
          apply Finset.sum_congr rfl
          intro j _
          exact MvPolynomial.C_mul_X_eq_monomial.symm
        rw [hR]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff_linear_poly (fun j => aC r j) j]
  have hQ_aeval : Q = MvPolynomial.aeval vC Fpoly := by
    change MvPolynomial.map (gℂ : A →+* ℂ) P = MvPolynomial.aeval vC Fpoly
    rw [hP_eval, MvPolynomial.map_aeval]
    have hbase : (MvPolynomial.map (gℂ : A →+* ℂ)).comp
        (algebraMap ℂ (MvPolynomial (Fin 2) A)) =
        algebraMap ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply RingHom.ext
      intro c
      change MvPolynomial.map (gℂ : A →+* ℂ)
        (MvPolynomial.C (algebraMap ℂ A c)) =
          MvPolynomial.C (algebraMap ℂ ℂ c)
      rw [MvPolynomial.map_C]
      congr 1
      exact gℂ.commutes c
    have hlin : (fun k => MvPolynomial.map (gℂ : A →+* ℂ) (linPoly k)) =
        fun k => ∑ j : Fin 2,
          MvPolynomial.C ((vC k).coeff (Finsupp.single j 1)) *
            MvPolynomial.X j := by
      funext k
      rw [hlinPoly_C k]
      obtain ⟨s, rfl⟩ := eC.surjective k
      cases s with
      | inl l =>
          apply Finset.sum_congr rfl
          intro j _
          rw [hLA_gℂ_inl l j, hvC_coeff_inl l j]
      | inr r =>
          apply Finset.sum_congr rfl
          intro j _
          rw [hLA_gℂ_inr r j, hvC_coeff_inr r j]
    rw [hbase, hlin, ← hvC_rep]
    rw [MvPolynomial.aeval_eq_eval₂Hom]
  have haevalC : MvPolynomial.aeval vC Fpoly = 0 := by
    rw [← hQ_aeval]
    exact hQzero
  have hvC_final : (Sum.elim MvPolynomial.X (Matrix.toMvPolynomial (Matrix.of a)) ∘
      e.symm) = vC := by
    funext k
    obtain ⟨s, rfl⟩ := eC.surjective k
    cases s with
    | inl j =>
        simp [vC, e]
    | inr i =>
        have he_symm : e.symm (eC (Sum.inr i)) = Sum.inr (finCongr hn i) := by
          simp [e, finCongr_symm]
        rw [Function.comp_apply, he_symm]
        simp only [vC, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        change Matrix.toMvPolynomial (Matrix.of a) (finCongr hn i) =
          Matrix.toMvPolynomial (Matrix.of aC) i
        have hrow : (Matrix.of a) (finCongr hn i) = (Matrix.of aC) i := by
          change aC (finCongr hn.symm (finCongr hn i)) = aC i
          rw [← finCongr_symm hn, Equiv.symm_apply_apply]
        simp only [Matrix.toMvPolynomial]
        apply Finset.sum_congr rfl
        intro j _
        rw [hrow]
  refine ⟨?_, ?_⟩
  · rw [hvC_final]
    exact haevalC
  · intro w
    dsimp only
    let wC : Fin (Module.finrank ℂ V - 2) → Fin 2 → ℂ :=
      fun i j => w (finCongr hn i) j
    let ψW : V →ₗ[ℂ] (Fin (Module.finrank ℂ V - 2) → DualNumber ℂ) :=
      b.constr ℂ (fun l =>
        Sum.elim
          (fun j => fun i =>
            -(TrivSqZeroExt.inl (aC i j) + TrivSqZeroExt.inr (wC i j)))
          (fun i => Pi.single i (1 : DualNumber ℂ))
          (eC.symm l))
    have hψW_inr : ∀ i : Fin (Module.finrank ℂ V - 2),
        ψW (b (eC (Sum.inr i))) = Pi.single i (1 : DualNumber ℂ) := by
      intro i
      simp [ψW]
    have hψW_inl : ∀ j : Fin 2,
        ψW (b (eC (Sum.inl j))) = fun i =>
          -(TrivSqZeroExt.inl (aC i j) + TrivSqZeroExt.inr (wC i j)) := by
      intro j
      simp [ψW]
    have hψW_self : ∀ i : Fin (Module.finrank ℂ V - 2),
        ψW (x_chart i) = Pi.single i (1 : DualNumber ℂ) := by
      intro i
      rw [hx_chart i]
      exact hψW_inr i
    let gChart : Module.Grassmannian.ChartAlgebra ℂ x_chart →ₐ[ℂ] DualNumber ℂ :=
      (Module.Grassmannian.ChartAlgebra.homEquiv ℂ x_chart).symm
        ⟨ψW, hψW_self⟩
    let gW : A →ₐ[ℂ] DualNumber ℂ := gChart.comp eA.symm.toAlgHom
    have hgW_apply : ∀ (m : V) (i : Fin (Module.finrank ℂ V - 2)),
        gW (eA (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i)) =
          ψW m i := by
      intro m i
      have h1 := Module.Grassmannian.ChartAlgebra.homEquiv_apply_apply
        (R := ℂ) (x := x_chart) (A := DualNumber ℂ) gChart m i
      have h2 := (Module.Grassmannian.ChartAlgebra.homEquiv ℂ x_chart).apply_symm_apply
        ⟨ψW, hψW_self⟩
      change gChart (eA.symm (eA
        (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i))) = ψW m i
      rw [eA.symm_apply_apply]
      rw [← h1]
      change (Module.Grassmannian.ChartAlgebra.homEquiv ℂ x_chart gChart).val m i = ψW m i
      rw [h2]
    have hgW_inl : ∀ (j : Fin 2) (i : Fin (Module.finrank ℂ V - 2)),
        (gW : A →+* DualNumber ℂ)
          (eA (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart
            (b (eC (Sum.inl j))) i)) =
          -(TrivSqZeroExt.inl (aC i j) + TrivSqZeroExt.inr (wC i j)) := by
      intro j i
      change gW (eA (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart
        (b (eC (Sum.inl j))) i)) = _
      rw [hgW_apply, hψW_inl]
    let fstψW : V →ₗ[ℂ] (Fin (Module.finrank ℂ V - 2) → ℂ) :=
      { toFun := fun m i => (ψW m i).fst
        map_add' := by
          intro x y
          funext i
          simp
        map_smul' := by
          intro c x
          funext i
          simp }
    have hfstψW : fstψW = ψ := by
      apply b.ext
      intro l
      funext i
      obtain ⟨s, rfl⟩ := eC.surjective l
      cases s with
      | inl j =>
          simp [fstψW, hψW_inl, hψ_inl]
      | inr r =>
          simp only [fstψW]
          change (ψW (b (eC (Sum.inr r))) i).fst =
            ψ (b (eC (Sum.inr r))) i
          rw [hψW_inr r, hψ_inr r]
          by_cases h : i = r <;> simp [h]
    have hchart_fst : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp gChart =
        gℂ.comp eA.toAlgHom := by
      apply (Module.Grassmannian.ChartAlgebra.homEquiv ℂ x_chart).injective
      apply Subtype.ext
      ext m i
      rw [Module.Grassmannian.ChartAlgebra.homEquiv_apply_apply,
        Module.Grassmannian.ChartAlgebra.homEquiv_apply_apply]
      change (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (gChart
        (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i)) =
          gℂ (eA (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i))
      have hgu : gChart (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i) =
          gW (eA (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i)) := by
        change gChart (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i) =
          gChart (eA.symm (eA
            (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i)))
        rw [eA.symm_apply_apply]
      rw [hgu, hgW_apply, hgℂ_apply]
      exact congrFun (congrFun (congrArg DFunLike.coe hfstψW) m) i
    have hfst_gW : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp gW = gℂ := by
      apply AlgHom.ext
      intro a
      obtain ⟨b, rfl⟩ := eA.surjective a
      change (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (gW (eA b)) = gℂ (eA b)
      have hgb : gW (eA b) = gChart b := by
        change gChart (eA.symm (eA b)) = gChart b
        rw [eA.symm_apply_apply]
      rw [hgb]
      exact congrArg (fun f : Module.Grassmannian.ChartAlgebra ℂ x_chart →ₐ[ℂ] ℂ => f b)
        hchart_fst
    have hgW_fst : ∀ a : A, (gW a).fst = gℂ a := by
      intro a
      exact congrArg (fun f : A →ₐ[ℂ] ℂ => f a) hfst_gW
    have hgW_units : ∀ s : y.asIdeal.primeCompl, IsUnit (gW s.1) := by
      intro s
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hgW_fst s.1]
      have hne : gℂ s.1 ≠ 0 := by
        intro h
        let a : A := s.1
        have hnot : a ∉ y.asIdeal := s.2
        have hker : a ∈ RingHom.ker (gℂ : A →+* ℂ) := by
          rw [RingHom.mem_ker]
          exact h
        have hmem : a ∈ y.asIdeal := by
          rw [hy_asIdeal]
          exact hker
        exact hnot hmem
      exact isUnit_iff_ne_zero.mpr hne
    let gWloc : Dloc →+* DualNumber ℂ :=
      IsLocalization.lift (M := y.asIdeal.primeCompl) (S := Dloc)
        (g := (gW : A →+* DualNumber ℂ)) hgW_units
    have hgWloc_apply : ∀ a : A, gWloc (algebraMap A Dloc a) = gW a := by
      intro a
      exact IsLocalization.lift_eq (M := y.asIdeal.primeCompl) (S := Dloc)
        (g := (gW : A →+* DualNumber ℂ)) hgW_units a
    let fstR : DualNumber ℂ →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
    let h1 : Dloc →+* ℂ := fstR.comp gWloc
    let h2 : Dloc →+* ℂ :=
      r.toRingHom.comp ((IsLocalRing.residue (G.presheaf.stalk x)).comp
        toDlocEquiv.symm.toRingHom)
    have h1_base : ∀ a : A, h1 (algebraMap A Dloc a) = gℂ a := by
      intro a
      change (gWloc (algebraMap A Dloc a)).fst = gℂ a
      rw [hgWloc_apply a, hgW_fst a]
    have h2_base : ∀ a : A, h2 (algebraMap A Dloc a) = gℂ a := by
      intro a
      change r (IsLocalRing.residue (G.presheaf.stalk x)
        (toDlocEquiv.symm (algebraMap A Dloc a))) = gℂ a
      have hsymm : toDlocEquiv.symm (algebraMap A Dloc a) = χA a := by
        rw [← htoDloc_χ a, toDlocEquiv.symm_apply_apply]
      rw [hsymm]
      exact hχ_eval a
    have hh_eq : h1 = h2 := by
      apply IsLocalization.ringHom_ext (y.asIdeal.primeCompl)
      apply RingHom.ext
      intro a
      exact (h1_base a).trans (h2_base a).symm
    let φW : G.presheaf.stalk x →+* DualNumber ℂ :=
      gWloc.comp toDlocEquiv.toRingHom
    have hφ_fst : ∀ z : G.presheaf.stalk x,
        (φW z).fst = r (IsLocalRing.residue (G.presheaf.stalk x) z) := by
      intro z
      have h := congrArg (fun f : Dloc →+* ℂ => f (toDlocEquiv z)) hh_eq
      simpa [h1, h2, φW, fstR, toDlocEquiv.symm_apply_apply] using h
    have hφ_χ : ∀ a : A, φW (χA a) = gW a := by
      intro a
      change gWloc (toDlocEquiv (χA a)) = gW a
      rw [htoDloc_χ a, hgWloc_apply a]
    let δC : Fin 6 → MvPolynomial (Fin 2) ℂ :=
      Sum.elim (fun _ => 0) (Matrix.toMvPolynomial (Matrix.of wC)) ∘ eC.symm
    have hδC_coeff_inl : ∀ (l j : Fin 2),
        (δC (eC (Sum.inl l))).coeff (Finsupp.single j 1) = 0 := by
      intro l j
      have h0 : δC (eC (Sum.inl l)) = 0 := by simp [δC]
      rw [h0]
      simp
    have hδC_coeff_inr : ∀ (r : Fin (Module.finrank ℂ V - 2)) (j : Fin 2),
        (δC (eC (Sum.inr r))).coeff (Finsupp.single j 1) = wC r j := by
      intro r j
      have hM : δC (eC (Sum.inr r)) =
          Matrix.toMvPolynomial (Matrix.of wC) r := by simp [δC]
      rw [hM]
      exact hcoeff_toMvPolynomial (Matrix.of wC) r j
    let uC : Fin 6 → MvPolynomial (Fin 2) (DualNumber ℂ) := fun k =>
      ∑ j : Fin 2,
        MvPolynomial.C (TrivSqZeroExt.inl ((vC k).coeff (Finsupp.single j 1)) +
          TrivSqZeroExt.inr ((δC k).coeff (Finsupp.single j 1))) * MvPolynomial.X j
    have hLA_gW_inl : ∀ (l j : Fin 2),
        (gW : A →+* DualNumber ℂ) (LA (b.dualBasis (eC (Sum.inl l))) (wA j)) =
          TrivSqZeroExt.inl (if j = l then (1 : ℂ) else 0) := by
      intro l j
      rw [hLA_eval_horiz l j]
      split_ifs <;> simp
    have hLA_gW_inr : ∀ (r : Fin (Module.finrank ℂ V - 2)) (j : Fin 2),
        (gW : A →+* DualNumber ℂ) (LA (b.dualBasis (eC (Sum.inr r))) (wA j)) =
          TrivSqZeroExt.inl (aC r j) + TrivSqZeroExt.inr (wC r j) := by
      intro r j
      rw [hLA_eval_vert r j]
      change (gW : A →+* DualNumber ℂ) (-(eA
        (Module.Grassmannian.ChartAlgebra.universalLinearMap
          ℂ x_chart (b (eC (Sum.inl j))) r))) = _
      rw [map_neg, hgW_inl j r, neg_neg]
    have hlin_gW : (fun k => MvPolynomial.map (gW : A →+* DualNumber ℂ)
        (linPoly k)) = uC := by
      funext k
      rw [hlinPoly_dual (gW : A →+* DualNumber ℂ) k]
      obtain ⟨s, rfl⟩ := eC.surjective k
      cases s with
      | inl l =>
          simp only [uC]
          apply Finset.sum_congr rfl
          intro j _
          rw [hLA_gW_inl l j, hvC_coeff_inl l j, hδC_coeff_inl l j]
          simp
      | inr r =>
          simp only [uC]
          apply Finset.sum_congr rfl
          intro j _
          rw [hLA_gW_inr r j, hvC_coeff_inr r j, hδC_coeff_inr r j]
    have hmap_gW_P : MvPolynomial.map (gW : A →+* DualNumber ℂ) P =
        MvPolynomial.eval₂Hom
          ((MvPolynomial.C : DualNumber ℂ →+*
            MvPolynomial (Fin 2) (DualNumber ℂ)).comp
            (algebraMap ℂ (DualNumber ℂ))) uC Fpoly := by
      rw [hP_eval, MvPolynomial.map_aeval]
      have hbase_map : (MvPolynomial.map (gW : A →+* DualNumber ℂ)).comp
          (algebraMap ℂ (MvPolynomial (Fin 2) A)) =
          algebraMap ℂ (MvPolynomial (Fin 2) (DualNumber ℂ)) := by
        apply RingHom.ext
        intro c
        change MvPolynomial.map (gW : A →+* DualNumber ℂ)
          (MvPolynomial.C (algebraMap ℂ A c)) =
            MvPolynomial.C (algebraMap ℂ (DualNumber ℂ) c)
        rw [MvPolynomial.map_C]
        congr 1
        exact gW.commutes c
      have hbase_coeff : algebraMap ℂ (MvPolynomial (Fin 2) (DualNumber ℂ)) =
          (MvPolynomial.C : DualNumber ℂ →+*
            MvPolynomial (Fin 2) (DualNumber ℂ)).comp
            (algebraMap ℂ (DualNumber ℂ)) := by
        apply RingHom.ext
        intro c
        change MvPolynomial.C (algebraMap ℂ (DualNumber ℂ) c) =
          MvPolynomial.C (algebraMap ℂ (DualNumber ℂ) c)
        rfl
      rw [hbase_map, ← hbase_coeff, hlin_gW]
    let vFinal : Fin 6 → BinaryPolynomial :=
      Sum.elim MvPolynomial.X (Matrix.toMvPolynomial (Matrix.of a)) ∘ e.symm
    let δFinal : Fin 6 → BinaryPolynomial :=
      Sum.elim (fun _ => 0) (Matrix.toMvPolynomial (Matrix.of w)) ∘ e.symm
    let uFinal : Fin 6 → MvPolynomial (Fin 2) (DualNumber ℂ) := fun k =>
      ∑ j : Fin 2,
        MvPolynomial.C (TrivSqZeroExt.inl ((vFinal k).coeff (Finsupp.single j 1)) +
          TrivSqZeroExt.inr ((δFinal k).coeff (Finsupp.single j 1))) * MvPolynomial.X j
    have hδC_final : (Sum.elim (fun _ : Fin 2 => (0 : BinaryPolynomial))
        (Matrix.toMvPolynomial (Matrix.of w)) ∘ e.symm) = δC := by
      funext k
      obtain ⟨s, rfl⟩ := eC.surjective k
      cases s with
      | inl j => simp [δC, e]
      | inr i =>
          have he_symm : e.symm (eC (Sum.inr i)) = Sum.inr (finCongr hn i) := by
            simp [e, finCongr_symm]
          rw [Function.comp_apply, he_symm]
          simp only [δC, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
          change Matrix.toMvPolynomial (Matrix.of w) (finCongr hn i) =
            Matrix.toMvPolynomial (Matrix.of wC) i
          congr 1
    have huC_eq_uFinal : uC = uFinal := by
      simp only [uC, uFinal, vFinal, δFinal, hvC_final, hδC_final]
    have hmap_gW_P_final : MvPolynomial.map (gW : A →+* DualNumber ℂ) P =
        MvPolynomial.eval₂Hom
          ((MvPolynomial.C : DualNumber ℂ →+*
            MvPolynomial (Fin 2) (DualNumber ℂ)).comp
            (algebraMap ℂ (DualNumber ℂ))) uFinal Fpoly := by
      rw [hmap_gW_P, huC_eq_uFinal]
    have hgW_coeff : ∀ i : Fin 4,
        gW (coeff i) =
          (MvPolynomial.map (gW : A →+* DualNumber ℂ) P).coeff
            (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) := by
      intro i
      rw [MvPolynomial.coeff_map]
      change gW (coeff i) =
        gW (P.coeff (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val))
      rw [hbmA_coeff i]
    have hdual : ∀ i : Fin 4,
        ((MvPolynomial.eval₂Hom
          ((MvPolynomial.C : DualNumber ℂ →+*
            MvPolynomial (Fin 2) (DualNumber ℂ)).comp
            (algebraMap ℂ (DualNumber ℂ))) uFinal Fpoly).coeff
            (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val)).snd =
          ((MvPolynomial.aeval
            (fun k => (TrivSqZeroExt.inl (vFinal k) +
              TrivSqZeroExt.inr (δFinal k) :
              TrivSqZeroExt BinaryPolynomial BinaryPolynomial))
            (MvPolynomial.map (MvPolynomial.C : ℂ →+* BinaryPolynomial)
              Fpoly)).snd).coeff
            (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) := by
      intro i
      simpa [uFinal, vFinal, δFinal] using
        dual_number_eval_coeff_snd (e := e) (a := a) (w := w) Fpoly i
    have hφ_coeff : ∀ i : Fin 4,
        (φW (c i)).snd =
          ((MvPolynomial.aeval
            (fun k => (TrivSqZeroExt.inl (vFinal k) +
              TrivSqZeroExt.inr (δFinal k) :
              TrivSqZeroExt BinaryPolynomial BinaryPolynomial))
            (MvPolynomial.map (MvPolynomial.C : ℂ →+* BinaryPolynomial)
              Fpoly)).snd).coeff
            (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) := by
      intro i
      rw [hframe_germ i, hφ_χ]
      rw [hgW_coeff i, hmap_gW_P_final]
      exact hdual i
    refine ⟨φW, hφ_fst, ?_⟩
    intro i
    simpa [vFinal, δFinal, e, a] using hφ_coeff i


end HodgeAtoms
