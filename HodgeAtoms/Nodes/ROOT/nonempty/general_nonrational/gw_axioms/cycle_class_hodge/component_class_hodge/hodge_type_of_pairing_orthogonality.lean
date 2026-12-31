module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.direct_sum
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.LinearAlgebra.DirectSum.Finite
@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory
open scoped DirectSum Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The cup-and-integrate bilinear form on the graded Tau Ceti complex singular cohomology ring
of a smooth connected projective complex `d`-fold is left-nondegenerate and vanishes off total
degree `2d`. -/
theorem gradedPoincarePairing_nondeg_and_deg
    (V : SmoothProjectiveComplexVariety) (d : ℕ) [SmoothOfRelativeDimension d V.over.hom] :
    let T : TopCat.{0} := TopCat.of (ComplexPoint V.over)
    let H_TC : ℕ → Type := fun n =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
    let B_X : LinearMap.BilinMap ℂ (DirectSum ℕ H_TC) ℂ :=
      tauCetiPoincarePairing d V.over
    B_X.SeparatingLeft ∧
    (∀ (a b : ℕ) (x : H_TC a) (y : H_TC b), a + b ≠ 2 * d →
      B_X (DirectSum.lof ℂ ℕ H_TC a x) (DirectSum.lof ℂ ℕ H_TC b y) = 0) := by
  classical
  intro T H_TC B_X
  obtain ⟨B_P, hB_P_homog, _, hB_P_deg, _, hB_P_nondeg, _⟩ := poincare_pairing d V.over
  let E_TC : DirectSum ℕ H_TC ≃ₗ[ℂ]
      DirectSum ℕ (fun n => AlgebraicTopology.Singular.Cohomology ℂ T n) :=
    (complexBettiToTauCeti T).symm
  have hE_lof : ∀ (n : ℕ) (z : H_TC n),
      E_TC (DirectSum.lof ℂ ℕ H_TC n z) =
        DirectSum.lof ℂ ℕ (fun m => AlgebraicTopology.Singular.Cohomology ℂ T m) n
          (complexBettiCompare T n z) :=
    fun n z => DirectSum.lmap_lof (fun m => (complexBettiCompare T m).toLinearMap) n z
  have hE_of : ∀ (n : ℕ) (z : H_TC n),
      E_TC (DirectSum.of H_TC n z) =
        DirectSum.of (fun m => AlgebraicTopology.Singular.Cohomology ℂ T m) n
          (complexBettiCompare T n z) := by
    intro n z
    rw [← DirectSum.lof_eq_of ℂ, hE_lof, DirectSum.lof_eq_of ℂ]
  have hB_eq : ∀ u w : DirectSum ℕ H_TC, B_X u w = B_P (E_TC u) (E_TC w) := by
    intro u w
    induction u using DirectSum.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
    | of a x =>
      induction w using DirectSum.induction_on with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]
      | of b y =>
        rw [hE_of, hE_of, hB_P_homog]
        have hcup :
            B_X (DirectSum.of H_TC a x) (DirectSum.of H_TC b y) =
              integration d V.over
                (DirectSum.of (fun m => AlgebraicTopology.Singular.Cohomology ℂ T m) (a + b)
                  (complexBettiCompare T (a + b) (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
                    (MonoidalCategory.leftUnitor _).hom a b (a + b) rfl x y))) := by
          have hB_apply : ∀ u' w' : DirectSum ℕ H_TC, B_X u' w' =
              integration d V.over
                (DirectSum.lmap (fun n => (complexBettiCompare T n).toLinearMap) (u' * w')) :=
            fun u' w' => tauCetiPoincarePairing_apply d V.over u' w'
          rw [hB_apply, DirectSum.of_mul_of, ← DirectSum.lof_eq_of ℂ, DirectSum.lmap_lof,
            DirectSum.lof_eq_of ℂ]
          rfl
        rw [hcup]
        congr 2
        have hEq : ∀ n : ℕ, complexBettiCompare T n =
            ((Iso.refl _).trans
              ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
                (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv :=
          fun n => complexBettiCompare_eq_choose T n
        simp only [hEq]
        change ((Iso.refl _).trans
              ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (a + b)).mapIso
                (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
            (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom a b (a + b) rfl x y) =
          ((Iso.refl _).trans
              ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (a + b)).mapIso
                (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
            (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom a b (a + b) rfl
                ((((Iso.refl _).trans
                  ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) a).mapIso
                    (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv).symm
                  (((Iso.refl _).trans
                    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) a).mapIso
                      (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv x))
                ((((Iso.refl _).trans
                  ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) b).mapIso
                    (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv).symm
                  (((Iso.refl _).trans
                    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) b).mapIso
                      (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv y)))
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · intro u hu
    apply E_TC.injective
    rw [map_zero]
    apply hB_P_nondeg
    intro v
    rw [← E_TC.apply_symm_apply v, ← hB_eq]
    exact hu (E_TC.symm v)
  · intro a b x y hne
    rw [hB_eq, hE_lof, hE_lof, DirectSum.lof_eq_of ℂ, DirectSum.lof_eq_of ℂ]
    exact hB_P_deg a b (complexBettiCompare T a x) (complexBettiCompare T b y) hne

/-- Abstract orthogonality criterion for membership in the middle summand `D p p` of a graded
module over a commutative semiring with a left-nondegenerate
degree-`2d` bilinear pairing. -/
theorem gradedPairing_mem_middle_of_orthogonality
    {K : Type*} [CommSemiring K]
    {H : ℕ → Type*} [∀ n, AddCommMonoid (H n)] [∀ n, Module K (H n)]
    (B : LinearMap.BilinMap K (DirectSum ℕ H) K)
    (d p : ℕ) (hpd : p ≤ d)
    (D : ∀ r s : ℕ, Submodule K (H (r + s)))
    (hB_nondeg : B.SeparatingLeft)
    (hB_deg : ∀ (a b : ℕ) (x : H a) (y : H b), a + b ≠ 2 * d →
      B (DirectSum.lof K ℕ H a x) (DirectSum.lof K ℕ H b y) = 0)
    (hOrth : ∀ (a b r s : ℕ) (x : H (a + b)) (y : H (r + s)),
      x ∈ D a b → y ∈ D r s → ((a : ℤ) - (b : ℤ)) + ((r : ℤ) - (s : ℤ)) ≠ 0 →
      B (DirectSum.lof K ℕ H (a + b) x) (DirectSum.lof K ℕ H (r + s) y) = 0)
    (hHD_2p : DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal (2 * p)) =>
        (Finset.mem_antidiagonal.mp i.property) ▸ D i.1.1 i.1.2))
    (hHD_2k : DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal (2 * (d - p))) =>
        (Finset.mem_antidiagonal.mp i.property) ▸ D i.1.1 i.1.2))
    (α : H (2 * p))
    (hpair : ∀ (r s : ℕ), r + s = 2 * (d - p) → (r ≠ d - p ∨ s ≠ d - p) →
      ∀ y ∈ D r s, B (DirectSum.lof K ℕ H (2 * p) α) (DirectSum.lof K ℕ H (r + s) y) = 0) :
    α ∈ (show p + p = 2 * p by omega) ▸ D p p := by
  classical
  let k := d - p
  have h2pp : p + p = 2 * p := by omega
  have h2kk : k + k = 2 * k := by omega
  have htop_2k : (⨆ j : ↥(Finset.antidiagonal (2 * k)),
        (Finset.mem_antidiagonal.mp j.property) ▸ D j.1.1 j.1.2) = ⊤ :=
    DirectSum.IsInternal.submodule_iSup_eq_top hHD_2k
  have hcast_orth : ∀ (a₁ b₁ r₁ s₁ : ℕ) (hab₁ : a₁ + b₁ = 2 * p)
      (hrs₁ : r₁ + s₁ = 2 * k) (x₁ : H (2 * p)) (y₁ : H (2 * k)),
      x₁ ∈ hab₁ ▸ D a₁ b₁ → y₁ ∈ hrs₁ ▸ D r₁ s₁ →
      ((a₁ : ℤ) - (b₁ : ℤ)) + ((r₁ : ℤ) - (s₁ : ℤ)) ≠ 0 →
      B (DirectSum.lof K ℕ H (2 * p) x₁) (DirectSum.lof K ℕ H (2 * k) y₁) = 0 := by
    intro a₁ b₁ r₁ s₁ hab₁ hrs₁
    have hgen : ∀ (m₁ m₂ : ℕ) (hm₁ : a₁ + b₁ = m₁) (hm₂ : r₁ + s₁ = m₂)
        (x₁ : H m₁) (y₁ : H m₂),
        x₁ ∈ hm₁ ▸ D a₁ b₁ → y₁ ∈ hm₂ ▸ D r₁ s₁ →
        ((a₁ : ℤ) - (b₁ : ℤ)) + ((r₁ : ℤ) - (s₁ : ℤ)) ≠ 0 →
        B (DirectSum.lof K ℕ H m₁ x₁) (DirectSum.lof K ℕ H m₂ y₁) = 0 := by
      rintro _ _ rfl rfl x₁ y₁ hx₁ hy₁ hne
      exact hOrth a₁ b₁ r₁ s₁ x₁ y₁ hx₁ hy₁ hne
    exact hgen (2 * p) (2 * k) hab₁ hrs₁
  obtain ⟨c, hc⟩ := hHD_2p.2 α
  have hα_sum : α = ∑ i : ↥(Finset.antidiagonal (2 * p)), (c i : H (2 * p)) := by
    let S : ↥(Finset.antidiagonal (2 * p)) → Submodule K (H (2 * p)) :=
      fun i => (Finset.mem_antidiagonal.mp i.property) ▸ D i.1.1 i.1.2
    rw [← hc]
    calc DirectSum.coeAddMonoidHom S c
        = DirectSum.coeAddMonoidHom S (∑ i : ↥(Finset.antidiagonal (2 * p)),
            DirectSum.of (fun j => ↥(S j)) i (c i)) := by rw [DirectSum.sum_univ_of]
      _ = ∑ i : ↥(Finset.antidiagonal (2 * p)),
            DirectSum.coeAddMonoidHom S (DirectSum.of (fun j => ↥(S j)) i (c i)) := map_sum _ _ _
      _ = ∑ i : ↥(Finset.antidiagonal (2 * p)), (c i : H (2 * p)) :=
            Finset.sum_congr rfl fun i _ => DirectSum.coeAddMonoidHom_of S i (c i)
  let mid : ↥(Finset.antidiagonal (2 * p)) :=
    ⟨(p, p), Finset.mem_antidiagonal.mpr h2pp⟩
  have hmid1 : mid.val.1 = p := rfl
  have hmid2 : mid.val.2 = p := rfl
  let m : H (2 * p) := (c mid : H (2 * p))
  let s : H (2 * p) := ∑ i ∈ Finset.univ.erase mid, (c i : H (2 * p))
  have hm_mem : m ∈ h2pp ▸ D p p := (c mid).2
  have hα_split : α = m + s := by
    rw [hα_sum]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ mid)).symm
  have hz0 : s = 0 := by
    have hpair_zero : ∀ w : DirectSum ℕ H,
        B (DirectSum.lof K ℕ H (2 * p) s) w = 0 := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]
      | of n y =>
        rw [← DirectSum.lof_eq_of K]
        by_cases hn : 2 * p + n = 2 * d
        · have hnk : n = 2 * k := by omega
          subst hnk
          have hy_mem : y ∈ ⨆ j : ↥(Finset.antidiagonal (2 * k)),
              (Finset.mem_antidiagonal.mp j.property) ▸ D j.1.1 j.1.2 := by
            rw [htop_2k]; trivial
          have hle : (⨆ j : ↥(Finset.antidiagonal (2 * k)),
              (Finset.mem_antidiagonal.mp j.property) ▸ D j.1.1 j.1.2) ≤
              LinearMap.ker ((B (DirectSum.lof K ℕ H (2 * p) s)).comp
                (DirectSum.lof K ℕ H (2 * k))) := by
            refine iSup_le fun j => ?_
            rcases j with ⟨⟨r', s'⟩, hrs'⟩
            have hrs'_eq : r' + s' = 2 * k := Finset.mem_antidiagonal.mp hrs'
            intro y' hy'
            simp only [LinearMap.mem_ker, LinearMap.comp_apply]
            by_cases hmid' : r' = k ∧ s' = k
            · obtain ⟨rfl, rfl⟩ := hmid'
              have hs_y : B (DirectSum.lof K ℕ H (2 * p) s)
                  (DirectSum.lof K ℕ H (2 * k) y') = 0 := by
                have hs_def : s = ∑ i ∈ Finset.univ.erase mid, (c i : H (2 * p)) := rfl
                rw [hs_def, map_sum, map_sum, LinearMap.sum_apply]
                refine Finset.sum_eq_zero fun i hi => ?_
                rcases i with ⟨⟨a, b⟩, hab⟩
                have hab' : a + b = 2 * p := Finset.mem_antidiagonal.mp hab
                have hne_mid : (⟨(a, b), hab⟩ : ↥(Finset.antidiagonal (2 * p))) ≠ mid := by
                  have := Finset.mem_erase.mp hi
                  exact fun h => this.1 h
                have ha_ne : a ≠ p := by
                  intro h; apply hne_mid
                  apply Subtype.ext; ext <;> dsimp <;> omega
                exact hcast_orth a b k k hab' h2kk _ y'
                  (c ⟨(a, b), hab⟩).2 hy' (by omega)
              exact hs_y
            · have hge : ¬ (r' = k ∧ s' = k) := hmid'
              have hr_ne : r' ≠ k := by
                intro h; apply hge; exact ⟨h, by omega⟩
              have hα_y : B (DirectSum.lof K ℕ H (2 * p) α)
                  (DirectSum.lof K ℕ H (2 * k) y') = 0 := by
                have hgen : ∀ (m' : ℕ) (hm : r' + s' = m') (y₀ : H m'),
                    y₀ ∈ hm ▸ D r' s' →
                    B (DirectSum.lof K ℕ H (2 * p) α) (DirectSum.lof K ℕ H m' y₀) = 0 := by
                  rintro _ rfl y₀ hy₀
                  exact hpair r' s' hrs'_eq (Or.inl hr_ne) y₀ hy₀
                exact hgen (2 * k) hrs'_eq y' hy'
              have hm_y : B (DirectSum.lof K ℕ H (2 * p) m)
                  (DirectSum.lof K ℕ H (2 * k) y') = 0 :=
                hcast_orth p p r' s' h2pp hrs'_eq m y' hm_mem hy' (by omega)
              have hα_split_y : B (DirectSum.lof K ℕ H (2 * p) α)
                  (DirectSum.lof K ℕ H (2 * k) y')
                  = B (DirectSum.lof K ℕ H (2 * p) m)
                      (DirectSum.lof K ℕ H (2 * k) y')
                    + B (DirectSum.lof K ℕ H (2 * p) s)
                      (DirectSum.lof K ℕ H (2 * k) y') := by
                rw [hα_split, map_add, map_add, LinearMap.add_apply]
              rw [hα_y, hm_y, zero_add] at hα_split_y
              exact hα_split_y.symm
          exact hle hy_mem
        · exact hB_deg (2 * p) n _ y hn
    have hlof_zero := hB_nondeg _ hpair_zero
    have hcomp := congrArg (DirectSum.component K ℕ H (2 * p)) hlof_zero
    simpa only [DirectSum.component.lof_self, map_zero] using hcomp
  rw [hα_split, hz0, add_zero]
  exact hm_mem

/-- A degree-`2p` complex singular cohomology class on a smooth projective complex `d`-fold that
pairs to zero under the Poincaré cup pairing with all off-middle Hodge components `H^{r,s}` of
complementary degree `2(d - p)` belongs to `H^{p,p}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_type_of_pairing_orthogonality"]
theorem hodge_type_of_pairing_orthogonality
    (V : SmoothProjectiveComplexVariety) (d p : ℕ)
    [SmoothOfRelativeDimension d V.over.hom] (hpd : p ≤ d)
    (α_TC : (TopCat.of (ComplexPoint V.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * p)) :
    let k : ℕ := d - p
    let T : TopCat.{0} := TopCat.of (ComplexPoint V.over)
    let H_TC : ℕ → Type := fun n =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
    let B_X : LinearMap.BilinMap ℂ (DirectSum ℕ H_TC) ℂ :=
      tauCetiPoincarePairing d V.over
    (∀ (r s : ℕ), r + s = 2 * k → (r ≠ k ∨ s ≠ k) →
      ∀ y ∈ (deRhamClass (E := Fin d → ℂ) (ComplexPoint V.over)).2 r s,
        B_X (DirectSum.lof ℂ ℕ H_TC (2 * p) α_TC)
          (DirectSum.lof ℂ ℕ H_TC (r + s) y) = 0) →
    α_TC ∈ (show p + p = 2 * p by omega) ▸
      (deRhamClass (E := Fin d → ℂ) (ComplexPoint V.over)).2 p p := by
  intro k T H_TC B_X hpair
  obtain ⟨hB_nondeg, hB_deg⟩ := gradedPoincarePairing_nondeg_and_deg V d
  have horth := hodge_component_pairing_orthogonality d V.over
  have hemb := complexPoint_projective_embedding V.over d
  have hdp := hodgeDecompositionDirectSum (E := Fin d → ℂ) (ComplexPoint V.over) (2 * p) hemb
  have hdk := hodgeDecompositionDirectSum (E := Fin d → ℂ) (ComplexPoint V.over) (2 * k) hemb
  refine gradedPairing_mem_middle_of_orthogonality (K := ℂ) (H := H_TC) B_X d p hpd
    (deRhamClass (E := Fin d → ℂ) (ComplexPoint V.over)).2
    hB_nondeg hB_deg ?_ hdp hdk α_TC hpair
  intro a b r s x y hx' hy' hneq
  refine horth (a : ℤ) (b : ℤ) (r : ℤ) (s : ℤ)
    (DirectSum.lof ℂ ℕ H_TC (a + b) x) (DirectSum.lof ℂ ℕ H_TC (r + s) y) ?_ ?_ hneq
  · refine (congrArg (fun S : Submodule ℂ (DirectSum ℕ H_TC) =>
        DirectSum.lof ℂ ℕ H_TC (a + b) x ∈ S)
      (ite_eq_left (⟨Int.natCast_nonneg a, Int.natCast_nonneg b⟩ :
        0 ≤ (a : ℤ) ∧ 0 ≤ (b : ℤ)))).mpr ?_
    exact Submodule.mem_map_of_mem hx'
  · refine (congrArg (fun S : Submodule ℂ (DirectSum ℕ H_TC) =>
        DirectSum.lof ℂ ℕ H_TC (r + s) y ∈ S)
      (ite_eq_left (⟨Int.natCast_nonneg r, Int.natCast_nonneg s⟩ :
        0 ≤ (r : ℤ) ∧ 0 ≤ (s : ℤ)))).mpr ?_
    exact Submodule.mem_map_of_mem hy'

end HodgeAtoms
