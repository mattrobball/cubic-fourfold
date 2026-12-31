module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.polynomial_pull_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.dual_matrices
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.dual_vectors_mem
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open QRR
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "pb(" p ")" => ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
local notation "gr(" X "," d ")" => DirectSum.summand ℂ (cohomologyPart X) d

/-- Exterior products of homogeneous basis vectors form a homogeneous
basis when exterior products span and the trace factors. Reversing the
order of the two duals absorbs the entire Koszul sign. -/
theorem bigJFixed_product_basis (X Y Z : SmoothProjectiveComplexVariety)
    (p : Z.over ⟶ X.over) (q : Z.over ⟶ Y.over)
    (span : Submodule.span ℂ (Set.range fun v : CohomologyRing X × CohomologyRing Y =>
      pb(p) v.1 * pb(q) v.2) = ⊤)
    (tr : ∀ x y, cohomologyForm Z (pb(p) x * pb(q) y) = cohomologyForm X x * cohomologyForm Y y)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (e : K ≃ I × J) (a : Module.Basis I ℂ (CohomologyRing X)) (b : Module.Basis J ℂ (CohomologyRing Y))
    (d : I → ℕ) (f : J → ℕ) (ha : ∀ i, a i ∈ gr(X,d i)) (hb : ∀ j, b j ∈ gr(Y,f j)) :
    ∃ c : Module.Basis K ℂ (CohomologyRing Z), ∀ k,
      c k = pb(p) (a (e k).1) * pb(q) (b (e k).2) ∧
      c k ∈ gr(Z,d (e k).1 + f (e k).2) ∧
      dualVectors Z c k = pb(q) (dualVectors Y b (e k).2) * pb(p) (dualVectors X a (e k).1) := by
  let P : CohomologyRing X →ₐ[ℂ] CohomologyRing Z := pb(p)
  let Q : CohomologyRing Y →ₐ[ℂ] CohomologyRing Z := pb(q)
  have trace : ∀ x y, cohomologyForm Z (P x * Q y) = cohomologyForm X x * cohomologyForm Y y := tr
  let v : K → CohomologyRing Z := fun k => P (a (e k).1) * Q (b (e k).2)
  let w : K → CohomologyRing Z := fun k => Q (dualVectors Y b (e k).2) * P (dualVectors X a (e k).1)
  have grade {U : SmoothProjectiveComplexVariety} (g : Z.over ⟶ U.over) {i : ℕ}
      {x : CohomologyRing U} (hx : x ∈ gr(U,i)) : pb(g) x ∈ gr(Z,i) := by
    rw [DirectSum.summand_def] at hx
    obtain ⟨x,rfl⟩ := hx
    change pb(g) (DirectSum.of (cohomologyPart U) i x) ∈ _
    rw [DirectSum.summand_def]
    exact ⟨_,(ordinaryCohomologyPullback_of (complexAnalytification.map g).hom i x).symm⟩
  have pair (j i : K) : cohomologyForm Z (v j * w i) = if j = i then 1 else 0 := by
    have hy := SetLike.mul_mem_graded (hb (e j).2) (dualVectors_mem_summand Y b f hb (e i).2)
    have hx := dualVectors_mem_summand X a d ha (e i).1
    have comm := cohomology_mul_koszul Z (grade q hy) (grade p hx)
    change Q _ * P _ = _ • (P _ * Q _) at comm
    unfold v w
    rw [mul_assoc, ← mul_assoc (Q _), ← map_mul, comm, mul_smul_comm,
      ← mul_assoc, ← map_mul (P) (a (e j).1) (dualVectors X a (e i).1), map_zsmul, trace]
    split_ifs with h hji hji
    · rw [cohomologyForm_eq_zero Y hy (by simpa only [Int.odd_natCast] using h.1),mul_zero,smul_zero]
      subst j
      have hbad := cohomologyForm_eq_zero Y hy (by simpa only [Int.odd_natCast] using h.1)
      rw [cohomologyForm_dual,ite_eq_left rfl] at hbad
      exact hbad.symm
    · rw [cohomologyForm_eq_zero Y hy (by simpa only [Int.odd_natCast] using h.1),mul_zero,smul_zero]
    · subst j
      simp [cohomologyForm_dual]
    · rw [one_smul,cohomologyForm_dual,cohomologyForm_dual]
      by_cases h₁ : (e j).1 = (e i).1
      · have h₂ : (e j).2 ≠ (e i).2 := fun h₂ => hji (e.injective (Prod.ext h₁ h₂))
        simp [h₂]
      · simp [h₁]
  have li := LinearIndependent.of_pairwise_dual_eq_zero_one v
    (fun i => (cohomologyForm Z).comp (LinearMap.mulRight ℂ (w i)))
    (fun i j h => (pair j i).trans (ite_eq_right (Ne.symm h)))
    (fun i => (pair i i).trans (ite_eq_left rfl))
  have gen : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change P x * Q y ∈ _
    rw [← a.sum_repr x,← b.sum_repr y,map_sum,map_sum,Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨e.symm (i,j),by simp [v]⟩
  let c := Module.Basis.mk li gen
  have hc (k) : c k = v k := Module.Basis.mk_apply _ _ _
  refine ⟨c,fun k => ⟨hc k,?_,?_⟩⟩
  · rw [hc]
    exact SetLike.mul_mem_graded (grade p (ha _)) (grade q (hb _))
  · change _ = w k
    rw [← dual_expansion c (dualVectors Z c) (cohomologyForm Z) (cohomologyForm_dual c) (w k)]
    simp only [hc,pair,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
end HodgeAtoms
