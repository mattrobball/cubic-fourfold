module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.iso_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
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
open CategoryTheory.Limits
/-- In a positive power the basis is multiplied from last to first,
so its trace-dual is multiplied in the original order of the slots. -/
theorem bigJFixed_basis_sequence (F : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (d : I → ℕ) (hφ : ∀ i, φ i ∈ gr(F,d i))
    (Y : ℕ → SmoothProjectiveComplexVariety)
    (π : ∀ k, Fin k → ((Y k).over ⟶ F.over))
    (inv₁ : F.over ⟶ (Y 1).over)
    (qp : inv₁ ≫ π 1 0 = 𝟙 _) (pq : π 1 0 ≫ inv₁ = 𝟙 _)
    (split : ∀ k : ℕ, ∃ p : (Y (k+2)).over ⟶ (Y (k+1)).over,
      IsPullback p.left (π (k+2) 0).left (Y (k+1)).over.hom F.over.hom ∧
      ∀ i : Fin (k+1), p ≫ π (k+1) i = π (k+2) i.succ) :
    ∀ n : ℕ, ∃ c : Module.Basis (Fin (n+1) → I) ℂ (CohomologyRing (Y (n+1))), ∀ v,
      c v = (List.ofFn fun i => pb(π (n+1) i) (φ (v i))).reverse.prod ∧
      c v ∈ gr(Y (n+1), ∑ i, d (v i)) ∧
      dualVectors (Y (n+1)) c v =
        (List.ofFn fun i => pb(π (n+1) i) (dualVectors F φ (v i))).prod := by
  intro n
  have comp {A B C : SmoothProjectiveComplexVariety} (p : A.over ⟶ B.over)
      (q : B.over ⟶ C.over) (x : CohomologyRing C) :
      pb(p ≫ q) x = pb(p) (pb(q) x) := by
    rw [Functor.map_comp]
    exact ordinaryCohomologyPullback_comp _ _ _
  have ident (A : SmoothProjectiveComplexVariety) (x : CohomologyRing A) :
      pb(𝟙 A.over) x = x := by
    rw [CategoryTheory.Functor.map_id]
    exact ordinaryCohomologyPullback_id _ _
  induction n with
  | zero =>
    let p := π 1 0
    let q := inv₁
    have hqp : q ≫ p = 𝟙 _ := qp
    have hpq : p ≫ q = 𝟙 _ := pq
    have : IsIso p.left := ⟨q.left,congrArg Over.Hom.left pq,congrArg Over.Hom.left qp⟩
    let P : CohomologyRing F →ₐ[ℂ] CohomologyRing (Y 1) := pb(p)
    let Q : CohomologyRing (Y 1) →ₐ[ℂ] CohomologyRing F := pb(q)
    have l : Function.LeftInverse Q P := by
      intro x
      change pb(q) (pb(p) x) = x
      rw [← comp (A := F) (B := Y 1) (C := F),hqp,ident]
    have r : Function.RightInverse Q P := by
      intro x
      change pb(p) (pb(q) x) = x
      rw [← comp (A := Y 1) (B := F) (C := Y 1),hpq,ident]
    let e : (Fin 1 → I) ≃ I := Equiv.funUnique _ _
    let c := (φ.map (LinearEquiv.ofBijective P.toLinearMap ⟨l.injective,r.surjective⟩)).reindex e.symm
    have hc (v) : c v = P (φ (v 0)) := by
      rw [Module.Basis.reindex_apply,Module.Basis.map_apply]
      rfl
    refine ⟨c,fun v => ?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.prod_cons,List.prod_nil,mul_one]
    refine ⟨hc v,?_,?_⟩
    · rw [hc,DirectSum.summand_def]
      have hm := hφ (v 0)
      rw [DirectSum.summand_def] at hm
      obtain ⟨x,hx⟩ := hm
      rw [← hx]
      exact ⟨_,(ordinaryCohomologyPullback_of (complexAnalytification.map p).hom _ x).symm⟩
    · have pair (w) : cohomologyForm (Y 1) (c w * P (dualVectors F φ (v 0))) =
          if w = v then 1 else 0 := by
        rw [hc,← map_mul]
        refine (bigJFixed_iso_trace F (Y 1) p _).trans ?_
        rw [cohomologyForm_dual]
        exact if_congr (e.injective.eq_iff) rfl rfl
      change _ = P _
      rw [← dual_expansion c (dualVectors (Y 1) c) (cohomologyForm (Y 1)) (cohomologyForm_dual c)
        (P (dualVectors F φ (v 0)))]
      simp only [pair,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨p,h,hp⟩ := split n
    let e := (Fin.consEquiv (fun _ : Fin (n+2) => I)).symm.trans (Equiv.prodComm _ _)
    let q := π (n+2) 0
    obtain ⟨c,hc⟩ := bigJFixed_product_basis (Y (n+1)) F (Y (n+2)) p q
      (bigJFixed_product_span (Y (n+1)) F (Y (n+2)) p q h) (bigJFixed_product_trace (Y (n+1)) F (Y (n+2)) p q h)
      e a φ (fun v => ∑ i, d (v i)) d (fun v => (ha v).2.1) hφ
    have step (i : Fin (n+1)) (x : CohomologyRing F) :
        pb(p) (pb(π (n+1) i) x) = pb(π (n+2) i.succ) x := by
      have hh : (p ≫ π (n+1) i) = π (n+2) i.succ := hp i
      rw [← comp (A := Y (n+2)) (B := Y (n+1)) (C := F),hh]
    refine ⟨c,fun v => ⟨?_,?_,?_⟩⟩
    · rw [(hc v).1,(ha _).1,map_list_prod,List.map_reverse,List.map_ofFn,
        List.ofFn_succ (f := fun i => pb(π (n+2) i) (φ (v i))),List.reverse_cons,List.prod_append]
      simp only [Function.comp_def,step,List.prod_cons,List.prod_nil,mul_one]
      rfl
    · rw [Fin.sum_univ_succ,add_comm (d (v 0))]
      exact (hc v).2.1
    · rw [(hc v).2.2,(ha _).2.2,map_list_prod,List.map_ofFn,
        List.ofFn_succ (f := fun i => pb(π (n+2) i) (dualVectors F φ (v i))),List.prod_cons]
      simp only [Function.comp_def,step]
      rfl
end HodgeAtoms
