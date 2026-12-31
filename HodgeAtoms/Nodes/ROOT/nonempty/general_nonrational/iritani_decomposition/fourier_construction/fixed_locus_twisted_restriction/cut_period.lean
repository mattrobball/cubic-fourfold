module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_lift
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1)))

/-- Finite-order liftability of all torsion labels is preserved on
each side of a separating cut, including the new node marking. -/
theorem bigJFixed_cut_period {B V : Scheme.{0}} {q : V ⟶ B} {n : ℕ}
    (G : PrestableMap q n) [IsNoetherian G.curve.total]
    {m : Fin 2 → ℕ} (A : ∀ w, PrestableMap q (m w + 1))
    (i : ∀ w, (A w).curve.total ⟶ G.curve.total) [∀ w, IsClosedImmersion (i w)]
    (U : Fin 2 → G.curve.total.Opens) [∀ w, QuasiCompact (U w).ι]
    (hi : ∀ w, (i w).ker = (U w).ι.ker)
    (ma : ∀ w, i w ≫ G.map = (A w).map)
    (u : ∀ w, Fin (m w) → Fin n)
    (ua : ∀ w (b : Fin (m w)), (A w).curve.marking b.castSucc ≫ i w = G.curve.marking (u w b))
    (σ : B ⟶ G.curve.total) (node : ∀ w, (A w).curve.marking (Fin.last _) ≫ i w = σ)
    (hd : Disjoint (U 0 : Set G.curve.total) (U 1)) (hc : (U 0 : Set G.curve.total) ∪ U 1 = (Set.range σ)ᶜ)
    (pb : IsPullback ((A 0).curve.marking (Fin.last _)) ((A 1).curve.marking (Fin.last _)) (i 0) (i 1))
    (a : (Over.mk (𝟙 S) ⟶ T) →* End V)
    (lift : ∀ g, IsOfFinOrder g → ∃ e : G.curve ≅ G.curve,
      IsOfFinOrder (End.of e.hom.hom) ∧ e.hom.hom ≫ G.map = G.map ≫ (a g).asHom)
    (w : Fin 2) (g : Over.mk (𝟙 S) ⟶ T) (hg : IsOfFinOrder g) :
    ∃ e : (A w).curve ≅ (A w).curve, IsOfFinOrder (End.of e.hom.hom) ∧
      e.hom.hom ≫ (A w).map = (A w).map ≫ (a g).asHom := by
  obtain ⟨e,ht,ha,hcl⟩ := bigJFixed_invariant_lift G a lift g hg
  have side (j : Fin 2) : (U j : Set G.curve.total) = (closure (U (1-j) : Set G.curve.total))ᶜ := by
    have dis : Disjoint (U j : Set G.curve.total) (U (1-j)) := by fin_cases j; exact hd; exact hd.symm
    have cov : (U j : Set G.curve.total) ∪ U (1-j) = (Set.range σ)ᶜ := by
      fin_cases j; exact hc; exact (Set.union_comm _ _).trans hc
    have sub : Set.range σ ⊆ closure (U (1-j) : Set G.curve.total) := by
      have eq := congrArg (fun I => (I.support : Set G.curve.total)) (hi (1-j))
      rw [Scheme.Hom.support_ker,Scheme.Hom.support_ker,(U (1-j)).range_ι] at eq
      rw [← eq,← node (1-j)]
      rintro _ ⟨y,rfl⟩
      exact subset_closure ⟨(A (1-j)).curve.marking (Fin.last _) y,rfl⟩
    refine Set.Subset.antisymm (fun _ h => Set.disjoint_left.mp (dis.closure_right (U j).isOpen) h) ?_
    intro x hx
    have mem : x ∈ (U j : Set G.curve.total) ∪ U (1-j) := cov.symm ▸ fun h => hx (sub h)
    exact mem.resolve_right fun h => hx (subset_closure h)
  have lab (j : Fin 2) : e.hom.hom ⁻¹' (U j : Set G.curve.total) = (U j : Set G.curve.total) := by
    rw [side j,Set.preimage_compl,hcl]
  obtain ⟨d,hd'⟩ := (bigJFixed_cut_action G G A A i i U U hi hi ma ma u ua ua
    ((node 0).trans (node 1).symm) pb e _ ha lab).exists
  refine ⟨d w,?_,(hd' w).2⟩
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have pow (r : ℕ) : (End.of (d w).hom.hom ^ r).asHom ≫ i w =
      i w ≫ (End.of e.hom.hom ^ r).asHom := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,pow_succ,End.mul_asHom,End.mul_asHom,Category.assoc,ih,
        ← Category.assoc,(hd' w).1,Category.assoc]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,End.ext ((cancel_mono (i w)).mp ?_)⟩
  rw [pow,he,End.one_asHom,End.one_asHom,Category.comp_id,Category.id_comp]
end HodgeAtoms
