module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.twist_series
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation_abstract
import Mathlib.Tactic

public noncomputable section
open scoped Classical
open Filter Topology
namespace HodgeAtoms

theorem TwistSeries.eventually_coeff_pow_zero {G : Type*} [AddCommMonoid G] {T : TwistData G}
    (hT : ∀ x ∈ T.K, {fs : List G | (∀ y ∈ fs, y ∈ T.K ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (z : TwistSeries T) (hz : z.coeff 0 = 0) (s : G) :
    ∀ᶠ n : ℕ in atTop, (z ^ n).coeff s = 0 := by
  by_cases hs : s ∈ T.K
  swap
  · exact Eventually.of_forall fun n => (z ^ n).coeff_eq_zero s fun h => hs h.1
  have hex : ∀ (n : ℕ) (x : G), (z ^ n).coeff x ≠ 0 →
      ∃ fs : List G, (∀ y ∈ fs, y ∈ T.K ∧ y ≠ 0) ∧ fs.sum = x ∧ fs.length = n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, TwistSeries.coeff_one] at hx
      have hx0 : x = 0 := Classical.byContradiction fun h => hx (ite_eq_right h)
      exact ⟨[], by simp [hx0]⟩
    | succ n ih =>
      intro x hx
      rw [pow_succ'] at hx
      obtain ⟨p,hp,h₁,h₂⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ x hx
      obtain ⟨hk,_,he⟩ := (T.mem_anti x p).mp hp
      obtain ⟨fs,hfs,hsum,hlen⟩ := ih p.2 h₂
      refine ⟨p.1 :: fs, ?_, by rw [List.sum_cons, hsum, he], by rw [List.length_cons, hlen]⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact ⟨hk,fun h => h₁ (h.symm ▸ hz)⟩
      · exact hfs y h
  obtain ⟨b,hb⟩ := ((hT s hs).image List.length).bddAbove
  filter_upwards [eventually_gt_atTop b] with n hn
  by_contra h
  obtain ⟨fs,hfs,hsum,hlen⟩ := hex n s h
  exact hn.not_ge (hb ⟨fs,⟨hfs,hsum⟩,hlen⟩)

theorem finite_support_and_finsum_of_open_kernel
    {A B ι : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] (g : A →+ B) (hg : {a | g a = 0} ∈ 𝓝 (0 : A))
    {f : ι → A} (hf : Summable f) :
    (Function.support fun i => g (f i)).Finite ∧ g (∑' i, f i) = ∑ᶠ i, g (f i) := by
  have hfin : (Function.support fun i => g (f i)).Finite :=
    eventually_cofinite.mp (show ∀ᶠ i in cofinite, g (f i) = 0 from
      hf.tendsto_cofinite_zero hg)
  refine ⟨hfin,?_⟩
  have hlim : Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 (∑' i, f i)) := hf.hasSum
  have hsub := hlim.sub_const (∑' i, f i)
  rw [sub_self] at hsub
  obtain ⟨s,hs,hge⟩ := ((show ∀ᶠ s : Finset ι in atTop, g ((∑ i ∈ s, f i) - ∑' i, f i) = 0 from hsub hg).and (eventually_ge_atTop hfin.toFinset)).exists
  change g ((∑ i ∈ s, f i) - ∑' i, f i) = 0 at hs
  rw [map_sub, map_sum, sub_eq_zero] at hs
  exact hs.symm.trans (finsum_eq_sum_of_support_subset _ (s := s)
    (fun i hi => hge (hfin.mem_toFinset.mpr hi))).symm

namespace BlowupCoefficientRings
local notation "PosIdx" => {a : ℕ // 0 < a}
variable {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
  {GS : ℤ → Submodule R S} {deg : M →+ ℤ} {wt : M →+ ℝ} {d : PosIdx → ℕ}
  (data : ConeBulkCompletionData R S GS M deg wt d)
local notation "Idx" => (({a : PosIdx // Even (d a)} →₀ ℕ) × Finset {a : PosIdx // Odd (d a)})

theorem coneBulk_finite_level_test (hfin : ∀ B : ℝ, {β | wt β < B}.Finite) (n : ℕ) :
    ∃ U : Set (M × Idx), U.Finite ∧
      ∀ x : degreewiseBulkCoordinateCompletion data.quotData,
        (∀ p ∈ U, coneBulkCoefficient data p.1 p.2 x = 0) →
        ∀ w, (data.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent data.quotData x w) = 0 := by
  let V : Set Idx := {mb | (∀ a, (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧
    (n + 1 < a.1.1 → mb.1 a = 0)) ∧ (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n)}
  have hv : V.Finite := (superPolyBulkFiltration R d).2.2.2.2.2.2.2.1 n
  let U : Set (M × Idx) := {c | wt c < ((n + 1 : ℕ) : ℝ)} ×ˢ V
  refine ⟨U,(hfin _).prod hv,?_⟩
  intro x hx w
  refine degreewiseCompletion_limπ_eq_zero_of_levelLift_eq_zero data.quotData
    (I := ↥U) (L := fun p => coneBulkCoefficientLevel wt p.val.1 p.val.2) (N := S)
    (f := fun p => coneTensorCoefficient (R := R) (S := S) (M := M) d p.val.1 p.val.2)
    (hf := fun p => coneTensorCoefficient_eq_zero_of_mem data p.val.1 p.val.2)
    n ?_ x ?_ w
  · intro a ha
    exact mem_level_of_coneTensorCoefficient_eq_zero data n a fun c mb hc hb =>
      ha ⟨(c,mb),hc,hb⟩ (coneBulkCoefficientLevel_le_of_surviving
        (wt := wt) (d := d) c mb n hc hb)
  · intro p _
    exact (coneBulkCoefficient_eq_levelLift data p.val.1 p.val.2 x).symm.trans
      (hx p.val p.property)

theorem isOpen_actualConeBulk_filtration
    [t : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData)]
    (ht : t = degreewiseCompletionTopology data.quotData)
    (grading : ℤ × ZMod 2 → Submodule R (degreewiseBulkCoordinateCompletion data.quotData))
    (parity : ZMod 2 → Submodule R (degreewiseBulkCoordinateCompletion data.quotData))
    (F : ℕ → Ideal (degreewiseBulkCoordinateCompletion data.quotData))
    (h : IsActualConeBulkStructure data (AlgEquiv.refl : _ ≃ₐ[R] _) grading parity F)
    (n : ℕ) : IsOpen (F n : Set (degreewiseBulkCoordinateCompletion data.quotData)) := by
  rw [ht, degreewiseCompletionTopology_eq_iInf]
  refine IsOpen.mono ?_ (iInf_le _ n)
  refine (isOpen_induced_iff (t := ⊥)).mpr ⟨{0}, trivial, ?_⟩
  ext x
  rw [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  exact (isActualConeBulkStructure_filtration_iff data _ grading parity F h n x).symm

theorem tendsto_zero_of_coneBulkCoefficient
    (hfin : ∀ B : ℝ, {β | wt β < B}.Finite)
    {A : Type} [Ring A] [Algebra R A] [TopologicalSpace A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (parity : ZMod 2 → Submodule R A)
    (F : ℕ → Ideal A) (h : IsActualConeBulkStructure data e grading parity F)
    (hF : ∀ U ∈ 𝓝 (0 : A), ∃ n, (F n : Set A) ⊆ U)
    {ι : Type*} {l : Filter ι} (f : ι → A)
    (hf : ∀ c mb, ∀ᶠ i in l, coneBulkCoefficient data c mb (e (f i)) = 0) :
    Tendsto f l (𝓝 0) := by
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨n,hn⟩ := hF U hU
  obtain ⟨V,hV,htest⟩ := coneBulk_finite_level_test data hfin n
  have hall : ∀ᶠ i in l, ∀ p ∈ V, coneBulkCoefficient data p.1 p.2 (e (f i)) = 0 :=
    hV.eventually_all.mpr fun p _ => hf p.1 p.2
  exact hall.mono fun i hi => hn ((isActualConeBulkStructure_filtration_iff
    data e grading parity F h n (f i)).mpr (htest _ hi))

end BlowupCoefficientRings
end HodgeAtoms
