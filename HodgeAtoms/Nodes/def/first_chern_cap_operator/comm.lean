module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.pushforward
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

/-! First Chern cap operators of two invertible sheaves commute on Chow groups. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.Chow

/-- On a quasi-compact scheme `X` locally of finite type over a field `k`, the first Chern cap operators of two invertible sheaves `M` and `N` commute: `c₁(N) ∩ (c₁(M) ∩ β) = c₁(M) ∩ (c₁(N) ∩ β)` in `CH_n(X)` for every `β ∈ CH_{n+2}(X)`. -/
@[blueprint "first_chern_cap_operator.comm"]
lemma ChowGroup.chernCap_comm (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    [X.Over (Spec (CommRingCat.of k))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (M N : X.Modules) [SheafOfModules.isInvertible X M] [SheafOfModules.isInvertible X N]
    {n : ℤ} (β : ChowGroup X (n + 1 + 1)) :
    HodgeAtoms.Chow.ChowGroup.chernCap k N (n := n)
        (HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n + 1) β) =
      HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n)
        (HodgeAtoms.Chow.ChowGroup.chernCap k N (n := n + 1) β) := by
  classical
  obtain ⟨γ, rfl⟩ := cycleClass_surjective β
  have hfin : γ.val.support.Finite := by
    have hcov : ∀ z : X, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ (U ∩ γ.val.support).Finite := by
      intro z
      obtain ⟨t, ht, hft⟩ := γ.val.supportLocallyFiniteWithinDomain z (Set.mem_univ z)
      obtain ⟨U, hUt, hU, hzU⟩ := mem_nhds_iff.mp ht
      exact ⟨U, hU, hzU, hft.subset (Set.inter_subset_inter_left _ hUt)⟩
    choose U hU hzU hfinU using hcov
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU (fun z _ => Set.mem_iUnion.mpr ⟨z, hzU z⟩)
    refine (F.finite_toSet.biUnion fun z _ => hfinU z).subset ?_
    intro x hx
    obtain ⟨z, hzF, hxU⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Set.mem_biUnion hzF ⟨hxU, hx⟩
  let s := hfin.toFinset
  have hγ : γ = ∑ x ∈ s.attach, γ.val x.1 •
      (⟨Function.locallyFinsuppWithin.single x.1 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension
          (mem_cyclesOfDimension_iff.mp γ.2 (hfin.mem_toFinset.mp x.2))⟩ :
        cyclesOfDimension X (n + 1 + 1)) := by
    apply Subtype.ext; ext y
    let evalY : cyclesOfDimension X (n + 1 + 1) →+ ℤ :=
      { toFun := fun c => (c : AlgebraicCycle X ℤ) y, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hEval : ∀ c : cyclesOfDimension X (n + 1 + 1), evalY c = (c : AlgebraicCycle X ℤ) y := fun _ => rfl
    change evalY γ = evalY _; rw [map_sum]
    by_cases hy : y ∈ s
    · rw [Finset.sum_eq_single ⟨y, hy⟩]
      · rw [map_zsmul, hEval, hEval]; simp [Function.locallyFinsuppWithin.single_apply]
      · intro x _ hne
        have hxy : x.1 ≠ y := fun h => hne (Subtype.ext h)
        rw [map_zsmul, hEval]; simp [Function.locallyFinsuppWithin.single_apply, hxy.symm]
      · intro hnm; exact absurd (Finset.mem_attach s ⟨y, hy⟩) hnm
    · rw [Finset.sum_eq_zero]
      · have hy0 : y ∉ γ.val.support := fun h => hy (hfin.mem_toFinset.mpr h)
        rw [hEval]; simpa [Function.mem_support] using hy0
      · intro x _
        have hxy : x.1 ≠ y := fun h => hy (h ▸ x.2)
        rw [map_zsmul, hEval]; simp [Function.locallyFinsuppWithin.single_apply, hxy.symm]
  rw [hγ, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  congr 1
  have hx : x.1 ∈ pointsOfDimension X (n + 1 + 1) :=
    mem_cyclesOfDimension_iff.mp γ.2 (hfin.mem_toFinset.mp x.2)
  let W := cycleComponent X x.1
  let ι := cycleComponentι X x.1
  let : W.Over (Spec (CommRingCat.of k)) := ⟨ι ≫ (X ↘ Spec (CommRingCat.of k))⟩
  have : ι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (W ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (ι ≫ (X ↘ Spec (CommRingCat.of k))))
  have : IsLocallyNoetherian W := HodgeAtoms.Chow.isLocallyNoetherian_cycleComponent x.1
  let M' := (Scheme.Modules.pullback ι).obj M
  let N' := (Scheme.Modules.pullback ι).obj N
  have hExM := TauCeti.SheafOfModules.exists_dense_open_trivialization M'
  have hExN := TauCeti.SheafOfModules.exists_dense_open_trivialization N'
  let sM := hExM.choose_spec.2.2.some
  let hUM := hExM.choose_spec.2.1
  let sN := hExN.choose_spec.2.2.some
  let hUN := hExN.choose_spec.2.1
  rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass,
    HodgeAtoms.Chow.cyclesChernCap_eq_of_section k M hx sM hUM]
  conv_rhs =>
    rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass,
      HodgeAtoms.Chow.cyclesChernCap_eq_of_section k N hx sN hUN]
  let dM : cyclesOfDimension W (n + 1) :=
    ⟨HodgeAtoms.Chow.rationalSectionDivisor M' sM hUM,
      HodgeAtoms.Chow.rationalSectionDivisor_mem_cyclesOfDimension k M' sM hUM
        (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx)⟩
  let dN : cyclesOfDimension W (n + 1) :=
    ⟨HodgeAtoms.Chow.rationalSectionDivisor N' sN hUN,
      HodgeAtoms.Chow.rationalSectionDivisor_mem_cyclesOfDimension k N' sN hUN
        (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx)⟩
  have hPushM : ∀ h, cycleClass ⟨AlgebraicCycle.map ι height height
      (HodgeAtoms.Chow.rationalSectionDivisor M' sM hUM), h⟩ =
      ChowGroup.pushforward ι (cycleClass dM) := by
    intro _; rw [ChowGroup.pushforward_cycleClass]; congr 1; apply Subtype.ext
    exact (coe_cyclesPushforward dM).symm
  have hPushN : ∀ h, cycleClass ⟨AlgebraicCycle.map ι height height
      (HodgeAtoms.Chow.rationalSectionDivisor N' sN hUN), h⟩ =
      ChowGroup.pushforward ι (cycleClass dN) := by
    intro _; rw [ChowGroup.pushforward_cycleClass]; congr 1; apply Subtype.ext
    exact (coe_cyclesPushforward dN).symm
  rw [hPushM, hPushN, ChowGroup.chernCap_pushforward k ι N (cycleClass dM), ChowGroup.chernCap_pushforward k ι M (cycleClass dN),
    HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass,
    HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
  congr 1
  exact HodgeAtoms.Chow.cyclesChernCap_rationalSectionDivisor_comm k M' N'
    (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx) sM hUM sN hUN

end HodgeAtoms.Chow
