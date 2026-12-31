module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.compare
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_iso
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

/-! Isomorphic invertible sheaves have the same first Chern cap operator. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- Isomorphic invertible sheaves have the same first Chern cap operator `CH_{n+1}(X) → CH_n(X)`. -/
@[blueprint "first_chern_cap_operator.iso"]
lemma ChowGroup.chernCap_iso (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    [X.Over (Spec (CommRingCat.of k))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (M N : X.Modules) [SheafOfModules.isInvertible X M] [SheafOfModules.isInvertible X N]
    (e : M ≅ N) {n : ℤ} (β : ChowGroup X (n + 1)) :
    HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n) β =
      HodgeAtoms.Chow.ChowGroup.chernCap k N (n := n) β := by
  classical
  have h := ChowGroup.chernCap_compare k M N 1 (n := n) (fun x hx => ?_) β
  · simpa only [one_zsmul] using h
  · let W := cycleComponent X x
    let ι := cycleComponentι X x
    let M' := (Scheme.Modules.pullback ι).obj M
    let N' := (Scheme.Modules.pullback ι).obj N
    have hExM := TauCeti.SheafOfModules.exists_dense_open_trivialization M'
    have hExN := TauCeti.SheafOfModules.exists_dense_open_trivialization N'
    obtain ⟨g, hg⟩ := rationalSectionDivisor_iso_diff M' N' ((Scheme.Modules.pullback ι).mapIso e)
      hExM.choose_spec.2.2.some hExM.choose_spec.2.1 hExN.choose_spec.2.2.some
      hExN.choose_spec.2.1
    refine mem_ratEquiv_of_coe_eq_map_div (𝟙 W)
      (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx) g ?_
    rw [AddSubgroup.coe_sub, one_zsmul, AlgebraicCycle.map_id]
    exact hg

end HodgeAtoms.Chow
