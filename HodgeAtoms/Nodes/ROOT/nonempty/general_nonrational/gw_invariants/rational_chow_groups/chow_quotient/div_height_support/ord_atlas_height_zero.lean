module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- At a point of height zero, the chart order of any rational function vanishes on every
locally Noetherian étale chart. -/
@[blueprint "stack_ord_atlas_height_zero"]
theorem ordAtlas_eq_zero_of_height_zero {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (ξ : StackPoints X.X)
    (hξ : @height _ (specializationPreorder (StackPoints X.X)) ξ = 0)
    (f : functionField X.X ξ) {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) X.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) (x : U) :
    ordAtlas p x f = 0 := by
  classical
  let S := ordAtlasSupport ξ p
  let V := reducedClosedSubscheme S
  let i : V ⟶ U := reducedClosedSubschemeι S
  letI : Preorder (StackPoints X.X) := specializationPreorder (StackPoints X.X)
  letI : Preorder V := specializationPreorder V
  have hno : ¬ ∃ z : V, i z = x ∧ Order.coheight z = 1 := by
    rintro ⟨z, hzx, hco⟩
    have himage : ∀ y : V, StackPoints.ofScheme p (i y) = ξ := by
      intro y
      have hyS : i y ∈ S := by
        change y.1 ∈ S
        exact y.2
      have hycl : StackPoints.ofScheme p (i y) ∈ closure ({ξ} : Set (StackPoints X.X)) := by
        change i y ∈ S
        exact hyS
      have hy_le : StackPoints.ofScheme p (i y) ≤ ξ := by
        change ξ ⤳ StackPoints.ofScheme p (i y)
        exact specializes_iff_mem_closure.mpr hycl
      have hmin : IsMin ξ := Order.height_eq_zero.mp hξ
      have hξ_le : ξ ≤ StackPoints.ofScheme p (i y) := hmin hy_le
      have hξcl : ξ ∈ closure ({StackPoints.ofScheme p (i y)} : Set (StackPoints X.X)) := by
        have hspec : StackPoints.ofScheme p (i y) ⤳ ξ := by
          change ξ ≤ StackPoints.ofScheme p (i y)
          exact hξ_le
        exact specializes_iff_mem_closure.mp hspec
      have hclosure :
          closure ({StackPoints.ofScheme p (i y)} : Set (StackPoints X.X)) =
            closure ({ξ} : Set (StackPoints X.X)) := by
        apply Set.Subset.antisymm
        · exact closure_minimal (by simpa using hycl) isClosed_closure
        · exact closure_minimal (by simpa using hξcl) isClosed_closure
      exact rationalCycleBasisT0 X hX ξ (StackPoints.ofScheme p (i y)) hclosure
    obtain ⟨s, hshead, hlen⟩ :=
      Order.exists_series_of_coheight_eq_coe z (n := 1) (by simpa using hco)
    have hstep : s.head < s.last := by
      have hs := s.step (⟨0, by rw [hlen]; omega⟩ : Fin s.length)
      simpa [RelSeries.head, RelSeries.last, Fin.last, hlen] using hs
    have hspecV : s.last ⤳ z := by
      rw [← hshead]
      exact hstep.1
    have hstrict : ¬ z ⤳ s.last := by
      intro h
      exact hstep.2 (by simpa [hshead] using h)
    have hspecU : i s.last ⤳ i z := hspecV.map i.continuous
    have himageU : StackPoints.ofScheme p (i s.last) = StackPoints.ofScheme p (i z) :=
      (himage s.last).trans (himage z).symm
    have heqU : i s.last = i z :=
      etaleChart_eq_of_specializes_of_map_eq X hX p hp (i s.last) (i z) hspecU himageU
    apply hstrict
    have hseries_eq : s.last = z := i.isClosedEmbedding.injective heqU
    simpa [hseries_eq] using (specializes_rfl : z ⤳ z)
  exact ordAtlas_eq_zero_of_not_exists_lift p x f hno

end HodgeAtoms.Stack
