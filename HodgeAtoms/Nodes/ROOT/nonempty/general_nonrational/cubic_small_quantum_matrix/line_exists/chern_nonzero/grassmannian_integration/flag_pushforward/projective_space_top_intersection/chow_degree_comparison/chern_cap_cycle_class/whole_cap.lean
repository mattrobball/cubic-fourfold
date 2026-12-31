module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_dimension
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_closed_pushforward.rational_section_divisor_iso

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms

open scoped Classical in
/-- On an integral scheme, the first Chern cap of the fundamental cycle is the class of the divisor
of any nonzero rational section. -/
theorem cyclesChernCap_genericPoint {K : Type u} [Field K]
    (U : Scheme.{u}) [U.Over (Spec (CommRingCat.of K))]
    [LocallyOfFiniteType (U ↘ Spec (CommRingCat.of K))]
    [IsLocallyNoetherian U] [AlgebraicGeometry.IsIntegral U]
    (M : U.Modules) [SheafOfModules.isInvertible U M] {O : U.Opens}
    (e : _root_.SheafOfModules.free (R := U.ringCatSheaf.over O) PUnit ≅ M.over O)
    (hO : Dense (O : Set U)) {n : ℤ}
    (hgen : genericPoint U ∈ pointsOfDimension U (n + 1)) :
    HodgeAtoms.Chow.cyclesChernCap K M
        ⟨Function.locallyFinsuppWithin.single (genericPoint U) 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩ =
      cycleClass ⟨HodgeAtoms.Chow.rationalSectionDivisor M e hO,
        HodgeAtoms.Chow.rationalSectionDivisor_mem_cyclesOfDimension K M e hO hgen⟩ := by
  let ι := AlgebraicGeometry.cycleComponentι U (genericPoint U)
  have : IsIso ι := by
    change IsIso (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {genericPoint U}, isClosed_closure⟩).subschemeι
    rw [Scheme.isIso_subschemeι_iff_eq_bot]
    have hcl : (⟨closure {genericPoint U}, isClosed_closure⟩ : TopologicalSpace.Closeds U) = ⊤ := by
      ext x
      simp
    rw [hcl, Scheme.IdealSheafData.vanishingIdeal_top]
    exact U.nilradical_eq_bot
  have hEx := TauCeti.SheafOfModules.exists_dense_open_trivialization
    ((Scheme.Modules.pullback ι).obj M)
  let e₁ := hEx.choose_spec.2.2.some
  rw [HodgeAtoms.Chow.cyclesChernCap_eq_of_section K M hgen e₁ hEx.choose_spec.2.1]
  obtain ⟨g, hg⟩ := HodgeAtoms.Chow.exists_rationalSectionDivisor_eq_map_add_div_of_iso
    (asIso ι) ((Scheme.Modules.pullback ι).obj M) M (Iso.refl _) e₁ hEx.choose_spec.2.1 e hO
  dsimp only [asIso_hom] at hg
  refine (cycleClass_eq_cycleClass_iff.mpr (mem_ratEquiv_of_coe_eq_map_div ι
    (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hgen) g ?_)).symm
  change HodgeAtoms.Chow.rationalSectionDivisor M e hO -
      AlgebraicCycle.map ι Order.height Order.height
        (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback ι).obj M) e₁
          hEx.choose_spec.2.1) =
    AlgebraicCycle.map ι Order.height Order.height (AlgebraicCycle.div g)
  rw [hg, AlgebraicCycle.map_add, add_sub_cancel_left]

end HodgeAtoms
