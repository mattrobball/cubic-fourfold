module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_bubble_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_fibre_product

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- For a stable-range genus-zero marked section at i, the marked cotangent module of the enlarged stable-map stack at either marking on the new three-pointed bubble (zero or the successor of i) pulls back to the unit module. -/
@[blueprint "HodgeAtoms.Stack.forgettingSection_line_trivial"]
theorem forgettingSection_line_trivial
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β hStable i)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hM' : IsSeparatedDMFiniteType (stableMapDMRealization Y (n + 1) β))
    (a : Fin (n + 1)) (ha : a = 0 ∨ a = i.succ) :
    Nonempty (rationalSectionPullbackTarget s.hom.left hM.1 hM'.1
        (stableMapPsiPowerCotangentModule Y (n + 1) β hM'.1
          (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1) a) ≅
      SheafOfModules.unit (structureSheaf (stableMapDMRealization Y n β).X.toSchPseudofunctor)) := by
  let p := chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1
  let P := twoFibreProductStack s.hom.left p.π
  let π : StackInGroupoids.Hom P (stableMapDMRealization Y n β).X :=
    TauCeti.Stack.twoFiberProduct.fst.{1,0} s.hom.left p.π
  obtain ⟨hP,t,ht⟩ := exists_section_lift_cotangent p hM.1 s.hom.left
  obtain ⟨⟨htπ⟩,⟨htg⟩,⟨pb⟩⟩ := ht a
  obtain ⟨e⟩ := trivial_section_of_open_bubble_tests hM.1 hP
    (stableMapDMRealization Y n β).toBase π (t a) htπ
    (exists_bubble_tests_on_fibre_product Y n β hStable i s hM.1 hM'.1 p a ha (t a) htπ htg)
  exact ⟨pb ≪≫ e⟩

end HodgeAtoms.Stack
