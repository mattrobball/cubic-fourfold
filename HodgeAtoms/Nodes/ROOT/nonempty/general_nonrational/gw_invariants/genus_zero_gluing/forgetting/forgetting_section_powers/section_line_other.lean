module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.other_open_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.etale_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.def.stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For a stable-range genus-zero marked section at i and another marking j distinct from i, the cotangent module at the successor of j on the enlarged stable-map stack pulls back to the old cotangent module at j. -/
@[blueprint "HodgeAtoms.Stack.forgettingSection_line_other"]
theorem forgettingSection_line_other
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β hStable i)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hM' : IsSeparatedDMFiniteType (stableMapDMRealization Y (n + 1) β))
    (j : Fin n) (hj : j ≠ i) :
    Nonempty (rationalSectionPullbackTarget s.hom.left hM.1 hM'.1
        (stableMapPsiPowerCotangentModule Y (n + 1) β hM'.1
          (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1) j.succ) ≅
      stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) j) := by
  let M := (stableMapDMRealization Y n β).X
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
  let q := chosenStableMapMarkedCotangentPresentation Y (n+1) β hM'.1
  let P := twoFibreProductStack s.hom.left q.π
  let π : StackInGroupoids.Hom P M := TauCeti.Stack.twoFiberProduct.fst.{1,0} s.hom.left q.π
  let g : StackInGroupoids.Hom P q.U := TauCeti.Stack.twoFiberProduct.snd.{1,0} s.hom.left q.π
  obtain ⟨A, u, v, t, hu, hv, ⟨cell⟩, ⟨eo⟩, ⟨en⟩⟩ :=
    forgettingSection_other_open_comparison Y n β hStable i s hM hM' j hj
  have hP : IsDeligneMumford P :=
    dmStackFibreProduct_isDeligneMumford s.hom.left q.π hM.1 hM'.1 q.hU
  have eu := isRepresentableWith_etale_of_representableOpenImmersion hu
  have ev := isRepresentableWith_etale_of_representableOpenImmersion hv
  have rep : IsRepresentableWith (fun _ _ _ => True) u := by
    obtain ⟨ha,hp,h⟩ := (isRepresentableWith_iff u).mp eu
    refine (isRepresentableWith_iff u).mpr ⟨ha,hp,fun T x => ?_⟩
    obtain ⟨R,-⟩ := h T x
    exact ⟨R,trivial⟩
  have hA := HodgeAtoms.isDeligneMumford_of_representable u rep hP
  have cart : IsTwoCartesian (A := P) (B := q.U) (C := M)
      (D := (stableMapDMRealization Y (n+1) β).X) g π q.π s.hom.left :=
    HodgeAtoms.isTwoCartesian_snd_fst s.hom.left q.π
  obtain ⟨pb⟩ := section_pullback_cotangent q j.succ hM.1 hP s.hom.left π g cart (t.vcomp u) en
  let w : A.toSchPseudofunctor ⟶ M.toSchPseudofunctor := u.vcomp π
  have cmp : Nonempty (stackSectionCotangentModule hM.1 hP π (t.vcomp u) ≅
      stackSectionCotangentModule hM.1 p.hU p.π (p.σ j)) := by
    obtain ⟨a⟩ := markedCotangentIsoOfEtale hM.1 hP hA π w u eu
      (Bicategory.rightUnitor w).symm t (t.vcomp u) (Iso.refl _)
    obtain ⟨b⟩ := markedCotangentIsoOfEtale hM.1 p.hU hA p.π w v ev
      (cell ≪≫ (Bicategory.rightUnitor w).symm) t (p.σ j) eo
    rw [stackSectionCotangentModule_eq, stackSectionCotangentModule_eq,
      HodgeAtoms.dmModulePullback_def, HodgeAtoms.dmModulePullback_def]
    exact ⟨a.symm ≪≫ b⟩
  rw [stableMapPsiPowerCotangentModule_def p j]
  exact ⟨pb ≪≫ (SheafOfModules.restrictScalars.{1}
    (structureSheafComparison M).inv).mapIso cmp.some⟩

end HodgeAtoms.Stack
