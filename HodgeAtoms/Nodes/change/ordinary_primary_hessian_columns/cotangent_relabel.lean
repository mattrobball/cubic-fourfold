module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».qrr_flow.supersymmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.cotangent_iso_equiv
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A lift of the relabelling equivalence to the tautological curve carrying
section j to section i identifies the pullback of line i with line j. -/
theorem relabel_pullback_cotangent_iso_of_curve_equiv
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (hM : IsDeligneMumford (stableMapDMRealization F n β).X)
    (r : StackOver.Hom (stableMapDMRealization F n β) (stableMapDMRealization F n β))
    (hr : StackInGroupoids.Hom.IsFiberwiseEquiv r.left) (i j : Fin n) :
    let M := (stableMapDMRealization F n β).X
    let p := chosenStableMapMarkedCotangentPresentation F n β hM
    ∀ (φ : StackInGroupoids.Hom p.U p.U) (_ : φ.IsFiberwiseEquiv)
      (_ : Cell(p.U, M; φ.vcomp p.π, p.π.vcomp r.left))
      (_ : Cell(M, p.U; (p.σ j).vcomp φ, Pseudofunctor.StrongTrans.vcomp r.left (p.σ i))),
      Nonempty (rationalSectionPullbackTarget r.left hM hM
          (stableMapPsiPowerCotangentModule F n β hM p i) ≅
        stableMapPsiPowerCotangentModule F n β hM p j) := by
  intro M p φ hφ eπ eσ
  have hcart : IsTwoCartesian φ p.π p.π r.left :=
    isTwoCartesian_of_isFiberwiseEquiv hφ hr eπ.hom.as
      (fun U => ⟨eπ.inv.as.app U,
        congrArg (fun m => m.as.app U) eπ.hom_inv_id,
        congrArg (fun m => m.as.app U) eπ.inv_hom_id⟩)
  obtain ⟨eΩ, -⟩ := (dmRelativeDifferentialBaseChange hM p.hU hM p.hU
    p.π p.π r.left φ hcart).exists
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism p.π hM p.hU).structureMap).1
  have lines : Nonempty (stackSectionCotangentModule hM p.hU p.π (Pseudofunctor.StrongTrans.vcomp r.left (p.σ i)) ≅
      stackSectionCotangentModule hM p.hU p.π (p.σ j)) := by
    rw [stackSectionCotangentModule_eq, stackSectionCotangentModule_eq,
      dmModulePullback_def, dmModulePullback_def]
    have step := (dmModulePullback (p.σ j) p.hU hM).mapIso eΩ
    rw [dmModulePullback_def, dmModulePullback_def] at step
    exact ⟨(dmModulePullbackTwoIso p.hU hM eσ Ω).symm.trans
      ((dmModulePullbackCompIso p.hU p.hU hM φ (p.σ j) Ω).trans step)⟩
  obtain ⟨e⟩ := rationalSectionPullbackTarget_stableMapPsiPowerCotangentModule_iso F n β hM r i
  obtain ⟨l⟩ := lines
  rw [stableMapPsiPowerCotangentModule_def p j]
  exact ⟨e.trans ((SheafOfModules.restrictScalars.{1}
    (structureSheafComparison M).inv).mapIso l)⟩

end HodgeAtoms.Stack
