module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_reach
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.birational_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.projectivity_over_C
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Blueprint.Attr
import Hironaka.Scheme.ProjectiveBundle.Proper
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Extension.Well
import Mathlib.Topology.MetricSpace.Closeds
import TauCeti.AlgebraicGeometry.IdealSheaf.Over

public section

namespace HodgeAtoms

open AlgebraicGeometry

/-- Smooth blowup reachability preserves connectedness, dimension four, and the Euler
triple-root property for smooth projective complex varieties. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.property_of_reach"]
theorem propertyOfReach (X Y : SmoothProjectiveComplexVariety)
    (hReach : BlowupReach X Y) (hConnected : ConnectedSpace X.scheme)
    (hDim : topologicalKrullDim X.scheme = 4) (hProperty : TripleRootProperty X) :
    ConnectedSpace Y.scheme ∧ topologicalKrullDim Y.scheme = 4 ∧ TripleRootProperty Y := by
  open CategoryTheory in
  have hIsoDim : ∀ {U V : Scheme.{0}}, (U ≅ V) →
      topologicalKrullDim U = topologicalKrullDim V := fun e =>
    IsHomeomorph.topologicalKrullDim_eq e.hom.homeomorph e.hom.homeomorph.isHomeomorph
  have hBlowupDim : ∀ (U : Scheme.{0}) (s : U ⟶ Spec (CommRingCat.of ℂ))
      [AlgebraicGeometry.IsIntegral U] [ConnectedSpace U] [IsProper s] [Smooth s]
      (I : U.IdealSheafData) [Smooth (I.subschemeι ≫ s)] (hI : I ≠ ⊥),
      topologicalKrullDim I.blowUp = topologicalKrullDim U := by
    intro U s _ _ _ _ I _ hI
    let : U.Over (Spec (CommRingCat.of ℂ)) := ⟨s⟩
    let : IsProper (U ↘ Spec (CommRingCat.of ℂ)) := ‹IsProper s›
    let : Smooth (U ↘ Spec (CommRingCat.of ℂ)) := ‹Smooth s›
    let : Smooth (I.subschemeι ≫ U ↘ Spec (CommRingCat.of ℂ)) := ‹Smooth (I.subschemeι ≫ s)›
    let : TopologicalSpace.NoetherianSpace U := Hironaka.Resolution.noetherianSpace_of_field s
    obtain ⟨hBlInt, hBlSep, hBlFT, _, _, _, _, ψ, hψOver, _⟩ := canonical_blowup_data U I hI
    let : AlgebraicGeometry.IsIntegral I.blowUp := hBlInt
    let : IsSeparated (I.blowUpπ ≫ s) := hBlSep
    let : FiniteType (I.blowUpπ ≫ s) := hBlFT
    have hBir : Scheme.BirationalOver (I.blowUpπ ≫ s) s := ⟨ψ, hψOver⟩
    obtain ⟨d, h1, h2⟩ := birational_dimension (I.blowUpπ ≫ s) s hBir
    exact h1.trans h2.symm
  have hBlowupPair : ∀ (B B' : SmoothProjectiveComplexVariety)
      (Z : B.scheme.IdealSheafData) (hZne : Z ≠ ⊥)
      (hZsm : Smooth (Z.subschemeι ≫ B.structureMap))
      (eB' : Over.mk (Z.blowUpπ ≫ B.structureMap) ≅ B'.over),
      topologicalKrullDim B.scheme = topologicalKrullDim B'.scheme ∧
      (topologicalKrullDim B.scheme = 4 → (TripleRootProperty B ↔ TripleRootProperty B')) := by
    intro B B' Z hZne hZsm eB'
    let : B.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨B.structureMap⟩
    have hGroth : IsGrothendieckProjective (B.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective B
    let : IsGrothendieckProjective (B.scheme ↘ Spec (CommRingCat.of ℂ)) := hGroth
    let : IsProper (B.scheme ↘ Spec (CommRingCat.of ℂ)) := hGroth.isProper
    let : ConnectedSpace B.scheme := inferInstance
    let : Smooth (B.scheme ↘ Spec (CommRingCat.of ℂ)) := B.smooth
    let : Smooth (Z.subschemeι ≫ B.scheme ↘ Spec (CommRingCat.of ℂ)) := hZsm
    let eBlB' : Z.blowUp ≅ B'.scheme := (Over.forget _).mapIso eB'
    have hDimEq : topologicalKrullDim B.scheme = topologicalKrullDim B'.scheme :=
      (hBlowupDim B.scheme B.structureMap Z hZne).symm.trans (hIsoDim eBlB')
    refine ⟨hDimEq, fun hDimB => ?_⟩
    obtain ⟨S, _Zcomp, _hZcConn, _hZcSm, _hZcCodim, _hZcSub, _hZcDisj, _hZcImg, _hZcCov,
      hStInt, hStConn, hStProp, hStSm, _hStGroth,
      hCenConn, hCenSm, hCenCodim, hStepBlow, _hCenIso,
      _hCompBlow, ⟨eLastBl, heLastBl⟩, _⟩ :=
      connected_center_reduction B.scheme Z hZne
    have hStProj : ∀ i : Fin (S.length + 1), IsProjective (S.stageMap i ≫ B.structureMap) := by
      have hProj0 : IsProjective (S.stageMap 0 ≫ B.structureMap) := by
        have : ∀ T : B.scheme.BlowUpSequence, IsProjective (T.stageMap 0 ≫ B.structureMap) := by
          intro T
          cases T with
          | nil _ =>
            change IsProjective (𝟙 B.scheme ≫ B.structureMap)
            rw [Category.id_comp]
            exact B.projective
          | cons _ _ _ =>
            change IsProjective (𝟙 B.scheme ≫ B.structureMap)
            rw [Category.id_comp]
            exact B.projective
        exact this S
      intro i
      induction i using Fin.induction with
      | zero => exact hProj0
      | succ j ih =>
        rw [AlgebraicGeometry.stageMap_succ, Category.assoc]
        let : IsProjective (S.stageMap j.castSucc ≫ B.structureMap) := ih
        exact projectivity_over_C (S.stageMap j.castSucc ≫ B.structureMap)
          (S.center j) (S.step j) (hStepBlow j)
    have hStDim : ∀ i : Fin (S.length + 1), topologicalKrullDim (S.stage i) = 4 := by
      have hDim0 : topologicalKrullDim (S.stage 0) = 4 := by
        have : ∀ T : B.scheme.BlowUpSequence,
            topologicalKrullDim (T.stage 0) = topologicalKrullDim B.scheme := by
          intro T; cases T <;> rfl
        exact (this S).trans hDimB
      intro i
      induction i using Fin.induction with
      | zero => exact hDim0
      | succ j ih =>
        have hCenterNe : S.center j ≠ ⊥ := by
          intro hbot
          have : IsIso (S.center j).subschemeι :=
            (Scheme.isIso_subschemeι_iff_eq_bot (S.center j)).mpr hbot
          let : ConnectedSpace (S.center j).subscheme := hCenConn j
          obtain ⟨z⟩ : Nonempty (S.center j).subscheme := inferInstance
          obtain ⟨m, r, hr, hm, hmr⟩ := hCenCodim j z
          have hco : Order.coheight ((S.center j).subschemeι z) = Order.coheight z :=
            Topology.IsOpenEmbedding.coheight_eq (S.center j).subschemeι
              (asIso (S.center j).subschemeι).hom.homeomorph.isOpenEmbedding
          rw [← hmr, ← hm] at hco
          have : m + r = m := by exact_mod_cast hco
          omega
        let : AlgebraicGeometry.IsIntegral (S.stage j.castSucc) := hStInt j.castSucc
        let : ConnectedSpace (S.stage j.castSucc) := hStConn j.castSucc
        let : IsProper (S.stageMap j.castSucc ≫ B.structureMap) := hStProp j.castSucc
        let : Smooth (S.stageMap j.castSucc ≫ B.structureMap) := hStSm j.castSucc
        let : Smooth ((S.center j).subschemeι ≫ S.stageMap j.castSucc ≫ B.structureMap) := hCenSm j
        obtain ⟨eStep, _, _⟩ :=
          (hStepBlow j).exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp (S.center j))
        exact (hIsoDim eStep).trans
          ((hBlowupDim (S.stage j.castSucc) (S.stageMap j.castSucc ≫ B.structureMap)
            (S.center j) hCenterNe).trans ih)
    let Vi : Fin (S.length + 1) → SmoothProjectiveComplexVariety := fun i =>
      { scheme := S.stage i
        isIntegral := hStInt i
        structureMap := S.stageMap i ≫ B.structureMap
        smooth := hStSm i
        projective := hStProj i }
    have hStepIff : ∀ i : Fin S.length,
        TripleRootProperty (Vi i.castSucc) ↔ TripleRootProperty (Vi i.succ) := by
      intro i
      let : ConnectedSpace (Vi i.castSucc).scheme := hStConn i.castSucc
      let : ConnectedSpace (S.center i).subscheme := hCenConn i
      let : Smooth ((S.center i).subschemeι ≫ (Vi i.castSucc).structureMap) := hCenSm i
      let : IrreducibleSpace (S.center i).subscheme :=
        irreducibleSpace_of_smooth_connectedSpace
          ((S.center i).subschemeι ≫ (Vi i.castSucc).structureMap)
      obtain ⟨Zv, eZ, heZ⟩ :=
        smoothConnectedProjective_of_closedImmersion (Vi i.castSucc) (S.center i).subschemeι
      let : ConnectedSpace Zv.scheme := inferInstance
      have hCenterDim : topologicalKrullDim (S.center i).subscheme ≤ 2 := by
        refine TauCeti.topologicalKrullDim_le_of_forall_coheight_le fun z => ?_
        obtain ⟨m, r, hr, hm, hmr⟩ := hCenCodim i z
        have hle4 : (Order.coheight ((S.center i).subschemeι z) : WithBot ℕ∞) ≤ 4 := by
          rw [← hStDim i.castSucc]
          exact TauCeti.coheight_le_topologicalKrullDim ((S.center i).subschemeι z)
        rw [← hmr] at hle4
        have h1 : ((m + r : ℕ) : ℕ∞) ≤ ((4 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hle4
        have hmr4 : m + r ≤ 4 := Nat.cast_le.mp h1
        rw [← hm]
        exact Nat.cast_le.mpr (by omega : m ≤ 2)
      have hZvDim : topologicalKrullDim Zv.scheme ≤ 2 := by
        rw [hIsoDim eZ]
        exact hCenterDim
      have hPropZv : TripleRootProperty Zv := lowDimensionalProperty Zv hZvDim
      obtain ⟨eStep, heStep, _⟩ :=
        (hStepBlow i).exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp (S.center i))
      have heStep' : eStep.hom ≫ (S.center i).blowUpπ ≫ (Vi i.castSucc).structureMap =
          (Vi i.succ).structureMap := by
        change eStep.hom ≫ (S.center i).blowUpπ ≫ S.stageMap i.castSucc ≫ B.structureMap =
          S.stageMap i.succ ≫ B.structureMap
        rw [← Category.assoc, heStep, AlgebraicGeometry.stageMap_succ, Category.assoc]
      exact ⟨fun h => blowupForward (Vi i.castSucc) Zv (Vi i.succ) (S.center i)
          (hCenCodim i) eZ heZ eStep heStep' h hPropZv,
        fun h => blowupDescent (Vi i.castSucc) Zv (Vi i.succ) (S.center i)
          (hCenCodim i) eZ heZ eStep heStep' h⟩
    have hChainIff : ∀ i : Fin (S.length + 1),
        TripleRootProperty (Vi 0) ↔ TripleRootProperty (Vi i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Iff.rfl
      | succ j ih => exact ih.trans (hStepIff j)
    obtain ⟨e0, he0⟩ : ∃ e0 : B.scheme ≅ (Vi 0).scheme,
        e0.hom ≫ (Vi 0).structureMap = B.structureMap := by
      have : ∀ T : B.scheme.BlowUpSequence,
          ∃ e0 : B.scheme ≅ T.stage 0, e0.hom ≫ T.stageMap 0 ≫ B.structureMap = B.structureMap := by
        intro T
        cases T with
        | nil _ => exact ⟨Iso.refl _, by change 𝟙 B.scheme ≫ 𝟙 B.scheme ≫ B.structureMap = _; simp⟩
        | cons _ _ _ => exact ⟨Iso.refl _, by change 𝟙 B.scheme ≫ 𝟙 B.scheme ≫ B.structureMap = _; simp⟩
      exact this S
    have hB0 : TripleRootProperty B ↔ TripleRootProperty (Vi 0) :=
      ⟨isomorphismInvariance B (Vi 0) e0 he0,
       isomorphismInvariance (Vi 0) B e0.symm (by rw [Iso.symm_hom, ← he0, Iso.inv_hom_id_assoc])⟩
    let eLast : (Vi (Fin.last S.length)).scheme ≅ B'.scheme := eLastBl ≪≫ eBlB'
    have heLast : eLast.hom ≫ B'.structureMap = (Vi (Fin.last S.length)).structureMap := by
      change (eLastBl.hom ≫ eB'.hom.left) ≫ B'.over.hom = S.composite ≫ B.structureMap
      rw [Category.assoc, eB'.hom.w]
      change eLastBl.hom ≫ Z.blowUpπ ≫ B.structureMap = S.composite ≫ B.structureMap
      rw [← Category.assoc, heLastBl]
    have hLastB' : TripleRootProperty (Vi (Fin.last S.length)) ↔ TripleRootProperty B' :=
      ⟨isomorphismInvariance (Vi (Fin.last S.length)) B' eLast heLast,
       isomorphismInvariance B' (Vi (Fin.last S.length)) eLast.symm
         (by rw [Iso.symm_hom, ← heLast, Iso.inv_hom_id_assoc])⟩
    exact hB0.trans ((hChainIff (Fin.last S.length)).trans hLastB')
  induction hReach with
  | refl =>
    exact ⟨hConnected, hDim, hProperty⟩
  | @tail U V _ hstep ih =>
    obtain ⟨_, hDimU, hPropU⟩ := ih
    have hConnV : ConnectedSpace V.scheme := inferInstance
    rcases hstep with hIso | ⟨Z, hZne, hZsm, ⟨e⟩⟩ | ⟨Z, hZne, hZsm, ⟨e⟩⟩
    · obtain ⟨e⟩ := hIso
      have hDimV : topologicalKrullDim V.scheme = 4 :=
        (hIsoDim ((Over.forget _).mapIso e)).symm.trans hDimU
      have hPropV : TripleRootProperty V :=
        isomorphismInvariance U V ((Over.forget _).mapIso e) e.hom.w hPropU
      exact ⟨hConnV, hDimV, hPropV⟩
    · obtain ⟨hDimEq, hIff⟩ := hBlowupPair U V Z hZne hZsm e
      exact ⟨hConnV, hDimEq.symm.trans hDimU, (hIff hDimU).mp hPropU⟩
    · obtain ⟨hDimEq, hIff⟩ := hBlowupPair V U Z hZne hZsm e
      have hDimV : topologicalKrullDim V.scheme = 4 := hDimEq.trans hDimU
      exact ⟨hConnV, hDimV, (hIff hDimV).mpr hPropU⟩

end HodgeAtoms
