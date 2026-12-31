module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction_formula_predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
attribute [local instance] _root_.Child1

local notation "cochain" => ComplexShape.up ℤ
local notation "Lφ" => ringedToposTotalLeftPullback R S φ
local notation "Rφ" => unboundedTotalDirectImage φ
local notation "Fc" => Functor.mapHomologicalComplex (modulePullback R S φ) cochain
local notation "Gc" => Functor.mapHomologicalComplex (moduleDirectImage φ) cochain

set_option maxHeartbeats 1200000 in
/-- The unit and counit comparison squares give the resolution formulas on
flat-term K-flat source resolutions and K-injective target replacements. -/
@[blueprint "ringed_topos_derived_adjunction_resolution_formulas"]
theorem ringedToposDerivedAdjunctionResolutionFormulas
    (ordinary : modulePullback R S φ ⊣ moduleDirectImage φ) (adj : Lφ ⊣ Rφ)
    (h :
    let ModR := SheafOfModules.{w} (ringCatSheaf R)
    let ModS := SheafOfModules.{w} (ringCatSheaf S)
    let QR := DerivedCategory.Q (C := ModR)
    let QS := DerivedCategory.Q (C := ModS)
    let WS := HomologicalComplex.quasiIso ModS cochain
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    let α := ringedToposPullbackCochainComparison R S φ
    let hReplace : ∀ X : CochainComplex ModS ℤ,
        ∃ (I : CochainComplex ModS ℤ) (i : X ⟶ I), QuasiIso i ∧ I.IsKInjective :=
      fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
    letI : (Gc ⋙ QR).HasRightDerivedFunctor WS :=
      (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
    let β : Gc ⋙ QR ⟶ QS ⋙ Rφ := (Gc ⋙ QR).totalRightDerivedUnit QS WS
    (∀ X : CochainComplex ModR ℤ,
      adj.unit.app (QR.obj X) ≫ (Rφ).map (α.app X) =
        QR.map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app X) ≫
          β.app ((Fc).obj X)) ∧
    (∀ Y : CochainComplex ModS ℤ,
      (Lφ).map (β.app Y) ≫ adj.counit.app (QS.obj Y) =
        α.app ((Gc).obj Y) ≫ QS.map (((Adjunction.mapHomologicalComplex ordinary) cochain).counit.app Y)))
            :
    RingedToposDerivedAdjunctionResolutionFormulas R S φ ordinary adj := by
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  obtain ⟨hUnit, hCounit⟩ := h
  have h4 :
      ∀ {X X' : DerivedCategory ModR} {Y Y' : DerivedCategory ModS}
        (a : X ⟶ X') (b : Y ⟶ Y') (f : (Lφ).obj X' ⟶ Y),
        adj.homEquiv X Y' ((Lφ).map a ≫ f ≫ b) =
          a ≫ adj.homEquiv X' Y f ≫ (Rφ).map b := by
    intro X X' Y Y' a b f
    rw [← Category.assoc ((Lφ).map a) f b,
      adj.homEquiv_naturality_right ((Lφ).map a ≫ f) b,
      adj.homEquiv_naturality_left a f, Category.assoc]
  let hReplace : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ,
      ∃ (I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) (i : X ⟶ I),
        QuasiIso i ∧ CochainComplex.IsKInjective I :=
    fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
  letI : (Gc ⋙ DerivedCategory.Q
        (C := SheafOfModules.{w} (ringCatSheaf R))).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain) :=
    (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
  have hβiso : ∀ (I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ),
      CochainComplex.IsKInjective I →
      IsIso (((Gc ⋙ DerivedCategory.Q
          (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit
        (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S)))
        (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) := by
    intro I hk
    obtain ⟨hAdd, hDerived, J, j, hj, hJ, hAll⟩ := kinjective_computation φ I
    obtain ⟨hUnit, -, -⟩ := hAll I (𝟙 I) inferInstance hk
    exact hUnit
  have hαiso : ∀ (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (res : FlatKResolution.{w} (J := J) R X),
      IsIso ((ringedToposPullbackCochainComparison R S φ).app res.P) := by
    intro X res
    let P := res.P
    let ModR := SheafOfModules.{w} (ringCatSheaf R)
    let ModS := SheafOfModules.{w} (ringCatSheaf S)
    let F := modulePullback R S φ
    letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    let FH := F.mapHomotopyCategory cochain
    let QhR := DerivedCategory.Qh (C := ModR)
    let QhS := DerivedCategory.Qh (C := ModS)
    letI : (FH ⋙ QhS).HasLeftDerivedFunctor (HomotopyCategory.quasiIso ModR cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
    let ε := (FH ⋙ QhS).totalLeftDerivedCounit QhR
      (HomotopyCategory.quasiIso ModR cochain)
    let q := HomotopyCategory.quotient ModR cochain
    obtain ⟨hAdd, hDerived, ec, hEq, -, -⟩ :=
      ringedToposTotalLeftPullback_flatKResolution_comparison R S φ
    have hEq2 : ((FH ⋙ QhS).totalLeftDerived QhR
          (HomotopyCategory.quasiIso ModR cochain)).map ((q ⋙ QhR).map res.toK) ≫
        (ec X res).hom = ε.app (q.obj res.P) :=
      hEq X res
    have hε : IsIso (ε.app (q.obj res.P)) := by
      have hIsoQ : IsIso (QhR.map (q.map res.toK)) :=
        Localization.inverts DerivedCategory.Qh _ _
          ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 res.quasi_iso)
      haveI : IsIso ((q ⋙ QhR).map res.toK) := by
        rwa [Functor.comp_map]
      rw [← hEq2, isIso_comp_left_iff]
      infer_instance
    unfold ringedToposPullbackCochainComparison
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj, isIso_comp_left_iff, isIso_comp_right_iff]
    exact hε
  exact ⟨by
    intro X res
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    haveI : QuasiIso res.toK := res.quasi_iso
    have hIsoQ : IsIso (DerivedCategory.Q.map res.toK) :=
      Localization.inverts DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) cochain)
        res.toK res.quasi_iso
    have hIsoA : IsIso ((ringedToposPullbackCochainComparison R S φ).app res.P) :=
      hαiso X res
    refine ⟨hIsoA, ((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P, ?_, ?_⟩
    · intro n
      simp
    · calc adj.unit.app (DerivedCategory.Q.obj X)
          = inv (DerivedCategory.Q.map res.toK) ≫
              (adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                (Rφ).map ((Lφ).map (DerivedCategory.Q.map res.toK))) := by
            have hnat : adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                (Rφ).map ((Lφ).map (DerivedCategory.Q.map res.toK)) =
                (DerivedCategory.Q.map res.toK) ≫ adj.unit.app (DerivedCategory.Q.obj X) := by
              have h := adj.unit.naturality (DerivedCategory.Q.map res.toK)
              simpa [Functor.comp_map, Functor.id_map] using h
            rw [hnat, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = inv (DerivedCategory.Q.map res.toK) ≫
              (DerivedCategory.Q.map
                  (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫
                ((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
                    (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app
                  (((modulePullback R S φ).mapHomologicalComplex cochain).obj res.P) ≫
                (Rφ).map (inv ((ringedToposPullbackCochainComparison R S φ).app res.P)) ≫
                (Rφ).map ((Lφ).map (DerivedCategory.Q.map res.toK))) := by
            have hunit : DerivedCategory.Q.map
                    (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫
                  ((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
                    (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app
                  (((modulePullback R S φ).mapHomologicalComplex cochain).obj res.P) =
                adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                  (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P) :=
              (hUnit res.P).symm
            have tail : ((adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                  (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P)) ≫
                (Rφ).map (inv ((ringedToposPullbackCochainComparison R S φ).app res.P))) =
                adj.unit.app (DerivedCategory.Q.obj res.P) := by
              calc ((adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                      (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P)) ≫
                    (Rφ).map (inv ((ringedToposPullbackCochainComparison R S φ).app res.P)))
                  = adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                      ((Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P) ≫
                        (Rφ).map (inv ((ringedToposPullbackCochainComparison R S φ).app res.P))) :=
                    Category.assoc _ _ _
                _ = adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                      (Rφ).map (((ringedToposPullbackCochainComparison R S φ).app res.P) ≫
                        inv ((ringedToposPullbackCochainComparison R S φ).app res.P)) :=
                    congrArg (fun s ↦ adj.unit.app (DerivedCategory.Q.obj res.P) ≫ s)
                      ((Functor.map_comp (Rφ) _ _).symm)
                _ = adj.unit.app (DerivedCategory.Q.obj res.P) ≫ (Rφ).map (𝟙 _) :=
                    congrArg (fun s ↦ adj.unit.app (DerivedCategory.Q.obj res.P) ≫ (Rφ).map s)
                      (IsIso.hom_inv_id _)
                _ = adj.unit.app (DerivedCategory.Q.obj res.P) ≫ 𝟙 _ :=
                    congrArg (fun s ↦ adj.unit.app (DerivedCategory.Q.obj res.P) ≫ s)
                      (Functor.map_id (Rφ) _)
                _ = adj.unit.app (DerivedCategory.Q.obj res.P) :=
                    Category.comp_id _
            have hstep : adj.unit.app (DerivedCategory.Q.obj res.P) =
                (DerivedCategory.Q.map
                    (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫
                  ((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
                    (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app
                  (((modulePullback R S φ).mapHomologicalComplex cochain).obj res.P)) ≫
                  (Rφ).map (inv ((ringedToposPullbackCochainComparison R S φ).app res.P)) := by
              calc adj.unit.app (DerivedCategory.Q.obj res.P)
                  = (adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                      (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P)) ≫
                      (Rφ).map (inv ((ringedToposPullbackCochainComparison R S φ).app res.P)) :=
                    tail.symm
                _ = (DerivedCategory.Q.map
                      (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫
                    ((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
                      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app
                    (((modulePullback R S φ).mapHomologicalComplex cochain).obj res.P)) ≫
                      (Rφ).map (inv ((ringedToposPullbackCochainComparison R S φ).app res.P)) :=
                    congrArg
                      (fun s ↦ s ≫ (Rφ).map
                        (inv ((ringedToposPullbackCochainComparison R S φ).app res.P)))
                      hunit.symm
            rw [hstep]
            exact congrArg (fun s ↦ inv (DerivedCategory.Q.map res.toK) ≫ s)
              ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
        _ = inv (DerivedCategory.Q.map res.toK) ≫
              DerivedCategory.Q.map
                  (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫
              ((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
                  (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app
                (((modulePullback R S φ).mapHomologicalComplex cochain).obj res.P) ≫
              (Rφ).map (inv ((ringedToposPullbackCochainComparison R S φ).app res.P)) ≫
              (Rφ).map ((Lφ).map (DerivedCategory.Q.map res.toK)) := by
            simp only [Category.assoc], by
    intro Y I repl hq hk
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    haveI : QuasiIso repl := hq
    haveI hIsoB : IsIso (DerivedCategory.Q.map repl) :=
      Localization.inverts DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)
        repl hq
    haveI hIsoBI : IsIso (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) := hβiso I hk
    refine ⟨hIsoBI, ((Adjunction.mapHomologicalComplex ordinary) cochain).counit.app I, ?_, ?_⟩
    · intro n
      simp
    · have hnat' : adj.counit.app (DerivedCategory.Q.obj Y) ≫
          (DerivedCategory.Q.map repl) =
          (Lφ).map ((Rφ).map (DerivedCategory.Q.map repl)) ≫
            adj.counit.app (DerivedCategory.Q.obj I) := by
        have h := adj.counit.naturality (DerivedCategory.Q.map repl)
        simpa [Functor.comp_map, Functor.id_map] using h
      have hcounit' : (Lφ).map ((((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) ≫ adj.counit.app (DerivedCategory.Q.obj I) =
          (ringedToposPullbackCochainComparison R S φ).app ((Gc).obj I) ≫ DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).counit.app I) :=
        hCounit I
      have htail : ((Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫ (Lφ).map (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) =
          (Lφ).map (𝟙 _) := by
        calc ((Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫ (Lφ).map (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I))
            = (Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI ≫ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) :=
              (Functor.map_comp (Lφ) _ _).symm
          _ = (Lφ).map (𝟙 _) := congrArg (Lφ).map (IsIso.inv_hom_id _)
      have tail' : ((((Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫ (Lφ).map ((((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I))) ≫ adj.counit.app (DerivedCategory.Q.obj I)) =
              adj.counit.app (DerivedCategory.Q.obj I)) :=
        ((congrArg (fun s ↦ s ≫ adj.counit.app (DerivedCategory.Q.obj I)) htail).trans (congrArg (fun s ↦ s ≫ adj.counit.app (DerivedCategory.Q.obj I)) (Functor.map_id (Lφ) _))).trans
          (Category.id_comp _)
      have hstep' : adj.counit.app (DerivedCategory.Q.obj I) =
          (Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫
            ((ringedToposPullbackCochainComparison R S φ).app ((Gc).obj I) ≫ DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).counit.app I)) := by
        have h1 : adj.counit.app (DerivedCategory.Q.obj I) =
            (((Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫ (Lφ).map (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) ≫ adj.counit.app (DerivedCategory.Q.obj I)) := tail'.symm
        have h2 : (((Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫ (Lφ).map (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) ≫ adj.counit.app (DerivedCategory.Q.obj I)) =
            (Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫
              ((Lφ).map (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ adj.counit.app (DerivedCategory.Q.obj I)) := Category.assoc _ _ _
        have h3 : ((Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫
              ((Lφ).map (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ adj.counit.app (DerivedCategory.Q.obj I))) =
            (Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫
              ((ringedToposPullbackCochainComparison R S φ).app ((Gc).obj I) ≫ DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).counit.app I)) :=
          congrArg (fun s ↦ (Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫ s) hcounit'
        exact h1.trans (h2.trans h3)
      calc adj.counit.app (DerivedCategory.Q.obj Y)
          = adj.counit.app (DerivedCategory.Q.obj Y) ≫
              ((DerivedCategory.Q.map repl) ≫ inv (DerivedCategory.Q.map repl)) := by
            rw [IsIso.hom_inv_id, Category.comp_id]
        _ = ((Lφ).map ((Rφ).map (DerivedCategory.Q.map repl)) ≫
              adj.counit.app (DerivedCategory.Q.obj I)) ≫
              inv (DerivedCategory.Q.map repl) := by
            calc adj.counit.app (DerivedCategory.Q.obj Y) ≫
                    ((DerivedCategory.Q.map repl) ≫ inv (DerivedCategory.Q.map repl))
                = (adj.counit.app (DerivedCategory.Q.obj Y) ≫
                    (DerivedCategory.Q.map repl)) ≫
                    inv (DerivedCategory.Q.map repl) :=
                  (Category.assoc _ _ _).symm
              _ = ((Lφ).map ((Rφ).map (DerivedCategory.Q.map repl)) ≫
                    adj.counit.app (DerivedCategory.Q.obj I)) ≫
                    inv (DerivedCategory.Q.map repl) :=
                  congrArg (fun s ↦ s ≫ inv (DerivedCategory.Q.map repl)) hnat'
        _ = (Lφ).map ((Rφ).map (DerivedCategory.Q.map repl)) ≫
              (((Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫
                ((ringedToposPullbackCochainComparison R S φ).app ((Gc).obj I) ≫ DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).counit.app I))) ≫
                inv (DerivedCategory.Q.map repl)) := by
            rw [hstep']
            exact Category.assoc _ _ _
        _ = (Lφ).map ((Rφ).map (DerivedCategory.Q.map repl)) ≫
              (Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫
              (ringedToposPullbackCochainComparison R S φ).app ((Gc).obj I) ≫
              DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).counit.app I) ≫
              inv (DerivedCategory.Q.map repl) := by
            exact congrArg (fun s ↦ (Lφ).map ((Rφ).map (DerivedCategory.Q.map repl)) ≫ s)
              ((Category.assoc _ _ _).trans
                (congrArg (fun t ↦ (Lφ).map (@CategoryTheory.inv _ _ _ _ (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) hIsoBI) ≫ t)
                  (Category.assoc _ _ _))), by
    intro X Y res I repl hq hk
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    haveI : QuasiIso res.toK := res.quasi_iso
    haveI : QuasiIso repl := hq
    have hIsoQ : IsIso (DerivedCategory.Q.map res.toK) :=
      Localization.inverts DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) cochain)
        res.toK res.quasi_iso
    have hIsoA : IsIso ((ringedToposPullbackCochainComparison R S φ).app res.P) :=
      hαiso X res
    have hIsoBI : IsIso (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) := hβiso I hk
    have hIsoB : IsIso (DerivedCategory.Q.map repl) :=
      Localization.inverts DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)
        repl hq
    have hunit3 : DerivedCategory.Q.map
            (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫
          (((Gc ⋙ DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).totalRightDerivedUnit (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))) (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app ((Fc).obj res.P)) =
        adj.unit.app (DerivedCategory.Q.obj res.P) ≫
          (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P) :=
      (hUnit res.P).symm
    have hForward : ∀ α : (Fc).obj res.P ⟶ I,
        ∃ β : res.P ⟶ (Gc).obj I,
          (∀ n, β.f n = (ordinary.homEquiv (res.P.X n) (I.X n)) (α.f n)) ∧
          adj.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)
            ((Lφ).map (inv (DerivedCategory.Q.map res.toK)) ≫
              (ringedToposPullbackCochainComparison R S φ).app res.P ≫
              DerivedCategory.Q.map α ≫ inv (DerivedCategory.Q.map repl)) =
            inv (DerivedCategory.Q.map res.toK) ≫
              DerivedCategory.Q.map β ≫
              (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
                (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫
              (Rφ).map (inv (DerivedCategory.Q.map repl)) := by
      intro α
      refine ⟨((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I α, ?_, ?_⟩
      · intro n
        simp
      · have hnat : (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app ((Fc).obj res.P)) ≫ (Rφ).map (DerivedCategory.Q.map α) =
            DerivedCategory.Q.map ((Gc).map α) ≫ (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) := (NatTrans.naturality _ _).symm
        have hnat2 := (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))) hnat)
        calc adj.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)
                ((Lφ).map (inv (DerivedCategory.Q.map res.toK)) ≫
                  (ringedToposPullbackCochainComparison R S φ).app res.P ≫
                  DerivedCategory.Q.map α ≫ inv (DerivedCategory.Q.map repl))
            = inv (DerivedCategory.Q.map res.toK) ≫
                adj.homEquiv (DerivedCategory.Q.obj res.P) (DerivedCategory.Q.obj Y)
                  ((ringedToposPullbackCochainComparison R S φ).app res.P ≫
                    DerivedCategory.Q.map α ≫ inv (DerivedCategory.Q.map repl)) := by
              rw [Adjunction.homEquiv_naturality_left]
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                (adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                  (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P ≫
                    DerivedCategory.Q.map α ≫ inv (DerivedCategory.Q.map repl))) := by
              rw [Adjunction.homEquiv_apply]
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                ((adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                  (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P)) ≫
                  ((Rφ).map (DerivedCategory.Q.map α) ≫
                    (Rφ).map (inv (DerivedCategory.Q.map repl)))) := by
              rw [Functor.map_comp, Functor.map_comp,
                ← Category.assoc (adj.unit.app (DerivedCategory.Q.obj res.P))]
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                (((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app ((Fc).obj res.P))) ≫ ((Rφ).map (DerivedCategory.Q.map α) ≫
                    (Rφ).map (inv (DerivedCategory.Q.map repl)))) := congrArg
            (fun t ↦ inv (DerivedCategory.Q.map res.toK) ≫
              (t ≫ ((Rφ).map (DerivedCategory.Q.map α) ≫
                (Rφ).map (inv (DerivedCategory.Q.map repl))))) hunit3.symm
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ ((DerivedCategory.Q.map ((Gc).map α) ≫ (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) ≫
                    (Rφ).map (inv (DerivedCategory.Q.map repl)))) := ((congrArg (inv (DerivedCategory.Q.map res.toK) ≫ ·) (Category.assoc _ _ _)).trans
            (congrArg (fun t ↦ inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ t)) hnat2))
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                (DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P ≫ (Gc).map α) ≫
                  ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) := by
            have e1 : inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ (((DerivedCategory.Q.map ((Gc).map α) ≫ (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))))) =
                inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ (DerivedCategory.Q.map ((Gc).map α) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))))) := congrArg (fun t ↦ inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ t)) (Category.assoc _ _ _)
            have e2 : inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ (DerivedCategory.Q.map ((Gc).map α) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))))) =
                inv (DerivedCategory.Q.map res.toK) ≫ (((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ DerivedCategory.Q.map ((Gc).map α)) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) := congrArg (inv (DerivedCategory.Q.map res.toK) ≫ ·) (Category.assoc _ _ _).symm
            have e3 : inv (DerivedCategory.Q.map res.toK) ≫ (((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ DerivedCategory.Q.map ((Gc).map α)) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) =
                inv (DerivedCategory.Q.map res.toK) ≫ (DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P ≫ (Gc).map α) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) := congrArg (fun t ↦ inv (DerivedCategory.Q.map res.toK) ≫ (t ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))))) (Functor.map_comp _ _ _).symm
            exact e1.trans (e2.trans e3)
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                (DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I α) ≫
                  ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) := by
              congr 1
    have hLeftRep : ∀ f : (Lφ).obj (DerivedCategory.Q.obj X) ⟶ DerivedCategory.Q.obj Y,
        ∃ α : (Fc).obj res.P ⟶ I,
          f = (Lφ).map (inv (DerivedCategory.Q.map res.toK)) ≫
            (ringedToposPullbackCochainComparison R S φ).app res.P ≫
            DerivedCategory.Q.map α ≫ inv (DerivedCategory.Q.map repl) := by
      intro f
      haveI : IsIso ((ringedToposPullbackCochainComparison R S φ).app res.P) := hIsoA
      haveI : CochainComplex.IsKInjective I := hk
      let f' : DerivedCategory.Q.obj ((Fc).obj res.P) ⟶ DerivedCategory.Q.obj I :=
        inv ((ringedToposPullbackCochainComparison R S φ).app res.P) ≫
          (Lφ).map (DerivedCategory.Q.map res.toK) ≫ f ≫ DerivedCategory.Q.map repl
      obtain ⟨α, hα⟩ := CochainComplex.IsKInjective.Q_map_surjective ((Fc).obj res.P) I f'
      refine ⟨α, ?_⟩
      rw [hα]
      simp only [f', Category.assoc, IsIso.hom_inv_id, Category.comp_id,
        IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc, IsIso.inv_hom_id,
        Functor.map_id, Category.id_comp]
    refine ⟨hForward, fun β ↦ ?_, hLeftRep, ?_⟩
    · refine ⟨(((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β, ?_, ?_⟩
      · intro n
        simp
      · have huniq : ((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P ≫ (Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β) = β :=
              (Adjunction.homEquiv_apply _ _ _ _).symm.trans (Equiv.apply_symm_apply _ β)
        have hnat : (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app ((Fc).obj res.P)) ≫ (Rφ).map (DerivedCategory.Q.map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) =
            DerivedCategory.Q.map ((Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫ (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) := (NatTrans.naturality _ _).symm
        have hnat2 := (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))) hnat)
        calc adj.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)
                ((Lφ).map (inv (DerivedCategory.Q.map res.toK)) ≫
                  (ringedToposPullbackCochainComparison R S φ).app res.P ≫
                  DerivedCategory.Q.map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β) ≫ inv (DerivedCategory.Q.map repl))
            = inv (DerivedCategory.Q.map res.toK) ≫
                adj.homEquiv (DerivedCategory.Q.obj res.P) (DerivedCategory.Q.obj Y)
                  ((ringedToposPullbackCochainComparison R S φ).app res.P ≫
                    DerivedCategory.Q.map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β) ≫ inv (DerivedCategory.Q.map repl)) := by
              rw [Adjunction.homEquiv_naturality_left]
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                (adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                  (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P ≫
                    DerivedCategory.Q.map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β) ≫ inv (DerivedCategory.Q.map repl))) := by
              rw [Adjunction.homEquiv_apply]
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                ((adj.unit.app (DerivedCategory.Q.obj res.P) ≫
                  (Rφ).map ((ringedToposPullbackCochainComparison R S φ).app res.P)) ≫
                  ((Rφ).map (DerivedCategory.Q.map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫
                    (Rφ).map (inv (DerivedCategory.Q.map repl)))) := by
              rw [Functor.map_comp, Functor.map_comp,
                ← Category.assoc (adj.unit.app (DerivedCategory.Q.obj res.P))]
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                (((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app ((Fc).obj res.P))) ≫ ((Rφ).map (DerivedCategory.Q.map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫
                    (Rφ).map (inv (DerivedCategory.Q.map repl)))) := congrArg
            (fun t ↦ inv (DerivedCategory.Q.map res.toK) ≫
              (t ≫ ((Rφ).map (DerivedCategory.Q.map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫
                (Rφ).map (inv (DerivedCategory.Q.map repl))))) hunit3.symm
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ ((DerivedCategory.Q.map ((Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫ (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) ≫
                    (Rφ).map (inv (DerivedCategory.Q.map repl)))) := ((congrArg (inv (DerivedCategory.Q.map res.toK) ≫ ·) (Category.assoc _ _ _)).trans
            (congrArg (fun t ↦ inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ t)) hnat2))
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                (DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P ≫ (Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫
                  ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) := by
            have e1 : inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ (((DerivedCategory.Q.map ((Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫ (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I)) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))))) =
                inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ (DerivedCategory.Q.map ((Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))))) := congrArg (fun t ↦ inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ t)) (Category.assoc _ _ _)
            have e2 : inv (DerivedCategory.Q.map res.toK) ≫ ((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ (DerivedCategory.Q.map ((Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))))) =
                inv (DerivedCategory.Q.map res.toK) ≫ (((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ DerivedCategory.Q.map ((Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β))) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) := congrArg (inv (DerivedCategory.Q.map res.toK) ≫ ·) (Category.assoc _ _ _).symm
            have e3 : inv (DerivedCategory.Q.map res.toK) ≫ (((DerivedCategory.Q).map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P) ≫ DerivedCategory.Q.map ((Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β))) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) =
                inv (DerivedCategory.Q.map res.toK) ≫ (DerivedCategory.Q.map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app res.P ≫ (Gc).map ((((Adjunction.mapHomologicalComplex ordinary) cochain).homEquiv res.P I).symm β)) ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) := congrArg (fun t ↦ inv (DerivedCategory.Q.map res.toK) ≫ (t ≫ ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl))))) (Functor.map_comp _ _ _).symm
            exact e1.trans (e2.trans e3)
          _ = inv (DerivedCategory.Q.map res.toK) ≫
                (DerivedCategory.Q.map β ≫
                  ((((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫ (Rφ).map (inv (DerivedCategory.Q.map repl)))) := by
              congr 1
              congr 1
              congr 1
    · intro g
      obtain ⟨α, hα⟩ := hLeftRep
        ((adj.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)).symm g)
      obtain ⟨β, -, hβ⟩ := hForward α
      refine ⟨β, ?_⟩
      calc g
          = adj.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)
              ((adj.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)).symm g) :=
            (Equiv.apply_symm_apply _ g).symm
        _ = adj.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)
              ((Lφ).map (inv (DerivedCategory.Q.map res.toK)) ≫
                (ringedToposPullbackCochainComparison R S φ).app res.P ≫
                DerivedCategory.Q.map α ≫ inv (DerivedCategory.Q.map repl)) :=
            congrArg (adj.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)) hα
        _ = inv (DerivedCategory.Q.map res.toK) ≫
              DerivedCategory.Q.map β ≫
              (((Gc ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
                (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) cochain)).app I) ≫
              (Rφ).map (inv (DerivedCategory.Q.map repl)) := hβ, h4⟩

end CategoryTheory.Sheaf
