module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».qrr_flow.api
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».qrr_flow.unstable.api
import HodgeAtoms.Nodes.«def».qrr_flow.perm_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.curve
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
import HodgeAtoms.Nodes.«def».qrr_flow.symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction
import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.NaiveCotangentSquare
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.«def».qrr_flow.supersymmetry
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section

section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

namespace HodgeAtoms

/-- Pushforward through a commuting square of proper morphisms of DM stacks. -/
theorem chowPushforward_endomorphism_square {M P : StackOver (Spec (.of ℂ))}
    (hM : IsSeparatedDMFiniteType M) (hP : IsSeparatedDMFiniteType P)
    (ev : StackOver.Hom M P) (he : IsProperMorphismDMStacks hM hP ev)
    (r : StackOver.Hom M M) (hr : IsProperMorphismDMStacks hM hM r)
    (q : StackOver.Hom P P) (hq : IsProperMorphismDMStacks hP hP q)
    (hc : (show M.toOver ⟶ P.toOver from r ≫ ev) = (show M.toOver ⟶ P.toOver from ev ≫ q))
    (k : ℤ) (z : rationalChowGroup M.X k) :
    chowProperPushforward ℂ k hP hP q hq (chowProperPushforward ℂ k hM hP ev he z) =
      chowProperPushforward ℂ k hM hP ev he (chowProperPushforward ℂ k hM hM r hr z) := by
  have hcongr : ∀ (g h : StackOver.Hom M P) (_ : g = h)
      (hg : IsProperMorphismDMStacks hM hP g) (hh : IsProperMorphismDMStacks hM hP h),
      chowProperPushforward ℂ k hM hP g hg = chowProperPushforward ℂ k hM hP h hh := by
    rintro g _ rfl hg hh
    rfl
  have h₁ := (chowProperPushforward_comp ℂ k hM hP hP ev q he hq).2
  have h₂ := (chowProperPushforward_comp ℂ k hM hM hP r ev hr he).2
  have h₃ := hcongr _ _ hc (dmStackProperComposition hM hM hP r ev hr he)
    (dmStackProperComposition hM hP hP ev q he hq)
  exact congrArg (fun f => f z) (h₁.symm.trans (h₃.symm.trans h₂))

/-- Evaluation and summation transport the relabeling of twisted descendants to the
Koszul rule for numerical curve classes. -/
theorem qrrFlowTwistedCorrelator_snd_perm_of_descendant
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (d : effectiveNumericalCurveClasses F.structureMap) (b : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (ha : ∀ i, a i ∈ DirectSum.summand ℂ
      (fun j => (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j) (e i))
    (hdesc : ∀ (β : IntegralSingularHomology 2 (ComplexPoint F.over)),
      let M := stableMapDMRealization F n β
      let hM := stableMapDMRealization_dm F n β
      let D := Stack.gwVirtualDimension F n β
      let A := fun k => rationalChowGroup M.X k
      let z := fun (c : Fin n → ℕ) (j t : ℕ) (m : ℤ) =>
        qrrFlowTwistingOperation n β W hW V j t m
          (DirectSum.component ℚ ℤ A m
            (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (c i)).prod
              (DirectSum.lof ℚ ℤ A D (virtualFundamentalClass F n β D))))
      ∀ (r : StackOver.Hom M M) (hr : IsProperMorphismDMStacks hM hM r)
        (_ : ∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨Opposite.op S⟩),
          (r.left.app ⟨Opposite.op S⟩).toFunctor.obj x = stableMapMarkingRelabeling F n β σ x)
        (_ : ∀ S : Scheme.{0}, (r.left.app ⟨Opposite.op S⟩).toFunctor.IsEquivalence)
        (_ : chowProperPushforward ℂ D hM hM r hr (virtualFundamentalClass F n β D) =
          virtualFundamentalClass F n β D)
        (j t : ℕ) (m : ℤ),
        chowProperPushforward ℂ (m - (j : ℤ)) hM hM r hr (z b j t m) =
          z (b ∘ σ) j t m) :
    (qrrFlowTwistedCorrelator F W hW V n (b ∘ σ)).2 d (a ∘ σ) =
      bulkKoszulSign (fun i => (e i : ℤ)) σ • (qrrFlowTwistedCorrelator F W hW V n b).2 d a := by
  classical
  rw [qrrFlowTwistedCorrelator_snd_apply_eq_sum, qrrFlowTwistedCorrelator_snd_apply_eq_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  let := degreeStableMapProperty_isClosed F n β
  obtain ⟨rSlice, hApp, r, _, _, hobj, hcoh, hequiv, _, hM, hr, hv⟩ :=
    relabelEquivariance F n β σ
  obtain ⟨q, heq, hc⟩ := markingRelabel_evaluationProduct F n β σ _ rSlice hApp r hcoh
  let X := schemePower F.over n
  let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack X.left, schemeStackMap X.hom⟩
  have props := schemePower_projective_integral F n
  let : AlgebraicGeometry.IsIntegral X.left := props.1
  let : IsLocallyNoetherian X.left := props.2.1
  let : IsProjective X.hom := props.2.2.1
  let : LocallyOfFiniteType X.hom := props.2.2.2.1
  let : LocallyOfFiniteType (X.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  have hP : IsSeparatedDMFiniteType P := schemeStackOver_dm_ft X
  have hq := properDMStack_hom_isProper hP hP (schemeStackOver_isProper X) q
  let ev := evaluationProductMorphism F n β
  have he := properDMStack_hom_isProper hM hP
    (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2 ev
  have hs : (∑ i, ((b ∘ σ) i : ℤ)) = ∑ i, (b i : ℤ) := Equiv.sum_comp σ fun i => (b i : ℤ)
  rw [qrrFlowTwistedCorrelator_fst_expand, qrrFlowTwistedCorrelator_fst_expand, Finset.smul_sum]
  refine Finset.sum_congr (by rw [hs]) fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_zsmul]
  apply congrArg
  let D := Stack.gwVirtualDimension F n β
  let m := D - ∑ i, (b i : ℤ)
  let A := fun k => rationalChowGroup (stableMapDMRealization F n β).X k
  let z := qrrFlowTwistingOperation n β W hW V j t m
    (DirectSum.component ℚ ℤ A m
      (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
        (DirectSum.lof ℚ ℤ A D (virtualFundamentalClass F n β D))))
  have H := schemePowerStack_pairing_perm F n σ e a ha (m - (j : ℤ)) hP q heq hq
    (chowProperPushforward ℂ (m - (j : ℤ)) hM hP ev he z)
  have hz := hdesc β r hr hobj hequiv (hv D) j t m
  rw [chowPushforward_endomorphism_square hM hP ev he r hr q hq hc _ z, hz] at H
  unfold qrrFlowTwistedEvaluationCyclePart
  dsimp only
  erw [hs]
  exact H

end HodgeAtoms
end

section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A right adjoint preserves invariant objects when its left adjoint intertwines
the given autoequivalences. -/
theorem rightAdjoint_invariant_of_equiv_square {C D : Type*} [Category* C] [Category* D]
    {P : C ⥤ D} {G : D ⥤ C} (adj : P ⊣ G)
    (R : C ⥤ C) (K : D ⥤ D) [R.IsEquivalence] [K.IsEquivalence]
    (sq : P ⋙ K ≅ R ⋙ P) (x : D) (hx : K.obj x ≅ x) :
    Nonempty (R.obj (G.obj x) ≅ G.obj x) := by
  let r := R.asEquivalence
  let k := K.asEquivalence
  have h : k.inverse ⋙ G ≅ G ⋙ r.inverse :=
    Adjunction.rightAdjointUniq
      (Adjunction.ofNatIsoLeft (adj.comp k.toAdjunction) sq)
      (r.toAdjunction.comp adj)
  have t : G.obj x ≅ r.inverse.obj (G.obj x) :=
    G.mapIso (k.unitIso.app x ≪≫ k.inverse.mapIso hx) ≪≫ h.app x
  exact ⟨R.mapIso t ≪≫ r.counitIso.app (G.obj x)⟩

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

/-- A fiberwise self-equivalence of a DM stack induces an equivalence of étale modules. -/
theorem modulePullback_isEquivalence_of_fiberwise {M : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (r : StackInGroupoids.Hom M M) (hr : r.IsFiberwiseEquiv) :
    (Sheaf.modulePullback.{1} (RingEt[M]) (RingEt[M])
      (inducedEtaleRingedToposMorphism r hM hM)).IsEquivalence := by
  let : ∀ t, (r.app t).toFunctor.IsEquivalence := fun t =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff r).mp hr t.as.unop
  let J := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence r
  let P := fun g : StackInGroupoids.Hom M M =>
    Sheaf.modulePullback.{1} (RingEt[M]) (RingEt[M]) (inducedEtaleRingedToposMorphism g hM hM)
  let E : ModEt[M] ≌ ModEt[M] := CategoryTheory.Equivalence.mk (P r) (P J.inv)
    ((etaleModuleCompIso r J.inv hM hM hM).symm ≪≫
      etaleModuleTwoIso J.counit hM hM ≪≫ etaleModuleIdIso M hM).symm
    ((etaleModuleCompIso J.inv r hM hM hM).symm ≪≫
      etaleModuleTwoIso J.unit.symm hM hM ≪≫ etaleModuleIdIso M hM)
  exact E.isEquivalence_functor

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {F : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over)}

/-- A lift of a self-equivalence to the universal curve preserving the target map
preserves the underived push-pull of any étale module on the target. -/
theorem StableMapUniversalCurve.pushPull_invariant (U : StableMapUniversalCurve F n β)
    (hM : IsDeligneMumford (stableMapDMRealization F n β).X)
    (r : StackInGroupoids.Hom (stableMapDMRealization F n β).X (stableMapDMRealization F n β).X)
    (hr : r.IsFiberwiseEquiv)
    (g : StackInGroupoids.Hom U.curve U.curve) (hg : g.IsFiberwiseEquiv)
    (hp : Cell(U.curve, (stableMapDMRealization F n β).X; g.vcomp U.proj, U.proj.vcomp r))
    (hf : Cell(U.curve, schemeStack F.scheme; g.vcomp U.f, U.f))
    (E : ModEt[schemeStack F.scheme]) :
    let M := (stableMapDMRealization F n β).X
    Nonempty ((Sheaf.modulePullback.{1} (RingEt[M]) (RingEt[M])
      (inducedEtaleRingedToposMorphism r hM hM)).obj (U.pushPull hM E) ≅ U.pushPull hM E) := by
  intro M
  have hU := U.isDeligneMumford
  have hF := schemeStack_isDeligneMumford F.scheme
  let R : ModEt[M] ⥤ ModEt[M] :=
    Sheaf.modulePullback (RingEt[M]) (RingEt[M]) (inducedEtaleRingedToposMorphism r hM hM)
  let K : ModEt[U.curve] ⥤ ModEt[U.curve] :=
    Sheaf.modulePullback (RingEt[U.curve]) (RingEt[U.curve]) (inducedEtaleRingedToposMorphism g hU hU)
  let : R.IsEquivalence := modulePullback_isEquivalence_of_fiberwise hM r hr
  let : K.IsEquivalence := modulePullback_isEquivalence_of_fiberwise hU g hg
  let P : ModEt[M] ⥤ ModEt[U.curve] :=
    Sheaf.modulePullback (RingEt[M]) (RingEt[U.curve]) (inducedEtaleRingedToposMorphism U.proj hM hU)
  let G : ModEt[U.curve] ⥤ ModEt[M] :=
    Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism U.proj hM hU)
  let T : ModEt[schemeStack F.scheme] ⥤ ModEt[U.curve] :=
    Sheaf.modulePullback (RingEt[schemeStack F.scheme]) (RingEt[U.curve])
      (inducedEtaleRingedToposMorphism U.f hF hU)
  have sq : P ⋙ K ≅ R ⋙ P :=
    (etaleModuleCompIso U.proj g hM hU hU).symm ≪≫ etaleModuleTwoIso hp hM hU ≪≫
      etaleModuleCompIso r U.proj hM hM hU
  have fix : T ⋙ K ≅ T :=
    (etaleModuleCompIso U.f g hF hU hU).symm ≪≫ etaleModuleTwoIso hf hF hU
  let adj : P ⊣ G := Sheaf.modulePullbackDirectImageAdjunction (RingEt[M]) (RingEt[U.curve])
    (inducedEtaleRingedToposMorphism U.proj hM hU)
  rw [StableMapUniversalCurve.pushPull_def]
  exact rightAdjoint_invariant_of_equiv_square adj R K sq (T.obj E) (fix.app E)

/-- The projection formula for the index Chern character needs only a lift of
the equivalence to the universal curve over the target. -/
theorem stableMapIndexChernCharacter_pushforward_of_curve_equiv
    (U : StableMapUniversalCurve F n β)
    (r : StackOver.Hom (stableMapDMRealization F n β) (stableMapDMRealization F n β))
    (hr : r.left.IsFiberwiseEquiv)
    (hrProper : IsProperMorphismDMStacks (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r)
    (g : StackInGroupoids.Hom U.curve U.curve) (hg : g.IsFiberwiseEquiv)
    (hp : Cell(U.curve, (stableMapDMRealization F n β).X; g.vcomp U.proj, U.proj.vcomp r.left))
    (hf : Cell(U.curve, schemeStack F.scheme; g.vcomp U.f, U.f))
    (V : ModEt[schemeStack F.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack F.scheme]) V)
    (k : ℕ) (m : ℤ) (x : rationalChowGroup (stableMapDMRealization F n β).X m) :
    chowProperPushforward ℂ (m - (k : ℤ)) (stableMapDMRealization_dm F n β)
        (stableMapDMRealization_dm F n β) r hrProper
        (stableMapIndexChernCharacter n β V hV k m x) =
      stableMapIndexChernCharacter n β V hV k m
        (chowProperPushforward ℂ m (stableMapDMRealization_dm F n β)
          (stableMapDMRealization_dm F n β) r hrProper x) := by
  let M := (stableMapDMRealization F n β).X
  have hM : IsDeligneMumford M := (stableMapDMRealization_dm F n β).1
  let P : ModEt[M] ⥤ ModEt[M] :=
    Sheaf.modulePullback (RingEt[M]) (RingEt[M]) (inducedEtaleRingedToposMorphism r.left hM hM)
  let T := SheafOfModules.restrictScalars.{1} (structureSheafComparison M).hom
  let S := SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv
  have hTS : T ⋙ S = 𝟭 _ := by
    unfold T S
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.inv_hom_id]
    rfl
  have inv : ∀ (E : ModEt[schemeStack F.scheme])
      (L : SheafOfModules.{1} (structureSheaf M.toSchPseudofunctor)),
      Nonempty (T.obj L ≅ U.pushPull hM E) →
      Nonempty (rationalSectionPullbackTarget r.left hM hM L ≅ L) := by
    rintro E L ⟨e⟩
    obtain ⟨i⟩ := U.pushPull_invariant hM r.left hr g hg hp hf E
    have hL : S.obj (T.obj L) = L := by rw [← Functor.comp_obj, hTS]; rfl
    exact ⟨S.mapIso (P.mapIso e ≪≫ i ≪≫ e.symm) ≪≫ eqToIso hL⟩
  obtain ⟨R⟩ := stableMapIndexResolution_nonempty U hM V hV
  exact stableMapIndexChernCharacter_relabel_pushforward_of_inv F n β V hV U R r hrProper
    (inv R.A _ R.represents_A) (inv R.B _ R.represents_B) k m x

end HodgeAtoms.Stack
end

section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Cotangent modules along maps related by a lift of a base self-equivalence. -/
theorem stackSectionCotangentModule_equiv_square {M U : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (π : StackInGroupoids.Hom U M) (s t : StackInGroupoids.Hom M U)
    (r : StackInGroupoids.Hom M M) (hr : r.IsFiberwiseEquiv)
    (g : StackInGroupoids.Hom U U) (hg : g.IsFiberwiseEquiv)
    (hp : Cell(U,M; g.vcomp π, π.vcomp r))
    (hs : Cell(M,U; s.vcomp g, t)) :
    Nonempty (stackSectionCotangentModule hM hU π s ≅
      stackSectionCotangentModule hM hU π t) := by
  have cart : IsTwoCartesian g π π r :=
    isTwoCartesian_of_isFiberwiseEquiv hg hr hp.hom.as
      (fun T => ⟨hp.inv.as.app T, congrArg (fun m => m.as.app T) hp.hom_inv_id,
        congrArg (fun m => m.as.app T) hp.inv_hom_id⟩)
  obtain ⟨i, _⟩ := (dmRelativeDifferentialBaseChange hM hU hM hU π π r g cart).exists
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism π hM hU).structureMap).1
  rw [dmModulePullback_def] at i
  have j := (dmModulePullback s hU hM).mapIso i.symm
  rw [stackSectionCotangentModule_eq, stackSectionCotangentModule_eq,
    dmModulePullback_def, dmModulePullback_def]
  rw [dmModulePullback_def] at j
  exact ⟨j ≪≫ (dmModulePullbackCompIso hU hU hM g s Ω).symm ≪≫
    dmModulePullbackTwoIso hU hM hs Ω⟩

/-- A lift respecting the marking sections gives the pushforward formula for psi powers. -/
theorem stableMapPsiPower_pushforward_of_curve_equiv
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (r : StackOver.Hom (stableMapDMRealization F n β) (stableMapDMRealization F n β))
    (hr : r.left.IsFiberwiseEquiv)
    (hrProper : IsProperMorphismDMStacks (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r) :
    let M := (stableMapDMRealization F n β).X
    let hM := (stableMapDMRealization_dm F n β).1
    let p := chosenStableMapMarkedCotangentPresentation F n β hM
    ∀ (g : StackInGroupoids.Hom p.U p.U) (_ : g.IsFiberwiseEquiv)
      (_ : Cell(p.U,M; g.vcomp p.π, p.π.vcomp r.left))
      (_ : Cell(M,p.U; (p.σ (σ i)).vcomp g, r.left.vcomp (p.σ i)))
      (e : ℕ) (m : ℤ) (x : rationalChowGroup M m),
      chowProperPushforward ℂ (m - (e : ℤ)) (stableMapDMRealization_dm F n β)
          (stableMapDMRealization_dm F n β) r hrProper
          (stableMapPsiPower F n β (σ i) e m x) =
        stableMapPsiPower F n β i e m
          (chowProperPushforward ℂ m (stableMapDMRealization_dm F n β) (stableMapDMRealization_dm F n β) r hrProper x) := by
  intro M hM p g hg hp hs e m x
  refine stableMapPsiPower_relabel_pushforward_of_iso F n β σ i e m r hrProper ?_ x
  obtain ⟨a⟩ := rationalSectionPullbackTarget_stableMapPsiPowerCotangentModule_iso F n β hM r i
  obtain ⟨b⟩ := stackSectionCotangentModule_equiv_square hM p.hU p.π (p.σ (σ i))
    (r.left.vcomp (p.σ i)) r.left hr g hg hp hs
  rw [stableMapPsiPowerCotangentModule_def _ (σ i)]
  exact ⟨a ≪≫ (SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv).mapIso b.symm⟩

end HodgeAtoms.Stack
end
