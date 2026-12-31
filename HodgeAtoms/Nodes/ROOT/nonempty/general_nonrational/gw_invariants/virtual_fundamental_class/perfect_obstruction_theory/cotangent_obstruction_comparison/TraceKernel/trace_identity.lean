module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.etale_single_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.etale_single_dual_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.abstract_identity

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Der[" X "]" => DerivedCategory (Mod[X])
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

/-- The trace construction recovers the original map after pullback and
precomposition with the dual of the counit and the comparison isomorphisms. -/
theorem cotangentTraceKernel_identity
    {Y U M : StackInGroupoids.{u}} (F : StackInGroupoids.Hom U Y)
    (π : StackInGroupoids.Hom U M)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (Ω : Mod[Y]) (H : Der[U])
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      (Single[M]).obj (SheafOfModules.unit (ringCatSheaf (Ret[M]))))
    (h : EtaleSingleDualComparison F π hY hU hM Ω H trace) :
    let FE := inducedEtaleRingedToposMorphism F hY hU
    let P := modulePullback (Ret[Y]) (Ret[U]) FE
    let L : Der[Y] ⥤ Der[U] := dmStackDerivedPullback F hY hU
    let R : Der[U] ⥤ Der[M] := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
    letI := derivedSheafMonoidalClosedData (Ret[Y])
    letI := derivedSheafMonoidalClosedData (Ret[U])
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI : L.Braided := pullback_symmetric_monoidal _ _ FE
    let Ω₀ := (Single[Y]).obj Ω
    let A := (Single[U]).obj (P.obj Ω)
    let V := L.obj ((ihom Ω₀).obj (𝟙_ Der[Y]))
    let a := ringedToposSinglePullbackComparison FE 0 Ω
    ∃ ha : IsIso a,
      let v : V ⟶ (ihom A).obj (𝟙_ Der[U]) :=
        monoidalInternalDualComparison L Ω₀ ≫ (MonoidalClosed.pre (@inv _ _ _ _ a ha)).app _
      let b : A ⟶ (ihom V).obj (𝟙_ Der[U]) :=
        TauCeti.doubleDualMap A ≫ (MonoidalClosed.pre v).app _
      let δ := etaleNodalTraceDuality π hU hM V H trace
      let unitComparison := (ihom (R.obj V)).map (etaleDerivedTensorUnitIso M).inv
      let comparison := R.map (b ▷ H) ≫ δ ≫ unitComparison
      ∃ (_hb : IsIso b) (hc : IsIso comparison),
        let Pπ := inducedEtaleRingedToposMorphism π hM hU
        let Lπ : Der[M] ⥤ Der[U] := dmStackDerivedPullback π hM hU
        letI : Lπ.Braided := pullback_symmetric_monoidal _ _ Pπ
        let W := R.obj V
        let ε := (derivedPullbackDirectImageAdjunction (Ret[M]) (Ret[U]) Pπ).derivedAdj.counit.app V
        ∀ (B : Der[U]) [ExactPairing B V]
          (hχ : IsIso (monoidalInternalDualComparison Lπ W))
          (K : Der[M]) (s : A ⟶ Lπ.obj K)
          (_hV : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 V K))
          (hproj : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 H K)),
          let φ := @universalCotangentMorphismComposite U M π hU hM A H (Lπ.obj K) K s
            (𝟙 _) (by infer_instance) (trace ≫ (etaleDerivedTensorUnitIso M).inv) hproj
          (b ≫ (MonoidalClosed.pre ε).app _ ≫ inv (monoidalInternalDualComparison Lπ W) ≫
            Lπ.map (inv comparison)) ≫ Lπ.map φ = s := by
  obtain ⟨ha, _, _, hb, _, hc⟩ := etaleSingleDualComparison_data F π hY hU hM Ω H trace h
  refine ⟨ha, hb, hc, ?_⟩
  intro Pπ Lπ W ε B pair hχ K s hV hproj φ
  let iπ : Lπ.Braided := pullback_symmetric_monoidal _ _ Pπ
  let closedU := derivedSheafMonoidalClosedData (Ret[U])
  let closedM := derivedSheafMonoidalClosedData (Ret[M])
  dsimp only [φ]
  rw [universalCotangentMorphismComposite_def, IsIso.inv_id, Category.comp_id]
  refine @traceKernel_abstract_identity (Der[M]) (Der[U]) _ _ _ _ _ _ closedM closedU
    Lπ iπ _ (derivedPullbackDirectImageAdjunction (Ret[M]) (Ret[U]) Pπ).derivedAdj
    _ H _ B pair K _ trace (etaleDerivedTensorUnitIso M).inv _ hb s hχ hV hproj _ hc ?_
  rw [etaleNodalTraceDuality_eq_traceDualityMorphism]

end HodgeAtoms.Stack
