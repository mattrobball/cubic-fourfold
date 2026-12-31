module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.pulled_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.nodal_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.pullback_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.pasted_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

universe u

/-- Unfolding characterization of `UniversalCotangentMorphismBaseChange`. -/
theorem universalCotangentMorphismBaseChange_iff
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶
      P₀.cotangentObject hU hC)
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) ⟶ P.cotangentObject hM hB) :
    UniversalCotangentMorphismBaseChange π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ ↔
      let K : Der[M] := P.cotangentObject hM hB
      let Lᵤ : Der[U] := P₀.cotangentObject hU hC
      let D := (system.descent π hU hM hc).data
      let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line
      ∀ {T V : StackInGroupoids.{u}} (g : StackInGroupoids.Hom T M)
        (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
        (sq : Square[V.toSchPseudofunctor; k, π'; π, g])
        (hT : IsDeligneMumford T) (hV : IsDeligneMumford V),
        ∃ hc' : hasAffineNodalSchemeCharts π',
          let D' := (system.descent π' hV hT hc').data
          let H' := (DerivedCategory.singleFunctor (DifferentialStackModules V) (-1)).obj D'.line
          let G := dmStackDerivedPullback g hM hT
          let J := dmStackDerivedPullback k hU hV
          let L := dmStackDerivedPullback π' hT hV
          let R := unboundedTotalDirectImage E[π',hT,hV]
          let e := cartesianSquareCell sq
          let θ := (dmDerivedPullbackCompIso g π' hM hT hV).symm ≪≫
            (dmEtaleDerivedTwoMorphism hM hV e).symm ≪≫ dmDerivedPullbackCompIso π k hM hU hV
          let c' : L.obj (G.obj K) ⟶ J.obj Lᵤ := θ.hom.app K ≫ J.map c
          let γ' := (canonicalProjectionMorphism (Ret[T]) (Ret[V]) E[π',hT,hV]).1 H' (G.obj K)
          let trace' : R.obj H' ⟶ 𝟙_ Der[T] :=
            @NodalTraceData.trace V T π' hV hT tr D' ≫ (etaleDerivedTensorUnitIso T).inv
          let ℓ := shiftedLinePullback E[k,hU,hV] D.line D'.line
            (system.lineBaseChange sq hU hM hV hT hc hc').hom
          letI : J.Braided := pullback_symmetric_monoidal _ _ E[k,hU,hV]
          let b := nodalCartesianDerivedComparison sq hU hM hV hT (A ⊗ H)
          let t : J.obj (A ⊗ H) ⟶ J.obj A ⊗ H' :=
            Functor.OplaxMonoidal.δ J A H ≫ (J.obj A ◁ ℓ)
          ∃ (hbc' : IsIso c') (hproj' : IsIso γ'),
            let φ' : R.obj (J.obj A ⊗ H') ⟶ G.obj K :=
              @universalCotangentMorphismComposite V T π' hV hT (J.obj A) H' (J.obj Lᵤ)
                (G.obj K) (J.map d) c' hbc' trace' hproj'
            IsIso b ∧ IsIso t ∧ G.map φ = b ≫ R.map t ≫ φ' ∧
            ∀ (aB : SmoothAtlas B.toSchPseudofunctor)
              (aC : SmoothAtlas C.toSchPseudofunctor),
              let pT := g.vcomp p
              let pV := k.vcomp p₀
              let PT := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pT) hT hB aB
              let PV := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pV) hV hC aC
              let KT : Der[T] := PT.cotangentObject hT hB
              let LV : Der[V] := PV.cotangentObject hV hC
              let jT : G.obj K ⟶ KT :=
                (@RelativeDmCotangentDescent M B T B hM hT hB hB p pT g
                  (𝟙 B.toSchPseudofunctor) (Pseudofunctor.StrongTrans.rightUnitor pT).symm
                  P PT _ _).val
              let jV : J.obj Lᵤ ⟶ LV :=
                (@RelativeDmCotangentDescent U C V C hU hV hC hC p₀ pV k
                  (𝟙 C.toSchPseudofunctor) (Pseudofunctor.StrongTrans.rightUnitor pV).symm
                  P₀ PV _ _).val
              let e' := (Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫
                Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e.symm p ≪≫
                Pseudofunctor.StrongTrans.associator k π p ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k e₀ ≪≫
                (Pseudofunctor.StrongTrans.associator k p₀ q).symm
              let cT : L.obj KT ⟶ LV :=
                (@RelativeDmCotangentDescent T B V C hT hV hB hC pT pV π' q e' PT PV _ _).val
              let γT := (canonicalProjectionMorphism (Ret[T]) (Ret[V]) E[π',hT,hV]).1 H' KT
              ∃ (hcT : IsIso cT) (hγT : IsIso γT),
                let ψ : R.obj (J.obj A ⊗ H') ⟶ KT :=
                  @universalCotangentMorphismComposite V T π' hV hT (J.obj A) H' LV KT
                    (J.map d ≫ jV) cT hcT trace' hγT
                G.map φ ≫ jT = b ≫ R.map t ≫ ψ := by
  rfl

/-- Derived direct-image comparison for the source complex suffices for the
universal cotangent morphism to commute with every Cartesian base change. -/
theorem universalCotangentMorphismBaseChange_of_comparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (D : UniversalCotangentMorphismDescentBaseData Y n β p q h iU eAbs) :
    let M := (stableMapDMRealization Y n β).X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let p₀ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
    ∀ (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
      (A : Der[U]) (d : A ⟶ P₀.cotangentObject D.hU D.hC),
      let c := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p p₀ π q
        (twoFibreProductComm p q) P P₀).val
      let K : Der[M] := P.cotangentObject D.hM D.hB
      let Lᵤ : Der[U] := P₀.cotangentObject D.hU D.hC
      let N := (D.system.descent π D.hU D.hM D.hc).data
      let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj N.line
      let trace : (unboundedTotalDirectImage E[π,D.hM,D.hU]).obj H ⟶ 𝟙_ Der[M] :=
        N.trace ≫ (etaleDerivedTensorUnitIso M).inv
      ∀ (hbc : IsIso c) (hproj : IsIso ((canonicalProjectionMorphism _ _ E[π,D.hM,D.hU]).1 H K)),
        let φ := @universalCotangentMorphismComposite U M π D.hU D.hM A H Lᵤ K d c hbc trace hproj
        (∀ {T V : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T M)
          (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
          (sq : Square[V.toSchPseudofunctor; k, π'; π, g])
          (hT : IsDeligneMumford T) (hV : IsDeligneMumford V),
          IsIso (nodalCartesianDerivedComparison sq D.hU D.hM hV hT (A ⊗ H))) →
        UniversalCotangentMorphismBaseChange π D.hU D.hM p q p₀ (twoFibreProductComm p q)
          D.hB D.hC P P₀ D.system D.hc A d c φ := by
  intro M U π p₀ P P₀ A d c K Lᵤ N H trace hbc hproj φ hb
  unfold UniversalCotangentMorphismBaseChange
  refine fun {T V} g k π' sq hT hV => ?_
  have hc' : hasAffineNodalSchemeCharts π' :=
    hasAffineNodalSchemeCharts_of_isTwoCartesian (π := π) (g := g) (k := k)
      ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
      (D.system.closed π g D.hU D.hM hT D.hc).2
  have hr := (nodalSchemeCharts_proper_flat_fp π' hV hT hc').2
  have hrep : IsRepresentableWith (fun _ _ _ => True) π' :=
    ⟨hr.1, hr.2.1, fun W m => (hr.2.2 W m).elim fun R _ => ⟨R, trivial⟩⟩
  refine ⟨hc', ?_⟩
  intro N' H' G J L R e θ c' γ' trace' ℓ b t
  letI : J.Braided := pullback_symmetric_monoidal _ _ E[k,D.hU,hV]
  haveI := N'.invertible
  haveI := N.invertible
  have hc : IsIso c' := IsIso.comp_isIso' (show IsIso (θ.hom.app K) from inferInstance)
    (J.map_isIso c)
  have hp : IsIso γ' :=
    nodalPulledCotangentProjectionIso π' hV hT hrep hc' N'.line g D.hM D.hB P
  refine ⟨hc, hp, ?_⟩
  intro φ'
  have hℓ : IsIso ℓ := shiftedLinePullback_isIso_of_finiteLocallyFree E[k,D.hU,hV]
    N.line N'.line (D.system.lineBaseChange sq D.hU D.hM hV hT D.hc hc')
    ⟨inferInstance, inferInstance⟩
  have ht : IsIso t := by unfold t; infer_instance
  have heq : G.map φ = b ≫ R.map t ≫ φ' := by
    letI : G.Braided := pullback_symmetric_monoidal _ _ E[g,D.hM,hT]
    have htr := nodalTrace_tensorUnit_baseChange sq D.hU D.hM hV hT D.hc hc' D.system
    dsimp only at htr
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq,
      etaleStructureSheafPullback_tensorUnit] at htr
    unfold b
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq]
    refine @cotangentComposite_baseChange_of_trace U M V T π g k π' D.hU D.hM hV hT θ
      (cotangentSquarePullback_isMonoidal π g k π' e D.hU D.hM hT hV)
      A H Lᵤ H' K ℓ d c hbc trace trace' (Functor.Monoidal.εIso G).inv htr ?_ hproj hp
    exact (Iso.eq_inv_comp (Functor.Monoidal.μIso G (𝟙_ Der[M]) K)).mp
      (Functor.OplaxMonoidal.left_unitality_hom G K).symm
  refine ⟨hb g k π' sq hT hV, ht, heq, ?_⟩
  intro aB aC pT pV PT PV KT LV jT jV e' cT γT
  have hcT : IsIso cT :=
    universalCotangentPastedComparison_isIso Y n β p q h iU eAbs D g k π' sq hT hV aB aC
  have hpT : IsIso γT := nodalCotangentProjectionIso π' hV hT hrep hc' N'.line D.hB PT
  refine ⟨hcT, hpT, ?_⟩
  intro ψ
  have paste : c' ≫ jV = L.map jT ≫ cT :=
    cotangentDescent_baseChange_paste π D.hU D.hM p q p₀ (twoFibreProductComm p q)
      D.hB D.hC P P₀ g k π' e hT hV PT PV
  have post : φ' ≫ jT = ψ := by
    refine sqCompositePostcomp π' hV hT (J.obj A) H' (J.obj Lᵤ) LV (G.obj K) KT
      (J.map d) (J.map d ≫ jV) c' cT jT hp hpT trace' ?_
    apply (cancel_mono cT).mp
    rw [Category.assoc, ← paste, Category.assoc, IsIso.inv_hom_id_assoc,
      Category.assoc (J.map d ≫ jV), IsIso.inv_hom_id, Category.comp_id]
  rw [heq, Category.assoc, Category.assoc, post]

/-- Over the identity on the base, Cartesian transport of the universal cotangent
morphism changes its source by an isomorphism. The trace used in the new composite
is the original trace on π. -/
theorem UniversalCotangentMorphismBaseChange.self_iso
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶
      P₀.cotangentObject hU hC)
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) ⟶ P.cotangentObject hM hB)
    (hφ : UniversalCotangentMorphismBaseChange π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ)
    (k : StackInGroupoids.Hom U U)
    (sq : Square[U.toSchPseudofunctor; k, π; π, 𝟙 M.toSchPseudofunctor]) :
    let K := P.cotangentObject hM hB
    let D := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line
    let G := dmStackDerivedPullback (𝟙 M.toSchPseudofunctor) hM hM
    let J := dmStackDerivedPullback k hU hU
    let R := unboundedTotalDirectImage E[π,hM,hU]
    let θ := (dmDerivedPullbackCompIso (𝟙 M.toSchPseudofunctor) π hM hM hU).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hU (cartesianSquareCell sq)).symm ≪≫
      dmDerivedPullbackCompIso π k hM hU hU
    let c' := θ.hom.app K ≫ J.map c
    let γ' := (canonicalProjectionMorphism (Ret[M]) (Ret[U]) E[π,hM,hU]).1 H (G.obj K)
    let trace : R.obj H ⟶ 𝟙_ Der[M] :=
      @NodalTraceData.trace U M π hU hM tr D ≫ (etaleDerivedTensorUnitIso M).inv
    ∃ (hbc : IsIso c') (hproj : IsIso γ') (ε : R.obj (A ⊗ H) ≅ R.obj (J.obj A ⊗ H)),
      ε.hom ≫ @universalCotangentMorphismComposite U M π hU hM (J.obj A) H
        (J.obj (P₀.cotangentObject hU hC)) (G.obj K) (J.map d) c' hbc trace hproj =
          φ ≫ (dmDerivedPullbackIdentityIso M hM).inv.app K := by
  obtain ⟨_, hbc, hproj, hb, ht, heq, _⟩ :=
    hφ (𝟙 M.toSchPseudofunctor) k π sq hM hU
  refine ⟨hbc, hproj, ?_⟩
  let G := dmStackDerivedPullback (𝟙 M.toSchPseudofunctor) hM hM
  let R := unboundedTotalDirectImage E[π,hM,hU]
  have transport {X Y : Der[M]} {V W : Der[U]}
      (f : X ⟶ Y) (f' : R.obj W ⟶ G.obj Y)
      (b : G.obj X ⟶ R.obj V) (t : V ⟶ W)
      (ib : IsIso b) (it : IsIso t) (eq : G.map f = b ≫ R.map t ≫ f') :
      ∃ ε : X ≅ R.obj W, ε.hom ≫ f' = f ≫ (dmDerivedPullbackIdentityIso M hM).inv.app Y := by
    let u := (dmDerivedPullbackIdentityIso M hM).symm.app X
    refine ⟨u ≪≫ asIso b ≪≫ R.mapIso (asIso t), ?_⟩
    change (u.hom ≫ b ≫ R.map t) ≫ f' = _
    rw [Category.assoc, Category.assoc, ← eq]
    exact ((dmDerivedPullbackIdentityIso M hM).inv.naturality f).symm
  exact transport φ _ _ _ hb ht heq

end HodgeAtoms.Stack
