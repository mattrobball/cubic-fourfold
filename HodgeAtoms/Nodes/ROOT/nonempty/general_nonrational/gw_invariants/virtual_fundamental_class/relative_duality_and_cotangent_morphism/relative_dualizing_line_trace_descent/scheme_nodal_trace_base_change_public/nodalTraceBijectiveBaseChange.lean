module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.localModelTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.stdPullbackStructureSheafModelCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedPushforwardBaseChangeModelCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryCone
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryModel
import StacksFrontier.AlgebraicGeometry.AmpleLocallyClosed.Basic
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.PerfectPairing
import StacksFrontier.Homology.DerivedCategory.Bridge.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules
  (derivedPushforwardBaseChange derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q
  (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

set_option quotPrecheck false in
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q
  (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

set_option quotPrecheck false in
local notation "R[" f "]" =>
  @Stacks.Duality.derivedPushforward _ _ f
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)

set_option quotPrecheck false in
local notation "LS[" X "]" =>
  Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X

set_option quotPrecheck false in
local notation "NodalComplex[" C "]" =>
  @DerivedCategory.singleFunctor (Scheme.Modules C) _ _ (HasDerivedCategory.standard _) (-1)
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)

local notation "Comparison[" f ", " f' ", " g ", " g' ", " sq "]" =>
  derivedPushforwardBaseChange f f' g g' (CommSq.mk (CommSq.w (IsPullback.toCommSq sq)))

set_option quotPrecheck false in
local notation "Shift[" C ", " C' ", " g' ", " L ", " β "]" =>
  α[g'].app (OneTerm[C].obj L) ≫ DerivedCategory.Q.map
    (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
      (ComplexShape.up ℤ) (-1)).app L).hom ≫ OneTerm[C'].map β)

set_option quotPrecheck false in
local notation "G[" X "]" =>
  (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor

/-- Transport of `HodgeAtoms.LocalModel.trace_baseChange_bijective` to the standard derived
category model: for a proper flat finitely presented morphism between quasi-compact
quasi-separated schemes and any pullback square over a quasi-compact quasi-separated base, a
bijective trace on a complex with quasi-coherent cohomology base changes to a bijective trace
on its derived pullback satisfying the derived base-change square. -/
@[blueprint "HodgeAtoms.standardModel_trace_baseChange_bijective"]
theorem standardModel_trace_baseChange_bijective
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y)
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [IsProper f] [AlgebraicGeometry.Flat f] [LocallyOfFinitePresentation f]
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    [CompactSpace X'] [QuasiSeparatedSpace X']
    [CompactSpace Y'] [QuasiSeparatedSpace Y']
    (M : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard X.Modules))
    (hM : ∀ j : ℤ,
      ((@DerivedCategory.homologyFunctor X.Modules _ _
        (HasDerivedCategory.standard X.Modules) j).obj M).IsQuasicoherent)
    (τ : R[f].obj M ⟶ derivedStructureSheaf Y)
    (hτ : ∀ K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard X.Modules),
      (∀ j : ℤ,
        ((@DerivedCategory.homologyFunctor X.Modules _ _
          (HasDerivedCategory.standard X.Modules) j).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ M => R[f].map t ≫ τ)) :
    ∃ τ' : R[f'].obj (L[g'].obj M) ⟶ derivedStructureSheaf Y',
      (derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app M ≫ τ' =
        L[g].map τ ≫ (derivedPullbackStructureSheafIso g).hom ∧
      ∀ K : @DerivedCategory X'.Modules _ _ (HasDerivedCategory.standard X'.Modules),
        (∀ j : ℤ,
          ((@DerivedCategory.homologyFunctor X'.Modules _ _
            (HasDerivedCategory.standard X'.Modules) j).obj K).IsQuasicoherent) →
        Function.Bijective (fun t : K ⟶ L[g'].obj M => R[f'].map t ≫ τ') := by
  let EX := Stacks.StacksDraft.DerivedModel.schemeModulesComparison X
  let EY := Stacks.StacksDraft.DerivedModel.schemeModulesComparison Y
  let EX' := Stacks.StacksDraft.DerivedModel.schemeModulesComparison X'
  let EY' := Stacks.StacksDraft.DerivedModel.schemeModulesComparison Y'
  -- Helper: the inverse of `schemeModulesComparison X` preserves quasi-coherent cohomology.
  have hInvQC : ∀ (K : @DerivedCategory X.Modules _ _ LS[X]),
      (∀ j : ℤ, ((@DerivedCategory.homologyFunctor X.Modules _ _ LS[X] j).obj K).IsQuasicoherent) →
      ∀ j : ℤ, ((@DerivedCategory.homologyFunctor X.Modules _ _ (HasDerivedCategory.standard _) j).obj
        (EX.inverse.obj K)).IsQuasicoherent := by
    intro K hK
    have hG : @Stacks.DerivedCategoryB.derivedCategoryB X.Modules _ _ LS[X]
        (SheafOfModules.isQuasicoherent X.ringCatSheaf) (EX.functor.obj (EX.inverse.obj K)) := by
      intro j
      exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf)
        ((@DerivedCategory.homologyFunctor X.Modules _ _ LS[X] j).mapIso (EX.counitIso.app K)).symm
        (hK j)
    have hM' : @Stacks.DerivedCategoryB.derivedCategoryB X.Modules _ _ LS[X]
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)
        ((Stacks.StacksDraft.DerivedModel.modelEquiv (HasDerivedCategory.standard X.Modules) LS[X]).functor.obj
          (EX.inverse.obj K)) := by
      intro j
      exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf)
        ((@DerivedCategory.homologyFunctor X.Modules _ _ LS[X] j).mapIso
          ((Stacks.StacksDraft.DerivedModel.grothendieckModelEquivFunctorIso X.Modules).app
            (EX.inverse.obj K))) (hG j)
    exact (Stacks.StacksDraft.DerivedModel.derivedCategoryB_modelEquiv_functor_obj_iff
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) (HasDerivedCategory.standard X.Modules) LS[X]
      (EX.inverse.obj K)).1 hM'
  -- Transport `M` and `τ` to the locally small model.
  let Mloc : @Stacks.Duality.quasiCoherentDerivedCategory X LS[X] :=
    ⟨EX.functor.obj M, Stacks.Duality.derivedCategoryB_schemeModulesComparison_obj M hM⟩
  let τloc : (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).obj Mloc.obj ⟶
      (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y).obj :=
    (derivedPushforwardModelIso f).inv.app M ≫ EY.functor.map τ
  have hτloc : ∀ K : @DerivedCategory X.Modules _ _ LS[X],
      (∀ j : ℤ, ((@DerivedCategory.homologyFunctor X.Modules _ _ LS[X] j).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ Mloc.obj =>
        (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map t ≫ τloc) := by
    intro K hK
    let Kstd : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard X.Modules) :=
      EX.inverse.obj K
    have hKstd := hInvQC K hK
    let e1 : (K ⟶ EX.functor.obj M) ≃ (EX.functor.obj Kstd ⟶ EX.functor.obj M) :=
      Iso.homCongr (EX.counitIso.app K).symm (Iso.refl _)
    let e2 : (EX.functor.obj Kstd ⟶ EX.functor.obj M) ≃ (Kstd ⟶ M) :=
      EX.fullyFaithfulFunctor.homEquiv.symm
    let e4 : (R[f].obj Kstd ⟶ derivedStructureSheaf Y) ≃
        (EY.functor.obj (R[f].obj Kstd) ⟶
          (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y).obj) :=
      EY.fullyFaithfulFunctor.homEquiv
    let preIso : (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).obj K ≅
        EY.functor.obj (R[f].obj Kstd) :=
      (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).mapIso (EX.counitIso.app K).symm ≪≫
        ((derivedPushforwardModelIso f).app Kstd).symm
    let e5 : (EY.functor.obj (R[f].obj Kstd) ⟶
          (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y).obj) ≃
        ((@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).obj K ⟶
          (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y).obj) :=
      Iso.homCongr preIso.symm (Iso.refl _)
    have hcomp : Function.Bijective (e5 ∘ e4 ∘ (fun u : Kstd ⟶ M => R[f].map u ≫ τ) ∘ e2 ∘ e1) :=
      e5.bijective.comp (e4.bijective.comp ((hτ Kstd hKstd).comp (e2.bijective.comp e1.bijective)))
    have hfun : (fun t : K ⟶ Mloc.obj =>
        (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map t ≫ τloc) =
        e5 ∘ e4 ∘ (fun u : Kstd ⟶ M => R[f].map u ≫ τ) ∘ e2 ∘ e1 := by
      funext t
      let u : Kstd ⟶ M := EX.fullyFaithfulFunctor.homEquiv.symm (EX.counitIso.hom.app K ≫ t)
      have hu : EX.functor.map u = EX.counitIso.hom.app K ≫ t :=
        EX.fullyFaithfulFunctor.homEquiv.apply_symm_apply _
      have he1 : e1 t = EX.counitIso.hom.app K ≫ t := by
        simp [e1, Iso.homCongr_apply, Iso.symm_inv, Iso.app_hom]
      have he2' : e2 (EX.counitIso.hom.app K ≫ t) = u := by
        simp [e2, u]
      have he4 : e4 (R[f].map u ≫ τ) =
          EY.functor.map (R[f].map u ≫ τ) := rfl
      have he5 : e5 (EY.functor.map (R[f].map u ≫ τ)) =
          (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map (EX.counitIso.inv.app K) ≫
            (derivedPushforwardModelIso f).inv.app Kstd ≫
            EY.functor.map (R[f].map u ≫ τ) := by
        simp only [e5, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Iso.symm_inv,
          preIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]
        simp only [Category.assoc]
      have hrhs :
          (e5 ∘ e4 ∘ (fun u : Kstd ⟶ M => R[f].map u ≫ τ) ∘ e2 ∘ e1) t =
            (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map (EX.counitIso.inv.app K) ≫
              (derivedPushforwardModelIso f).inv.app Kstd ≫
              EY.functor.map (R[f].map u ≫ τ) := by
        simp only [Function.comp_apply]
        rw [he1, he2', he4, he5]
      rw [hrhs]
      dsimp only [τloc]
      have hnat := (derivedPushforwardModelIso f).inv.naturality u
      simp only [Functor.comp_map] at hnat
      symm
      calc
        (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map (EX.counitIso.inv.app K) ≫
            (derivedPushforwardModelIso f).inv.app Kstd ≫ EY.functor.map (R[f].map u ≫ τ)
            = (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map (EX.counitIso.inv.app K) ≫
                ((derivedPushforwardModelIso f).inv.app Kstd ≫
                  EY.functor.map (R[f].map u)) ≫ EY.functor.map τ := by
              rw [EY.functor.map_comp, Category.assoc]
        _ = (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map (EX.counitIso.inv.app K) ≫
              ((@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map (EX.functor.map u) ≫
                (derivedPushforwardModelIso f).inv.app M) ≫ EY.functor.map τ := by
              rw [← hnat]
        _ = ((@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map (EX.counitIso.inv.app K) ≫
              (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map (EX.functor.map u)) ≫
              (derivedPushforwardModelIso f).inv.app M ≫ EY.functor.map τ := by
              simp only [Category.assoc]
        _ = (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map t ≫
              (derivedPushforwardModelIso f).inv.app M ≫ EY.functor.map τ := by
              rw [← (@Stacks.Duality.derivedPushforward X Y f LS[X] LS[Y]).map_comp, hu,
                Iso.inv_hom_id_app_assoc]
    rw [hfun]
    exact hcomp
  -- Apply the locally small base-change theorem.
  obtain ⟨τ'loc, hsqLoc, hbijLoc⟩ :=
    HodgeAtoms.LocalModel.trace_baseChange_bijective f sq Mloc τloc hτloc
  -- Transport `τ'loc` back to the standard model.
  let τ' : R[f'].obj (L[g'].obj M) ⟶ derivedStructureSheaf Y' :=
    EY'.fullyFaithfulFunctor.preimage
      ((derivedPushforwardModelIso f').hom.app (L[g'].obj M) ≫
        (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
          ((stdPullbackModelIso g').hom.app M) ≫ τ'loc)
  have hτ'map :
      EY'.functor.map τ' =
        (derivedPushforwardModelIso f').hom.app (L[g'].obj M) ≫
          (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
            ((stdPullbackModelIso g').hom.app M) ≫ τ'loc :=
    EY'.fullyFaithfulFunctor.map_preimage _
  refine ⟨τ', ?_, ?_⟩
  · -- Verify the derived base-change square via faithfulness of `G[Y']`.
    apply EY'.fullyFaithfulFunctor.map_injective
    apply (cancel_epi ((stdPullbackModelIso g).inv.app (R[f].obj M))).mp
    have hbc := derivedPushforwardModelIso_baseChange_compat f f' g g' sq.w
      (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g')
      (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g) M hM
    have hstruct :
        (stdPullbackModelIso g).inv.app (derivedStructureSheaf Y) ≫
            EY'.functor.map (derivedPullbackStructureSheafIso g).hom =
          (Stacks.Duality.derivedPullbackUnitIsoScheme g).hom := by
      rw [← stdPullbackModelIso_comp_derivedPullbackUnitIsoScheme g,
        ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    have hunitEq :
        ((Stacks.Duality.DerivedPushforward.quasiCoherentDerivedPullbackDerivedStructureSheafIsoOfIsQuasicoherent
          g (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g)).hom).hom =
        (Stacks.Duality.derivedPullbackUnitIsoScheme g).hom := by
      simp [Stacks.Duality.DerivedPushforward.quasiCoherentDerivedPullbackDerivedStructureSheafIsoOfIsQuasicoherent,
        Stacks.Duality.quasiCoherentDerivedPullbackCompιIso,
        CategoryTheory.ObjectProperty.liftCompιIso]
    have hnatStd := (stdPullbackModelIso g).inv.naturality τ
    simp only [Functor.comp_map] at hnatStd
    rw [EY'.functor.map_comp, EY'.functor.map_comp, hτ'map]
    calc
      (stdPullbackModelIso g).inv.app (R[f].obj M) ≫
          EY'.functor.map ((derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app M) ≫
          (derivedPushforwardModelIso f').hom.app (L[g'].obj M) ≫
          (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
            ((stdPullbackModelIso g').hom.app M) ≫ τ'loc
          = ((stdPullbackModelIso g).inv.app (R[f].obj M) ≫
              EY'.functor.map ((derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app M) ≫
              (derivedPushforwardModelIso f').hom.app (L[g'].obj M)) ≫
            (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
              ((stdPullbackModelIso g').hom.app M) ≫ τ'loc := by
          simp only [Category.assoc]
      _ = ((Stacks.Duality.derivedPullback g).map ((derivedPushforwardModelIso f).hom.app M) ≫
              ((Stacks.Duality.quasiCoherentDerivedBaseChange g' f' f g
                (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g')
                (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)
                (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f')
                (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g)
                (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g)
                (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g') sq.w).app Mloc).hom ≫
              (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
                ((stdPullbackModelIso g').inv.app M)) ≫
            (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
              ((stdPullbackModelIso g').hom.app M) ≫ τ'loc := by
          rw [← hbc]
      _ = (Stacks.Duality.derivedPullback g).map ((derivedPushforwardModelIso f).hom.app M) ≫
            (((Stacks.Duality.quasiCoherentDerivedBaseChange g' f' f g
                (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g')
                (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)
                (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f')
                (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g)
                (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g)
                (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g') sq.w).app Mloc).hom ≫
              τ'loc) := by
          have hcompR :
              (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
                    ((stdPullbackModelIso g').inv.app M) ≫
                  (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
                    ((stdPullbackModelIso g').hom.app M) = 𝟙 _ := by
            rw [← (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map_comp,
              Iso.inv_hom_id_app]
            exact (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map_id _
          simp only [Category.assoc]
          rw [← Category.assoc ((@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map
                ((stdPullbackModelIso g').inv.app M)), hcompR]
          simp
      _ = (Stacks.Duality.derivedPullback g).map ((derivedPushforwardModelIso f).hom.app M) ≫
            (Stacks.Duality.derivedPullback g).map τloc ≫
            (Stacks.Duality.derivedPullbackUnitIsoScheme g).hom := by
          rw [hsqLoc, hunitEq]
      _ = (Stacks.Duality.derivedPullback g).map (EY.functor.map τ) ≫
            (Stacks.Duality.derivedPullbackUnitIsoScheme g).hom := by
          rw [← (Stacks.Duality.derivedPullback g).map_comp_assoc]
          dsimp only [τloc]
          rw [Iso.hom_inv_id_app_assoc]
      _ = (Stacks.Duality.derivedPullback g).map (EY.functor.map τ) ≫
            (stdPullbackModelIso g).inv.app (derivedStructureSheaf Y) ≫
            EY'.functor.map (derivedPullbackStructureSheafIso g).hom := by
          rw [hstruct]
      _ = (stdPullbackModelIso g).inv.app (R[f].obj M) ≫
            EY'.functor.map (L[g].map τ) ≫
            EY'.functor.map (derivedPullbackStructureSheafIso g).hom := by
          dsimp only [EY, EY']
          have hlast := congrArg
            (fun m => m ≫ (Stacks.StacksDraft.DerivedModel.schemeModulesComparison Y').functor.map
              (derivedPullbackStructureSheafIso g).hom) hnatStd
          simpa only [Category.assoc] using hlast
  · -- Verify bijectivity of `τ'` on complexes with quasi-coherent cohomology.
    intro K hK
    have hKloc := Stacks.Duality.derivedCategoryB_schemeModulesComparison_obj K hK
    let e1 : (K ⟶ L[g'].obj M) ≃ (EX'.functor.obj K ⟶ EX'.functor.obj (L[g'].obj M)) :=
      EX'.fullyFaithfulFunctor.homEquiv
    let e2 : (EX'.functor.obj K ⟶ EX'.functor.obj (L[g'].obj M)) ≃
        (EX'.functor.obj K ⟶ ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj Mloc).obj) :=
      Iso.homCongr (Iso.refl _) ((stdPullbackModelIso g').app M)
    let e4 : ((@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).obj (EX'.functor.obj K) ⟶
          (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y').obj) ≃
        (EY'.functor.obj (R[f'].obj K) ⟶
          (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y').obj) :=
      Iso.homCongr ((derivedPushforwardModelIso f').app K).symm (Iso.refl _)
    let e5 : (EY'.functor.obj (R[f'].obj K) ⟶
          (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y').obj) ≃
        (R[f'].obj K ⟶ derivedStructureSheaf Y') :=
      { toFun := EY'.fullyFaithfulFunctor.preimage
        invFun := EY'.functor.map
        left_inv := fun f => EY'.fullyFaithfulFunctor.map_preimage f
        right_inv := fun f => EY'.fullyFaithfulFunctor.preimage_map f }
    have hcomp : Function.Bijective
        (e5 ∘ e4 ∘ (fun s : EX'.functor.obj K ⟶
            ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj Mloc).obj =>
          (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map s ≫ τ'loc) ∘ e2 ∘ e1) :=
      e5.bijective.comp (e4.bijective.comp ((hbijLoc (EX'.functor.obj K) hKloc).comp
        (e2.bijective.comp e1.bijective)))
    have hfun : (fun t : K ⟶ L[g'].obj M => R[f'].map t ≫ τ') =
        e5 ∘ e4 ∘ (fun s : EX'.functor.obj K ⟶
            ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj Mloc).obj =>
          (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map s ≫ τ'loc) ∘ e2 ∘ e1 := by
      funext t
      apply EY'.fullyFaithfulFunctor.map_injective
      simp only [Function.comp_apply, e1, e2, e4, e5, Iso.homCongr_apply,
        Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
        Functor.FullyFaithful.homEquiv_apply, Equiv.coe_fn_mk]
      have hnat := (derivedPushforwardModelIso f').hom.naturality t
      simp only [Functor.comp_map] at hnat
      rw [EY'.functor.map_comp, hτ'map, ← Category.assoc, hnat, Category.assoc,
        ← (@Stacks.Duality.derivedPushforward X' Y' f' LS[X'] LS[Y']).map_comp_assoc]
      rw [Functor.FullyFaithful.map_preimage, Iso.symm_inv]
      rfl
    rw [hfun]
    exact hcomp

/-- Statement D of plan `#101896`: for a prestable curve family over a quasi-compact
quasi-separated base and any pullback square over a quasi-compact quasi-separated base, a
bijective relative trace on an invertible sheaf `L` placed in degree `-1` base changes to a
bijective relative trace on an isomorphic pulled-back line `L'` satisfying the derived
base-change square. -/
@[blueprint "HodgeAtoms.nodalTrace_bijective_baseChange"]
theorem nodalTrace_bijective_baseChange {S C S' C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
    (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
    [CompactSpace S'] [QuasiSeparatedSpace S']
    (L : C.Modules) (hL : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) L)
    (L' : C'.Modules) (β : (Scheme.Modules.pullback g').obj L ≅ L')
    (τ : R[f].obj (NodalComplex[C].obj L) ⟶ derivedStructureSheaf S)
    (hτ : ∀ K : @DerivedCategory C.Modules _ _ (HasDerivedCategory.standard C.Modules),
      (∀ j : ℤ,
        ((@DerivedCategory.homologyFunctor C.Modules _ _
          (HasDerivedCategory.standard C.Modules) j).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ NodalComplex[C].obj L => R[f].map t ≫ τ)) :
    ∃ τ' : R[f'].obj (NodalComplex[C'].obj L') ⟶ derivedStructureSheaf S',
      (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj L) ≫
        R[f'].map (Shift[C, C', g', L, β.hom]) ≫ τ' =
      L[g].map τ ≫ (derivedPullbackStructureSheafIso g).hom ∧
      ∀ K : @DerivedCategory C'.Modules _ _ (HasDerivedCategory.standard C'.Modules),
        (∀ j : ℤ,
          ((@DerivedCategory.homologyFunctor C'.Modules _ _
            (HasDerivedCategory.standard C'.Modules) j).obj K).IsQuasicoherent) →
        Function.Bijective (fun t : K ⟶ NodalComplex[C'].obj L' => R[f'].map t ≫ τ') := by
  haveI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  haveI : SyntomicOfRelativeDimension 1 f := PrestableFamily.syntomic f
  haveI : AlgebraicGeometry.Flat f := SyntomicOfRelativeDimension.flat 1 f
  haveI : LocallyOfFinitePresentation f :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 f
  haveI : CompactSpace C' :=
    Stacks.AmpleLocallyClosed.compactSpace_of_quasiCompact f' inferInstance inferInstance
  haveI : QuasiSeparatedSpace C' :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated f'
  have hLqc : L.IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isInvertible_le_isQuasicoherent C L hL
  have hMqc : ∀ j : ℤ,
      ((@DerivedCategory.homologyFunctor C.Modules _ _
        (HasDerivedCategory.standard C.Modules) j).obj
        (NodalComplex[C].obj L)).IsQuasicoherent :=
    Stacks.DerivedCategoryB.derivedCategoryB_singleFunctor_obj
      (SheafOfModules.isQuasicoherent C.ringCatSheaf)
      (Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre C) (-1) hLqc
  -- The shifted line map `Shift[C, C', g', L, β.hom]` is an isomorphism since `L` is invertible.
  have hCounitIso : IsIso (α[g'].app (OneTerm[C].obj L)) := by
    have hflatL : _root_.Flat.{u} C.sheaf L := by
      let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf C :=
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree C).obj ⟨L, hL⟩
      letI : ExactPairing E.obj E.dual.obj :=
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingObjDual E
      letI : ExactPairing E.dual.obj E.obj :=
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingDualObj E
      letI : (MonoidalCategory.tensorLeft L).IsRightAdjoint :=
        (tensorLeftAdjunction E.obj E.dual.obj).isRightAdjoint
      letI : (MonoidalCategory.tensorLeft L).IsLeftAdjoint :=
        (tensorLeftAdjunction E.dual.obj E.obj).isLeftAdjoint
      exact (exactFunctor_iff (C := C.Modules) (D := C.Modules)
        (MonoidalCategory.tensorLeft L)).2 ⟨inferInstance, inferInstance⟩
    have hflat0 : ∀ M : C.Modules, Limits.IsZero M → _root_.Flat.{u} C.sheaf M := by
      intro M hM
      have e : (Functor.const C.Modules).obj M ≅ MonoidalCategory.tensorLeft M :=
        NatIso.ofComponents
          (fun Y => hM.iso (Functor.map_isZero (MonoidalCategory.tensorRight Y) hM))
          (fun {Y Y'} φ => hM.eq_of_src _ _)
      have hG : Limits.IsZero ((Functor.const C.Modules).obj M) :=
        (Functor.isZero_iff _).2 (fun Y => hM)
      haveI : Limits.PreservesFiniteLimits ((Functor.const C.Modules).obj M) :=
        ⟨fun {J} _ _ => ((Functor.const C.Modules).obj M).preservesLimitsOfShape_of_isZero hG J⟩
      haveI : Limits.PreservesFiniteColimits ((Functor.const C.Modules).obj M) :=
        ⟨fun {J} _ _ => ((Functor.const C.Modules).obj M).preservesColimitsOfShape_of_isZero hG J⟩
      exact (exactFunctor_iff (MonoidalCategory.tensorLeft M)).2
        ⟨Limits.preservesFiniteLimits_of_natIso e, Limits.preservesFiniteColimits_of_natIso e⟩
    have hflat : ∀ n, _root_.Flat.{u} C.sheaf
        (((CochainComplex.singleFunctor C.Modules (-1)).obj L).X n) := by
      intro n
      by_cases hn : n = -1
      · subst hn
        rw [HomologicalComplex.single_obj_X_self]
        exact hflatL
      · exact hflat0 _ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
    have hkflat : CochainComplex.IsKFlat
        ((CochainComplex.singleFunctor C.Modules (-1)).obj L) := by
      have hex : exactFunctor C.Modules C.Modules (MonoidalCategory.tensorLeft L) := hflatL
      haveI : Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft L) :=
        ((exactFunctor_iff (C := C.Modules) (D := C.Modules)
          (MonoidalCategory.tensorLeft L)).mp hex).1
      haveI : Limits.PreservesFiniteColimits (MonoidalCategory.tensorLeft L) :=
        ((exactFunctor_iff (C := C.Modules) (D := C.Modules)
          (MonoidalCategory.tensorLeft L)).mp hex).2
      exact CochainComplex.isKFlat_single_of_flat _ _
    have h := schemeDerivedPullbackCounitIso g'
      (fun K : CochainComplex C.Modules ℤ =>
        CochainComplex.IsKFlat K ∧ ∀ n, _root_.Flat.{u} C.sheaf (K.X n))
      (fun K => K.property)
      ⟨(CochainComplex.singleFunctor C.Modules (-1)).obj L, hkflat, hflat⟩
    haveI : IsIso ((DerivedCategory.quotientCompQhIso C.Modules).hom.app
        ((CochainComplex.singleFunctor C.Modules (-1)).obj L)) :=
      ⟨⟨(DerivedCategory.quotientCompQhIso _).inv.app _, Iso.hom_inv_id_app _ _,
        Iso.inv_hom_id_app _ _⟩⟩
    haveI : IsIso ((DerivedCategory.quotientCompQhIso C'.Modules).inv.app
        (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor C.Modules (-1)).obj L))) :=
      ⟨⟨(DerivedCategory.quotientCompQhIso _).hom.app _, Iso.inv_hom_id_app _ _,
        Iso.hom_inv_id_app _ _⟩⟩
    exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp h)
  haveI : IsIso (Shift[C, C', g', L, β.hom]) := by
    haveI := hCounitIso
    infer_instance
  let dIso : L[g'].obj (NodalComplex[C].obj L) ≅ NodalComplex[C'].obj L' :=
    asIso (Shift[C, C', g', L, β.hom])
  obtain ⟨τ'pb, hsqPb, hbijPb⟩ :=
    standardModel_trace_baseChange_bijective f sq (NodalComplex[C].obj L) hMqc τ hτ
  let τ' : R[f'].obj (NodalComplex[C'].obj L') ⟶ derivedStructureSheaf S' :=
    R[f'].map dIso.inv ≫ τ'pb
  refine ⟨τ', ?_, ?_⟩
  · calc
      (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj L) ≫
          R[f'].map (Shift[C, C', g', L, β.hom]) ≫ τ'
          = (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj L) ≫
              (R[f'].map dIso.hom ≫ R[f'].map dIso.inv) ≫ τ'pb := by
            simp only [τ', dIso, asIso_hom, Category.assoc]
      _ = (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj L) ≫ τ'pb := by
            rw [← R[f'].map_comp, dIso.hom_inv_id, R[f'].map_id]
            simp
      _ = L[g].map τ ≫ (derivedPullbackStructureSheafIso g).hom := hsqPb
  · intro K hK
    have hpost : Function.Bijective
        (fun t : K ⟶ NodalComplex[C'].obj L' => t ≫ dIso.inv) := by
      have h := (Iso.homCongr (Iso.refl K) dIso.symm).bijective
      convert h using 1
      funext t
      simp
    have hcomp := (hbijPb K hK).comp hpost
    have hfun : (fun t : K ⟶ NodalComplex[C'].obj L' => R[f'].map t ≫ τ') =
        (fun s : K ⟶ L[g'].obj (NodalComplex[C].obj L) => R[f'].map s ≫ τ'pb) ∘
        (fun t : K ⟶ NodalComplex[C'].obj L' => t ≫ dIso.inv) := by
      funext t
      simp only [Function.comp_apply, τ', Functor.map_comp, Category.assoc]
    rw [hfun]
    exact hcomp

end HodgeAtoms
