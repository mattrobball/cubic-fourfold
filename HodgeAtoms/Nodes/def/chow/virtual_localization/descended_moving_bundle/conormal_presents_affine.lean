module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_linear
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_square.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_point
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_lies_over
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_class_detects
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_span
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_generators
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- On affine Cartesian charts related by a compatible pair, the basic section
comparison determines the entire pulled presentation. -/
theorem conormalPresents_pullback_affine {F X P Z : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {j : StackInGroupoids.Hom P Z}
    {p : StackInGroupoids.Hom P F} {g : StackInGroupoids.Hom Z X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (c : Cell(P, X; p.vcomp i, j.vcomp g))
    (hi : Stack.IsClosedImmersion i) (hj : Stack.IsClosedImmersion j)
    (a : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (ha : IsDmCartesianChart a)
    (d : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ)) (hd : IsDmCartesianChart d)
    [AlgebraicGeometry.IsClosedImmersion a.schemeMap] [AlgebraicGeometry.IsClosedImmersion d.schemeMap]
    [IsAffine a.target.U] [IsAffine d.target.U]
    (m : ((sectionPairFunctor g hX hZ).obj a.target.object).obj.obj (op d.target.object))
    (α : ((sectionPairFunctor p hF hP).obj a.source.object).obj.obj (op d.source.object))
    (hα : IsDmChartMorphismCompatible c a d m α)
    (N : StackFiniteLocallyFreeModule F)
    (q : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶ dmConormalModule i hX hF)
    (q' : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N))) ⟶
        dmConormalModule j hZ hP)
    (basic : ∀ (sF : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier a.source.object))
    (wF : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op a.source.object))
    (wP : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op d.source.object))
    (_hqF : q.val.app (op a.source.object)
        (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op a.source.object) sF) =
      dmConormalClass i hX hF a.source.object wF)
    (_hx : dmConormalKernelInclusion j hZ hP d.source.object wP =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism p hF hP).geometric
        (dmConormalBaseChangeRingMap hF hX hP hZ i g p j c)
        (dmSectionPairPoint p hF hP α)
        (dmConormalKernelInclusion i hX hF a.source.object wF)),
    q'.val.app (op d.source.object)
        (stackFiniteLocallyFree_toEtaleSection
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N)) (op d.source.object)
          (stackFiniteLocallyFree_etalePullbackSection p hF hP
            (stackFiniteLocallyFree_dual N) a.source.object sF d.source.object α)) =
      dmConormalClass j hZ hP d.source.object wP)
    : let V := a.source
      let W := d.source
      let k := Functor.elementsMk V.object.V.obj (op V.U) (V.chart.inv.hom.app (op V.U) (𝟙 V.U))
      let l := Functor.elementsMk W.object.V.obj (op W.U) (W.chart.inv.hom.app (op W.U) (𝟙 W.U))
      let x := (CoGrothendieck.map V.object.v).obj (schemePointObject
        (X := ofAlgSpace V.object.V) (T := V.U) (ofPresheafHom V.chart.inv.hom))
      let y := (CoGrothendieck.map W.object.v).obj (schemePointObject
        (X := ofAlgSpace W.object.V) (T := W.U) (ofPresheafHom W.chart.inv.hom))
      let D := stackFiniteLocallyFree_dual N
      let D' := stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback p N)
      ∀ (u : (CoGrothendieck.map p).obj y ⟶ x)
        (_hu : ∀ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier V.object),
          (stackFiniteLocallyFree_etalePullbackSection p hF hP D V.object s W.object α).1 l =
            D.carrier.val.presheaf.map u.op (s.1 k))
        (sq : IsPullback d.schemeMap u.base (relativeChartMap g hZ hX d.target a.target m) a.schemeMap)
        (qa : (N.pullback x).dual.obj ⟶ a.schemeMap.conormal.obj)
        (_ : ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier V.object))
          (σ : Γ(a.schemeMap.ker.sheaf, ⊤))
          (w : (cotangentKernelInSourceRing.{u + 1}
            (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V.object)),
          qa.app ⊤ (s.1 k) = Scheme.Modules.Hom.app a.schemeMap.conormalObjIsoPullbackKer.inv ⊤
            (a.schemeMap.pullbackSections a.schemeMap.ker.sheaf ⊤ σ) →
          dmConormalKernelInclusion i hX hF V.object w =
            dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a.square)
              (dmChartFunction a.target (a.schemeMap.ker.sheafι.app ⊤ σ)) →
          q.val.app (op V.object) (stackFiniteLocallyFree_toEtaleSection D (op V.object) s) =
            dmConormalClass i hX hF V.object w),
      let qd := (dualPullbackIsoOfIso u.base (N.pullback x) (N.pullback ((CoGrothendieck.map p).obj y))
          (stackFiniteLocallyFree_trans N u)).inv ≫
        (Scheme.Modules.pullback u.base).map qa ≫ conormalCartesianMap sq
      ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D'.carrier W.object))
        (τ : Γ(d.schemeMap.ker.sheaf, ⊤))
        (w : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op W.object)),
        qd.app ⊤ (s.1 l) = Scheme.Modules.Hom.app d.schemeMap.conormalObjIsoPullbackKer.inv ⊤
          (d.schemeMap.pullbackSections d.schemeMap.ker.sheaf ⊤ τ) →
        dmConormalKernelInclusion j hZ hP W.object w =
          dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP d.square)
            (dmChartFunction d.target (d.schemeMap.ker.sheafι.app ⊤ τ)) →
        ((dualPullbackEtaleIso p N).inv ≫ q').val.app (op W.object)
          (stackFiniteLocallyFree_toEtaleSection D' (op W.object) s) =
            dmConormalClass j hZ hP W.object w := by
  intro V W k l x y D D' u hu sq qa hqa qd s τ w hτ hw
  obtain ⟨R, hinj, hadd, hsmul, hclass⟩ := exists_conormalChartEvaluation hj d hd
  obtain ⟨L, hL⟩ := exists_dual_chart_linear d (stackFiniteLocallyFree_pullback p N)
    ((dualPullbackEtaleIso p N).inv ≫ q') R hadd hsmul
  apply hinj
  erw [← hL s, hclass τ w hw, ← hτ]
  have : IsAffine a.source.U := isAffine_of_isAffineHom a.schemeMap
  have : IsAffine d.source.U := isAffine_of_isAffineHom d.schemeMap
  have : IsAffine x.base := isAffine_of_isAffineHom a.schemeMap
  have : IsAffine ((CoGrothendieck.map p).obj y).base := isAffine_of_isAffineHom d.schemeMap
  let e := dualPullbackIsoOfIso u.base (N.pullback x) (N.pullback ((CoGrothendieck.map p).obj y))
    (stackFiniteLocallyFree_trans N u)
  refine affine_pullback_linear_ext u.base e qa (conormalCartesianMap sq) L ?_ _
  intro z
  obtain ⟨sF, hsF⟩ := dual_chart_family D V z
  obtain ⟨_, _, lift⟩ := conormal_class_detects hi a ha inferInstance
  obtain ⟨σ, wF, hσ, hwF, _⟩ := lift (qa.app ⊤ z)
  have hqF := hqa sF σ wF ((congrArg (qa.app ⊤) hsF).trans hσ) hwF
  obtain ⟨t, ht, hct⟩ := conormalCartesianMap_app_top sq σ
  have hz : d.schemeMap.appTop (d.schemeMap.ker.sheafι.app ⊤ t) = 0 :=
    (Scheme.Hom.mem_ker_sections_iff d.schemeMap).mp (d.schemeMap.ker.sheafι_app_mem ⊤ t)
  have hk := (dmConormalPulledBackFunction_mem_ker_iff (i := j) (hX := hZ) (hF := hP)
    d.source d.target d.square (d.schemeMap.ker.sheafι.app ⊤ t)).mpr hz
  obtain ⟨_, hι, hr⟩ := dmConormalKernelInclusion_spec j hZ hP
  obtain ⟨wP, hP'⟩ := (hr (op d.source.object)).2.2 _ hk
  have hwP := (hι _ wP).symm.trans hP'
  have hb := basic sF wF wP hqF (by
    rw [hwF, dmConormalBaseChange_chart_function c a d m α hα, ← ht]
    exact hwP)
  let s' := stackFiniteLocallyFree_etalePullbackSection p hF hP D V.object sF W.object α
  let δ := (dualPullbackIso p N).hom
  let s₀ := ((stackFiniteLocallyFree_toEtalePresheafMap δ).app (op W.object)).hom s'
  have h₀ : s₀.1 l = s'.1 l :=
    (stackFiniteLocallyFree_toEtalePresheafMap_app_apply δ (op W.object) s' l).trans
      (dualPullbackIso_hom_app p N _ _)
  have hval : s₀.1 l = e.hom.app ⊤ (u.base.pullbackSections (N.pullback x).dual.obj ⊤ z) :=
    h₀.trans ((hu sF).trans ((congrArg (D.carrier.val.presheaf.map u.op) hsF).trans
      (dual_restrict_app N u z)))
  have hq' := (dualPullbackEtaleIso_cancel_section p N W.object q' s').symm.trans hb
  erw [← hval, hL s₀, hq', hclass t wP hwP, hσ, hct]

end HodgeAtoms
