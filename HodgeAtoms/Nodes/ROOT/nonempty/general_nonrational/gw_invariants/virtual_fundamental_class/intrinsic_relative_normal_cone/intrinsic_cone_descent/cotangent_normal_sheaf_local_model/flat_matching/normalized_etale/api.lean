module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_ends.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.square_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.differential_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDifferentialFixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_qc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_choose_law
public section
open HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.CotangentLocal
namespace HodgeAtoms.Stack
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A Cartesian presentation lift realizes both comparisons at any
specified endpoints satisfying the section and triangle conditions. -/
theorem chartNormalized_lift {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
    letI := chart.isClosedImmersion
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let U := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hU hS a
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
      hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
    let F := normalChartEtaleModule chart.U
    let EU := SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
    let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
    let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
    let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
    let S₀ := DerivedCategory.singleFunctor EU 0
    let τ := DerivedCategory.TStructure.t (C := EU)
    let E := (@DerivedCategory.homologyFunctor _ _ _ locP 0).obj LP
    let g := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    ∀ (Ω : chart.P.Modules)
      (model : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf chart.P E)
      (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent),
    let V : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ (δ : chart.i.conormal ⟶ V),
    let d₀ := δ.hom
    @IsSmoothChartConormalDifferential S hS chart.P chart.U chart.toTarget hP a locP chart.i chart.isClosedImmersion Ω model d₀ →
    ∀ (T : QuasicoherentSheaf chart.U ⥤ EU)
      (ρ : ∀ L : QuasicoherentSheaf chart.U, uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj L.obj.val ≅
        schemeEtaleZariskiModulePresheaf chart.U (T.obj L)),
      IsNaturalZariskiModel chart.U T ρ → (∀ L, (T.obj L).IsQuasicoherent) →
    let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
      letI := chart.isClosedImmersion
      chart.i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj chart.i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      ∀ (m : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf chart.U (T.obj chart.i.conormal))
        (ν : (Sheaf.modulePullback _ _ g).obj E ⟶ T.obj V)
        (s : D.obj LP ≅ S₀.obj (T.obj V))
        (k : (τ.truncGE (-1)).obj LI ≅ (S₀.obj (T.obj chart.i.conormal))⟦(1 : ℤ)⟧),
        HEq m.hom (conormalLift ≫ (ρ chart.i.conormal).hom) →
        isChartModulePullbackMap chart.i Ω E (T.obj V) model (ρ V) ν →
        isChartSmoothEnd g LP (T.obj V) ν s →
        isChartConormalEnd chart.i I (T.obj chart.i.conormal) m k →
        Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I)
          ((τ.truncGEπ (-1)).app LI ≫ k.hom ≫
            (S₀.map (T.map δ))⟦(1 : ℤ)⟧' ≫ s.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} EU) →
      ∃ (c : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj
          ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk (T.map δ)))),
        isChartConormalCochainModel hS chart hU hP P U I (T.map δ) s k c ∧
        isConormalTransitivityComparison (T.map δ) (Iso.refl _)
          (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I) s k c := by
  let := chart.isClosedImmersion
  intro hU hP P U I F EU D LP LI S₀ τ E g Ω model hG V δ d₀ hd T ρ hn hq conormalIso conormalLift
    m ν s k hm hν hs hk ht
  let sqCell : schemeStackMap chart.i ≫ chart.toTarget ≅
      chart.toSource.vcomp p ≫ 𝟙 S.toSchPseudofunctor :=
    chart.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (chart.toSource.vcomp p)).symm
  obtain ⟨B,Pmap,hBase,hb,he,hcart⟩ := relativeDmCotangentCartesianBaseLift
    (f' := chart.toSource.vcomp p) P chart.i sqCell
  let RB := SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech (schemeStack chart.U) hU.isAlgebraicStack B.source)
  let ModB := SheafOfModules.{1} (ringCatSheaf RB)
  letI := derivedSheafLocallySmall (ringCatSheaf RB)
  letI locB : HasDerivedCategory.{1} ModB :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso ModB (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModB))
  let cmp := (Pmap.totalSquares hP hU hS hS).2.choose_spec.choose_spec.choose
  with_reducible_and_instances
    have test := @chartSquareSectionTest_of_smooth X S p chart hS a locP locU Ω model hG δ hd T ρ hn
      m hm ν s hν hs _ _ _ _ _ _ RB locB _ _ cmp
    dsimp only [presentationCechMap] at test
    have H := @isConormalTransitivityComparison_of_sections X S p hS chart hU hP P U I locP locU
      _ _ (T.map δ) m s k hk B hBase Pmap hb he hcart (hq _) (hq _) test (by with_unfolding_all exact ht)
    exact H.elim fun _ hc => ⟨_, hc⟩

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Transport a distinguished triangle through the natural isomorphism
realizing the Zariski section comparisons at both ends. -/
theorem chartNormalized_transport {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
    letI := chart.isClosedImmersion
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let U := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hU hS a
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
      hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
    let F := normalChartEtaleModule chart.U
    let EU := SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
    let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
    let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
    let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
    let S₀ := DerivedCategory.singleFunctor EU 0
    let τ := DerivedCategory.TStructure.t (C := EU)
    let E := (@DerivedCategory.homologyFunctor _ _ _ locP 0).obj LP
    let g := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    ∀ (Ω : chart.P.Modules)
      (model : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf chart.P E)
      (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent),
    let V : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ (δ : chart.i.conormal ⟶ V),
    let d₀ := δ.hom
    @IsSmoothChartConormalDifferential S hS chart.P chart.U chart.toTarget hP a locP chart.i chart.isClosedImmersion Ω model d₀ →
    let N := (Scheme.Modules.pullback chart.i).obj Ω
    let G := F.obj N
    let M := F.obj chart.i.conormal.obj
    ∀ (rU : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf chart.U G)
      (μ : (Sheaf.modulePullback _ _ g).obj E ≅ G)
      (smooth : D.obj LP ≅ S₀.obj G)
      (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf chart.U M)
      (closed : (τ.truncGE (-1)).obj LI ≅ (S₀.obj M)⟦(1 : ℤ)⟧),
    isChartEtaleModuleComparison chart.U N G rU (𝟙 G) →
    isChartModulePullbackMap chart.i Ω E G model rU μ.hom →
    isChartSmoothEnd g LP G μ.hom smooth →
    isChartEtaleModuleComparison chart.U _ M r (F.map chart.i.conormalObjIsoPullbackKer.inv) →
    isChartConormalEnd chart.i I M r closed →
        Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I)
          ((τ.truncGEπ (-1)).app LI ≫ closed.hom ≫
            (S₀.map (F.map d₀))⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} EU) →
    ∀ (T : QuasicoherentSheaf chart.U ⥤ EU)
      (ρ : ∀ L : QuasicoherentSheaf chart.U, uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj L.obj.val ≅
        schemeEtaleZariskiModulePresheaf chart.U (T.obj L)),
      IsNaturalZariskiModel chart.U T ρ → (∀ L, (T.obj L).IsQuasicoherent) →
    let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
      letI := chart.isClosedImmersion
      chart.i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj chart.i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      ∃ (m : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf chart.U (T.obj chart.i.conormal))
        (ν : (Sheaf.modulePullback _ _ g).obj E ⟶ T.obj V)
        (s : D.obj LP ≅ S₀.obj (T.obj V))
        (k : (τ.truncGE (-1)).obj LI ≅ (S₀.obj (T.obj chart.i.conormal))⟦(1 : ℤ)⟧),
        HEq m.hom (conormalLift ≫ (ρ chart.i.conormal).hom) ∧
        isChartModulePullbackMap chart.i Ω E (T.obj V) model (ρ V) ν ∧
        isChartSmoothEnd g LP (T.obj V) ν s ∧
        isChartConormalEnd chart.i I (T.obj chart.i.conormal) m k ∧
        Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I)
          ((τ.truncGEπ (-1)).app LI ≫ k.hom ≫
            (S₀.map (T.map δ))⟦(1 : ℤ)⟧' ≫ s.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} EU)  := by
  let := chart.isClosedImmersion
  intro hU hP P U I F EU D LP LI S₀ τ E g Ω model hG V δ d₀ hd N G M rU μ smooth r closed
    hN hm he hr hc ht T ρ hn hq conormalIso conormalLift
  obtain ⟨θ,hθ⟩ := chartNormalized_naturalIso chart.U T ρ hn hq
  let x : M ≅ T.obj chart.i.conormal := θ.app chart.i.conormal
  let y : G ≅ T.obj V := θ.app V
  obtain ⟨j,hj⟩ := exists_uliftModulePresheafIso conormalIso
  let m := j ≪≫ ρ chart.i.conormal
  let R := shiftFunctor (DerivedCategory.{1} EU) (1 : ℤ)
  refine ⟨m, μ.hom ≫ y.hom, smooth ≪≫ S₀.mapIso y, closed ≪≫ R.mapIso (S₀.mapIso x),
    ?_, ?_, ?_, ?_, ?_⟩
  · have hj' : j.hom = conormalLift := by
      apply PresheafOfModules.hom_ext
      intro W
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact fun z => hj W z.down
    exact heq_of_eq (congrArg (fun f => f ≫ (ρ chart.i.conormal).hom) hj')
  · apply chartNormalized_pullback chart.i Ω E G model rU μ.hom _ (ρ V) y.hom hm
    exact chartNormalized_sections chart.U (𝟙 N) rU (ρ V) (𝟙 G) y.hom hN (hθ V) y.hom
      (by rw [CategoryTheory.Functor.map_id])
  · exact chartNormalized_smooth g LP G μ.hom smooth y he
  · apply chartNormalized_closed chart.i I M r closed x m hc
    intro W z
    have hh := chartNormalized_sections chart.U conormalIso.hom r (ρ chart.i.conormal)
      (F.map conormalIso.hom) x.hom hr (hθ chart.i.conormal) x.hom rfl W z
    exact hh.trans (congrArg (fun t => (ρ chart.i.conormal).hom.app (op W) t) (hj (op W) z).symm)
  · have h : F.map d₀ ≫ y.hom = x.hom ≫ T.map δ := θ.hom.naturality δ
    have hf : S₀.map x.hom ≫ S₀.map (T.map δ) ≫ S₀.map y.inv ≫ smooth.inv =
        S₀.map (F.map d₀) ≫ smooth.inv := by
      rw [← Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp, Category.assoc,
        ← Category.assoc (S₀.map y.hom), ← Functor.map_comp, y.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    change Triangle.mk _ _ ((τ.truncGEπ (-1)).app LI ≫ (closed.hom ≫ R.map (S₀.map x.hom)) ≫
      R.map (S₀.map (T.map δ)) ≫ R.map (S₀.map y.inv ≫ smooth.inv)) ∈ _
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hf, Functor.map_comp]
    exact ht

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- With the native distinguished triangle fixed, transport the chart
normalizations through any natural quasicoherent realization on the étale site. -/
theorem chartNormalized_etale {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
    letI := chart.isClosedImmersion
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let U := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hU hS a
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
      hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
    let F := normalChartEtaleModule chart.U
    let EU := SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
    let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
    let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
    let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
    let S₀ := DerivedCategory.singleFunctor EU 0
    let τ := DerivedCategory.TStructure.t (C := EU)
    let E := (@DerivedCategory.homologyFunctor _ _ _ locP 0).obj LP
    let g := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    ∀ (Ω : chart.P.Modules)
      (model : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf chart.P E)
      (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent),
    let V : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ (δ : chart.i.conormal ⟶ V),
    let d₀ := δ.hom
    @IsSmoothChartConormalDifferential S hS chart.P chart.U chart.toTarget hP a locP chart.i chart.isClosedImmersion Ω model d₀ →
    let N := (Scheme.Modules.pullback chart.i).obj Ω
    let G := F.obj N
    let M := F.obj chart.i.conormal.obj
    ∀ (rU : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf chart.U G)
      (μ : (Sheaf.modulePullback _ _ g).obj E ≅ G)
      (smooth : D.obj LP ≅ S₀.obj G)
      (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf chart.U M)
      (closed : (τ.truncGE (-1)).obj LI ≅ (S₀.obj M)⟦(1 : ℤ)⟧),
    isChartEtaleModuleComparison chart.U N G rU (𝟙 G) →
    isChartModulePullbackMap chart.i Ω E G model rU μ.hom →
    isChartSmoothEnd g LP G μ.hom smooth →
    isChartEtaleModuleComparison chart.U _ M r (F.map chart.i.conormalObjIsoPullbackKer.inv) →
    isChartConormalEnd chart.i I M r closed →
        Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I)
          ((τ.truncGEπ (-1)).app LI ≫ closed.hom ≫
            (S₀.map (F.map d₀))⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} EU) →
    ∀ (T : QuasicoherentSheaf chart.U ⥤ EU)
      (ρ : ∀ L : QuasicoherentSheaf chart.U, uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj L.obj.val ≅
        schemeEtaleZariskiModulePresheaf chart.U (T.obj L)),
      IsNaturalZariskiModel chart.U T ρ → (∀ L, (T.obj L).IsQuasicoherent) →
    let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
      letI := chart.isClosedImmersion
      chart.i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj chart.i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      ∃ (m : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf chart.U (T.obj chart.i.conormal))
        (ν : (Sheaf.modulePullback _ _ g).obj E ⟶ T.obj V)
        (s : D.obj LP ≅ S₀.obj (T.obj V))
        (k : (τ.truncGE (-1)).obj LI ≅ (S₀.obj (T.obj chart.i.conormal))⟦(1 : ℤ)⟧)
        (c : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj
          ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk (T.map δ)))),
        HEq m.hom (conormalLift ≫ (ρ chart.i.conormal).hom) ∧
        isChartModulePullbackMap chart.i Ω E (T.obj V) model (ρ V) ν ∧
        isChartSmoothEnd g LP (T.obj V) ν s ∧
        isChartConormalEnd chart.i I (T.obj chart.i.conormal) m k ∧
        isChartConormalCochainModel hS chart hU hP P U I (T.map δ) s k c ∧
        isConormalTransitivityComparison (T.map δ) (Iso.refl _)
          (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I) s k c := by
  let := chart.isClosedImmersion
  refine fun Ω model hG δ hd rU μ smooth r closed hN hm he hr hc ht T ρ hn hq => ?_
  with_reducible_and_instances
    have H := @chartNormalized_transport X S p chart hS a locP locU Ω model hG δ hd rU μ smooth
      r closed hN hm he hr hc ht T ρ hn hq
    obtain ⟨m,ν,s,k,h₁,h₂,h₃,h₄,h₅⟩ := H
    have K := @chartNormalized_lift X S p chart hS a locP locU Ω model hG δ hd T ρ hn hq
      m ν s k h₁ h₂ h₃ h₄ h₅
    exact K.elim fun c hc' => ⟨m,ν,s,k,c,h₁,h₂,h₃,h₄,hc'⟩

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Specialize the normalized triangle and its cochain comparison to the
differential selected by the chart. -/
theorem chartNormalized_etale_of_differential {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
    letI := chart.isClosedImmersion
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      letI := derivedSheafLocallySmall RP
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let U := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hU hS a
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
      hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
    let EU := SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
    let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
    let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
    let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
    let S₀ := DerivedCategory.singleFunctor EU 0
    let τ := DerivedCategory.TStructure.t (C := EU)
    let E := (@DerivedCategory.homologyFunctor _ _ _ locP 0).obj LP
    let g := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    let omegaModel := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP chart.smooth
      (hS.diagonal chart.P chart.toTarget) a locP
    let Ω := omegaModel.choose
    let model := omegaModel.choose_spec.2.some
    ∀ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (δ : chart.i.conormal ⟶ (⟨_, hG⟩ : QuasicoherentSheaf chart.U)),
      IsChartCotangentDifferential hS a chart ((Scheme.Modules.pullback chart.i).obj Ω) δ.hom →
    let V : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ (T : QuasicoherentSheaf chart.U ⥤ EU)
      (ρ : ∀ L : QuasicoherentSheaf chart.U, uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj L.obj.val ≅
        schemeEtaleZariskiModulePresheaf chart.U (T.obj L)),
      IsNaturalZariskiModel chart.U T ρ → (∀ L, (T.obj L).IsQuasicoherent) →
    let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
      letI := chart.isClosedImmersion
      chart.i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj chart.i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      ∃ (m : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf chart.U (T.obj chart.i.conormal))
        (ν : (Sheaf.modulePullback _ _ g).obj E ⟶ T.obj V)
        (s : D.obj LP ≅ S₀.obj (T.obj V))
        (k : (τ.truncGE (-1)).obj LI ≅ (S₀.obj (T.obj chart.i.conormal))⟦(1 : ℤ)⟧)
        (c : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj
          ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk (T.map δ)))),
        HEq m.hom (conormalLift ≫ (ρ chart.i.conormal).hom) ∧
        isChartModulePullbackMap chart.i Ω E (T.obj V) model (ρ V) ν ∧
        isChartSmoothEnd g LP (T.obj V) ν s ∧
        isChartConormalEnd chart.i I (T.obj chart.i.conormal) m k ∧
        isChartConormalCochainModel hS chart hU hP P U I (T.map δ) s k c ∧
        isConormalTransitivityComparison (T.map δ) (Iso.refl _)
          (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I) s k c := by
  let := chart.isClosedImmersion
  intro hU hP RP locP P U I EU D LP LI S₀ τ E g omegaModel Ω model hG dQC hd V T ρ hn hq
  have hqc : Ω.IsQuasicoherent := by
    let := omegaModel.choose_spec.1.2
    infer_instance
  obtain ⟨d₀, hd₀, heq⟩ := chartDifferential_fixed hS a chart _ dQC.hom hd
  have hh : dQC.hom = d₀ := eq_of_heq (Sigma.mk.inj heq).2
  subst d₀
  obtain ⟨rU, μ, smooth, hN, hm, he⟩ := @chartSmoothPullback_normalized _ _ chart.i S hS chart.toTarget
    chart.smooth a locP locU Ω hqc model
  obtain ⟨r, closed, hr, hc⟩ := @chartClosedConormal_normalized _ _ chart.i chart.isClosedImmersion locU I
  let δ := dQC.hom
  let smooth' : D.obj LP ≅ S₀.obj ((normalChartEtaleModule chart.U).obj V.obj) := smooth
  with_reducible_and_instances
    have ht := @chartCotangent_normalized_triangle _ S p chart hS a locP locU Ω model δ hd₀
      rU μ smooth' r closed hN hm (by with_unfolding_all exact he) hr hc
    exact @chartNormalized_etale X S p chart hS a locP locU Ω model hG dQC hd₀
      rU μ smooth' r closed hN hm (by with_unfolding_all exact he) hr hc ht T ρ hn hq


end HodgeAtoms.Stack
