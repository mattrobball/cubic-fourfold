module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_conormal_end_square_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_sections

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_model_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_subterminal_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.api
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits

set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction

private theorem cast_eq_of_heq {α β : Type (u + 1)} (e : α = β) {a : α} {b : β} (h : HEq a b) :
    cast e a = b := by
  cases e
  exact eq_of_heq h

private theorem chartMateSection_open_aux {V U : Scheme.{u}}
    (MU : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing V)))
    (g : Sheaf.RingedToposMorphism (EtaleRing U) (EtaleRing V))
    (Φ : (Sheaf.modulePullback.{u+1} _ _ g).obj MU ⟶ MV)
    (W : U.Opens) (y : (schemeEtaleZariskiModulePresheaf U MU).obj (op W)) :
    (((HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism U).geometric.R.map
      ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
        sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor)
          (forget AddCommGrpCat.{u+1})).map
        ((Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv MU MV Φ))).hom.app
        (op (AsSmall.equiv.functor.obj W))) y =
      (Sheaf.modulePullbackMateOnTypes g MU MV Φ).hom.app (op (OpenAt U W))
        (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y) := by
  have h1 := etaleZariski_directImage_map_app U
    ((Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv MU MV Φ) W y
  have h2 := modulePullbackMateOnTypes_homEquiv_section g MU MV Φ (OpenAt U W)
    (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y)
  have hc := congrArg (fun z =>
    cast (etaleZariskiDirectImage_obj_eq_top U ((Sheaf.moduleDirectImage g).obj MV) W).symm z)
    h2.symm
  have hc2 : cast (etaleZariskiDirectImage_obj_eq_top U ((Sheaf.moduleDirectImage g).obj MV) W).symm
      ((Sheaf.modulePullbackMateOnTypes g MU MV Φ).hom.app (op (OpenAt U W))
        (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y)) =
      (Sheaf.modulePullbackMateOnTypes g MU MV Φ).hom.app (op (OpenAt U W))
        (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y) := rfl
  exact h1.trans (hc.trans hc2)

private theorem chartMateSection_open_step {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing V)))
    (g : Sheaf.RingedToposMorphism (EtaleRing U) (EtaleRing V))
    (sq : GeometricMorphism.Iso
      ((HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u,u+1} h).geometric.comp
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism V).geometric)
      ((HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism U).geometric.comp g.geometric))
    (Φ : (Sheaf.modulePullback.{u+1} _ _ g).obj MU ⟶ MV)
    (W : U.Opens)
    (p : (g.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1))).obj
      (yoneda.obj (OpenAt U W)))).obj.obj
        (op (OpenAt V (h ⁻¹ᵁ W))))
    (hp : ∀ (F : Sheaf (etaleTopology (schemeStack V).toSchPseudofunctor) (Type (u+1)))
      (x : (g.geometric.R.obj F).obj.obj (op (OpenAt U W))),
      (sq.beta.inv.app F).hom.app (op (AsSmall.equiv.functor.obj W)) x =
        evaluateDirectImageSection g.geometric p x)
    (y : (schemeEtaleZariskiModulePresheaf U MU).obj (op W)) :
    (sq.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing V)) ⋙
        sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor)
          (forget AddCommGrpCat.{u+1})).obj MV)).hom.app
      (op (AsSmall.equiv.functor.obj W))
      (((HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism U).geometric.R.map
        ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
          sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor)
            (forget AddCommGrpCat.{u+1})).map
          ((Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv MU MV Φ))).hom.app
        (op (AsSmall.equiv.functor.obj W)) y) =
      (Φ.val.app (op (OpenAt V (h ⁻¹ᵁ W)))).hom
        (modulePullbackPointValue g MU p
          (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y)) := by
  have h3 := chartMateSection_open_aux MU MV g Φ W y
  have h4 := congrArg (fun z =>
    (sq.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing V)) ⋙
      sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor)
        (forget AddCommGrpCat.{u+1})).obj MV)).hom.app
      (op (AsSmall.equiv.functor.obj W)) z) h3
  have h5 := (hp ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing V)) ⋙
      sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor)
        (forget AddCommGrpCat.{u+1})).obj MV)
      ((Sheaf.modulePullbackMateOnTypes g MU MV Φ).hom.app (op (OpenAt U W))
        (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y))).trans
    (modulePullbackPointValue_app g MU MV Φ p
      (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y)).symm
  exact h4.trans h5

private theorem chartMateSection_open_eq {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing V))) :
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hU hV
    let sq := (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta
    ∀ (Φ : (Sheaf.modulePullback.{u+1} _ _ gh).obj MU ⟶ MV)
      (W : U.Opens)
      (p : (gh.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt U W)))).obj.obj
          (op (OpenAt V (h ⁻¹ᵁ W)))),
      (∀ (F : Sheaf (etaleTopology (schemeStack V).toSchPseudofunctor) (Type (u+1)))
        (x : (gh.geometric.R.obj F).obj.obj (op (OpenAt U W))),
        (sq.inv.app F).hom.app (op (AsSmall.equiv.functor.obj W)) x =
          evaluateDirectImageSection gh.geometric p x) →
      ∀ (y : (schemeEtaleZariskiModulePresheaf U MU).obj (op W)),
        HEq (chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _ gh).homEquiv MU MV Φ) W y)
          ((Φ.val.app (op (OpenAt V (h ⁻¹ᵁ W)))).hom
            (modulePullbackPointValue gh MU p
              (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y))) := by
  intro hU hV gh sq Φ W p hp y
  have hdef := chartMateSection_def h
    ((Sheaf.modulePullbackDirectImageAdjunction.{u+1} _ _ gh).homEquiv MU MV Φ) W y
  have hstep := chartMateSection_open_step h MU MV gh
    (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiRingedSquare h).choose.toGeometricIso
    Φ W p hp y
  exact (heq_of_eq hdef).trans (heq_of_eq hstep)

private theorem chartMateSection_open_of_eq {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing V)))
    (gh : Sheaf.RingedToposMorphism (EtaleRing U) (EtaleRing V))
    (hgh : gh = inducedEtaleRingedToposMorphism (schemeStackMap h)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))
    (Φ : (Sheaf.modulePullback.{u+1} _ _ gh).obj MU ⟶ MV)
    (mate : MU ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap h)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))).obj MV)
    (hmate : HEq mate ((Sheaf.modulePullbackDirectImageAdjunction.{u+1} _ _ gh).homEquiv MU MV Φ))
    (W : U.Opens) (y : (schemeEtaleZariskiModulePresheaf U MU).obj (op W)) :
    ∃ p : (gh.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1))).obj
      (yoneda.obj (OpenAt U W)))).obj.obj (op (OpenAt V (h ⁻¹ᵁ W))),
      HEq (chartMateSection h mate W y)
        ((Φ.val.app (op (OpenAt V (h ⁻¹ᵁ W)))).hom
          (modulePullbackPointValue gh MU p
            (cast (etaleZariskiDirectImage_obj_eq_top U MU W) y))) := by
  subst hgh
  cases eq_of_heq hmate
  obtain ⟨p, hp⟩ := exists_chartPullbackPoint h W
  exact ⟨p, chartMateSection_open_eq h MU MV Φ W p hp y⟩

private theorem chartPullbackPoint_ring_of_eq {U P : Scheme.{u}} (r : U ⟶ P)
    (gr : Sheaf.RingedToposMorphism (EtaleRing P) (EtaleRing U))
    (hgr : gr = inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))
    (V : P.Opens) (x : P.presheaf.obj (op V)) :
    ∃ p_r : (gr.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
      (yoneda.obj (OpenAt P V)))).obj.obj (op (OpenAt U (r ⁻¹ᵁ V))),
      cotangentPulledBackRingSections gr.geometric gr.structureMap p_r
        (((Sheaf.moduleDirectImageRingMap (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).hom.app
          (op (AsSmall.equiv.functor.obj V))).hom (ULift.up x)) =
        ((Sheaf.moduleDirectImageRingMap (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism U)).hom.app
          (op (AsSmall.equiv.functor.obj (r ⁻¹ᵁ V)))).hom (ULift.up (r.app V x)) := by
  subst hgr
  obtain ⟨p_r, hp_r⟩ := exists_chartPullbackPoint r V
  exact ⟨p_r, chartPullbackPoint_ring r V p_r hp_r x⟩

private theorem chartPullbackPoint_model_eq {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let sq := (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta
    ∀ (m : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B),
      isChartModulePullbackMap i N A B rP rU m →
      ∀ (W : P.Opens) (s : N.val.obj (op W))
        (p : (g.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
          (yoneda.obj (OpenAt P W)))).obj.obj
            (op (OpenAt U (i ⁻¹ᵁ W)))),
        (∀ (F : Sheaf (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1)))
          (x : (g.geometric.R.obj F).obj.obj (op (OpenAt P W))),
          (sq.inv.app F).hom.app (op (AsSmall.equiv.functor.obj W)) x =
            evaluateDirectImageSection g.geometric p x) →
        HEq (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections N W s)))
          ((m.val.app (op (OpenAt U (i ⁻¹ᵁ W)))).hom
            (modulePullbackPointValue g A p
              (cast (etaleZariskiDirectImage_obj_eq_top P A W) (rP.hom.app (op W) (ULift.up s))))) := by
  intro hP hU g sq m hm W s p hp
  have h1 := chartPullback_mate_section i N A B rP rU m hm W s
  have hpb_sec : rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections N W s)) =
      rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s)) :=
    congrArg (fun z => rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up z)) (Scheme.Hom.pullbackSections_apply i N W s)
  exact (heq_of_eq (hpb_sec.trans h1)).trans
    (chartMateSection_open_eq i A B m W p hp (rP.hom.app (op W) (ULift.up s)))

/-- At the canonical point above the inverse image open, the étale model map
takes the pulled generator to the realization of the scheme pullback. -/
theorem chartPullbackPoint_model_canonical {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    ∀ (m : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B),
      isChartModulePullbackMap i N A B rP rU m →
      ∀ (W : P.Opens) (s : N.val.obj (op W)),
      let p := (exists_chartPullbackPoint i W).choose
      ((m.val.app (op (OpenAt U (i ⁻¹ᵁ W)))).hom
        (modulePullbackPointValue g A p
          (cast (etaleZariskiDirectImage_obj_eq_top P A W) (rP.hom.app (op W) (ULift.up s))))) =
        cast (etaleZariskiDirectImage_obj_eq_top U B (i ⁻¹ᵁ W))
          (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections N W s))) := by
  intro hP hU g m hm W s p
  have h := chartPullbackPoint_model_eq i N A B rP rU m hm W s p
    (exists_chartPullbackPoint i W).choose_spec
  exact eq_of_heq (h.symm.trans (cast_heq _ _).symm)

private theorem chartConormalMate_side_of_eq {U P : Scheme.{u}} (i : U ⟶ P)
    (M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (gi : Sheaf.RingedToposMorphism (EtaleRing P) (EtaleRing U))
    (hgi : gi = inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))
    (Q : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (hQ : Q = cotangentKernelInQuotientRing.{u+1} gi.structureMap)
    (c : Q ≅ M) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let gi₀ := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let Q₀ := cotangentKernelInQuotientRing.{u + 1} gi₀.structureMap
    let A₀ := (Sheaf.ringedInverseImage gi₀.geometric).obj (EtaleRing P)
    let inverseImage₀ : Sheaf.RingedToposMorphism (EtaleRing P) A₀ := ⟨gi₀.geometric, 𝟙 A₀⟩
    let F₀ := Sheaf.modulePullback.{u+1} _ _ inverseImage₀
    let G₀ := Sheaf.modulePullback.{u+1} _ _ gi₀
    let IE₀ := (normalChartEtaleModule P).obj i.ker.sheaf
    ∀ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf P IE₀)
      (k : F₀.obj IE₀ ≅ cotangentKernelInSourceRing.{u+1} gi₀.structureMap)
      (m : G₀.obj IE₀ ⟶ Q₀) (c₀ : Q₀ ≅ M),
      HEq c c₀ →
      isChartEtaleModuleComparison P i.ker.sheaf IE₀ rP (𝟙 _) →
      isChartCotangentKernelComparison i k → isChartConormalModuleMap i k m →
      isChartModulePullbackMap i i.ker.sheaf IE₀ M rP model (m ≫ c₀.hom) →
      ∀ (W : P.Opens) (x : Γ(i.ker.sheaf, W)),
        ∃ (p : (gi.geometric.L.obj ((presheafToSheaf
            (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
            (yoneda.obj (OpenAt P W)))).obj.obj (op (OpenAt U (i ⁻¹ᵁ W))))
          (s : (cotangentKernelInSourceRing.{u+1} gi.structureMap).val.obj (op (OpenAt U (i ⁻¹ᵁ W)))),
          cotangentKernelSectionValue gi.structureMap s =
            cotangentPulledBackRingSections gi.geometric (𝟙 _) p
              (((Sheaf.moduleDirectImageRingMap (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).hom.app
                (op (AsSmall.equiv.functor.obj W))).hom
                (ULift.up (i.ker.sheafι.val.app (op W) x))) ∧
          HEq (model.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))
            ((c.hom.val.app (op (OpenAt U (i ⁻¹ᵁ W)))).hom
              (cast (by rw [hQ]) (cotangentKernelSectionClass gi.structureMap s))) := by
  subst hgi hQ
  intro hP hU gi₀ Q₀ A₀ inverseImage₀ F₀ G₀ IE₀ rP k m c₀ hc hE hk hm hpb W x
  cases eq_of_heq hc
  obtain ⟨p, hp⟩ := exists_chartPullbackPoint i W
  let x_et : IE₀.val.obj (op (OpenAt P W)) :=
    cast (etaleZariskiDirectImage_obj_eq_top P IE₀ W) (rP.hom.app (op W) (ULift.up x))
  let s : (cotangentKernelInSourceRing.{u+1} gi₀.structureMap).val.obj (op (OpenAt U (i ⁻¹ᵁ W))) :=
    (k.hom.val.app (op (OpenAt U (i ⁻¹ᵁ W)))).hom (modulePullbackPointValue inverseImage₀ IE₀ p x_et)
  have hs := cotangentKernelValue_of_isChartCotangentKernelComparison i rP k hE hk W x p
  have hmod := chartPullbackPoint_model_eq i i.ker.sheaf IE₀ M rP model (m ≫ c.hom) hpb W x p hp
  have hcl := cotangentKernelClass_of_isChartConormalModuleMap i k m hm p x_et
  exact ⟨p, s, hs, hmod.trans (heq_of_eq (congrArg (fun t =>
    (c.hom.val.app (op (OpenAt U (i ⁻¹ᵁ W)))).hom t) hcl))⟩

private theorem chartConormalMate_assemble_free
    {C D C' D' : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify K' AddCommGrpCat.{u + 1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {R' : Sheaf J' CommRingCat.{u + 1}} {S' : Sheaf K' CommRingCat.{u + 1}}
    (gi : Sheaf.RingedToposMorphism R S) (gi' : Sheaf.RingedToposMorphism R' S')
    (gr : Sheaf.RingedToposMorphism R R') (gh : Sheaf.RingedToposMorphism S S')
    (e_ring : Sheaf.RingedToposMorphism.Iso (gi.comp gh) (gr.comp gi'))
    {M : SheafOfModules.{u + 1} (ringCatSheaf S)}
    {M' : SheafOfModules.{u + 1} (ringCatSheaf S')}
    (Q : SheafOfModules.{u + 1} (ringCatSheaf S))
    (hQ : Q = cotangentKernelInQuotientRing.{u + 1} gi.structureMap)
    (Q' : SheafOfModules.{u + 1} (ringCatSheaf S'))
    (hQ' : Q' = cotangentKernelInQuotientRing.{u + 1} gi'.structureMap)
    (c : Q ≅ M) (c' : Q' ≅ M')
    (cbar : (Sheaf.modulePullback.{u + 1} _ _ gh).obj Q ⟶ Q')
    (f : (Sheaf.modulePullback.{u + 1} _ _ gh).obj M ⟶ M')
    (hf : f = (Sheaf.modulePullback.{u + 1} _ _ gh).map c.inv ≫ cbar ≫ c'.hom)
    (hcbar : ∀ (V : D) (U_ : D')
      (p : (gh.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U_))
      (s : (cotangentKernelInSourceRing.{u + 1} gi.structureMap).val.obj (op V))
      (s' : (cotangentKernelInSourceRing.{u + 1} gi'.structureMap).val.obj (op U_)),
      cotangentKernelSectionValue gi'.structureMap s' =
          cotangentPulledBackRingSections gh.geometric
            (Sheaf.RingedToposMorphism.squareBaseRingMap gi gi' gr gh e_ring).1 p
            (cotangentKernelSectionValue gi.structureMap s) →
        (cbar.val.app (op U_)).hom
            (modulePullbackPointValue gh Q p
              (cast (by rw [hQ]) (cotangentKernelSectionClass gi.structureMap s))) =
          cast (by rw [hQ']) (cotangentKernelSectionClass gi'.structureMap s'))
    {V₀ : C} {U₀ : D} {U'₀ : C'} {O₁ O₂ : D'} (hO : O₂ = O₁) (hV₀ : IsSubterminal V₀)
    (p_i : (gi.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V₀))).obj.obj (op U₀))
    (p_h : (gh.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U₀))).obj.obj (op O₂))
    (p_r : (gr.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V₀))).obj.obj (op U'₀))
    (p_i' : (gi'.geometric.L.obj ((presheafToSheaf J' (Type (u + 1))).obj (yoneda.obj U'₀))).obj.obj (op O₁))
    (z : R.obj.obj (op V₀))
    (s : (cotangentKernelInSourceRing.{u + 1} gi.structureMap).val.obj (op U₀))
    (s' : (cotangentKernelInSourceRing.{u + 1} gi'.structureMap).val.obj (op O₁))
    (hs : cotangentKernelSectionValue gi.structureMap s =
      cotangentPulledBackRingSections gi.geometric (𝟙 _) p_i z)
    (hs' : cotangentKernelSectionValue gi'.structureMap s' =
      cotangentPulledBackRingSections gi'.geometric (𝟙 _) p_i'
        (cotangentPulledBackRingSections gr.geometric gr.structureMap p_r z))
    {α₁ α₂ : Type (u + 1)} {y₁ : α₁} {y₂ : α₂}
    (hy₁ : HEq y₁ ((c'.hom.val.app (op O₁)).hom
      (cast (by rw [hQ']) (cotangentKernelSectionClass gi'.structureMap s'))))
    (hy₂ : HEq y₂ ((f.val.app (op O₂)).hom
      (modulePullbackPointValue gh M p_h
        ((c.hom.val.app (op U₀)).hom
          (cast (by rw [hQ]) (cotangentKernelSectionClass gi.structureMap s)))))) :
    HEq y₁ y₂ := by
  subst hQ hQ' hf hO
  have hring := squareBaseRingMap_pulledBackRingSections_of_subterminal gi gi' gr gh e_ring
    p_i p_h p_r p_i' hV₀ z
  have hval : cotangentKernelSectionValue gi'.structureMap s' =
      cotangentPulledBackRingSections gh.geometric
        (Sheaf.RingedToposMorphism.squareBaseRingMap gi gi' gr gh e_ring).1 p_h
        (cotangentKernelSectionValue gi.structureMap s) :=
    hs'.trans (hring.symm.trans (congrArg _ hs.symm))
  have hcl := hcbar U₀ O₂ p_h s s' hval
  have hmod := modulePullbackPointValue_change_models gh c c' cbar p_h
    (cotangentKernelSectionClass gi.structureMap s)
    (cotangentKernelSectionClass gi'.structureMap s') hcl
  exact hy₁.trans ((heq_of_eq hmod.symm).trans hy₂.symm)

theorem chartConormalMate_generators
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] (w : i' ≫ r = h ≫ i)
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))}
    {M' : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U').toSchPseudofunctor))}
    (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (model' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' M')
    :
    let hPdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hUdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hPdm hUdm
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i') hP'dm hU'dm
    let gr := inducedEtaleRingedToposMorphism (schemeStackMap r) hPdm hP'dm
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hUdm hU'dm
    let Q := cotangentKernelInQuotientRing.{u + 1} gi.structureMap
    let Q' := cotangentKernelInQuotientRing.{u + 1} gi'.structureMap
    ∀ (e_ring : Sheaf.RingedToposMorphism.Iso (gi.comp gh) (gr.comp gi')) ,
    let base := Sheaf.RingedToposMorphism.squareBaseRingMap gi gi' gr gh e_ring
    let A := (Sheaf.ringedInverseImage gi.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨gi.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    let G := Sheaf.modulePullback.{u+1} _ _ gi
    let IE := (normalChartEtaleModule P).obj i.ker.sheaf
    ∀ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
            schemeEtaleZariskiModulePresheaf P IE)
          (k : F.obj IE ≅ cotangentKernelInSourceRing.{u+1} gi.structureMap) (m : G.obj IE ⟶ Q) (c : Q ≅ M),
        isChartEtaleModuleComparison P i.ker.sheaf IE rP (𝟙 _) →
        isChartCotangentKernelComparison i k → isChartConormalModuleMap i k m →
        isChartModulePullbackMap i i.ker.sheaf IE M rP model (m ≫ c.hom) →
    let A' := (Sheaf.ringedInverseImage gi'.geometric).obj (EtaleRing P')
    let inverseImage' : Sheaf.RingedToposMorphism (EtaleRing P') A' := ⟨gi'.geometric, 𝟙 A'⟩
    let F' := Sheaf.modulePullback.{u+1} _ _ inverseImage'
    let G' := Sheaf.modulePullback.{u+1} _ _ gi'
    let IE' := (normalChartEtaleModule P').obj i'.ker.sheaf
    ∀ (rP' : uliftModulePresheaf.{u+1} P'.ringCatSheaf.obj i'.ker.sheaf.val ≅
            schemeEtaleZariskiModulePresheaf P' IE')
          (k' : F'.obj IE' ≅ cotangentKernelInSourceRing.{u+1} gi'.structureMap) (m' : G'.obj IE' ⟶ Q') (c' : Q' ≅ M'),
        isChartEtaleModuleComparison P' i'.ker.sheaf IE' rP' (𝟙 _) →
        isChartCotangentKernelComparison i' k' → isChartConormalModuleMap i' k' m' →
        isChartModulePullbackMap i' i'.ker.sheaf IE' M' rP' model' (m' ≫ c'.hom) →
    ∀ (cbar : (Sheaf.modulePullback.{u + 1} _ _ gh).obj Q ⟶ Q'),
        (∀ (V : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
            (U_ : AlgebraicSpaceEtaleObject (schemeStack U').toSchPseudofunctor)
            (p : (gh.geometric.L.obj
              ((presheafToSheaf (etaleTopology (schemeStack U).toSchPseudofunctor)
                (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U_))
            (s : (cotangentKernelInSourceRing.{u + 1} gi.structureMap).val.obj (op V))
            (s' : (cotangentKernelInSourceRing.{u + 1} gi'.structureMap).val.obj (op U_)),
            cotangentKernelSectionValue gi'.structureMap s' =
                cotangentPulledBackRingSections gh.geometric base.1 p
                  (cotangentKernelSectionValue gi.structureMap s) →
              (cbar.val.app (op U_)).hom
                  (modulePullbackPointValue gh (cotangentKernelInQuotientRing.{u + 1}
                    gi.structureMap) p (cotangentKernelSectionClass gi.structureMap s)) =
                cotangentKernelSectionClass gi'.structureMap s') →
    let f := (Sheaf.modulePullback.{u + 1} _ _ gh).map c.inv ≫ cbar ≫ c'.hom
    let mate := (Sheaf.modulePullbackDirectImageAdjunction _ _ gh).homEquiv M M' f
    ∀ (V : P.Opens) (x : Γ(i.ker.sheaf, V)) (x' : Γ(i'.ker.sheaf, r ⁻¹ᵁ V)),
      Scheme.Modules.Hom.app i'.ker.sheafι (r ⁻¹ᵁ V) x' =
        r.app V (Scheme.Modules.Hom.app i.ker.sheafι V x) →
      HEq (model'.hom.app (op (i' ⁻¹ᵁ (r ⁻¹ᵁ V))) (ULift.up (i'.pullbackSections i'.ker.sheaf (r ⁻¹ᵁ V) x')))
        (chartMateSection h mate (i ⁻¹ᵁ V)
          (model.hom.app (op (i ⁻¹ᵁ V)) (ULift.up (i.pullbackSections i.ker.sheaf V x)))) := by
  intro hPdm hUdm hP'dm hU'dm gi gi' gr gh Q Q' e_ring base
    A inverseImage F G IE rP k m c hE hk hm hpb
    A' inverseImage' F' G' IE' rP' k' m' c' hE' hk' hm' hpb'
    cbar hcbar f mate V x x' hx
  have hZ : h ⁻¹ᵁ (i ⁻¹ᵁ V) = i' ⁻¹ᵁ (r ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, w]
  have hO : OpenAt U' (h ⁻¹ᵁ (i ⁻¹ᵁ V)) = OpenAt U' (i' ⁻¹ᵁ (r ⁻¹ᵁ V)) :=
    congrArg (fun Z : U'.Opens => OpenAt U' Z) hZ
  let z : (EtaleRing P).obj.obj (op (OpenAt P V)) :=
    ((Sheaf.moduleDirectImageRingMap (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).hom.app
      (op (AsSmall.equiv.functor.obj V))).hom
      (ULift.up (i.ker.sheafι.val.app (op V) x))
  have hside := chartConormalMate_side_of_eq i M model gi rfl Q rfl c rP k m c HEq.rfl hE hk hm hpb V x
  let p_i := hside.choose
  let s := hside.choose_spec.choose
  have hsi := hside.choose_spec.choose_spec
  have hside' := chartConormalMate_side_of_eq i' M' model' gi' rfl Q' rfl c' rP' k' m' c' HEq.rfl hE' hk' hm' hpb' (r ⁻¹ᵁ V) x'
  let p_i' := hside'.choose
  let s' := hside'.choose_spec.choose
  have hsi' := hside'.choose_spec.choose_spec
  have hring_ex := chartPullbackPoint_ring_of_eq r gr rfl V (i.ker.sheafι.val.app (op V) x)
  let p_r := hring_ex.choose
  have hring_r := hring_ex.choose_spec
  have hring_eq :
      ((Sheaf.moduleDirectImageRingMap (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism P')).hom.app
        (op (AsSmall.equiv.functor.obj (r ⁻¹ᵁ V)))).hom
        (ULift.up (i'.ker.sheafι.val.app (op (r ⁻¹ᵁ V)) x')) =
      cotangentPulledBackRingSections gr.geometric gr.structureMap p_r z :=
    (congrArg (fun t => ((Sheaf.moduleDirectImageRingMap
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism P')).hom.app
        (op (AsSmall.equiv.functor.obj (r ⁻¹ᵁ V)))).hom (ULift.up t)) hx).trans hring_r.symm
  have hs' :
      cotangentKernelSectionValue gi'.structureMap s' =
        cotangentPulledBackRingSections gi'.geometric (𝟙 A') p_i'
          (cotangentPulledBackRingSections gr.geometric gr.structureMap p_r z) :=
    hsi'.1.trans (congrArg (cotangentPulledBackRingSections gi'.geometric (𝟙 A') p_i') hring_eq)
  let y_i := model.hom.app (op (i ⁻¹ᵁ V)) (ULift.up (i.pullbackSections i.ker.sheaf V x))
  have hM_sec := cast_eq_of_heq (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ V)) hsi.2
  have hmate_ex := chartMateSection_open_of_eq h M M' gh rfl f mate HEq.rfl (i ⁻¹ᵁ V) y_i
  let p_h := hmate_ex.choose
  have hm_open := hmate_ex.choose_spec
  have hMate := hm_open.trans (heq_of_eq (congrArg (fun t =>
    (f.val.app (op (OpenAt U' (h ⁻¹ᵁ (i ⁻¹ᵁ V))))).hom (modulePullbackPointValue gh M p_h t)) hM_sec))
  exact chartConormalMate_assemble_free gi gi' gr gh e_ring Q rfl Q' rfl c c' cbar f rfl hcbar
    hO (isSubterminal_chartOpen P V) p_i p_h p_r p_i' z s s' hsi.1 hs' hsi'.2 hMate

end HodgeAtoms.Stack
