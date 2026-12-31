module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.conormal_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.double_zariski
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_point_ext
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public noncomputable section
open scoped AlgebraicGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option backward.isDefEq.respectTransparency false in
/-- To compare a conormal projection after base change with a differential,
it suffices to compute the projection formula on ambient ideal sections. -/
theorem chartConormalProjection_ext {U P : Scheme.{u}} (i : U ⟶ P)
    {D : Type (u+1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A' B' : Sheaf K CommRingCat.{u+1}} (φ' : A' ⟶ B')
    (g : RingedToposMorphism (EtaleRing U) B') :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage η.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨η.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    let IE := (normalChartEtaleModule P).obj i.ker.sheaf
    let B := EtaleRing U
    let φ := η.structureMap
    ∀ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf P IE)
    (b : F.obj IE ≅ cotangentKernelInSourceRing φ)
    (_hr : isChartEtaleModuleComparison P i.ker.sheaf IE rP (𝟙 _))
    (_hb : isChartCotangentKernelComparison i b)
    (l : (modulePullback _ B η).obj IE ≅ cotangentKernelInQuotientRing φ)
    (_hl : isChartConormalModuleMap i b l.hom)
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (_comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {M N : SheafOfModules.{u+1} (ringCatSheaf B)}
    (m : cotangentKernelInQuotientRing φ ≅ M)
    (k : cotangentKernelInQuotientRing φ' ≅ (modulePullback B B' g).obj M)
    (_hk : ∀ (V : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor) (Z : D) (p : (g.geometric.L.obj
        ((presheafToSheaf (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op Z))
      (s : (cotangentKernelInSourceRing φ).val.obj (op V))
      (s' : (cotangentKernelInSourceRing φ').val.obj (op Z)),
      cotangentKernelSectionValue φ' s' =
          cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
        (k.hom.val.app (op Z)).hom (cotangentKernelSectionClass φ' s') =
          modulePullbackPointValue g _ p ((m.hom.val.app (op V)).hom (cotangentKernelSectionClass φ s)))
    (f : cotangentKernelInQuotientRing φ' ⟶ (modulePullback B B' g).obj N)
    (w : ∀ U : D, A'.obj.obj (op U) → ((modulePullback B B' g).obj N).val.obj (op U))
    (_hf : ∀ (U : D) (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
      (f.val.app (op U)).hom (cotangentKernelSectionClass φ' s') =
        w U (cotangentKernelSectionValue φ' s'))
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (_hm : isChartModulePullbackMap i i.ker.sheaf IE M rP rU (l.hom ≫ m.hom))
    (d : M ⟶ N),
    (∀ (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)),
      let Y := OpenAt U (i ⁻¹ᵁ W)
      let p := (exists_chartPullbackPoint i W).choose
      ∀ (Z : D)
      (q : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj Y))).obj.obj (op Z)),
      w Z (cotangentPulledBackRingSections g.geometric a q
        (cotangentPulledBackRingSections η.geometric (𝟙 A) p
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x))))) =
        modulePullbackPointValue g N q ((d.val.app (op Y)).hom
          (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
            (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))))) →
    f = k.hom ≫ (modulePullback B B' g).map d := by
  intro hP hU η A inverseImage F IE B φ rP b hr hb l hl a comm M N m k hk f w hf rU hm d hw
  let G := modulePullback B B' g
  apply (cancel_epi k.inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply (cancel_epi (G.map (l.hom ≫ m.hom))).mp
  rw [← G.map_comp, Category.assoc]
  let O := fun W : P.Opens => OpenAt P W
  let V := fun W : P.Opens => OpenAt U (i ⁻¹ᵁ W)
  let u := fun (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)) =>
    cast (etaleZariskiDirectImage_obj_eq_top P IE W) (rP.hom.app (op W) (ULift.up x))
  let pt := fun W : P.Opens => (exists_chartPullbackPoint i W).choose
  refine pullback_ext_of_sections g _ P.Opens (fun W => i.ker.sheaf.val.obj (op W)) V
    (fun W x => modulePullbackPointValue η IE (pt W) (u W x))
    (fun E => chartZariski_point_ext η IE P.Opens (fun W => i.ker.sheaf.val.obj (op W))
      O u (fun Q => chartZariski_sections_ext P i.ker.sheaf Q rP) V pt
      (fun W => chartPullbackPoint_injective i W) E) (G.obj N) _ _ ?_
  intro W x Z q
  let Y := V W
  let p := pt W
  let z := u W x
  have he := chartPullbackPoint_model_canonical i i.ker.sheaf IE M rP rU (l.hom ≫ m.hom) hm W x
  have hd := congrArg (fun v => modulePullbackPointValue g N q ((d.val.app (op Y)).hom v)) he
  have hx := cotangentKernelClass_of_isChartConormalModuleMap i b l.hom hl p z
  have hv := cotangentKernelValue_of_isChartCotangentKernelComparison i rP b hr hb W x p
  exact (conormalProjection_on_generator φ φ' g a comm m k hk f w hf l.hom q
    (modulePullbackPointValue η IE p z)
    (b.hom.val.app (op Y) (modulePullbackPointValue inverseImage IE p z)) hx).trans
    ((congrArg (fun v => w Z (cotangentPulledBackRingSections g.geometric a q v)) hv).trans
      (((hw W x Z q).trans hd.symm).trans (modulePullbackPointValue_naturality g (l.hom ≫ m.hom ≫ d)
        q (modulePullbackPointValue η IE p z)).symm))

end HodgeAtoms.Stack
