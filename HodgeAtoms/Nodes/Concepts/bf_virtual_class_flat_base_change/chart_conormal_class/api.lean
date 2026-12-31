module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.mate.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise evaluation of a conormal module map from heterogeneous equality of
`modulePullbackMateOnTypes`. -/
theorem cotangentKernelClass_point_of_mateOnTypes
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (g : Sheaf.RingedToposMorphism R S) (I : SheafOfModules.{u + 1} (ringCatSheaf R)) :
    let A := (Sheaf.ringedInverseImage g.geometric).obj R
    let v : Sheaf.RingedToposMorphism R A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u + 1} _ _ v
    let ψ := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map g.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf S)
    let L := cotangentKernelInSourceRing.{u + 1} g.structureMap
    let Q := cotangentKernelInQuotientRing.{u + 1} g.structureMap
    letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ψ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    ∀ (k : F.obj I ≅ L) (m : (modulePullback _ _ g).obj I ⟶ Q),
      let m' := k.hom ≫ (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app L
      HEq (Sheaf.modulePullbackMateOnTypes g I Q m)
        (Sheaf.modulePullbackMateOnTypes v I ((SheafOfModules.pushforward ψ).obj Q) m') →
      ∀ {V : C} {W : D}
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
        (x : I.val.obj (op V)),
        m.val.app (op W) (modulePullbackPointValue g I p x) =
          cotangentKernelSectionClass g.structureMap
            (k.hom.val.app (op W) (modulePullbackPointValue v I p x)) := by
  intro A v F ψ L Q k m m' hm V W p x
  have e : Sheaf.modulePullbackMateOnTypes g I Q m =
      Sheaf.modulePullbackMateOnTypes v I ((SheafOfModules.pushforward ψ).obj Q) m' :=
    eq_of_heq hm
  exact (modulePullbackPointValue_app g I Q m p x).trans
    ((congrArg (fun t : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj I ⟶
        g.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) =>
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q)
        g.geometric p (t.hom.app (op V) x)) e).trans
      (modulePullbackPointValue_app v I ((SheafOfModules.pushforward ψ).obj Q) m' p x).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Under `isChartConormalModuleMap`, evaluating `m` at a pullback point produces the conormal
kernel class of `k` at that point. -/
theorem cotangentKernelClass_of_isChartConormalModuleMap {U P : Scheme.{u}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u + 1} _ _ inverseImage
    let G := Sheaf.modulePullback.{u + 1} _ _ g
    let IE := (normalChartEtaleModule P).obj i.ker.sheaf
    let K := cotangentKernelInSourceRing.{u + 1} g.structureMap
    let Q := cotangentKernelInQuotientRing.{u + 1} g.structureMap
    ∀ (k : F.obj IE ≅ K) (m : G.obj IE ⟶ Q),
      isChartConormalModuleMap i k m →
      ∀ {V : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
        {W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor}
        (p : (g.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op W))
        (x : IE.val.obj (op V)),
        m.val.app (op W) (modulePullbackPointValue g IE p x) =
          cotangentKernelSectionClass g.structureMap
            (k.hom.val.app (op W) (modulePullbackPointValue inverseImage IE p x)) := by
  intro hP hU g A inverseImage F G IE K Q k m hm V W p x
  exact cotangentKernelClass_point_of_mateOnTypes g IE k m
    (mateHeq_of_isChartConormalModuleMap i k m hm) p x

end HodgeAtoms.Stack
