module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_pullback_unit

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
theorem cotangentKernelValue_point_of_inclusion
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
    (g : Sheaf.RingedToposMorphism R S) (I : SheafOfModules.{u+1} (ringCatSheaf R)) :
    let A := (Sheaf.ringedInverseImage g.geometric).obj R
    let v : Sheaf.RingedToposMorphism R A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ v
    let ψ := (sheafCompose _ (forget₂ CommRingCat RingCat.{u+1})).map g.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u+1} _).inv.app (ringCatSheaf S)
    let L := cotangentKernelInSourceRing.{u+1} g.structureMap
    letI := Sheaf.modulePullbackMonoidal R A v
    ∀ (k : F.obj I ≅ L) (j : I ⟶ SheafOfModules.unit (ringCatSheaf R)),
      k.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u+1} (F := 𝟭 _) ψ) =
        F.map j ≫ Functor.OplaxMonoidal.η F →
      ∀ {V : C} {W : D}
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
        (x : I.val.obj (op V)),
        cotangentKernelSectionValue g.structureMap
            (k.hom.val.app (op W) (modulePullbackPointValue v I p x)) =
          cotangentPulledBackRingSections g.geometric (𝟙 A) p (j.val.app (op V) x) := by
  intro A v F ψ L k j he V W p x
  have he' := congrArg (fun t : F.obj I ⟶ SheafOfModules.unit (ringCatSheaf A) =>
    (t.val.app (op W)).hom (modulePullbackPointValue v I p x)) he
  exact he'.trans (modulePullback_toUnit_point v j p x)

end HodgeAtoms.Stack
