module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.ringed_direct_image_precomposition
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.SchemeEtaleZariski

universe u w

set_option backward.isDefEq.respectTransparency false

/-- The ringed-topos morphism induced by a scheme morphism on the lifted Zariski
sites. Its structure map is adjoint to the lift of the scheme's section map. -/
@[blueprint "zariski_lifted_ringed_topos_morphism"]
def zariskiLiftedRingedToposMorphism {X S : Scheme.{u}} (f : X ⟶ S) :
    RingedToposMorphism (zariskiLiftedCommRingSheaf.{u,w} S).1
      (zariskiLiftedCommRingSheaf.{u,w} X).1 := by
  let eS : S.Opens ≌ AsSmall.{w} S.Opens := AsSmall.equiv
  let eX : X.Opens ≌ AsSmall.{w} X.Opens := AsSmall.equiv
  let JS := Opens.grothendieckTopology S
  let JX := Opens.grothendieckTopology X
  let J := eS.inverse.inducedTopology JS
  let K := eX.inverse.inducedTopology JX
  let G := Opens.map f.base ⋙ eX.functor
  letI : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
  let F := eS.inverse ⋙ G
  letI : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
  letI : RepresentablyFlat F := by dsimp [F, G]; infer_instance
  let g : GeometricMorphism J K :=
    { L := F.sheafPullback (Type (max u w)) J K
      R := F.sheafPushforwardContinuous _ J K
      adj := F.sheafAdjunctionContinuous _ J K
      preservesFiniteLimits := Functor.sheafPullbackConstruction.preservesFiniteLimits F _ J K }
  let A := (zariskiLiftedCommRingSheaf.{u,w} S).1
  let B := (zariskiLiftedCommRingSheaf.{u,w} X).1
  let h : A ⟶ (F.sheafPushforwardContinuous CommRingCat J K).obj B :=
    ⟨{ app := fun U => CommRingCat.ofHom
          (f.toLRSHom.c.app (eS.inverse.op.obj U)).hom.ulift
       naturality := by
         intro U V a
         ext s
         exact congrArg ULift.up (ConcreteCategory.congr_hom
           (f.toLRSHom.c.naturality (eS.inverse.op.map a)) s.down) }⟩
  let δ := Classical.choose (ringedDirectImage_precomposition F g rfl)
  exact ⟨g, (RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B |>.symm
    (h ≫ δ.hom.app B)⟩

end HodgeAtoms.SchemeEtaleZariski
