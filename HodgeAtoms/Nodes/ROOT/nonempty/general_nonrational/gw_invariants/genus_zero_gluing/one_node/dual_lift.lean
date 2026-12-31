module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.single_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_core

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "deg(" X "," n ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom
local notation "dtri(" hY "," hM "," hN "," t "," g "," ε ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε

/-- **The lift of a differential on the pullback.** Let `t : W ⟶ Y`, `g : Q ⟶ W` and `u = t g`. A map
`v` from the dual of `t^* K^∨` to `P ≅ E` gives a map `t^* Ω ⟶ E`. If `v` becomes `w` on `Q`, then this
map becomes the one given by `w`. -/
theorem dualLift_pullback {Y W Q : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (hW : IsDeligneMumford W) (hQ : IsDeligneMumford Q) (g : StackInGroupoids.Hom Q W)
    (t : StackInGroupoids.Hom W Y) {u : StackInGroupoids.Hom Q Y} (ε : Cell(Q, Y; g.vcomp t, u))
    {Ω : DifferentialStackModules Y}
    (j₁ : (dmStackDerivedPullback t hY hW).obj ((deg(Y,0)).obj Ω) ≅
      (deg(W,0)).obj (dmModulePullbackObj hY hW t Ω)) (h₁ : j₁.hom = single(t,hY,hW,0,Ω))
    (j : (dmStackDerivedPullback u hY hQ).obj ((deg(Y,0)).obj Ω) ≅
      (deg(Q,0)).obj (dmModulePullbackObj hY hQ u Ω)) (h₂ : j.hom = single(u,hY,hQ,0,Ω))
    {P E E' : D[W]} {X : D[Q]}
    (v : complexDual ((dmStackDerivedPullback t hY hW).obj (complexDual ((deg(Y,0)).obj Ω))) ⟶ P)
    (w : complexDual ((dmStackDerivedPullback u hY hQ).obj (complexDual ((deg(Y,0)).obj Ω))) ⟶ X)
    (i : (dmStackDerivedPullback g hW hQ).obj P ≅ X)
    (h : (dmStackDerivedPullback g hW hQ).map v ≫ i.hom = dualPullback hW hQ g _ ≫
      complexDualMap ((dtri(hY,hW,hQ,t,g,ε)).inv.app (complexDual ((deg(Y,0)).obj Ω))) ≫ w)
    (Θ : E ≅ P) (m : E ⟶ E') :
    single(g,hW,hQ,0,(dmModulePullbackObj hY hW t Ω)) ≫ (deg(Q,0)).map tri(hY,hW,hQ,t,g,ε,Ω) ≫
        (j.inv ≫ pullbackToDual hQ hY u _) ≫ w ≫
          ((dmStackDerivedPullback g hW hQ).mapIso Θ ≪≫ i).inv ≫
            (dmStackDerivedPullback g hW hQ).map m =
      (dmStackDerivedPullback g hW hQ).map
        ((j₁.inv ≫ pullbackToDual hW hY t _ ≫ v ≫ Θ.inv) ≫ m) := by
  have h₃ : complexDualMap ((dtri(hY,hW,hQ,t,g,ε)).hom.app (complexDual ((deg(Y,0)).obj Ω))) ≫
      complexDualMap ((dtri(hY,hW,hQ,t,g,ε)).inv.app (complexDual ((deg(Y,0)).obj Ω))) = 𝟙 _ := by
    rw [← complexDualMap_comp, Iso.inv_hom_id_app]
    exact complexDualMap_id _
  refine pulled_lift_eq (dmStackDerivedPullback g hW hQ) j₁ (pullbackToDual hW hY t _) v Θ m _ _ j
    (pullbackToDual hQ hY u _) w i (dualPullback hW hQ g _) _ _
    ((dtri(hY,hW,hQ,t,g,ε)).hom.app ((deg(Y,0)).obj Ω)) h₃ ?_ (pullbackToDual_comp hW hQ hY g t ε _) h
  rw [h₁, h₂]
  exact singlePullback_triangle hQ hW hY g t ε Ω

end HodgeAtoms.Stack
