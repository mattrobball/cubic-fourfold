module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.restriction.section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.section_pull.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.test_pull

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.objects

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}}
attribute [local instance] Q_locallySmall

/-- Pulling back the point classified by a map to the torsor amounts to
precomposing that map. -/
lemma objOfY_naturality (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T)
    (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) (hx : (S.fibFunctor (Over.mk g)).obj x = z₀)
    {Y : Over T} [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    (hliftNat : ∀ {W W' : Over (Over.mk g)} (h : W' ⟶ W) (p : x.obj.torsor.sheaf.obj.obj (op W)),
      lift W' (x.obj.torsor.sheaf.obj.map h.op p) = (yoneda.obj S.H).map h.left.op (lift W p))
    {b b' : Scheme.{0}} (f : b' ⟶ b) (y : b ⟶ Y.left) :
    objOfY S t z₀ hz₀ g x hx hTorY eY lift hfac (f ≫ y) =
      (TauCeti.Stack.twoFiberProduct.map S.atlasTrans t f.op).obj
        (objOfY S t z₀ hz₀ g x hx hTorY eY lift hfac y) := by
  let w : Over.mk ((f ≫ y) ≫ Y.hom) ⟶ Over.mk (y ≫ Y.hom) :=
    Over.homMk f (by simp [Category.assoc])
  let W := (sliceEquivFwd g).obj (Over.mk (y ≫ Y.hom))
  let W' := (sliceEquivFwd g).obj (Over.mk ((f ≫ y) ≫ Y.hom))
  let k := (sliceEquivFwd g).map w
  have hc : coneOfY S hTorY eY lift (f ≫ y) = k.left ≫ coneOfY S hTorY eY lift y := by
    ext1
    exact S.hconeOfY_nat hTorY eY lift hliftNat f y
  have r := (S.objOfY_spec t z₀ hz₀ g x hx hTorY eY lift hfac y).choose
  have r' := (S.objOfY_spec t z₀ hz₀ g x hx hTorY eY lift hfac (f ≫ y)).choose
  have hp := S.secOfY_naturality hTorY eY f y
  have hb := S.tNat_pull_inv t z₀ hz₀ (y ≫ Y.hom) f
  have hs := S.atlas_pullback_point_eq (T := Over.mk g)
  dsimp only [Over.mk_left, Over.mk_hom] at hs
  have h0 := hs t z₀ hz₀ x hx W (V := W'.left) k.left W'.hom k rfl
  dsimp only [k, w, W, W', Over.iteratedSliceBackward, sliceEquivFwd, Over.mk_left,
    Over.mk_hom, Over.homMk_left] at h0
  have he := h0 hb
    (S.secOfY hTorY eY y) (S.coneOfY hTorY eY lift y) (S.coneOfY_jB hTorY eY lift hfac y)
    (S.secOfY hTorY eY (f ≫ y)) (S.coneOfY hTorY eY lift (f ≫ y))
    (S.coneOfY_jB hTorY eY lift hfac (f ≫ y))
    hp hc r r'
  dsimp only [objOfY, sliceEquivFwd, Over.iteratedSliceBackward, Over.mk_left, Over.mk_hom, Over.homMk_left]
  exact he

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
