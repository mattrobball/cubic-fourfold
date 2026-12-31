module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.recover.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.section_extract

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.transport

public section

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

/-- Each atlas pullback object is the image of a point of the representing torsor. -/
lemma exists_objOfY_eq (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T)
    (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (g : T ⟶ X)
    (hgeq : g = SliceExtension.g (F := S.Q₀) z₀)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) (hx : (S.fibFunctor (Over.mk g)).obj x = z₀)
    {Y : Over T} [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    {b : Scheme.{0}}
    (o : CategoricalPullback (S.atlasTrans.app ⟨op b⟩).toFunctor (t.app ⟨op b⟩).toFunctor) :
    ∃ y : b ⟶ Y.left, S.objOfY t z₀ hz₀ g x hx hTorY eY lift hfac y = o := by
  have recover (y : b ⟶ Y.left) (u : b ⟶ T) (hu : y ≫ Y.hom = u)
      (p : x.obj.torsor.sheaf.obj.obj (op ((sliceEquivFwd g).obj (Over.mk u))))
      (hp : HEq (S.secOfY hTorY eY y) p)
      (c : ((sliceEquivFwd g).obj (Over.mk u)).left ⟶ S.H)
      (hc : S.jB _ c = x.obj.toB _ p) :
      let W := (sliceEquivFwd g).obj (Over.mk u)
      ∀ e : (S.fibFunctor W.left).obj ((S.Q.map W.hom.op.toLoc).toFunctor.obj x) =
          (SliceExtension.pull (F := S.Q₀) u).obj z₀,
        S.objOfY t z₀ hz₀ g x hx hTorY eY lift hfac y =
          { fst := ⟨⟨c.left⟩⟩
            snd := ⟨⟨u⟩⟩
            iso := eqToIso (S.atlasTrans_objOver W.left c) ≪≫
              (S.fibFunctor W.left).mapIso (S.trivialQuotIsoOfSection x W p c hc) ≪≫
              eqToIso e ≪≫ (S.tNat t z₀ hz₀ u).symm } := by
    subst u
    obtain rfl := eq_of_heq hp
    have ec : S.coneOfY hTorY eY lift y = c :=
      S.jB_injective _ ((S.coneOfY_jB hTorY eY lift hfac y).trans hc.symm)
    subst c
    obtain ⟨_, e⟩ := S.objOfY_spec t z₀ hz₀ g x hx hTorY eY lift hfac y
    exact fun _ => e
  rcases o with ⟨⟨⟨c₀⟩⟩, ⟨⟨u⟩⟩, iso⟩
  let iso1 : (S.atlasTrans.app ⟨op b⟩).toFunctor.obj ⟨⟨c₀⟩⟩ ≅
      (SliceExtension.pull (F := S.Q₀) u).obj z₀ :=
    iso ≪≫ tNat S t z₀ hz₀ u
  have hbase : c₀ ≫ S.H.hom = u ≫ g := by
    have hg2 : SliceExtension.g ((SliceExtension.pull (F := S.Q₀) u).obj z₀) = u ≫ g := by
      rw [hgeq]; exact SliceExtension.pullObj_g u z₀
    have h := SliceExtension.g_eq_of_hom iso1.hom
    rw [S.atlasTrans_obj c₀,
        ← S.fiberBase_eq_g ((S.fibFunctor (Over.mk (c₀ ≫ S.H.hom))).obj
          (S.trivialQuotObj (Over.mk (c₀ ≫ S.H.hom)) (Over.homMk c₀ rfl))),
        S.fiberBase_mk] at h
    exact h.trans hg2
  let W : Over (Over.mk g) := (sliceEquivFwd g).obj (Over.mk u)
  let cOver : W.left ⟶ S.H := Over.homMk c₀ hbase
  have hAtlas := S.atlasTrans_objOver W.left cOver
  have hPullZ : (S.fibFunctor W.left).obj ((S.Q.map W.hom.op.toLoc).toFunctor.obj x) =
      (SliceExtension.pull (F := S.Q₀) u).obj z₀ := by
    have h2 := S.pull_obj_fibFunctor u g x
    rw [show (S.fibFunctor (Over.mk g)).obj x = z₀ from hx] at h2
    exact h2.symm
  let a := eqToHom hAtlas.symm ≫ iso1.hom ≫ eqToHom hPullZ.symm
  obtain ⟨p, hc, eq⟩ := S.exists_section_of_trivial_quot_hom x W cOver (S.fiberHom a)
  let v := S.yOver hTorY eY u p
  refine ⟨v.left, (recover v.left u (Over.w v) p (S.secOfY_yOver hTorY eY u p)
    cOver hc hPullZ).trans ?_⟩
  have hf := (congrArg (S.fibFunctor W.left).map eq).trans (S.fibFunctor_map_fiberHom a)
  have h := iso_recover_of_transport iso (S.tNat t z₀ hz₀ u) hAtlas hPullZ
    ((S.fibFunctor W.left).mapIso (S.trivialQuotIsoOfSection x W p cOver hc)) hf
  exact congrArg (fun i => (⟨⟨⟨c₀⟩⟩, ⟨⟨u⟩⟩, i⟩ :
    CategoricalPullback (S.atlasTrans.app ⟨op b⟩).toFunctor (t.app ⟨op b⟩).toFunctor)) h

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
