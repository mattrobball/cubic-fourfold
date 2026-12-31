module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.trivialQuotIsoOfSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlasTNat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre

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

/-- The point of the atlas fibre product associated with a point of the representing torsor. -/
def objOfY (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T)
    (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) (hx : (S.fibFunctor (Over.mk g)).obj x = z₀)
    {Y : Over T} [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    {b : Scheme.{0}} (y : b ⟶ Y.left) :
    CategoricalPullback (S.atlasTrans.app ⟨op b⟩).toFunctor (t.app ⟨op b⟩).toFunctor :=
  let W := (sliceEquivFwd g).obj (Over.mk (y ≫ Y.hom))
  let cOver := coneOfY S hTorY eY lift y
  have hAtlas := S.atlasTrans_objOver W.left cOver
  have hPullZ : (S.fibFunctor W.left).obj ((S.Q.map W.hom.op.toLoc).toFunctor.obj x) =
      (SliceExtension.pull (F := S.Q₀) (y ≫ Y.hom)).obj z₀ := by
    have h2 := S.pull_obj_fibFunctor (y ≫ Y.hom) g x
    rw [show (S.fibFunctor (Over.mk g)).obj x = z₀ from hx] at h2
    exact h2.symm
  let qIso := S.trivialQuotIsoOfSection x W (secOfY S hTorY eY y) cOver (coneOfY_jB S hTorY eY lift hfac y)
  { fst := ⟨⟨cOver.left⟩⟩
    snd := ⟨⟨y ≫ Y.hom⟩⟩
    iso := eqToIso hAtlas ≪≫ (S.fibFunctor W.left).mapIso qIso ≪≫
      eqToIso hPullZ ≪≫ (tNat S t z₀ hz₀ (y ≫ Y.hom)).symm }

/-- Both projections and the comparison arrow of the constructed object. -/
lemma objOfY_spec (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T)
    (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) (hx : (S.fibFunctor (Over.mk g)).obj x = z₀)
    {Y : Over T} [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    {b : Scheme.{0}} (y : b ⟶ Y.left) :
    let W := (sliceEquivFwd g).obj (Over.mk (y ≫ Y.hom))
    let c := coneOfY S hTorY eY lift y
    ∃ h : (S.fibFunctor W.left).obj ((S.Q.map W.hom.op.toLoc).toFunctor.obj x) =
        (SliceExtension.pull (F := S.Q₀) (y ≫ Y.hom)).obj z₀,
      objOfY S t z₀ hz₀ g x hx hTorY eY lift hfac y =
      { fst := ⟨⟨c.left⟩⟩
        snd := ⟨⟨y ≫ Y.hom⟩⟩
        iso := eqToIso (S.atlasTrans_objOver W.left c) ≪≫
          (S.fibFunctor W.left).mapIso
            (S.trivialQuotIsoOfSection x W (secOfY S hTorY eY y) c
              (coneOfY_jB S hTorY eY lift hfac y)) ≪≫
          eqToIso h ≪≫ (tNat S t z₀ hz₀ (y ≫ Y.hom)).symm } := by
  refine ⟨?_, rfl⟩
  have h2 := S.pull_obj_fibFunctor (y ≫ Y.hom) g x
  rw [show (S.fibFunctor (Over.mk g)).obj x = z₀ from hx] at h2
  exact h2.symm

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
