module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.restriction.point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.pull.api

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

/-- The point of the atlas pullback over a restricted torsor section is
the restriction of the original point. -/
lemma atlas_pullback_point_eq (S : ConeQuotientSetup X) {T : Over X}
    (t : (schemeStack T.left).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z : (totalProj S.Q₀).Fiber T.left)
    (hz : z = (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 T.left⟩⟩)
    (x : S.Q.obj ⟨op T⟩) (hx : (S.fibFunctor T).obj x = z)
    (W : Over T) {V : Over X} (u : V ⟶ W.left) (f' : V ⟶ T)
    (k : Over.mk f' ⟶ W) (hk : k.left = u)
    (hbase : (S.Z.X.toSchPseudofunctor.map u.left.op.toLoc).toFunctor.map
          (tNat S t z hz W.hom.left).inv ≫
        (t.naturality u.left.op.toLoc).inv.toNatTrans.app ⟨⟨W.hom.left⟩⟩ =
      (S.Z.X.toSchPseudofunctor.mapComp W.hom.left.op.toLoc u.left.op.toLoc).inv.toNatTrans.app z ≫
        (tNat S t z hz (u.left ≫ W.hom.left)).inv)
    (p : x.obj.torsor.sheaf.obj.obj (op W)) (c : W.left ⟶ S.H)
    (hc : S.jB W.left c = x.obj.toB W p)
    (p' : x.obj.torsor.sheaf.obj.obj (op (Over.mk f'))) (c' : V ⟶ S.H)
    (hc' : S.jB V c' = x.obj.toB (Over.mk f') p')
    (hp : p' = x.obj.torsor.sheaf.obj.map k.op p) (hd : c' = u ≫ c)
    (r : (S.fibFunctor W.left).obj ((S.Q.map W.hom.op.toLoc).toFunctor.obj x) =
      (SliceExtension.pull (F := S.Q₀) W.hom.left).obj z)
    (r' : (S.fibFunctor V).obj ((S.Q.map f'.op.toLoc).toFunctor.obj x) =
      (SliceExtension.pull (F := S.Q₀) f'.left).obj z) :
    let o : CategoricalPullback (S.atlasTrans.app ⟨op W.left.left⟩).toFunctor
        (t.app ⟨op W.left.left⟩).toFunctor :=
      { fst := ⟨⟨c.left⟩⟩
        snd := ⟨⟨W.hom.left⟩⟩
        iso := eqToIso (S.atlasTrans_objOver W.left c) ≪≫
          (S.fibFunctor W.left).mapIso (S.trivialQuotIsoOfSection x W p c hc) ≪≫
          eqToIso r ≪≫ (tNat S t z hz W.hom.left).symm }
    let o' : CategoricalPullback (S.atlasTrans.app ⟨op V.left⟩).toFunctor
        (t.app ⟨op V.left⟩).toFunctor :=
      { fst := ⟨⟨c'.left⟩⟩
        snd := ⟨⟨f'.left⟩⟩
        iso := eqToIso (S.atlasTrans_objOver V c') ≪≫
          (S.fibFunctor V).mapIso (S.trivialQuotIsoOfSection x (Over.mk f') p' c' hc') ≪≫
          eqToIso r' ≪≫ (tNat S t z hz f'.left).symm }
    o' = (TauCeti.Stack.twoFiberProduct.map S.atlasTrans t u.left.op).obj o := by
  have hf : u ≫ W.hom = f' := by rw [← hk]; exact Over.w k
  subst hf hd hp hx
  have he : k = (Over.homMk u rfl : Over.mk (u ≫ W.hom) ⟶ W) := by ext1; exact hk
  subst he
  intro o o'
  let v := S.trivialQuotIsoOfSection x W p c hc
  let v' := S.trivialQuotIsoOfSection x (Over.mk (u ≫ W.hom))
    (x.obj.torsor.sheaf.obj.map (Over.homMk u rfl : Over.mk (u ≫ W.hom) ⟶ W).op p) (u ≫ c) hc'
  have hv := S.trivialQuotIsoOfSection_pull_comp x W u p c hc hc'
  have h := S.restricted_point_comp t x W.hom u c v v' hv
    (S.atlasTrans_objOver V (u ≫ c))
    (tNat S t _ hz W.hom.left) (tNat S t _ hz (u.left ≫ W.hom.left))
    hbase r r'
  exact h

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
