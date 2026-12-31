module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.trivialQuotIsoOfSection
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.abelian_quotient_stack_triv_nat
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.trivialQuotIsoOfSection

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

attribute [local instance] Q_locallySmall

/-- The trivialization given by a torsor section commutes with restriction. -/
lemma trivialQuotIsoOfSection_pull_comp (S : ConeQuotientSetup X) {T : Over X}
    (x : S.Q.obj ⟨op T⟩) (W : Over T) {V : Over X} (u : V ⟶ W.left)
    (p : x.obj.torsor.sheaf.obj.obj (op W)) (c : W.left ⟶ S.H)
    (hc : S.jB W.left c = x.obj.toB W p) :
    let W' : Over T := Over.mk (u ≫ W.hom)
    let k : W' ⟶ W := Over.homMk u rfl
    let p' := x.obj.torsor.sheaf.obj.map k.op p
    ∀ hc' : S.jB V (u ≫ c) = x.obj.toB W' p',
    (S.trivialQuotObjPullIso u c).inv ≫
      (S.Q.map u.op.toLoc).toFunctor.map (S.trivialQuotIsoOfSection x W p c hc).hom ≫
      (S.Q.mapComp W.hom.op.toLoc u.op.toLoc).inv.toNatTrans.app x =
    (S.trivialQuotIsoOfSection x W' p' (u ≫ c) hc').hom := by
  intro W' k p' hc'
  let J := (Scheme.fppfTopology.over X).over V
  let V₁ := Over.mk (𝟙 V)
  let A := (Over.map u).obj V₁
  let G := (abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over W.left)).obj (S.A.over W.left)
  let G' := (abelianSheafToGrpSheaf J).obj (S.A.over V)
  let one := (S.trivialQuotObjTriv W.left c).iso.hom.hom.hom.app (op A) (1 : G.obj.obj (op A))
  let one' := (S.trivialQuotObjTriv V (u ≫ c)).iso.hom.hom.hom.app (op V₁) (1 : G'.obj.obj (op V₁))
  apply ObjectProperty.hom_ext
  apply QuotientIso.ext
  apply Iso.ext
  have hcov : J.CoversTop (fun _ : PUnit.{1} => V₁) := by
    intro Y
    refine J.superset_covering ?_ (J.top_mem Y)
    intro Z _ _
    exact ⟨PUnit.unit, ⟨Over.homMk Z.hom (Category.comp_id Z.hom)⟩⟩
  refine Sheaf.Torsor.hom_ext_of_coversTop hcov (fun _ => one') fun _ => ?_
  have hi : (S.trivialQuotObjPullIso u c).inv.hom.toIso.hom.hom.hom.app (op V₁) one' = one := by
    have h := S.trivialQuotObjPullIso_hom_apply u c V₁ 1
    exact (congrArg ((S.trivialQuotObjPullIso u c).inv.hom.toIso.hom.hom.hom.app (op V₁))
      h.symm).trans (congrArg (fun a => a.hom.toIso.hom.hom.hom.app (op V₁) one)
        (S.trivialQuotObjPullIso u c).hom_inv_id)
  let v : (Over.map W.hom).obj A ⟶ W := Over.homMk A.hom (by simp)
  have ht : (S.trivialQuotIsoOfSection x W p c hc).hom.hom.toIso.hom.hom.hom.app (op A) one =
      x.obj.torsor.sheaf.obj.map v.op p := by
    have he : (S.trivialQuotObjTriv W.left c).iso.inv.hom.hom.app (op A) one = (1 : G.obj.obj (op A)) :=
      congrArg (fun a => a.hom.hom.app (op A) (1 : G.obj.obj (op A)))
        (S.trivialQuotObjTriv W.left c).iso.hom_inv_id
    dsimp only [trivialQuotIsoOfSection]
    refine (Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app _ _ (op A) _).trans ?_
    refine (congrArg (fun a : G.obj.obj (op A) => a • _) he).trans ?_
    exact one_smul (G.obj.obj (op A)) _
  refine Eq.trans ?_ (S.trivialQuotIsoOfSection_apply_one x W' p' (u ≫ c) hc').symm
  have hcomp : ((S.Q.mapComp W.hom.op.toLoc u.op.toLoc).inv.toNatTrans.app x).hom.toIso.hom.hom =
      ((Scheme.fppfTopology.over X).overMapPullbackComp (Type 0) u W.hom).hom.app x.obj.torsor.sheaf :=
    abelianQuotientStack_mapComp_inv u W.hom x.obj
  change ((S.Q.mapComp W.hom.op.toLoc u.op.toLoc).inv.toNatTrans.app x).hom.toIso.hom.hom.hom.app (op V₁)
    ((S.trivialQuotIsoOfSection x W p c hc).hom.hom.toIso.hom.hom.hom.app (op A)
      ((S.trivialQuotObjPullIso u c).inv.hom.toIso.hom.hom.hom.app (op V₁) one')) = p'
  rw [hi, ht, hcomp]
  change x.obj.torsor.sheaf.obj.map ((Over.mapComp u W.hom).hom.app V₁).op
    (x.obj.torsor.sheaf.obj.map v.op p) = p'
  rw [← Functor.map_comp_apply, ← op_comp]
  have hk : (Over.mapComp u W.hom).hom.app V₁ ≫ v = k := by
    ext1
    change 𝟙 V ≫ (𝟙 V ≫ u) = u
    simp
  exact congrArg (fun m : W' ⟶ W => x.obj.torsor.sheaf.obj.map m.op p) hk

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
