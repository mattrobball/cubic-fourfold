module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api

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

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

attribute [local instance] Q_locallySmall

/-- Helper: given a section `p ∈ x.obj.torsor(W)` of `x ∈ S.Q(T₀)` and `c : W.left ⟶ S.H`
with `S.jB W.left c = x.obj.toB W p`, construct the canonical isomorphism
`trivialQuotObj W.left c ≅ pullback(W.hom) x` in `S.Q(W.left)` sending `1 ↦ p`. -/
def trivialQuotIsoOfSection {T₀ : Over X} (x : S.Q.obj ⟨op T₀⟩) (W : Over T₀)
    (p : x.obj.torsor.sheaf.obj.obj (op W)) (c : W.left ⟶ S.H)
    (hc : S.jB W.left c = x.obj.toB W p) :
    S.trivialQuotObj W.left c ≅ (S.Q.map W.hom.op.toLoc).toFunctor.obj x := by
  let J := Scheme.fppfTopology.over X
  let G := (abelianSheafToGrpSheaf (J.over W.left)).obj (S.A.over W.left)
  let P := ((QuotientObject.pullbackFunctor J S.A S.B S.δ W.hom).obj x.obj).torsor
  let vHom (V : Over W.left) : (Over.map W.hom).obj V ⟶ W := Over.homMk V.hom (by simp)
  let sec : P.sheaf.obj.sections := ⟨fun V => x.obj.torsor.sheaf.obj.map (vHom V.unop).op p,
    fun {V₁ V₂} u => by
      change x.obj.torsor.sheaf.obj.map ((Over.map W.hom).map u.unop).op
        (x.obj.torsor.sheaf.obj.map (vHom V₁.unop).op p) =
          x.obj.torsor.sheaf.obj.map (vHom V₂.unop).op p
      have hv : (Over.map W.hom).map u.unop ≫ vHom V₁.unop = vHom V₂.unop := by
        ext1; exact Over.w u.unop
      rw [← Functor.map_comp_apply, ← op_comp, hv]⟩
  let fwdTriv : Sheaf.Torsor.trivial G ⟶ P := (Sheaf.Torsor.trivialHomEquiv P).symm sec
  let fwd : (S.trivialQuotObj W.left c).obj.torsor ⟶ P :=
    (S.trivialQuotObjTriv W.left c).iso.inv ≫ fwdTriv
  let y₀ : QuotientObject (J.over W.left) (S.A.over W.left) (S.B.over W.left)
      ((J.overPullback AddCommGrpCat W.left).map S.δ) := (S.trivialQuotObj W.left c).obj
  let z₀ : QuotientObject (J.over W.left) (S.A.over W.left) (S.B.over W.left)
      ((J.overPullback AddCommGrpCat W.left).map S.δ) :=
    (QuotientObject.pullbackFunctor J S.A S.B S.δ W.hom).obj x.obj
  let qIso : y₀ ≅ z₀ :=
    (Groupoid.isoEquivHom _ _).symm
      { toIso := asIso fwd
        compatible := fun V q => by
          let g : G.obj.obj (op V) := (S.trivialQuotObjTriv W.left c).iso.inv.hom.hom.app (op V) q
          obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over W.left) (op V)).surjective g
          have hq : q = (S.trivialQuotObjTriv W.left c).iso.hom.hom.hom.app (op V)
              (abelianSheafToGrpSheafObjEquiv (S.A.over W.left) (op V) m) := by
            rw [hm]
            exact (congrArg (fun k => k.hom.hom.app (op V) q)
              (S.trivialQuotObjTriv W.left c).iso.inv_hom_id).symm
          have hfwd : fwd.hom.hom.app (op V) q =
              Torsor.pullbackGroupEquiv J S.A W.hom (op V) g •
                x.obj.torsor.sheaf.obj.map (vHom V).op p :=
            Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app P sec (op V) g
          let jc : (S.B.over W.left).obj.obj (op V) := S.jB V.left (V.hom ≫ c)
          have hL : x.obj.toB ((Over.map W.hom).obj V) (fwd.hom.hom.app (op V) q) =
              ((J.overPullback AddCommGrpCat W.left).map S.δ).hom.app (op V) m.toAdd + jc := by
            let q' := x.obj.torsor.sheaf.obj.map (vHom V).op p
            have hgrp : Torsor.pullbackGroupEquiv J S.A W.hom (op V) g =
                abelianSheafToGrpSheafObjEquiv (S.A.over T₀) (op ((Over.map W.hom).obj V)) m :=
              (congrArg (Torsor.pullbackGroupEquiv J S.A W.hom (op V)) hm.symm).trans
                (Torsor.pullbackGroupEquiv_apply J S.A W.hom (op V) m)
            have hjc : x.obj.toB ((Over.map W.hom).obj V) q' = jc :=
              (x.obj.toB_natural (vHom V) p).symm.trans
                ((congrArg ((S.B.over T₀).obj.map (vHom V).op) hc.symm).trans
                  (S.jB_comp V.hom c).symm)
            exact ((congrArg (x.obj.toB ((Over.map W.hom).obj V)) hfwd).trans
              (congrArg (fun k => x.obj.toB ((Over.map W.hom).obj V) (k • q')) hgrp)).trans
                ((x.obj.equivariant ((Over.map W.hom).obj V) m.toAdd q').trans
                  (congrArg (fun z => ((J.overPullback AddCommGrpCat W.left).map S.δ).hom.app
                    (op V) m.toAdd + z) hjc))
          have hR : (S.trivialQuotObj W.left c).obj.toB V q =
              ((J.overPullback AddCommGrpCat W.left).map S.δ).hom.app (op V) m.toAdd + jc := by
            rw [hq]
            refine ((S.trivialQuotObjTriv W.left c).toB_eq V m.toAdd).trans ?_
            congr 1
            exact (S.jB_comp V.hom c).symm
          exact hL.trans hR.symm }
  exact {
    hom := ObjectProperty.homMk qIso.hom
    inv := ObjectProperty.homMk qIso.inv
    hom_inv_id := congrArg ObjectProperty.homMk qIso.hom_inv_id
    inv_hom_id := congrArg ObjectProperty.homMk qIso.inv_hom_id }

lemma trivialQuotIsoOfSection_apply_one {T₀ : Over X} (x : S.Q.obj ⟨op T₀⟩) (W : Over T₀)
    (p : x.obj.torsor.sheaf.obj.obj (op W)) (c : W.left ⟶ S.H)
    (hc : S.jB W.left c = x.obj.toB W p) :
    (S.trivialQuotIsoOfSection x W p c hc).hom.hom.toIso.hom.hom.hom.app (op (Over.mk (𝟙 W.left)))
        ((S.trivialQuotObjTriv W.left c).iso.hom.hom.hom.app (op (Over.mk (𝟙 W.left)))
          (1 : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over W.left)).obj
            (S.A.over W.left)).obj.obj (op (Over.mk (𝟙 W.left))))) = p := by
  let G := (abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over W.left)).obj (S.A.over W.left)
  let U := op (Over.mk (𝟙 W.left))
  have hcancel : (S.trivialQuotObjTriv W.left c).iso.inv.hom.hom.app U
      ((S.trivialQuotObjTriv W.left c).iso.hom.hom.hom.app U (1 : G.obj.obj U)) =
        (1 : G.obj.obj U) :=
    congrArg (fun k => k.hom.hom.app U (1 : G.obj.obj U))
      (S.trivialQuotObjTriv W.left c).iso.hom_inv_id
  dsimp only [trivialQuotIsoOfSection]
  refine (Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app _ _ U _).trans ?_
  refine (congrArg (fun a : G.obj.obj U => a • _) hcancel).trans ?_
  refine (one_smul (G.obj.obj U) _).trans ?_
  change x.obj.torsor.sheaf.obj.map (Over.homMk (𝟙 W.left) (by simp) :
      (Over.map W.hom).obj (Over.mk (𝟙 W.left)) ⟶ W).op p = p
  have hf : (Over.homMk (𝟙 W.left) (by simp) :
      (Over.map W.hom).obj (Over.mk (𝟙 W.left)) ⟶ W) = 𝟙 W := by
    ext1; rfl
  exact (congrArg (fun k : W ⟶ W => x.obj.torsor.sheaf.obj.map k.op p) hf).trans
    (congrArg (fun k => k p) (x.obj.torsor.sheaf.obj.map_id (op W)))

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

end
