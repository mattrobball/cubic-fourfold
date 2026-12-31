module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The point map attached to the restricted object `r_L(s)` is isomorphic as a leg `h_L ⟶ X` to
the composite of `h_s` with `r`. -/
@[blueprint "pointTrans_schemeStackMap_modification"]
theorem pointTrans_schemeStackMap_modification
    {X : SchPseudofunctor.{u}} (B L : Scheme.{u}) (s : L ⟶ B)
    (r : (schemeStack B).toSchPseudofunctor.StrongTrans X) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (pointTrans X L ((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s))))
      (show (schemeStack L).toSchPseudofunctor ⟶ X from
        (HodgeAtoms.schemeStackMap s).vcomp r)) := by
  classical
  let β : X.obj ⟨op L⟩ :=
    (r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s))
  let tβ : (schemeStack L).toSchPseudofunctor ⟶ X :=
    pointTrans X L β
  let tR : (schemeStack L).toSchPseudofunctor ⟶ X :=
    (HodgeAtoms.schemeStackMap s).vcomp r
  let P := CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj L)
  have hScheme : (schemeStack L).toSchPseudofunctor =
      P :=
    schemeStack_toSchPseudofunctor L
  letI : Category (CategoryTheory.Pseudofunctor.StrongTrans P X) :=
    CategoryTheory.Pseudofunctor.StrongTrans.homCategory
  let tβ' : CategoryTheory.Pseudofunctor.StrongTrans P X := hScheme ▸ tβ
  let tR' : CategoryTheory.Pseudofunctor.StrongTrans P X := hScheme ▸ tR
  let γ := (CategoryTheory.Pseudofunctor.yonedaEvaluation X L).obj tR'
  let eYoneda : tR' ≅ CategoryTheory.Pseudofunctor.yonedaPullbackObj X L γ :=
    CategoryTheory.Pseudofunctor.yonedaUnitIsoApp X L tR'
  have hEval : γ ≅ β := by
    cases hScheme
    simp only [γ, CategoryTheory.Pseudofunctor.yonedaEvaluation_obj, tR', tR]
    rw [HodgeAtoms.schemeStackMap_def]
    change (r.app ⟨op L⟩).toFunctor.obj
      (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).app ⟨op L⟩).toFunctor.obj
        ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
          (P := yoneda.obj L) (op L)).symm (𝟙 L))) ≅ β
    let q := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj B) (op L)
    have hInput :
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).app ⟨op L⟩).toFunctor.obj
            ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
              (P := yoneda.obj L) (op L)).symm (𝟙 L)) = q.symm s := by
      apply q.injective
      rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
      simp [Category.id_comp]
    rw [hInput]
    exact Iso.refl _
  set_option backward.isDefEq.respectTransparency false in
  have hPt : tβ' ≅ CategoryTheory.Pseudofunctor.yonedaPullbackObj X L β := by
    let δ := (CategoryTheory.Pseudofunctor.yonedaEvaluation X L).obj tβ'
    have hEvalPt : δ ≅ β := by
      cases hScheme
      have h_id : (pt (yoneda.obj L)
          ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op L)).symm (𝟙 L))).op.toLoc =
          𝟙 (LocallyDiscrete.mk (op L)) := rfl
      simpa [δ, tβ', tβ, pointTrans,
        CategoryTheory.Pseudofunctor.yonedaEvaluation_obj, h_id] using
        (Cat.Hom.toNatIso (X.mapId
          (LocallyDiscrete.mk (op L)))).app β
    exact CategoryTheory.Pseudofunctor.yonedaUnitIsoApp X L tβ' ≪≫
      (CategoryTheory.Pseudofunctor.yonedaPullback X L).mapIso hEvalPt
  have hbase : tβ' ≅ tR' := hPt ≪≫
    ((CategoryTheory.Pseudofunctor.yonedaPullback X L).mapIso hEval).symm ≪≫
    eYoneda.symm
  cases hScheme
  exact ⟨hbase.hom.as⟩

end HodgeAtoms.Stack
