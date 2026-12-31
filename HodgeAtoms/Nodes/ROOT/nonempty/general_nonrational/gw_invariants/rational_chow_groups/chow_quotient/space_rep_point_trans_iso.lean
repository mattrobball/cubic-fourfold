module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_modification_of_hom
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite nonempty representation of the fibre over the point map attached to an object `x`
of the fibre over `L` transports to a finite nonempty representation over the restriction of the
field-valued point along `s`, using the comparison isomorphism with `x`. -/
@[blueprint "space_rep_point_trans_iso"]
theorem spaceRep_pointTrans_iso
    {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    {L : Scheme.{u}}
    (s : L ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (x : X.toSchPseudofunctor.obj ⟨op L⟩)
    (hcompare : Nonempty (((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s))) ≅ x))
    (hrep : ∃ (R : SpaceRep p (pointTrans X.toSchPseudofunctor L x))
      (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧ Nonempty T) :
    ∃ (R : SpaceRep p ((HodgeAtoms.schemeStackMap s).vcomp r))
      (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧ Nonempty T := by
  classical
  obtain ⟨R, T, e, hfin, hne⟩ := hrep
  obtain ⟨φ⟩ := hcompare
  -- `φ` identifies `x` with the object of `X` over `L` obtained by restricting `r` along `s`.
  obtain ⟨m⟩ := exists_pointTrans_modification X.toSchPseudofunctor L φ.hom
  obtain ⟨R', ei, htb⟩ :=
    spaceRep_of_modification (G := X.toSchPseudofunctor)
      (fun Y : Scheme.{u} => X.isGroupoid Y) m R
  have hfin' : IsFinite (yoneda.preimage ((e ≪≫ ei.symm).hom ≫ R'.toBase)) := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [htb, Category.assoc, Iso.inv_hom_id_assoc]
    exact hfin
  have hbase :
      (show (schemeStack L).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
        pointTrans X.toSchPseudofunctor L
          ((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) ≅
      (show (schemeStack L).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap s).vcomp r) := by
    let β : X.toSchPseudofunctor.obj ⟨op L⟩ :=
      (r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s))
    let tβ : (schemeStack L).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      pointTrans X.toSchPseudofunctor L β
    let tR : (schemeStack L).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.schemeStackMap s).vcomp r
    let P := CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj L)
    have hScheme : (schemeStack L).toSchPseudofunctor =
        P :=
      schemeStack_toSchPseudofunctor L
    letI : Category (CategoryTheory.Pseudofunctor.StrongTrans P X.toSchPseudofunctor) :=
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
    let tβ' : CategoryTheory.Pseudofunctor.StrongTrans P X.toSchPseudofunctor := hScheme ▸ tβ
    let tR' : CategoryTheory.Pseudofunctor.StrongTrans P X.toSchPseudofunctor := hScheme ▸ tR
    let γ := (CategoryTheory.Pseudofunctor.yonedaEvaluation X.toSchPseudofunctor L).obj tR'
    let eYoneda : tR' ≅ CategoryTheory.Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor L γ :=
      CategoryTheory.Pseudofunctor.yonedaUnitIsoApp X.toSchPseudofunctor L tR'
    have hEval : γ ≅ β := by
      cases hScheme
      simp only [γ, CategoryTheory.Pseudofunctor.yonedaEvaluation_obj, tR', tR]
      rw [HodgeAtoms.schemeStackMap_def]
      change (r.app ⟨op L⟩).toFunctor.obj
        (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).app ⟨op L⟩).toFunctor.obj
          ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj L) (op L)).symm (𝟙 L))) ≅ β
      let q := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec ↧F)) (op L)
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
    have hPt : tβ' ≅ CategoryTheory.Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor L β := by
      let δ := (CategoryTheory.Pseudofunctor.yonedaEvaluation X.toSchPseudofunctor L).obj tβ'
      have hEvalPt : δ ≅ β := by
        cases hScheme
        have h_id : (pt (yoneda.obj L)
            ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op L)).symm (𝟙 L))).op.toLoc =
            𝟙 (LocallyDiscrete.mk (op L)) := rfl
        simpa [δ, tβ', tβ, pointTrans,
          CategoryTheory.Pseudofunctor.yonedaEvaluation_obj, h_id] using
          (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId
            (LocallyDiscrete.mk (op L)))).app β
      exact CategoryTheory.Pseudofunctor.yonedaUnitIsoApp X.toSchPseudofunctor L tβ' ≪≫
        (CategoryTheory.Pseudofunctor.yonedaPullback X.toSchPseudofunctor L).mapIso hEvalPt
    have hbase' : tβ' ≅ tR' := hPt ≪≫
      ((CategoryTheory.Pseudofunctor.yonedaPullback X.toSchPseudofunctor L).mapIso hEval).symm ≪≫
      eYoneda.symm
    cases hScheme
    exact hbase'
  let P : BaseHomProperty.{u} := fun {Z : SchemePresheaf.{u}} {B : Scheme.{u}}
      (g : Z ⟶ yoneda.obj B) =>
    ∃ (T' : Scheme.{u}) (e' : yoneda.obj T' ≅ Z),
      IsFinite (yoneda.preimage (e'.hom ≫ g)) ∧ Nonempty T'
  obtain ⟨R'', hP⟩ :=
    SpaceRep.iso_congr_point (P := P) hbase R' ⟨T, e ≪≫ ei.symm, hfin', hne⟩
  exact ⟨R'', hP⟩

end HodgeAtoms.Stack
