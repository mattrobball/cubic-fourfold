module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_difference
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.inv.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (ι map)
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_pointSquare {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} (C W : RelativeConeEmbeddingChart p)
    (q : NormalSheafChartChange p coneSchemeMapComp C W) :
    let pt : C.point ⟶ W.point :=
      (ι X.toSchPseudofunctor C.U).map ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) ≫
        (map W.toSource).map (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap))
    let edge := fun D : RelativeConeEmbeddingChart p =>
      (show (map p).obj D.point ⟶ schemePointObject D.toTarget from
        (ι S.toSchPseudofunctor D.U).map ((D.overTarget.inv.as.app ⟨op D.U⟩).toNatTrans.app ⟨⟨𝟙 D.U⟩⟩) ≫
          (map D.toTarget).map (schemeStackHomT D.U (𝟙 D.U ≫ D.i)))
    pt.base = q.ambient.chartMap ∧ (edge C).base = C.i ∧ (edge W).base = W.i ∧
    ∃ A : schemePointObject C.toTarget ⟶ schemePointObject W.toTarget,
      A.base = q.ambient.ambientMap ∧ edge C ≫ A = (map p).map pt ≫ edge W := by
  intro pt edge
  let a := q.ambient.ambientMap
  let b := q.ambient.chartMap
  let s := schemeStackHomT C.U (𝟙 C.U ≫ C.i)
  let t := schemeStackHomT C.U (𝟙 C.U ≫ b)
  let j := schemeStackHomT W.U (𝟙 W.U ≫ W.i)
  let k := schemeStackHomT C.P (𝟙 C.P ≫ a)
  let m {V W : Scheme.{0}} (f : V ⟶ W) :
      (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor := schemeStackMap f
  let D := (coneSchemeMapComp C.i a).symm ≪≫ eqToIso (congrArg m q.ambient.commutingSquare) ≪≫
    coneSchemeMapComp b W.i
  let J := (ι (schemeStack W.P).toSchPseudofunctor C.U).map
    ((D.inv.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩)
  let H := (ι S.toSchPseudofunctor C.P).map
    ((q.ambient.overTarget.inv.as.app ⟨op C.P⟩).toNatTrans.app ⟨⟨𝟙 C.P⟩⟩)
  refine ⟨?_,?_,?_,H ≫ (map W.toTarget).map k,?_,?_⟩
  · change 𝟙 C.U ≫ (schemeStackHomT _ _).base = _
    rw [schemeStackHomT_base,Category.id_comp,Category.id_comp]
  · change 𝟙 C.U ≫ s.base = _
    simp [s,schemeStackHomT_base]
  · change 𝟙 W.U ≫ j.base = _
    simp [j,schemeStackHomT_base]
  · change 𝟙 C.P ≫ k.base = _
    simp [k,schemeStackHomT_base,a]
  have hJ : J ≫ (map (m a)).map s ≫ k = (map (m W.i)).map t ≫ j := by
    apply schemeStack_arrow_ext
    change 𝟙 C.U ≫ s.base ≫ k.base = t.base ≫ j.base
    simp only [s,k,t,j,schemeStackHomT_base,Category.id_comp,a,b,q.ambient.commutingSquare]
  let H' := (ι S.toSchPseudofunctor C.U).map
    ((q.ambient.overTarget.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U ≫ C.i⟩⟩)
  let T := (ι S.toSchPseudofunctor C.U).map
    ((W.overTarget.inv.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U ≫ b⟩⟩)
  let B := (ι X.toSchPseudofunctor C.U).map
    ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩)
  have e : (ι S.toSchPseudofunctor C.U).map
      ((C.overTarget.inv.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) =
      (map p).map B ≫ T ≫ (map W.toTarget).map J ≫ H' := by
    rw [q.coherent]
    unfold B J T H'
    rw [coGrothendieck_map_ι_map,coGrothendieck_map_ι_map,← Functor.map_comp,
      ← Functor.map_comp,← Functor.map_comp]
    apply congrArg (ι S.toSchPseudofunctor C.U).map
    let P := (p.app ⟨op C.U⟩).toFunctor.map
      ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩)
    let Q := (W.overTarget.inv.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U ≫ b⟩⟩
    let R := (W.toTarget.app ⟨op C.U⟩).toFunctor.map
      ((D.inv.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩)
    let Z := (q.ambient.overTarget.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U ≫ C.i⟩⟩
    change (((((P ≫ 𝟙 _) ≫ Q) ≫ 𝟙 _) ≫ R) ≫ 𝟙 _) ≫ Z = P ≫ Q ≫ R ≫ Z
    simp
  have h : H' ≫ (map C.toTarget).map s ≫ H = (map W.toTarget).map ((map (m a)).map s) := by
    let z := coGrothendieckMapIso q.ambient.overTarget
    have l := z.hom.naturality s
    have n := (congrArg (· ≫ z.hom.app _) (map_vcomp_map
      (schemeStackMap a) W.toTarget s)).symm.trans l
    have law := congrArg (fun f => f ≫ z.inv.app _) n
    rw [Category.assoc, Iso.hom_inv_id_app,Category.comp_id, Category.assoc] at law
    unfold z at law
    rw [coGrothendieckMapIso_hom_app,coGrothendieckMapIso_inv_app] at law
    exact law.symm
  let V := (ι S.toSchPseudofunctor W.U).map
    ((W.overTarget.inv.as.app ⟨op W.U⟩).toNatTrans.app ⟨⟨𝟙 W.U⟩⟩)
  have vv : (map p).map ((map W.toSource).map t) ≫ V =
      T ≫ (map W.toTarget).map ((map (m W.i)).map t) := by
    obtain ⟨N,hN⟩ := exists_iso_map_comp W.toSource p (schemeStackMap W.i) W.toTarget W.overTarget.symm
    have h := N.hom.naturality t
    rw [hN,hN] at h
    exact h
  change (_ ≫ (map C.toTarget).map s) ≫ H ≫ (map W.toTarget).map k =
    (map p).map (B ≫ (map W.toSource).map t) ≫ V ≫ (map W.toTarget).map j
  rw [e,Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc _ V,vv,Category.assoc,← Category.assoc _ H,← Category.assoc H' (_ ≫ H),
    h,← Functor.map_comp (map W.toTarget) _ k,← Functor.map_comp (map W.toTarget) J, hJ,Functor.map_comp]
end HodgeAtoms.Stack
