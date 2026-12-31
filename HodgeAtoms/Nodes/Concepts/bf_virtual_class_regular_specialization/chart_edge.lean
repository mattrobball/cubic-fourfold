module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a chart with the target gives a marked arrow.
Following it from a test scheme recovers the prescribed map to the target. -/
theorem regularSpecialization_chartEdge {S : Scheme.{0}} {B Y : StackOver S}
    {X : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X B.X) (t : StackOver.Hom B Y)
    (W : RelativeConeEmbeddingChart p) (T₀ : Over S) (t₀ : StackOver.Hom (schemeOverStack T₀) Y)
    (r : W.P ⟶ T₀.left)
    (comparison : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t₀.left) (W.toTarget.vcomp t.left))
    (V : StackOver S) (π : StackInGroupoids.Hom V.X X) (g : StackOver.Hom V Y)
    (hg : g.left = π.vcomp (p.vcomp t.left)) {L : Scheme.{0}}
    (v : StackInGroupoids.Hom (schemeStack L) V.X)
    (a : (map π).obj (schemePointObject v) ⟶ W.point) :
    let edge : (map p).obj W.point ⟶ schemePointObject W.toTarget :=
      (ι B.X.toSchPseudofunctor W.U).map ((W.overTarget.inv.as.app ⟨op W.U⟩).toNatTrans.app ⟨⟨𝟙 W.U⟩⟩) ≫
        (map W.toTarget).map (schemeStackHomT W.U (𝟙 W.U ≫ W.i))
    ∃ R : (map t.left).obj (schemePointObject W.toTarget) ⟶ schemePointObject t₀.left,
      R.base = r ∧ ∃ (k : L ⟶ S) (tV : StackOver.Hom (schemeOverStack (Over.mk k)) V),
        tV.left = v ∧ Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap (a.base ≫ W.i ≫ r)).vcomp t₀.left) (v.vcomp g.left)) ∧
        ((map (p.vcomp t.left)).map a ≫ (map t.left).map edge ≫ R).base = a.base ≫ W.i ≫ r := by
  intro edge
  obtain ⟨R, hR⟩ := exists_schemePointObject_arrow W.toTarget t.left r t₀.left ⟨comparison.symm⟩
  obtain ⟨α, hα⟩ : ∃ α : yoneda.obj L ⟶ yoneda.obj S, v.vcomp V.toBase = Pseudofunctor.ofPresheafMap α :=
    Pseudofunctor.exists_eq_ofPresheafMap (v.vcomp V.toBase)
  have he : edge.base = W.i := by
    change 𝟙 W.U ≫ (schemeStackHomT W.U (𝟙 W.U ≫ W.i)).base = _
    rw [schemeStackHomT_base, Category.id_comp, Category.id_comp]
  let c := (map (p.vcomp t.left)).map a ≫ (map t.left).map edge ≫ R
  have hc : c.base = a.base ≫ W.i ≫ r :=
    congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) he hR)
  refine ⟨R, hR, yoneda.preimage α, Over.homMk v (hα.trans ?_), rfl, ?_, hc⟩
  · exact congrArg Pseudofunctor.ofPresheafMap (yoneda.map_preimage α).symm
  · rw [hg]
    exact nonempty_iso_of_schemePointObject_arrow (v.vcomp (π.vcomp (p.vcomp t.left))) t₀.left c _ hc

end HodgeAtoms.Stack
