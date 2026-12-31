module
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
public import HodgeAtoms.Nodes.def.stack_layer.geometric_point
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.lift_geometric_point_of_nonempty_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A geometric point lifts to a chart carrying a two-term presentation. -/
theorem bigJFixed_fiber_chart {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (M : DerivedCategory (DifferentialStackModules X)) (hM : PerfectAmplitudeComplex X hX M)
    (x : GeometricPoint X) :
    ∃ (V : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) X)
      (d : Spec (CommRingCat.of x.K) ⟶ V),
      HasLocalPresentation hX M v ∧
      Nonempty (@Iso ((schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ ((schemeStackMap d).vcomp v) x.point) := by
  obtain ⟨ι,W,w,het,cov,pres⟩ := hM
  let S := Spec (CommRingCat.of x.K)
  obtain ⟨i,R,y,_⟩ := cov S x.point (Classical.arbitrary S)
  obtain ⟨Q,p,hp⟩ := (het i).2.2 S x.point
  have : Etale (yoneda.preimage (p.a ≫ Q.toBase)) := hp
  obtain ⟨t,⟨e⟩⟩ := lift_geometricPoint_of_nonempty_fiber (w i) (K := x.K)
    x.point R y Q p inferInstance
  rcases t with ⟨⟨d⟩⟩
  refine ⟨W i,w i,d,pres i,⟨strongTrans_iso_of_schemeStack_id _ _ ?_⟩⟩
  refine eqToIso ?_ ≪≫ e
  rw [schemeStackMap_def]
  change ((w i).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S ≫ d⟩⟩ = _
  rw [Category.id_comp]

end HodgeAtoms.Stack
