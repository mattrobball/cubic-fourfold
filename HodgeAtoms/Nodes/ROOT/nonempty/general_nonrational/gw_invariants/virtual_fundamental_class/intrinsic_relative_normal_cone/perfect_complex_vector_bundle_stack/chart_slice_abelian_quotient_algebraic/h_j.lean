module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p_facts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.theta_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.nu
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.induced_topology_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.induced_topology_id
public import Mathlib.CategoryTheory.Sites.InducedTopology

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe v u w

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)

/-- The functor `θ : Over W ⥤ Over U'` induces on `Over W` the fppf topology, when the
site topology is transported to the chart point `U'`. -/
@[blueprint "csa_hJ"]
theorem skel_hJ
    (site : StackBigFlatSite S F)
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθbase : ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F) = Over.map cW)
    (hθfiber : ∀ (t : Over W),
      ∃ (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)) :
    θ.inducedTopology
        (((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) =
      Scheme.fppfTopology.over W := by
  have hν := skel_nu cW yW θ hθbase hθfiber hθmu
  have hpe := skelP_facts F site (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))
  have hp := hpe.1
  have hp2 := hpe.2
  have hθeq := skel_theta F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)) θ hp hν
  let : (skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).IsEquivalence := hp
  let : θ.IsEquivalence := hθeq
  have hA : θ.inducedTopology
        (((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) =
      θ.inducedTopology ((skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).inducedTopology
        (Scheme.fppfTopology.over _)) :=
    congrArg (fun J => θ.inducedTopology J) hp2.symm
  have hB : θ.inducedTopology ((skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).inducedTopology
        (Scheme.fppfTopology.over _)) =
      (θ ⋙ skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).inducedTopology
        (Scheme.fppfTopology.over _) :=
    (inducedTopology_comp_of_isEquivalence (Scheme.fppfTopology.over _)).symm
  have hC : (θ ⋙ skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).inducedTopology
        (Scheme.fppfTopology.over _) =
      (𝟭 (Over W)).inducedTopology (Scheme.fppfTopology.over _) :=
    Functor.inducedTopology_eq_of_iso hν
  have hD : (𝟭 (Over W)).inducedTopology (Scheme.fppfTopology.over _) =
      Scheme.fppfTopology.over _ :=
    inducedTopology_id (Scheme.fppfTopology.over _)
  exact hA.trans (hB.trans (hC.trans hD))

end HodgeAtoms.Stack
