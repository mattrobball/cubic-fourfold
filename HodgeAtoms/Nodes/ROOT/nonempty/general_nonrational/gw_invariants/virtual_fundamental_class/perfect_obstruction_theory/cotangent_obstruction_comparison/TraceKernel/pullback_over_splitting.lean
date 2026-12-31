module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.direct_restrict_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.over_splitting_transport

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
set_option backward.isDefEq.respectTransparency false

/-- On an unchanged site, a section over `V` of a map of modules gives a
section over `V` of any map extending its pullback along a map of structure
sheaves, with the expected values on pulled back sections. -/
theorem traceKernel_pullback_over_splitting
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {B R : Sheaf J CommRingCat.{w}} (g : B ⟶ R) :
    let F := ringedToposMorphismOfRingMap g
    let W := modulePullback B R F
    let adj := modulePullbackDirectImageAdjunction B R F
    ∀ {X N : SheafOfModules.{w} (ringCatSheaf B)} (p : X ⟶ N)
      {U Y : SheafOfModules.{w} (ringCatSheaf R)} (b : W.obj X ⟶ U) (q : U ⟶ Y)
      (e : W.obj N ≅ Y) (_ : b ≫ q = W.map p ≫ e.hom) (V : C)
      (l : N.over V ⟶ X.over V) (_ : l ≫ p.over V = 𝟙 _),
      ∃ t : Y.over V ⟶ U.over V, t ≫ q.over V = 𝟙 _ ∧
        ∀ (T : (Over V)ᵒᵖ) (x : N.val.obj ((Over.forget V).op.obj T)),
          (t.val.app T).hom
            ((((adj.homEquiv _ _) e.hom).val.app ((Over.forget V).op.obj T)).hom x) =
          (((adj.homEquiv _ _) b).val.app ((Over.forget V).op.obj T)).hom
            ((l.val.app T).hom x) := by
  intro F W adj X N p U Y b q e hb V l hl
  obtain ⟨i, hi⟩ := traceKernel_direct_restrict_natural g
  obtain ⟨t, ht, hv⟩ := overSplitting_of_rightAdjointIso _ adj i p b q e hb V l hl
  exact ⟨t, ht, fun T x => (congrArg (t.val.app T).hom (hi Y _ _)).symm.trans
    ((hv T x).trans (hi U _ _))⟩

end HodgeAtoms.Stack
