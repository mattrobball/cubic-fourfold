module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
open TauCeti.SheafOfModules (ringCatSheaf)

open CategoryTheory.Pseudofunctor (CoGrothendieck)

/-- The big-site arrow used by evaluation is the fibre comparison
followed by the canonical chart arrow. -/
theorem bigJFixed_eval_arrow {Y : StackInGroupoids.{0}} {T : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack T) Y)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj T,t,ht⟩
    let hx := CategoryTheory.Functor.Elements.isInitialYonedaObj T
    ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (f : V ⟶ U) (y : V.V.obj.Elements),
    etaleSiteHomToCoGroth f y ≫ etaleElemHomToCoGroth U (hx.to ((NatTrans.mapElements f.φ.hom).obj y)) =
      (CoGrothendieck.ι Y.toSchPseudofunctor y.1.unop).map (f.α y.1 y.2).hom ≫
        (CoGrothendieck.map t).map (nodeChartArrow (f.φ.hom.app y.1 y.2)) := by
  intro U hx V f y
  let j := (NatTrans.mapElements f.φ.hom).obj y
  let b := hx.to j
  have hb : b.hom.unop = f.φ.hom.app y.1 y.2 := by
    have he := b.map_val
    change b.hom.unop ≫ 𝟙 T = _ at he
    rw [Category.comp_id] at he
    exact he
  have : CategoryTheory.IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨y.1⟩) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  apply congrArg ((CoGrothendieck.ι Y.toSchPseudofunctor y.1.unop).map (f.α y.1 y.2).hom ≫ ·)
  unfold etaleElemHomToCoGroth
  apply congrArg (CoGrothendieck.map t).map
  refine CoGrothendieck.Hom.ext _ _ ?_ (Subsingleton.elim _ _)
  rw [nodeChartArrow_base]
  exact hb
end HodgeAtoms.Stack
