module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_chart_cover_dense
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Scheme charts are still cover dense after postcomposition along
an equivalence of stacks. -/
theorem markedChartDense {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData Y.toSchPseudofunctor => A.object)
    (p ⋙ F).IsCoverDense (etaleTopology X.toSchPseudofunctor) := by
  intro F p
  have : F.IsEquivalence := markedEtaleEquivalence (X := X) (Y := Y) e hg
  let J := etaleTopology X.toSchPseudofunctor
  constructor
  intro A
  let B := F.objPreimage A
  let i : F.obj B ≅ A := F.objObjPreimageIso A
  apply (J.pullback_mem_iff_of_isIso (i := i.hom)).mp
  have hc := (etalePostcomp_mem_topology_iff hX hY e.hom hg B (Sieve.coverByImage p B)).mp
    ((schemeChart_coverDense Y.toSchPseudofunctor).is_cover B)
  refine J.superset_covering ?_ hc
  rintro U f ⟨V,a,b,⟨⟨T,l,m,hl⟩⟩,rfl⟩
  refine ⟨⟨T,b ≫ F.map l,F.map m ≫ i.hom,?_⟩⟩
  rw [Category.assoc, ← Category.assoc (F.map l), ← F.map_comp, hl, Category.assoc]

end HodgeAtoms.Stack
