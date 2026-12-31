module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The canonical isomorphism from the pullback of the dual of the trivial finite
locally free sheaf along `g` to the dual of the trivial finite locally free sheaf on
the source. -/
@[blueprint "trivialDualPullbackIso"]
def trivialDualPullbackIso {T' T : Scheme.{u}} (g : T' ⟶ T) :
    (Scheme.Modules.pullback g).obj
        (dualQuasicoherent
          ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).obj ≅
      (dualQuasicoherent
        ((InvertibleSheaf.toFiniteLocallyFree T').obj (InvertibleSheaf.trivial T'))).obj := by
  let E : FiniteLocallyFreeSheaf T :=
    (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)
  let E' : FiniteLocallyFreeSheaf T' :=
    (InvertibleSheaf.toFiniteLocallyFree T').obj (InvertibleSheaf.trivial T')
  let e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E' :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E) ≪≫
        InvertibleSheaf.pullbackTrivialObjIso g)
  exact dualPullbackIsoOfIso g E E' e

/-- The underlying module map of `trivialDualPullbackIso g` is the dual pullback
isomorphism of the trivial finite locally free sheaf along `g`, followed by the inverse
dual of the trivial pullback transition isomorphism. -/
theorem trivialDualPullbackIso_hom_eq {T' T : Scheme.{u}} (g : T' ⟶ T) :
    (trivialDualPullbackIso g).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g
          ((InvertibleSheaf.toFiniteLocallyFree T).obj
            (InvertibleSheaf.trivial T)).dual).symm ≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso g
            ((InvertibleSheaf.toFiniteLocallyFree T).obj
              (InvertibleSheaf.trivial T)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (finiteLocallyFree_trivialPullbackIso g).op).symm).hom).hom := by
  simp only [trivialDualPullbackIso, dualPullbackIsoOfIso,
    finiteLocallyFree_trivialPullbackIso]
  rfl

end HodgeAtoms.Stack
