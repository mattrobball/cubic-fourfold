module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.adjunction_twist_evaluation
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For finite locally free sheaves `F` and `L` on a scheme `T`, the canonical cancellation
morphism `(F ⊗ L).obj ⊗ L.dual.obj ⟶ F.obj` built from the monoidal comparison, associator,
internal-Hom evaluation `L ⊗ L^∨ ⟶ 𝒪_T`, and right unitor. -/
@[blueprint "finite_locally_free_twist_cancel"]
def finiteLocallyFree_twistCancel {T : Scheme.{u}} (F L : FiniteLocallyFreeSheaf T) :
    (F ⊗ L).obj ⊗ L.dual.obj ⟶ F.obj :=
  let μFL : F.obj ⊗ L.obj ≅ (F ⊗ L).obj :=
    Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι F L
  (μFL.inv ▷ L.dual.obj) ≫
    HodgeAtoms.adjunctionTwistEvaluation
      (Adjunction.id : (𝟭 T.Modules) ⊣ (𝟭 T.Modules)) F.obj L.obj

end HodgeAtoms.Stack
