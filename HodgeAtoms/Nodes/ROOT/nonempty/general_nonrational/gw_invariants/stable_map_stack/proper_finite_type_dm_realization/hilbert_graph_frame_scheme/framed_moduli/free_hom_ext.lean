module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_transport

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.HilbertGraph

/-- A morphism out of a free module sheaf is determined by the images of the basis sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.free_hom_ext"]
theorem freeHom_ext_basis {X : Scheme.{0}} {I : Type} [Finite I] {M : X.Modules}
    (f g : SheafOfModules.free (R := X.ringCatSheaf) I ⟶ M)
    (h : ∀ i, (Scheme.Modules.Hom.app (X := X) f ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := X.sheaf) I (op ⊤) i) =
      (Scheme.Modules.Hom.app (X := X) g ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := X.sheaf) I (op ⊤) i)) : f = g := by
  apply M.freeHomEquiv.injective
  funext i
  refine congrArg M.unitHomEquiv (unitHom_ext_top _ _ ?_)
  have hi : (Scheme.Modules.Hom.app (X := X) (SheafOfModules.ιFree (R := X.ringCatSheaf) i) ⊤)
      (1 : Γ(X, ⊤)) = TauCeti.SheafOfModules.freeBasis (R := X.sheaf) I (op ⊤) i :=
    (TauCeti.SheafOfModules.freeBasis_apply (R := X.sheaf) I (op ⊤) i).symm
  exact (congrArg (Scheme.Modules.Hom.app (X := X) f ⊤) hi).trans
    ((h i).trans (congrArg (Scheme.Modules.Hom.app (X := X) g ⊤) hi).symm)

end HodgeAtoms.HilbertGraph
