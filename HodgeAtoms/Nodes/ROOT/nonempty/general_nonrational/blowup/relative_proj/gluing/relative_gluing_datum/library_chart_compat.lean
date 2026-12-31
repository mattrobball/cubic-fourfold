module
import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.blowup.relative_proj.gluing.relative_gluing_datum.library_bridge
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Y : Scheme.{u}} (A : QuasiCoherentGradedAlgebra Y)

/-- The charts of the library's relative `Proj` agree along every inclusion of affine opens
`W ⊆ W'` (the library's gluing index only has basic-open inclusions): the morphism
`Proj (Γ(W, A)) ⟶ Proj (Γ(W', A))` induced by restriction of sections, followed by the chart of
`A.obj.relativeProj` over `W'`, is the chart over `W`. The charts are written as the
coprojections of the library's gluing diagram (they are `A.obj.relativeProjCover.f`). -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.relative_gluing_datum.library_chart_compat"]
theorem relativeProjChart_transition {W W' : Y.affineOpens} (h : W ⟶ W') :
    (relativeGluingData A).functor.map h ≫
        colimit.ι A.obj.relativeProjGluingData.functor ⟨W'.1, W'.2⟩ =
      colimit.ι A.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩ := by
  obtain ⟨e, -, he⟩ := (relativeGluingData_library_bridge A).2
  have e1 : colimit.ι (relativeGluingData A).functor W ≫ e.hom =
      colimit.ι A.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩ := he ⟨W.1, W.2⟩
  have e2 : colimit.ι A.obj.relativeProjGluingData.functor ⟨W'.1, W'.2⟩ =
      colimit.ι (relativeGluingData A).functor W' ≫ e.hom := (he ⟨W'.1, W'.2⟩).symm
  rw [e2]
  exact (colimit.w_assoc (relativeGluingData A).functor h e.hom).trans e1

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
