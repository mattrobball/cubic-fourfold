module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms.TorusReparametrizations

universe u

variable {S : Scheme.{u}} {T T' : Grp (Over S)}

/-- The source group scheme of a reparametrization. -/
def source (i : TorusReparametrizations T) : Grp (Over S) := by
  exact i.unop.obj.left

/-- An isogeny from a group scheme isomorphic to a split torus defines a reparametrization. -/
def ofIsogeny (ρ : T' ⟶ T) (hSplit : IsSplitTorusOver T')
    (hIsogeny : TauCeti.GroupScheme.IsIsogeny ρ) : TorusReparametrizations T := by
  exact op ⟨Over.mk ρ, hSplit, hIsogeny⟩

@[simp]
theorem source_ofIsogeny (ρ : T' ⟶ T) (hSplit : IsSplitTorusOver T')
    (hIsogeny : TauCeti.GroupScheme.IsIsogeny ρ) :
    (ofIsogeny ρ hSplit hIsogeny).source = T' := by
  rfl

/-- The source group scheme of a reparametrization is a split torus. -/
theorem source_isSplitTorusOver (i : TorusReparametrizations T) :
    IsSplitTorusOver i.source :=
  i.unop.property.1

/-- The presheaf of a reparametrization is represented by its source group scheme. -/
def presheafIso (i : TorusReparametrizations T) : i.presheaf ≅ yonedaGrp.obj i.source :=
  eqToIso (by rfl)

end HodgeAtoms.TorusReparametrizations

/-- An isomorphism to the split torus on a finite index type exhibits splitness. -/
theorem HodgeAtoms.IsSplitTorusOver.of_iso_splitTorusOver.{u} {S : Scheme.{u}}
    {T : Grp (Over S)} {ι : Type u} [Finite ι]
    (e : T ≅ HodgeAtoms.splitTorusOver S ι) : HodgeAtoms.IsSplitTorusOver T := by
  exact ⟨ι, inferInstance, ⟨e⟩⟩
