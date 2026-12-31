module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_cover
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_cover

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- Unfolding equation for `IsEtaleCoverTop`. -/
theorem isEtaleCoverTop_iff {X : SchPseudofunctor.{u}} {W : AlgebraicSpaceEtaleObject X}
    {ι : Type*} (Y : ι → AlgebraicSpaceEtaleObject X) (f : (i : ι) → Y i ⟶ W) :
    IsEtaleCoverTop Y f ↔
      (∀ i, IsEtaleSpaceHom (EtaleSiteHom.φ (f i))) ∧
        ∀ x : Points W.V.obj, ∃ i, ∃ y : Points (Y i).V.obj,
          Points.map (EtaleSiteHom.φ (f i)).hom y = x := by
  rfl

/-- Unfolding equation for `IsEtaleCoverAt`. -/
theorem isEtaleCoverAt_iff {X : SchPseudofunctor.{u}} {W : AlgebraicSpaceEtaleObject X}
    (x : Points W.V.obj) (Y : AlgebraicSpaceEtaleObject X) (f : Y ⟶ W) :
    IsEtaleCoverAt x Y f ↔
      IsEtaleSpaceHom (EtaleSiteHom.φ f) ∧
        ∃ y : Points Y.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x := by
  rfl

end HodgeAtoms
