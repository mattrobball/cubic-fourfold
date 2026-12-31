module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change.composite.api
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change.composite.api

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

private theorem squareComparison_def_aux
    {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    {z : Sheaf.RingedToposMorphism R₁ R₂} {e' : Sheaf.RingedToposMorphism R₂ R₃}
    {e : Sheaf.RingedToposMorphism R₁ R₄} {i : Sheaf.RingedToposMorphism R₄ R₃}
    (s : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp z e')
      (Sheaf.RingedToposMorphism.comp e i))
    (M : SheafOfModules.{u + 1} (ringCatSheaf R₁)) :
    squareComparison s M =
      (Sheaf.modulePullbackCompIso.{u + 1} z e').inv.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} s).hom.app M ≫
        (Sheaf.modulePullbackCompIso.{u + 1} e i).hom.app M := rfl

/-- The square comparison composite is the inverse pullback composition comparison,
the two-cell comparison of the square, and the pullback composition comparison. -/
theorem squareComparison_def
    {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    {z : Sheaf.RingedToposMorphism R₁ R₂} {e' : Sheaf.RingedToposMorphism R₂ R₃}
    {e : Sheaf.RingedToposMorphism R₁ R₄} {i : Sheaf.RingedToposMorphism R₄ R₃}
    (s : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp z e')
      (Sheaf.RingedToposMorphism.comp e i))
    (M : SheafOfModules.{u + 1} (ringCatSheaf R₁)) :
    squareComparison s M =
      (Sheaf.modulePullbackCompIso.{u + 1} z e').inv.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} s).hom.app M ≫
        (Sheaf.modulePullbackCompIso.{u + 1} e i).hom.app M :=
  squareComparison_def_aux s M

end HodgeAtoms.Stack
