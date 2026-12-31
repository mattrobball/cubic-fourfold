module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]

/-- The tensor-unit component of `F.ihomComparison P`, followed by internal Hom
applied to the monoidal unit isomorphism. -/
@[blueprint "monoidal_internal_dual_comparison"]
def monoidalInternalDualComparison (F : C ⥤ D) [F.Monoidal] (P : C) :
    F.obj (P ⟶[C] 𝟙_ C) ⟶ (F.obj P ⟶[D] 𝟙_ D) :=
  (F.ihomComparison P).app (𝟙_ C) ≫ (ihom (F.obj P)).map (Functor.OplaxMonoidal.η F)

end HodgeAtoms
