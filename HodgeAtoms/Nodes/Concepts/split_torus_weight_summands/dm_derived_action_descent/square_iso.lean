module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent

/-!
# Derived pull-backs along the two ways round a commutative square
-/

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {X₀ X₁ X₁' X₂ : StackInGroupoids.{u}} (h₀ : IsDeligneMumford X₀)
  (h₁ : IsDeligneMumford X₁) (h₁' : IsDeligneMumford X₁') (h₂ : IsDeligneMumford X₂)
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₀)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₁)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₁')]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₂)]

/-- The derived pull-backs of an object along the two ways round a commutative square of stacks
are isomorphic. -/
@[blueprint "derived_pullback_square_iso"]
def dmDerivedPullbackSquareIso {d : StackInGroupoids.Hom X₂ X₁}
    {g : StackInGroupoids.Hom X₁ X₀} {d' : StackInGroupoids.Hom X₂ X₁'}
    {g' : StackInGroupoids.Hom X₁' X₀}
    (h : Pseudofunctor.StrongTrans.vcomp d g = Pseudofunctor.StrongTrans.vcomp d' g')
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    (dmStackDerivedPullback d h₁ h₂).obj ((dmStackDerivedPullback g h₀ h₁).obj E) ≅
      (dmStackDerivedPullback d' h₁' h₂).obj ((dmStackDerivedPullback g' h₀ h₁').obj E) :=
  ((dmDerivedPullbackCompIso g d h₀ h₁ h₂).app E).symm ≪≫
    dmStackDerivedPullbackEqualityAppIso _ _ h h₀ h₂ E ≪≫
    (dmDerivedPullbackCompIso g' d' h₀ h₁' h₂).app E

/-- The isomorphism round a commutative square, read on the pull-backs along the composites. -/
@[blueprint "derived_pullback_square_iso_formula"]
theorem dmDerivedPullbackSquareIso_hom {d : StackInGroupoids.Hom X₂ X₁}
    {g : StackInGroupoids.Hom X₁ X₀} {d' : StackInGroupoids.Hom X₂ X₁'}
    {g' : StackInGroupoids.Hom X₁' X₀}
    (h : Pseudofunctor.StrongTrans.vcomp d g = Pseudofunctor.StrongTrans.vcomp d' g')
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    (dmDerivedPullbackCompIso g d h₀ h₁ h₂).hom.app E ≫
        (dmDerivedPullbackSquareIso h₀ h₁ h₁' h₂ h E).hom =
      (dmStackDerivedPullbackEqualityAppIso _ _ h h₀ h₂ E).hom ≫
        (dmDerivedPullbackCompIso g' d' h₀ h₁' h₂).hom.app E :=
  Iso.hom_inv_id_app_assoc (dmDerivedPullbackCompIso g d h₀ h₁ h₂) E _

/-- The derived pull-back of an object along a map and then along a section of it is the
object. -/
@[blueprint "derived_pullback_section_iso"]
def dmDerivedPullbackSectionIso {d : StackInGroupoids.Hom X₀ X₁}
    {g : StackInGroupoids.Hom X₁ X₀}
    (h : Pseudofunctor.StrongTrans.vcomp d g =
      Pseudofunctor.StrongTrans.id X₀.toSchPseudofunctor)
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    (dmStackDerivedPullback d h₁ h₀).obj ((dmStackDerivedPullback g h₀ h₁).obj E) ≅ E :=
  ((dmDerivedPullbackCompIso g d h₀ h₁ h₀).app E).symm ≪≫
    dmStackDerivedPullbackEqualityAppIso _ _ h h₀ h₀ E ≪≫
    (dmDerivedPullbackIdentityIso X₀ h₀).app E

/-- The isomorphism of a section, read on the pull-back along the composite. -/
@[blueprint "derived_pullback_section_iso_formula"]
theorem dmDerivedPullbackSectionIso_hom {d : StackInGroupoids.Hom X₀ X₁}
    {g : StackInGroupoids.Hom X₁ X₀}
    (h : Pseudofunctor.StrongTrans.vcomp d g =
      Pseudofunctor.StrongTrans.id X₀.toSchPseudofunctor)
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    (dmDerivedPullbackCompIso g d h₀ h₁ h₀).hom.app E ≫
        (dmDerivedPullbackSectionIso h₀ h₁ h E).hom =
      (dmStackDerivedPullbackEqualityAppIso _ _ h h₀ h₀ E).hom ≫
        (dmDerivedPullbackIdentityIso X₀ h₀).hom.app E :=
  Iso.hom_inv_id_app_assoc (dmDerivedPullbackCompIso g d h₀ h₁ h₀) E _

omit [HasDerivedCategory.{u + 1} (DifferentialStackModules X₀)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₁)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₁')]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₂)] in
/-- For an isomorphism `θ` between the derived pull-backs of an object along two maps `p` and `a`,
the composite of its pull-backs along the faces `d₀` and `d₂`, read as an isomorphism between
pull-backs along the face `d₁`. The derived categories are given explicitly. -/
@[blueprint "derived_action_cocycle_iso"]
def dmDerivedCocycleIso (i₀ : HasDerivedCategory.{u + 1} (DifferentialStackModules X₀))
    (i₁ : HasDerivedCategory.{u + 1} (DifferentialStackModules X₁))
    (i₂ : HasDerivedCategory.{u + 1} (DifferentialStackModules X₂))
    {p a : StackInGroupoids.Hom X₁ X₀} {d₀ d₁ d₂ : StackInGroupoids.Hom X₂ X₁}
    (H₀₁ : Pseudofunctor.StrongTrans.vcomp d₁ p = Pseudofunctor.StrongTrans.vcomp d₀ p)
    (H₀₂ : Pseudofunctor.StrongTrans.vcomp d₀ a = Pseudofunctor.StrongTrans.vcomp d₂ p)
    (H₂₁ : Pseudofunctor.StrongTrans.vcomp d₂ a = Pseudofunctor.StrongTrans.vcomp d₁ a)
    (E : DerivedCategory (DifferentialStackModules X₀))
    (θ : (dmStackDerivedPullback p h₀ h₁).obj E ≅ (dmStackDerivedPullback a h₀ h₁).obj E) :
    (dmStackDerivedPullback d₁ h₁ h₂).obj ((dmStackDerivedPullback p h₀ h₁).obj E) ≅
      (dmStackDerivedPullback d₁ h₁ h₂).obj ((dmStackDerivedPullback a h₀ h₁).obj E) :=
  dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ H₀₁ E ≪≫
    (dmStackDerivedPullback d₀ h₁ h₂).mapIso θ ≪≫
    dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ H₀₂ E ≪≫
    (dmStackDerivedPullback d₂ h₁ h₂).mapIso θ ≪≫
    dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ H₂₁ E

/-- The two sides of the cocycle equation agree when the pull-back along `d₁` is the composite
written out. -/
@[blueprint "derived_action_cocycle_iso_formula"]
theorem dmDerivedCocycleIso_eq {p a : StackInGroupoids.Hom X₁ X₀}
    {d₀ d₁ d₂ : StackInGroupoids.Hom X₂ X₁}
    (H₀₁ : Pseudofunctor.StrongTrans.vcomp d₁ p = Pseudofunctor.StrongTrans.vcomp d₀ p)
    (H₀₂ : Pseudofunctor.StrongTrans.vcomp d₀ a = Pseudofunctor.StrongTrans.vcomp d₂ p)
    (H₂₁ : Pseudofunctor.StrongTrans.vcomp d₂ a = Pseudofunctor.StrongTrans.vcomp d₁ a)
    (E : DerivedCategory (DifferentialStackModules X₀))
    (θ : (dmStackDerivedPullback p h₀ h₁).obj E ≅ (dmStackDerivedPullback a h₀ h₁).obj E) :
    dmDerivedCocycleIso h₀ h₁ h₂ inferInstance inferInstance inferInstance H₀₁ H₀₂ H₂₁ E θ =
      dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ H₀₁ E ≪≫
        (dmStackDerivedPullback d₀ h₁ h₂).mapIso θ ≪≫
        dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ H₀₂ E ≪≫
        (dmStackDerivedPullback d₂ h₁ h₂).mapIso θ ≪≫
        dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ H₂₁ E :=
  (rfl)

omit [HasDerivedCategory.{u + 1} (DifferentialStackModules X₀)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₁)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₁')]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₂)] in
/-- The comparison between the pull-backs along a common section `d` of two maps `p` and `a`: down
to the object along `p` and up again along `a`. The derived categories are given explicitly. -/
@[blueprint "derived_action_unit_iso"]
def dmDerivedUnitIso (i₀ : HasDerivedCategory.{u + 1} (DifferentialStackModules X₀))
    (i₁ : HasDerivedCategory.{u + 1} (DifferentialStackModules X₁))
    {p a : StackInGroupoids.Hom X₁ X₀} {d : StackInGroupoids.Hom X₀ X₁}
    (Hp : Pseudofunctor.StrongTrans.vcomp d p =
      Pseudofunctor.StrongTrans.id X₀.toSchPseudofunctor)
    (Ha : Pseudofunctor.StrongTrans.vcomp d a =
      Pseudofunctor.StrongTrans.id X₀.toSchPseudofunctor)
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    (dmStackDerivedPullback d h₁ h₀).obj ((dmStackDerivedPullback p h₀ h₁).obj E) ≅
      (dmStackDerivedPullback d h₁ h₀).obj ((dmStackDerivedPullback a h₀ h₁).obj E) :=
  dmDerivedPullbackSectionIso h₀ h₁ Hp E ≪≫ (dmDerivedPullbackSectionIso h₀ h₁ Ha E).symm

/-- The comparison along a common section, written out. -/
@[blueprint "derived_action_unit_iso_formula"]
theorem dmDerivedUnitIso_eq {p a : StackInGroupoids.Hom X₁ X₀} {d : StackInGroupoids.Hom X₀ X₁}
    (Hp : Pseudofunctor.StrongTrans.vcomp d p =
      Pseudofunctor.StrongTrans.id X₀.toSchPseudofunctor)
    (Ha : Pseudofunctor.StrongTrans.vcomp d a =
      Pseudofunctor.StrongTrans.id X₀.toSchPseudofunctor)
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    dmDerivedUnitIso h₀ h₁ inferInstance inferInstance Hp Ha E =
      dmDerivedPullbackSectionIso h₀ h₁ Hp E ≪≫ (dmDerivedPullbackSectionIso h₀ h₁ Ha E).symm :=
  (rfl)

end HodgeAtoms
