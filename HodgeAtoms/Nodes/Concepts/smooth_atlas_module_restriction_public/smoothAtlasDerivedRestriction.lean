module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import TauCeti.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Sites.CoverLifting
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasModuleRestriction
public import Mathlib.Algebra.Category.Grp.Zero

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

universe u




/-- The derived restriction from the lisse-étale site along a representable smooth map
from a DM stack, with values on its small étale site. -/
@[blueprint "smooth_atlas_derived_restriction"]
def smoothAtlasDerivedRestriction {X Q : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Q) (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)] :
    let M := SheafOfModules.{u + 1} (chartStructureSheaf Q.toSchPseudofunctor @Smooth)
    @DerivedCategory _ _ _ (HasDerivedCategory.standard M) ⥤
      DerivedCategory (DifferentialStackModules X) := by
  let h := smoothAtlasModuleRestriction p hp hX
  let F := h.choose
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u + 1} (chartStructureSheaf Q.toSchPseudofunctor @Smooth))
  letI : F.Additive := h.choose_spec.1
  letI : PreservesFiniteLimits F := h.choose_spec.2.1
  letI : PreservesFiniteColimits F := h.choose_spec.2.2.1
  exact F.mapDerivedCategory



end HodgeAtoms.Stack
