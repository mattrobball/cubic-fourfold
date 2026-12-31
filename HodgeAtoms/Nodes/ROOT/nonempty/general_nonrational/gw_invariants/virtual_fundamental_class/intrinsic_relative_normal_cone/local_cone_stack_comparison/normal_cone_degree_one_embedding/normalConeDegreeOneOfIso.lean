module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- The degree-one embedding of the normal cone for a fixed isomorphism `e` over `U`
from the cone to the pullback of the glued associated-graded scheme, chosen once here
from `normalConeDegreeOneEmbedding i e`. Users refer to this sealed definition rather
than choosing a witness themselves; its defining properties are
`normalConeDegreeOneOfIso_spec`. -/
def normalConeDegreeOneOfIso {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase i)) :
    yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U) :=
  (normalConeDegreeOneEmbedding i e).choose

/-- Specification of `normalConeDegreeOneOfIso i e`: it is a normal-cone
degree-one embedding for `i` with respect to `e`, that is, it is injective on
points and satisfies the degree-one chart evaluation law for `e`. -/
theorem normalConeDegreeOneOfIso_spec {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase i)) :
    IsNormalConeDegreeOneEmbedding i e (normalConeDegreeOneOfIso i e) :=
  ⟨(normalConeDegreeOneEmbedding i e).choose_spec.1,
    (normalConeDegreeOneEmbedding i e).choose_spec.2⟩

end HodgeAtoms.Stack
