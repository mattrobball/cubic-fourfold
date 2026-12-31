module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api

public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (Ring[X])))

/-- If two coefficient complexes on the small étale site of `X` are isomorphic, invertibility
of the derived trace pairing for one is equivalent to invertibility for the other. -/
theorem etaleNodalTraceDuality_isIso_of_iso
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {A₁ A₂ : DerivedCategory.{u+1} (Mod[X])} (e : A₁ ≅ A₂)
    (H : DerivedCategory.{u+1} (Mod[X]))
    (tr : (R(E[f,hS,hX])).obj H ⟶ Unit[S]) :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    letI := derivedSheafMonoidalClosedData (Ring[S])
    IsIso (etaleNodalTraceDuality f hX hS A₂ H tr) →
      IsIso (etaleNodalTraceDuality f hX hS A₁ H tr) := by
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI := derivedSheafMonoidalClosedData (Ring[S])
  intro h
  haveI := h
  have hnat := etaleNodalTraceDuality_naturality f hX hS e.hom H tr
  haveI key : IsIso ((R(E[f,hS,hX])).map (((MonoidalClosed.pre e.hom).app (𝟙_ _)) ▷ H) ≫
      etaleNodalTraceDuality f hX hS A₁ H tr) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((R(E[f,hS,hX])).map (((MonoidalClosed.pre e.hom).app (𝟙_ _)) ▷ H))
    (etaleNodalTraceDuality f hX hS A₁ H tr)

end HodgeAtoms
