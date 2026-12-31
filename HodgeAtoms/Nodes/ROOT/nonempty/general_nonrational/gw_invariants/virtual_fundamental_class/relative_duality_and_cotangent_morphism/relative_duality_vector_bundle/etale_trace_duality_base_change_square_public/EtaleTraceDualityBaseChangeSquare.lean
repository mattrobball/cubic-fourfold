module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality

public noncomputable section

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
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p






/-- The two direct-image mates and the pullback comparison for the internal dual
are invertible and identify the two trace-induced maps across a Cartesian square. -/
@[blueprint "etale_trace_duality_base_change_square"]
def EtaleTraceDualityBaseChangeSquare
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (A H : DerivedCategory.{u + 1} (Mod[X])) (H' : DerivedCategory.{u + 1} (Mod[Y]))
    (lineComparison : (L(E[k,hX,hY])).obj H ⟶ H')
    (trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S])
    (trace' : (R(E[q,hT,hY])).obj H' ⟶ Unit[T]) : Prop :=  EtaleTraceDualityBaseChangeSquareWith sq hX hS hY hT A H
    ((L(E[k,hX,hY])).obj A) H' (Iso.refl _) lineComparison trace trace'

end HodgeAtoms
