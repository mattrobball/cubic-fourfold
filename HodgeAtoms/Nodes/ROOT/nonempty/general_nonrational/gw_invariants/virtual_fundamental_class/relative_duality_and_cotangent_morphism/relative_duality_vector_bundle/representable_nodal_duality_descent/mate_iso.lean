module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison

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

/-- If the derived trace-duality base-change square holds, then its derived base-change
comparison on the coefficient is invertible. -/
theorem mateIso
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} {sq : Square[Y.toSchPseudofunctor; k, q; f, g]}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {hY : IsDeligneMumford Y} {hT : IsDeligneMumford T}
    {A H : DerivedCategory.{u + 1} (Mod[X])}
    {H' : DerivedCategory.{u + 1} (Mod[Y])}
    {lineComparison : (L(E[k,hX,hY])).obj H ⟶ H'}
    {trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S]}
    {trace' : (R(E[q,hT,hY])).obj H' ⟶ Unit[T]}
    (h : EtaleTraceDualityBaseChangeSquare sq hX hS hY hT A H H' lineComparison trace trace') :
    IsIso (nodalCartesianDerivedComparison sq hX hS hY hT A) := by
  rw [EtaleTraceDualityBaseChangeSquare_def, EtaleTraceDualityBaseChangeSquareWith_def] at h
  have hp : IsIso (nodalCartesianDerivedComparison sq hX hS hY hT A ≫
      (R(E[q,hT,hY])).map (Iso.refl _).hom) := h.2.1
  have hmap : (R(E[q,hT,hY])).map
      (Iso.refl ((L(E[k,hX,hY])).obj A)).hom = 𝟙 _ := by
    rw [Iso.refl_hom]
    exact CategoryTheory.Functor.map_id (R(E[q,hT,hY])) ((L(E[k,hX,hY])).obj A)
  simpa only [hmap, Category.comp_id] using hp

end HodgeAtoms
