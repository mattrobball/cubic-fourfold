module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_derived_isIso_of_etale_surjective_scheme_cover

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))))
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- A trace-duality base-change square over a surjective étale chart
detects invertibility of the original pairing. -/
theorem etaleNodalTraceDuality_isIso_iff_on_chart
    {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (U : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) U.toBase)
    (A H : DerivedCategory.{1} (Mod[X]))
    (H' : DerivedCategory.{1} (Mod[schemeStack U.curve]))
    (l : (L(E[U.toCurve,hX,DM[U.curve]])).obj H ⟶ H')
    (t : (R(E[f,hS,hX])).obj H ⟶ Unit[S])
    (s : (R(E[schemeStackMap U.family,DM[U.base],DM[U.curve]])).obj H' ⟶ Unit[schemeStack U.base])
    (hsq : EtaleTraceDualityBaseChangeSquare U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      A H H' l t s) :
    IsIso (etaleNodalTraceDuality f hX hS A H t) ↔
      IsIso (etaleNodalTraceDuality (schemeStackMap U.family) (DM[U.curve]) (DM[U.base])
        ((L(E[U.toCurve,hX,DM[U.curve]])).obj A) H' s) := by
  rw [EtaleTraceDualityBaseChangeSquare_def, EtaleTraceDualityBaseChangeSquareWith_def] at hsq
  obtain ⟨_, _, hb, hd, hi, he⟩ := hsq
  have cancel : ∀ {B D E F G : DerivedCategory.{1} (Mod[schemeStack U.base])}
      (a : B ⟶ D) (i : D ⟶ E) (b : B ⟶ F) (c : F ⟶ G) (d : G ⟶ E),
      IsIso i → IsIso b → IsIso d → a ≫ i = b ≫ c ≫ d → (IsIso a ↔ IsIso c) := by
    intro B D E F G a i b c d hi' hb' hd' eq
    rw [← isIso_comp_right_iff a i, eq, isIso_comp_left_iff b, isIso_comp_right_iff c]
  have hc := cancel
    ((L(E[U.toBase,hS,DM[U.base]])).map (etaleNodalTraceDuality f hX hS A H t))
    _ _ (etaleNodalTraceDuality (schemeStackMap U.family) (DM[U.curve]) (DM[U.base])
      ((L(E[U.toCurve,hX,DM[U.curve]])).obj A) H' s) _ hi hb hd he
  exact ⟨fun h => hc.mp (by infer_instance),
    fun h => etaleDerived_isIso_of_etaleSurjectiveSchemeCover hS U.toBase het hsurj _ (hc.mpr h)⟩

end HodgeAtoms
