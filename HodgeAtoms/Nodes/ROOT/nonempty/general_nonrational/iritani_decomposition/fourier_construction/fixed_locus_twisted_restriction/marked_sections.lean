module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nodal_dual_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image



namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option cleanup.letToHave false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])
/-- Transport an action on a bundle to derived sections by inverting
the projection comparison on the proper nodal family. -/
theorem bigJFixed_marked_sections {X M Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X M} {q : StackInGroupoids.Hom Y T}
    {l k : StackInGroupoids.Hom Y X} {b a : StackInGroupoids.Hom T M}
    (sp : Square[Y.toSchPseudofunctor; l, q; f, b])
    (sa : Square[Y.toSchPseudofunctor; k, q; f, a])
    (hX : IsDeligneMumford X) (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : IsProperNodalFamily f)
    {A : DerivedCategory (Mod[X])} (hA : IsBundleComplex A)
    (α : (K[k,hX,hY]).obj A ⟶ (K[l,hX,hY]).obj A) :
    ∃ s : (K[a,hM,hT]).obj ((F[f,hM,hX]).obj A) ⟶ (K[b,hM,hT]).obj ((F[f,hM,hX]).obj A),
      s ≫ nodalCartesianDerivedComparison sp hX hM hY hT A =
        nodalCartesianDerivedComparison sa hX hM hY hT A ≫ (F[q,hT,hY]).map α := by
  obtain ⟨_,_,_,_,_,flat,_,U,het,hsurj⟩ := hf
  have hr : IsRepresentableWith (fun _ _ _ => True) f := by
    refine ⟨flat.1, flat.2.1, fun W t => ?_⟩
    obtain ⟨R, -⟩ := flat.2.2 W t
    exact ⟨R, trivial⟩
  obtain ⟨V,hV,⟨e⟩⟩ := hA
  have hp := nodalCartesianDerivedComparison_isIso_single sp hX hM hY hT hr U het hsurj V hV 0
  have hn := nodalCartesianDerivedComparison_naturality sp hX hM hY hT e.hom
  have hi := IsIso.of_isIso_fac_right hn.symm
  refine ⟨(nodalCartesianDerivedComparison sa hX hM hY hT A ≫ (F[q,hT,hY]).map α) ≫ inv (nodalCartesianDerivedComparison sp hX hM hY hT A),
    by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
end HodgeAtoms.Stack
