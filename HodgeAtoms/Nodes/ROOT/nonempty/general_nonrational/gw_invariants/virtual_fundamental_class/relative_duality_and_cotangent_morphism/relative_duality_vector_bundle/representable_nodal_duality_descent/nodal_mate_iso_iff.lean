module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.nodal_cartesian_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Sheaf
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Oet[" X "]" => TauCeti.SheafOfModules.ringCatSheaf
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Changing the apex of a Cartesian square does not affect invertibility of the mate. -/
theorem nodalMate_isIso_iff
    {X S Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (A : DerivedCategory.{1} (Mod[X])) :
    IsIso (nodalCartesianDerivedComparison sq hX hS hY hT A) ↔
      IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A) := by
  obtain ⟨e, ep, eq, h⟩ := nodalCartesianMate_viaApex sq hX hS hY hT hP
  rw [h A, etaleDerivedBaseChangeViaApex_eq]
  dsimp only
  rw [etaleBaseChangeMateAt_eq, etaleApexPullbackComparisonAt_eq]
  haveI := etaleApexPushforwardComparison_app_isIso
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) e q eq hP hY hT
    ((ringedToposTotalLeftPullback _ _
      (inducedEtaleRingedToposMorphism (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)
        hX hP)).obj A)
  constructor
  · intro hcomp
    have cancel : ∀ {C : Type 2} [Category.{1} C] {a b c d : C}
        (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d),
        IsIso ((x ≫ y) ≫ z) → IsIso y → IsIso z → IsIso x := by
      intro C _ a b c d x y z hxyz hy hz
      have := IsIso.of_isIso_comp_right (x ≫ y) z
      exact IsIso.of_isIso_comp_right x y
    exact cancel _ _ _ hcomp inferInstance inferInstance
  · intro hbc
    exact IsIso.comp_isIso' (IsIso.comp_isIso' hbc inferInstance) inferInstance

/-- Invertibility of the mate is invariant under isomorphisms of coefficients. -/
theorem nodalMate_isIso_of_iso
    {X S Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {A B : DerivedCategory.{1} (Mod[X])} (e : A ≅ B)
    (ha : IsIso (nodalCartesianDerivedComparison sq hX hS hY hT A)) :
    IsIso (nodalCartesianDerivedComparison sq hX hS hY hT B) := by
  have h := nodalCartesianDerivedComparison_naturality sq hX hS hY hT e.hom
  refine @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ ?_ ?_ h
  · infer_instance
  · exact IsIso.comp_isIso' ha inferInstance

end HodgeAtoms
