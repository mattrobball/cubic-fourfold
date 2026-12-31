module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.affine_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.pasted_square_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single_deg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_single_flf_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change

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

/-- Base change for a vector bundle in one degree can be checked by pulling
a single nodal atlas back to affine schemes. -/
theorem nodalCartesianDerivedComparison_isIso_single
    {X S Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (U : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) U.toBase)
    (W : Mod[X]) (hW : SheafOfModules.isFiniteLocallyFree (Oet[X]) W) (n : ℤ) :
    IsIso (nodalCartesianDerivedComparison sq hX hS hY hT
      ((DerivedCategory.singleFunctor (Mod[X]) n).obj W)) := by
  let A := (DerivedCategory.singleFunctor (Mod[X]) n).obj W
  have hP := dmStackFibreProduct_isDeligneMumford f g hX hS hT
  refine (nodalMate_isIso_iff sq hX hS hY hT hP A).mpr ?_
  refine dmBaseChange_of_affine_lifts f g hX hS hT hP hf U.toBase het hsurj A ?_
  intro Z hZ z hV
  haveI : CompactSpace U.base := U.baseCompact
  haveI : QuasiSeparatedSpace U.base := U.baseQuasiSeparated
  haveI : PrestableFamily U.family := U.prestable
  have hpb := IsPullback.of_hasPullback U.family z
  obtain ⟨Q, ha, hb, hc⟩ := schemePullbackIsTwoCartesian hpb
  let sq₂ : Square[(schemeStack (pullback U.family z)).toSchPseudofunctor;
      schemeStackMap (pullback.fst U.family z), schemeStackMap (pullback.snd U.family z);
      schemeStackMap U.family, schemeStackMap z] := TwoCartesianSquareAt.mk Q ha hb hc
  have hcell : cartesianSquareCell sq₂ = schemeNodalSquareCell hpb := by
    apply Iso.ext
    ext i x
    exact Discrete.hom_eq
  obtain ⟨outer, ho⟩ := exists_pastedSquareAt U.cartesian sq₂
  have hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (Iso.refl _) f ≪≫
      cartesianSquareCell outer =
      (cartesianSquareCell outer) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
          (schemeStackMap (pullback.snd U.family z)) (Iso.refl _) := by
    apply Iso.ext
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  conv at hcoh =>
    rhs
    rw [ho]
  have hU := dmStackFibreProduct_isDeligneMumford f U.toBase hX hS (DM[U.base])
  haveI h₁ := (nodalMate_isIso_iff U.cartesian hX hS (DM[U.curve]) (DM[U.base]) hU A).mpr
    (dmEtaleBaseChange f U.toBase hX hS (DM[U.base]) hU hf het A)
  obtain ⟨N, hN, ⟨e⟩⟩ := etaleBundle_pullback_native_exists_deg hX W hW U.toCurve n
  haveI h₂ := nodalMate_isIso_of_iso sq₂ (DM[U.curve]) (DM[U.base])
    (DM[pullback U.family z]) (DM[Z]) e
    (nodalCartesianDerivedComparison_isIso_of_single_flf hpb sq₂ hcell n N hN)
  refine (nodalMate_isIso_iff outer hX hS (DM[pullback U.family z]) (DM[Z]) hV A).mp ?_
  rw [← nodalCartesianDerivedComparison_paste U.cartesian sq₂ outer (Iso.refl _) (Iso.refl _)
    hcoh hX hS (DM[U.curve]) (DM[U.base]) (DM[pullback U.family z]) (DM[Z]) A]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' h₂ inferInstance))

end HodgeAtoms
