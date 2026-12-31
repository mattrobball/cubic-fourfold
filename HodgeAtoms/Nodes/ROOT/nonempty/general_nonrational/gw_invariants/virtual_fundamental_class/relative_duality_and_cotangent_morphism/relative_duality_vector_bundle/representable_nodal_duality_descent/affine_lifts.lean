module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_mate_iso_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_scheme_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_family_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale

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

/-- Test arbitrary base change on affine schemes mapping into a fixed étale atlas. -/
theorem dmBaseChange_of_affine_lifts
    {X S T : StackInGroupoids.{0}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    {B : Scheme.{0}} (s : StackInGroupoids.Hom (schemeStack B) S)
    (hsEt : IsRepresentableWith (HoldsViaSome @Etale) s)
    (hsSurj : IsRepresentableWith (HoldsViaSome @Surjective) s)
    (E : DerivedCategory.{1} (Mod[X]))
    (hlocal : ∀ (Z : Scheme.{0}) [IsAffine Z] (z : Z ⟶ B)
        (hV : IsDeligneMumford (twoFibreProductStack f ((schemeStackMap z).vcomp s))),
      IsIso ((dmDerivedBaseChangeComparison f ((schemeStackMap z).vcomp s)
        hX hS (DM[Z]) hV).app E)) :
    IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app E) := by
  obtain ⟨W, a, haEt, haSurj⟩ := hT.exists_etale_atlas
  refine dmStack_etaleDerived_isIso_of_atlasRefinement hT a haEt haSurj _ ?_
  intro x
  obtain ⟨Z, r, z, hAff, hr, hit, ⟨γ⟩⟩ :=
    exists_affine_etale_lift_through_atlas s hsEt hsSurj (a.vcomp g) x
  let t : StackInGroupoids.Hom (schemeStack Z) T := (schemeStackMap r).vcomp a
  refine ⟨Z, r, t, hr, hit, ⟨Iso.refl _⟩, ?_⟩
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale r) haEt
  have hV := dmStackFibreProduct_isDeligneMumford f ((schemeStackMap z).vcomp s) hX hS (DM[Z])
  have hV' := dmStackFibreProduct_isDeligneMumford f (t.vcomp g) hX hS (DM[Z])
  have hcomp : IsIso ((dmDerivedBaseChangeComparison f (t.vcomp g) hX hS (DM[Z]) hV').app E) := by
    obtain ⟨e, v, w, he⟩ := dmDerivedBaseChange_twoMorphism f
      (t.vcomp g) ((schemeStackMap z).vcomp s)
      (Pseudofunctor.StrongTrans.associator (schemeStackMap r) a g ≪≫ γ)
      hX hS (DM[Z]) hV' hV
    haveI := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence e hV hV'
    rw [← he E]
    refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' (hlocal Z z hV) ?_)
    · infer_instance
    · exact IsIso.comp_isIso' (mateEquivAppIsIsoOfIsEquivalence _ _ _ _) inferInstance
  let P := twoFibreProductStack f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g
  have hq : IsRepresentableWith (fun _ _ _ => True) q := by
    refine ⟨P.isGroupoid, T.isGroupoid, fun V v => ?_⟩
    obtain ⟨R, _⟩ := hf.2.2 V (v.vcomp g)
    obtain ⟨R', _⟩ := dmPullbackProjectionSpaceRep f g v R
    exact ⟨R', trivial⟩
  have hQ := dmStackFibreProduct_isDeligneMumford q t hP hT (DM[Z])
  obtain ⟨c, hc⟩ := dmDerivedBaseChange_pasting f g t hX hS hT (DM[Z]) hP hQ hV'
  haveI := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV' hQ
  rw [dmStackDerivedPullback_eq]
  refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_ (hc E).symm
  · exact dmEtaleBaseChange q t hP hT (DM[Z]) hQ hq ht _
  · refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' hcomp ?_)
    · infer_instance
    · exact IsIso.comp_isIso' (mateEquivAppIsIsoOfIsEquivalence _ _ _ _) inferInstance

end HodgeAtoms
