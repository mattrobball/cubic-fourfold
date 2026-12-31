module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
import Mathlib.Algebra.Category.ModuleCat.Ulift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.structure_agree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "A(" R ", " U ", " e ", " M ")" =>
  (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom).obj
    ((etaleAssociatedModuleFunctor R U e).obj M)
set_option quotPrecheck false in
local notation "G(" R ", " e ")" =>
  ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso (Iso.op e)).commRingCatIsoToRingEquiv

/-- The associated étale module, with scalars transported to the commutative
structure sheaf, is quasi-coherent and recovers the given module on the identity chart. -/
theorem affineCoefficient_terminal_sections (R : CommRingCat.{u}) (T : Scheme.{u})
    (e : T ≅ Spec R) [IsAffine T] (N : ModuleCat.{u} R) :
    (A(R, T, e, N)).IsQuasicoherent ∧
    ∃ z : N ≃+ (A(R, T, e, N)).val.obj (op (I(T))),
      ∀ (r : R) (n : N), z (r • n) =
        (show (O(T)).obj.obj (op (I(T))) from
          schemeEtaleRingEquiv T (𝟙 T) (G(R, e) r)) • z n := by
  let X := (schemeStack T).toSchPseudofunctor
  let S := structureSheaf X
  let h := schemeEtaleObjIdentityIsTerminal T
  let c := structureSheafComparison_gen X
  let φ := (G(R, e)).trans (schemeEtaleRingEquiv T (𝟙 T)) |>.trans
    (((sheafToPresheaf _ _).mapIso c).app (op (I(T)))).ringCatIsoToRingEquiv
  let P := (ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom).obj
    ((ModuleCat.uliftFunctor.{u + 1, u} R).obj N)
  let F := (etaleAssociatedModuleFunctor R T e).obj N
  obtain ⟨θ⟩ := etaleAssociatedModule_terminal_iso_uliftFunctor R T e
  let i : (associatedSheafFunctor S h).obj P ≅ F := θ.app N
  rw [← splitEtale_structureSheafComparison_eq (schemeStack T) (schemeStack_isDeligneMumford T)]
  constructor
  · obtain ⟨p⟩ := nonempty_presentation_associatedSheaf S h P
    exact isQuasicoherent_restrictScalars_of_iso c
      ((SheafOfModules.isQuasicoherent S).prop_of_iso i (isQuasicoherent_of_presentation h p))
  · let adj := associatedSheafAdjunction S h
    haveI : IsIso adj.unit := associatedSheafUnitIsIsoStructureSheaf (T := T) inferInstance
    let ev := SheafOfModules.evaluation S (op (I(T)))
    let a : P ≅ ev.obj F := asIso (adj.unit.app P) ≪≫ ev.mapIso i
    let l := LinearEquiv.ofBijective a.hom.hom (ConcreteCategory.bijective_of_isIso a.hom)
    let b : N ≃+ P := (AddEquiv.ulift : ULift.{u + 1} N ≃+ N).symm
    refine ⟨b.trans l.toAddEquiv, fun r n => ?_⟩
    have hb : b (r • n) = φ r • b n := by
      change ULift.up (r • n) = ULift.up (φ.symm (φ r) • n)
      rw [φ.symm_apply_apply]
    change l (b (r • n)) = φ r • l (b n)
    rw [hb, l.map_smul]

end HodgeAtoms.Stack
