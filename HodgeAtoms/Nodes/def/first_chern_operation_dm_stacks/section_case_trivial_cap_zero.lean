module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_divisor_helpers
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unit_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_pullback_frame
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_local_unit_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism

/-- If the restriction of an invertible `𝒪_X`-module `L` to an integral closed substack `Z` of a
separated finite-type Deligne–Mumford stack `X` over a field `K` is trivial (isomorphic to the
unit module sheaf `𝒪_Z`), then the first Chern cap generator `firstChernCapGenerator X hX L Z m`
vanishes in every degree `m`. -/
theorem firstChernCapGenerator_eq_zero_of_restrict_unitIso
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X)
    (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) L]
    (Z : IntegralClosedSubstack X) (m : ℤ)
    (e : SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)) ≅
      restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X Z.W).left hX.1
        (wholeIntegralClosedSubstack X Z).isDeligneMumford L) :
    firstChernCapGenerator X hX L Z m = 0 := by
  classical
  let hZ := wholeIntegralClosedSubstack X Z
  let hZDM : IsDeligneMumford Z.W.toStack := hZ.isDeligneMumford
  let LZ := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X Z.W).left hX.1 hZDM L
  have hLZInv := isInvertible_restrictLineBundleToSubstack X hX.1 L Z
  let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
    (structureSheafCommRing Z.W.toStack.toSchPseudofunctor) LZ 1).1
  let LN : SheafOfModules.{u + 1} (structureSheaf Z.W.toStack.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z.W.toStack).inv).obj LN_pow
  have hLNInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Z.W.toStack.toSchPseudofunctor) LN :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Z.W.toStack).inv LN_pow
      (hM := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing Z.W.toStack.toSchPseudofunctor) LZ 1
        (Nat.one_le_iff_ne_zero.mpr (by omega)) (hE := hLZInv))
  -- Transport `unit ≅ LZ = LN_pow` along `(structureSheafComparison Z.W.toStack).inv`.
  let φ := structureSheafComparison Z.W.toStack
  let eUnitPre : (SheafOfModules.unit (structureSheaf Z.W.toStack.toSchPseudofunctor)).val ≅
      ((SheafOfModules.restrictScalars.{u + 1} φ.inv).obj
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)))).val := by
    refine PresheafOfModules.isoMk (fun U => ?_) (fun {U V} i => ?_)
    · let R := (structureSheaf Z.W.toStack.toSchPseudofunctor).obj.obj U
      let S := (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)).obj.obj U
      exact
        { hom := ModuleCat.ofHom
            (X := (SheafOfModules.unit (structureSheaf Z.W.toStack.toSchPseudofunctor)).val.obj U)
            (Y := ((SheafOfModules.restrictScalars.{u + 1} φ.inv).obj
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)))).val.obj U)
            { toFun := fun (x : R) => ((φ.inv.hom.app U).hom x : S)
              map_add' := fun (x y : R) => map_add (φ.inv.hom.app U).hom x y
              map_smul' := fun (r : R) (x : R) => by
                change (φ.inv.hom.app U).hom (r * x) =
                  (φ.inv.hom.app U).hom r * (φ.inv.hom.app U).hom x
                exact map_mul (φ.inv.hom.app U).hom r x }
          inv := ModuleCat.ofHom
            (X := ((SheafOfModules.restrictScalars.{u + 1} φ.inv).obj
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)))).val.obj U)
            (Y := (SheafOfModules.unit (structureSheaf Z.W.toStack.toSchPseudofunctor)).val.obj U)
            { toFun := fun (y : S) => ((φ.hom.hom.app U).hom y : R)
              map_add' := fun (x y : S) => map_add (φ.hom.hom.app U).hom x y
              map_smul' := fun (r : R) (y : S) => by
                change (φ.hom.hom.app U).hom ((φ.inv.hom.app U).hom r * y) =
                  r * (φ.hom.hom.app U).hom y
                rw [map_mul]
                congr 1
                change ((φ.inv.hom.app U ≫ φ.hom.hom.app U).hom r) = r
                have h := congrArg (fun f : _ ⟶ _ => (f.hom.app U).hom r) φ.inv_hom_id
                exact h }
          hom_inv_id := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro (x : R)
            change ((φ.inv.hom.app U ≫ φ.hom.hom.app U).hom x) = x
            exact congrArg (fun f : _ ⟶ _ => (f.hom.app U).hom x) φ.inv_hom_id
          inv_hom_id := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro (y : S)
            change ((φ.hom.hom.app U ≫ φ.inv.hom.app U).hom y) = y
            exact congrArg (fun f : _ ⟶ _ => (f.hom.app U).hom y) φ.hom_inv_id }
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (((structureSheaf Z.W.toStack.toSchPseudofunctor).obj.map i ≫ φ.inv.hom.app V).hom x) =
        ((φ.inv.hom.app U ≫ (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)).obj.map i).hom x)
      rw [φ.inv.hom.naturality i]
  let eUnit : SheafOfModules.unit (structureSheaf Z.W.toStack.toSchPseudofunctor) ≅
      (SheafOfModules.restrictScalars.{u + 1} φ.inv).obj
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.W.toStack.toSchPseudofunctor))) :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso eUnitPre
  let eLN : SheafOfModules.unit (structureSheaf Z.W.toStack.toSchPseudofunctor) ≅ LN :=
    eUnit ≪≫ (SheafOfModules.restrictScalars.{u + 1} φ.inv).mapIso e
  -- The global nowhere-vanishing rational section of `LN` induced by `eLN` is nonzero.
  have hs : rationalSectionOfUnitIso LN eLN ≠ zeroRationalSection Z.W.toStack LN := by
    obtain ⟨U, p, hpE, hpS⟩ := Z.etaleAtlas_exists
    have hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
      refine ⟨hpE.1, hpE.2.1, fun T t => ?_⟩
      obtain ⟨R, π, hπ⟩ := hpE.2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance⟩
    let atlas : SmoothAtlas Z.W.toStack.toSchPseudofunctor :=
      { U := U, map := p, isSmooth := hSmooth, isSurjective := hpS }
    have hsurj : Function.Surjective
        (fun x : U => dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U p x) :=
      (points_atlas_and_space_agreement.2 atlas).2.2
    let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points Z.W.toStack) := Z.irreducible
    obtain ⟨pt⟩ := IrreducibleSpace.toNonempty (X := dmFiniteTypeProperStacks.points Z.W.toStack)
    obtain ⟨u, -⟩ := hsurj pt
    rw [rationalSectionOfUnitIso_eq_mk]
    have hU : ∀ (L' : Scheme.{u}) (g : AlgSpace.ofScheme.obj L' ⟶ AlgSpace.ofScheme.obj U) (l : L'),
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack L'
          ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp p) l ∈
          (rationalSectionRepresentativeOfUnitIso LN eLN).denseOpen.val := by
      intro L' g l
      rw [rationalSectionRepresentativeOfUnitIso_denseOpen]
      trivial
    refine rationalSection_mk_ne_zero_of_chart_frame (Z.W.toStackOver X) hZ LN
      (rationalSectionRepresentativeOfUnitIso LN eLN) U p hpE u hU ?_
    intro A k sec
    exact frame_of_unitIso LN eLN A
      (denseOpenEtale_mem_of_hom (rationalSectionRepresentativeOfUnitIso LN eLN).denseOpen.val k hU)
      sec
  obtain ⟨a⟩ := dmStackNormalization_exists K X Z
  have hcap := firstChernCapGenerator_eq_of_sectionDivisor X hX L Z m
    (rationalSectionOfUnitIso LN eLN) hs a
  have hdiv_gen : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
      (X' : StackOver B) (Z' : IntegralClosedSubstack X')
      (hZDM' : IsDeligneMumford Z'.W.toStack)
      (a' : normalizationDatum X' Z') (d' : ℤ)
      (F : SheafOfModules.{u + 1} (structureSheaf Z'.W.toStack.toSchPseudofunctor))
      (hFInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Z'.W.toStack.toSchPseudofunctor) F)
      (eF : SheafOfModules.unit (structureSheaf Z'.W.toStack.toSchPseudofunctor) ≅ F)
      (hsF : rationalSectionOfUnitIso F eF ≠ zeroRationalSection Z'.W.toStack F),
      firstChernNormalizedDivisor X' Z' hZDM' F hFInv
        (rationalSectionOfUnitIso F eF) hsF a' d' = 0 := by
    intro B _ _ _ X' Z' hZDM' a' d' F hFInv eF hsF
    ext i
    rw [Finsupp.zero_apply]
    rw [coeff_firstChernNormalizedDivisor X' Z' hZDM' F hFInv
      (rationalSectionOfUnitIso F eF) hsF a' d' i]
    rw [Int.cast_eq_zero]
    exact sectionOrder_pullback_rationalSectionOfUnitIso_eq_zero X' Z' a' Z'.W.toStack hZDM' F
      (hM := hFInv) eF a'.nu.left
      (points_map_continuous_existsUnique a'.nu.left).choose
      (points_map_continuous_existsUnique a'.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique a'.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X' Z' a'
        (points_map_continuous_existsUnique a'.nu.left).choose
        (points_map_continuous_existsUnique a'.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique a'.nu.left).choose_spec.1.2 A hOpen hDense)
      (normalization_rationalSectionPullback_ne_zero X' Z' a' hZDM' F
        (points_map_continuous_existsUnique a'.nu.left).choose
        (points_map_continuous_existsUnique a'.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique a'.nu.left).choose_spec.1.2
        (fun A hOpen hDense => normalization_points_dense_preimage X' Z' a'
          (points_map_continuous_existsUnique a'.nu.left).choose
          (points_map_continuous_existsUnique a'.nu.left).choose_spec.1.1
          (points_map_continuous_existsUnique a'.nu.left).choose_spec.1.2 A hOpen hDense)
        (rationalSectionOfUnitIso F eF) hsF)
      i.val
  have hdiv : firstChernNormalizedDivisor X Z hZDM LN hLNInv
      (rationalSectionOfUnitIso LN eLN) hs a (m - 1) = 0 :=
    hdiv_gen X Z hZDM a (m - 1) LN hLNInv eLN hs
  rw [hcap, hdiv, map_zero, Submodule.Quotient.mk_zero, map_zero]

end HodgeAtoms.Stack
