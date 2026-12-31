module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_proper_representable_source_qcqs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_base_change_from_singles
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure


@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Flat base change is invertible on bounded-above complexes with quasi-coherent cohomology. -/
@[blueprint "dm_derived_flat_base_change_iso"]
theorem dmDerivedFlatBaseChange_isIso
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (_hXcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (_hScompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (_hXdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_hSdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (_hTcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology T))
    (_hTdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal T)
    (_hproper : IsProperStack f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hscheme : ∀ (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) S),
      ∃ (R : SpaceRep f v) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (_hgflat : IsRepresentableWith (HoldsViaSome @Flat) g) :
    let P := twoFibreProductStack f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    IsProperStack q ∧ IsRepresentableWith (HoldsViaSome @Flat) q ∧
      IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) q ∧
      (∀ (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) T),
        ∃ (R : SpaceRep q v) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U)) ∧
      ∃ hP : IsDeligneMumford P,
        @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology P) ∧
        dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal P ∧
        ∀ A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))),
          (∃ n : ℤ, A.IsLE n) →
          (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj A).IsQuasicoherent) →
          IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A) := by
  dsimp only
  let P := twoFibreProductStack f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  have transfer (Q : BaseHomProperty.{u}) (hf : IsRepresentableWith Q f) :
      IsRepresentableWith Q q := by
    refine ⟨P.isGroupoid, T.isGroupoid, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hf.2.2 V (v.vcomp g)
    obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f g v R
    have hProperty := congrArg
      (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V => Q a.2) hR'
    exact ⟨R', hProperty.mpr hR⟩
  have hqProper : IsProperStack q := transfer _ _hproper
  have hqProperRep : IsRepresentableWith IsProperHom q :=
    (IsProperStack.iff_representable q).mp hqProper
  have hqQuasiCompact : IsRepresentableWith IsQuasiCompactHom q := by
    refine ⟨hqProperRep.1, hqProperRep.2.1, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hqProperRep.2.2 V v
    exact ⟨R, ((isProperHom_iff R.toBase).mp hR).2.1.1⟩
  have hqSeparated : IsRepresentableWith IsSeparatedHom q := by
    refine ⟨hqProperRep.1, hqProperRep.2.1, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hqProperRep.2.2 V v
    exact ⟨R, ((isProperHom_iff R.toBase).mp hR).1⟩
  have hqFlat : IsRepresentableWith (HoldsViaSome @Flat) q := transfer _ _hflat
  have hqFP : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) q :=
    transfer _ _hfp
  have hqScheme : ∀ (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) T),
      ∃ (R : SpaceRep q v) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U) := by
    intro V v
    obtain ⟨R, U, hU⟩ := _hscheme V (v.vcomp g)
    obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f g v R
    have hSpace : R'.space = R.space := congrArg Sigma.fst hR'
    exact ⟨R', U, hSpace.symm ▸ hU⟩
  have hqSchemeRep : IsRepresentableWith (fun F _ _ => F.IsRepresentable) q := by
    refine ⟨hqProperRep.1, hqProperRep.2.1, ?_⟩
    intro V v
    obtain ⟨R, U, hU⟩ := hqScheme V v
    exact ⟨R, Functor.IsRepresentable.mk' hU.some.symm⟩
  have hP : IsDeligneMumford P := dmStackFibreProduct_isDeligneMumford f g hX hS hT
  obtain ⟨hPCompact, hPDiagonal⟩ :=
    dmProperRepresentableSourceQcqs q hT _hTcompact _hTdiagonal hqQuasiCompact hqSeparated
      hqSchemeRep
  refine ⟨hqProper, hqFlat, hqFP, hqScheme, hP, hPCompact, hPDiagonal, ?_⟩
  intro A hAUpper hAQC
  have hfProperRep : IsRepresentableWith IsProperHom f := (IsProperStack.iff_representable f).mp _hproper
  have hfQCSeparated : IsRepresentableWith
      (fun _ _ r => IsQuasiCompactHom r ∧ IsSeparatedHom r) f := by
    refine ⟨hfProperRep.1, hfProperRep.2.1, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hfProperRep.2.2 V v
    exact ⟨R, ⟨((isProperHom_iff R.toBase).mp hR).2.1.1, ((isProperHom_iff R.toBase).mp hR).1⟩⟩
  have hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f := by
    refine ⟨hfProperRep.1, hfProperRep.2.1, ?_⟩
    intro V v
    obtain ⟨R, U, hU⟩ := _hscheme V v
    exact ⟨R, Functor.IsRepresentable.mk' hU.some.symm⟩
  exact dmFlatBaseChangeFromSingles f g hX hS hT hP _hproper
    (fun V v => let ⟨R, _, ⟨e⟩⟩ := _hscheme V v; ⟨R, Functor.IsRepresentable.mk' e.symm⟩)
    _hgflat _hflat _hfp
    _hXcompact _hScompact _hTcompact hPCompact _hXdiagonal _hSdiagonal _hTdiagonal hPDiagonal
    hqProper hqFlat hqFP
    (fun V v => let ⟨R, _, ⟨e⟩⟩ := hqScheme V v; ⟨R, Functor.IsRepresentable.mk' e.symm⟩)
    (dmFlatBaseChangeSingle f g hX hS hT hP hfQCSeparated hfScheme _hgflat) A hAUpper hAQC

end HodgeAtoms.Stack
