module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_square_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "hT⟨" T "⟩" => schemeStack_isDeligneMumford T
set_option quotPrecheck false in
local notation "XT⟨" π ", " g "⟩" => twoFibreProductStack (π).left g
set_option quotPrecheck false in
local notation "hXT⟨" π ", " g ", " hC ", " hM ", " T "⟩" =>
  dmStackFibreProduct_isDeligneMumford (π).left g hC hM hT⟨T⟩
set_option quotPrecheck false in
local notation "r⟨" C ", " π ", " g "⟩" =>
  (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (π).left g :
    StackInGroupoids.Hom (twoFibreProductStack (π).left g) (C).X)
set_option quotPrecheck false in
local notation "q⟨" π ", " g ", " T "⟩" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (π).left g :
    StackInGroupoids.Hom (twoFibreProductStack (π).left g) (schemeStack T))
set_option quotPrecheck false in
local notation "πEt⟨" π ", " hC ", " hM "⟩" =>
  inducedEtaleRingedToposMorphism (π).left hM hC
set_option quotPrecheck false in
local notation "rEt⟨" C ", " π ", " g ", " hC ", " hM ", " T "⟩" =>
  inducedEtaleRingedToposMorphism r⟨C, π, g⟩ hC hXT⟨π, g, hC, hM, T⟩
set_option quotPrecheck false in
local notation "gEt⟨" g ", " hM ", " T "⟩" => inducedEtaleRingedToposMorphism g hM hT⟨T⟩
set_option quotPrecheck false in
local notation "qEt⟨" π ", " g ", " hC ", " hM ", " T "⟩" =>
  inducedEtaleRingedToposMorphism q⟨π, g, T⟩ hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩

/-- The comparison of the 2-fibre square as a module-sheaf iso is the inverse of the
canonical `modulePullbackSquareIso` for the ringed-topos composition and two-cell
comparisons of the stack morphisms. -/
theorem stackPullbackSquareIso_eq_modulePullbackSquareIso_symm
    {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) :
    stackPullbackSquareIso π hC hM T g =
      (CategoryTheory.Sheaf.modulePullbackSquareIso
        (R := RingEt[M.X]) (S := RingEt[C.X])
        (T := RingEt[schemeStack T]) (U := RingEt[XT⟨π, g⟩])
        πEt⟨π, hC, hM⟩ rEt⟨C, π, g, hC, hM, T⟩
        gEt⟨g, hM, T⟩ qEt⟨π, g, hC, hM, T⟩
        (etaleRingedToposCompositionIso (X := M.X) (Y := schemeStack T)
          (Z := XT⟨π, g⟩) g q⟨π, g, T⟩ hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩)
        (etaleRingedToposCompositionIso (X := M.X) (Y := C.X)
          (Z := XT⟨π, g⟩) (π).left r⟨C, π, g⟩ hM hC hXT⟨π, g, hC, hM, T⟩)
        (etaleRingedToposTwoCellIso (X := M.X) (Y := XT⟨π, g⟩)
          hM hXT⟨π, g, hC, hM, T⟩ (twoFibreProductComm.{0, 1} (π).left g))).symm := by
  rw [stackPullbackSquareIso_eq, CategoryTheory.Sheaf.modulePullbackSquareIso_eq]
  rw [HodgeAtoms.etaleModuleCompIso_eq, HodgeAtoms.etaleModuleCompIso_eq,
    HodgeAtoms.etaleModuleTwoIso_eq]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]

/-- The ordinary base-change comparison of the 2-fibre square is the module-level mate of
the pullback-square comparison for the ringed-topos composition and two-cell comparisons. -/
theorem stackOrdinaryBaseChange_eq_modulePullbackSquareMate
    {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) :
    stackOrdinaryBaseChange π hC hM T g =
      CategoryTheory.Sheaf.modulePullbackSquareMate
        (R := RingEt[M.X]) (S := RingEt[C.X])
        (T := RingEt[schemeStack T]) (U := RingEt[XT⟨π, g⟩])
        πEt⟨π, hC, hM⟩ rEt⟨C, π, g, hC, hM, T⟩
        gEt⟨g, hM, T⟩ qEt⟨π, g, hC, hM, T⟩
        (etaleRingedToposCompositionIso (X := M.X) (Y := schemeStack T)
          (Z := XT⟨π, g⟩) g q⟨π, g, T⟩ hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩)
        (etaleRingedToposCompositionIso (X := M.X) (Y := C.X)
          (Z := XT⟨π, g⟩) (π).left r⟨C, π, g⟩ hM hC hXT⟨π, g, hC, hM, T⟩)
        (etaleRingedToposTwoCellIso (X := M.X) (Y := XT⟨π, g⟩)
          hM hXT⟨π, g, hC, hM, T⟩ (twoFibreProductComm.{0, 1} (π).left g)) := by
  rw [stackOrdinaryBaseChange_eq, CategoryTheory.Sheaf.modulePullbackSquareMate_eq]
  dsimp only
  rw [← stackPullbackSquareIso_eq, stackPullbackSquareIso_eq_modulePullbackSquareIso_symm]
  rfl

/-- The derived base-change comparison of the 2-fibre square is the derived-adjunction
mate of the same `totalPullbackSquareIso` attached to the ringed-topos composition and
two-cell comparisons. -/
theorem dmDerivedBaseChangeComparison_eq_totalPullbackSquareIso_mate
    {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) :
    dmDerivedBaseChangeComparison (π).left g hC hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩ =
      mateEquiv
        (derivedPullbackDirectImageAdjunction (RingEt[M.X]) (RingEt[C.X]) πEt⟨π, hC, hM⟩).derivedAdj
        (derivedPullbackDirectImageAdjunction (RingEt[schemeStack T])
          (RingEt[XT⟨π, g⟩]) qEt⟨π, g, hC, hM, T⟩).derivedAdj
        (CategoryTheory.Sheaf.totalPullbackSquareIso
          (R := RingEt[M.X]) (S := RingEt[C.X])
          (T := RingEt[schemeStack T]) (U := RingEt[XT⟨π, g⟩])
          πEt⟨π, hC, hM⟩ rEt⟨C, π, g, hC, hM, T⟩
          gEt⟨g, hM, T⟩ qEt⟨π, g, hC, hM, T⟩
          (etaleRingedToposCompositionIso (X := M.X) (Y := schemeStack T)
            (Z := XT⟨π, g⟩) g q⟨π, g, T⟩ hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩)
          (etaleRingedToposCompositionIso (X := M.X) (Y := C.X)
            (Z := XT⟨π, g⟩) (π).left r⟨C, π, g⟩ hM hC hXT⟨π, g, hC, hM, T⟩)
          (etaleRingedToposTwoCellIso (X := M.X) (Y := XT⟨π, g⟩)
            hM hXT⟨π, g, hC, hM, T⟩ (twoFibreProductComm.{0, 1} (π).left g))).hom := by
  unfold dmDerivedBaseChangeComparison dmDerivedBaseChangeComparisonOfCell
  dsimp only
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ :=
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec
  rw [hcomp, hcomp]
  simp only [dmDerivedPullbackCompIso_eq, dmEtaleDerivedTwoMorphism_eq]
  rw [← CategoryTheory.Sheaf.totalPullbackSquareIso_eq]
  rfl

end HodgeAtoms.Stack
