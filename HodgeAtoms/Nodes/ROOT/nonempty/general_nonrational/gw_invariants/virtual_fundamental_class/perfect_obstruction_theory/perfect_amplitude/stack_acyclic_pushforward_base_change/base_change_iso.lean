module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.derived_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.helpers_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.single_mate_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.vanishing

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
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0
set_option quotPrecheck false in
local notation "hT⟨" T "⟩" => schemeStack_isDeligneMumford T
set_option quotPrecheck false in
local notation "XT⟨" π ", " g "⟩" => twoFibreProductStack (π).left g
set_option quotPrecheck false in
local notation "hXT⟨" π ", " g ", " hC ", " hM ", " T "⟩" =>
  dmStackFibreProduct_isDeligneMumford (π).left g hC hM hT⟨T⟩
set_option quotPrecheck false in
local notation "dBC⟨" C ", " π ", " g ", " hC ", " hM ", " T "⟩" =>
  dmDerivedBaseChangeComparison (π).left g hC hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩

/-- For a proper flat finitely presented representable family of curves over a
Deligne--Mumford stack, a finite locally free fibre-acyclic module `F` and a morphism
`g` from a scheme `T`, the ordinary base-change comparison at `F` and the derived
base-change comparison at `F` placed in each integer degree are isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.stack_base_change_comparison_is_iso"]
theorem stackBaseChangeComparisonIsIso {C M : StackOver ℂₛ}
    (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F)
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) :
    IsIso ((stackOrdinaryBaseChange π hC hM T g).app F) ∧
      ∀ n : ℤ, IsIso ((dBC⟨C, π, g, hC, hM, T⟩).app
        ((DerivedCategory.singleFunctor (ModEt[C.X]) n).obj F)) := by
  have hD := isIso_derivedBaseChange_single π hC hM hProper hFlatFP hFibre F hF hFV T g
  refine ⟨?_, hD⟩
  -- The ordinary map follows from the derived map in degree zero.
  let := fun {X Y : StackInGroupoids.{0}} (h : StackInGroupoids.Hom Y X)
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) =>
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (inducedEtaleRingedToposMorphism h hX hY)).choose
  let := fun {X Y : StackInGroupoids.{0}} (h : StackInGroupoids.Hom Y X)
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) =>
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism h hX hY)).right_adjoint_additive
  have h0 := stackPushforwardFiniteAndConcentrated π hC hM hProper hFlatFP hFibre F hF hFV
  have h1 := stackPushforwardFiniteAndConcentrated_snd π hC hM hProper hFlatFP hFibre F hF
    hFV T g (schemeStack_isDeligneMumford T)
    (dmStackFibreProduct_isDeligneMumford π.left g hC hM (schemeStack_isDeligneMumford T))
  have h := hD 0
  rw [dmDerivedBaseChangeComparison_eq_totalPullbackSquareIso_mate] at h
  rw [stackOrdinaryBaseChange_eq_modulePullbackSquareMate]
  exact HodgeAtoms.isIso_modulePullbackSquareMate_of_derived
    _ _ _ _ _ _ _ F hF h0.1 h0.2 h1.2 h

end HodgeAtoms.Stack
