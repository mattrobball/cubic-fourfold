module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.helpers_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.single_mate_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.family_base_change

public section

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

/-- For a proper flat family of curves over a Deligne--Mumford stack and a finite locally free
fibre-acyclic module `F`, invertibility of the ordinary base-change map at `F` along a morphism
from a scheme implies invertibility of the derived base-change map at `F` in every degree. -/
theorem isIso_derivedBaseChange_single_of_isIso_ordinary {C M : StackOver ℂₛ}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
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
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X)
    (hord : IsIso ((stackOrdinaryBaseChange π hC hM T g).app F)) (n : ℤ) :
    IsIso ((dmDerivedBaseChangeComparison π.left g hC hM (schemeStack_isDeligneMumford T)
        (dmStackFibreProduct_isDeligneMumford π.left g hC hM
          (schemeStack_isDeligneMumford T))).app
      ((DerivedCategory.singleFunctor (ModEt[C.X]) n).obj F)) := by
  let B : StackOver ℂₛ := ⟨schemeStack T, g.vcomp M.toBase⟩
  have hB : IsDeligneMumford B.X := schemeStack_isDeligneMumford T
  have h0 := stackPushforwardFiniteAndConcentrated π hC hM hProper hFlatFP hFibre F hF hFV
  have h1 := stackPushforwardFiniteAndConcentrated (pulledFamily π (B := B) g)
    (dmStackFibreProduct_isDeligneMumford π.left g hC hM hB) hB
    (isProperStack_pulledFamily π (B := B) g hProper)
    (isRepresentableWith_pulledFamily π (B := B) g hFlatFP)
    (pulledFamily_fibre π (B := B) g hFibre) _
    (pulledFamily_pullback_finite π (B := B) hC hM hB F hF g)
    (stackFibreAcyclic_pulledFamily π (B := B) hC hM hB F hF hFV g)
  rw [stackOrdinaryBaseChange_eq_modulePullbackSquareMate] at hord
  rw [dmDerivedBaseChangeComparison_eq_totalPullbackSquareIso_mate]
  rw [pulledFamily_left] at h1
  let := fun {X Y : StackInGroupoids.{0}} (h : StackInGroupoids.Hom Y X)
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) =>
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (inducedEtaleRingedToposMorphism h hX hY)).choose
  exact isIso_derivedSquareMate_single_of_finiteLocallyFree
    _ _ _ _ _ _ _ F hF h0.1 hord h0.2 h1.2 n

end HodgeAtoms.Stack
