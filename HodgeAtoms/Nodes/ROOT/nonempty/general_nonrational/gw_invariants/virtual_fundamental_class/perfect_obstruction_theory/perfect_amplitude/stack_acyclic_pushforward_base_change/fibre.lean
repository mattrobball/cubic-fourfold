module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonCanonical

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

/-- A finite locally free module on the small etale site of `C` is fibre-acyclic for
`pi` when its pullback to every geometric fibre scheme has a finite locally free Zariski
model with vanishing cohomology in positive degrees. -/
def StackFibreAcyclic {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) (F : ModEt[C.X]) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X)
    (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
      (e : R.space ≅ yoneda.obj D),
      e.hom ≫ yoneda.map d = R.toBase → IsProper d → topologicalKrullDim D ≤ 1 →
      IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)) →
      let ι : StackInGroupoids.Hom (schemeStack D) C.X :=
        (HodgeAtoms.Stack.ofPresheafHom e.symm.hom :
          (schemeStack D).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space) ≫
          R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left s
      ∃ N : D.Modules, Scheme.Modules.isFiniteLocallyFree D N ∧
        Nonempty ((Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D).1
            (RingEt[schemeStack D]) (etaleZariskiRingedToposMorphism D)).obj
              ((nativeZariskiModuleLift D).obj N) ≅
          (Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack D])
            (inducedEtaleRingedToposMorphism ι hC (schemeStack_isDeligneMumford D))).obj F) ∧
        ∀ i : ℕ, 1 ≤ i → Subsingleton (Scheme.Modules.Cohomology N i)

/-- Unfolding of `StackFibreAcyclic`. -/
theorem stackFibreAcyclic_iff {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) (F : ModEt[C.X]) :
    StackFibreAcyclic π hC hM F ↔
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X)
    (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
      (e : R.space ≅ yoneda.obj D),
      e.hom ≫ yoneda.map d = R.toBase → IsProper d → topologicalKrullDim D ≤ 1 →
      IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)) →
      let ι : StackInGroupoids.Hom (schemeStack D) C.X :=
        (HodgeAtoms.Stack.ofPresheafHom e.symm.hom :
          (schemeStack D).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space) ≫
          R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left s
      ∃ N : D.Modules, Scheme.Modules.isFiniteLocallyFree D N ∧
        Nonempty ((Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D).1
            (RingEt[schemeStack D]) (etaleZariskiRingedToposMorphism D)).obj
              ((nativeZariskiModuleLift D).obj N) ≅
          (Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack D])
            (inducedEtaleRingedToposMorphism ι hC (schemeStack_isDeligneMumford D))).obj F) ∧
        ∀ i : ℕ, 1 ≤ i → Subsingleton (Scheme.Modules.Cohomology N i) :=
  Iff.rfl

end HodgeAtoms.Stack
