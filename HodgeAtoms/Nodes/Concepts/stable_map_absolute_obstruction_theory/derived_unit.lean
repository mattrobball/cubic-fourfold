module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.degree_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.nodal_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.push_unit
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.unit_acyclic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public section

open CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0


/-- The structure module of a family with nodal charts and proper genus-zero
geometric fibres pushes forward to the structure module in degree zero. -/
theorem derivedUnitIsoOfNodal {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hc : hasAffineNodalSchemeCharts π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    : Nonempty ((single₀[M.X]).obj (SheafOfModules.unit (Oet[M.X])) ≅
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj
          ((single₀[C.X]).obj (SheafOfModules.unit (Oet[C.X])))) := by
  obtain ⟨hp, hf⟩ := nodalSchemeCharts_proper_flat_fp π.left hC hM hc
  have := etaleSite_hasBinaryProducts C.X hC
  have hfree : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) (SheafOfModules.unit (Oet[C.X])) :=
    (SheafOfModules.isFiniteLocallyFree (Oet[C.X])).prop_of_iso
      SheafOfModules.freePUnitIso
        ⟨inferInstanceAs (SheafOfModules.free (R := Oet[C.X]) PUnit.{2}).IsLocallyFree,
          TauCeti.SheafOfModules.isFinitePresentation_free PUnit.{2}⟩
  have hv := (stackPushforwardFiniteAndConcentrated π hC hM hp hf hFibre _ hfree
    (stackFibreAcyclic_unit π hC hM)).2
  obtain ⟨e⟩ := directImage_unit_of_ringMap π.left hM hC
    (structureSheafRingMap_bijective_of_nodal_charts π.left hM hC hc)
  obtain ⟨i, _⟩ := stackDegreeZeroIsoFamily π hC hM
  exact ⟨(single₀[M.X]).mapIso e ≪≫ i _ hv⟩

end HodgeAtoms.Stack
