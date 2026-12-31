module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.two_term_retract
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.flf_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A retract in the derived category of sheaves of modules on a Deligne-Mumford stack of a
perfect complex of amplitude `[-1, 0]` is again perfect of amplitude `[-1, 0]`. -/
theorem perfectAmplitudeComplex_of_retract {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    {E M : DerivedCategory (DifferentialStackModules X)} (ρ : Retract M E)
    (h : PerfectAmplitudeComplex X hX E) :
    PerfectAmplitudeComplex X hX M := by
  obtain ⟨ι, V, v, hetale, hjoint, hlocal⟩ := h
  refine ⟨ι, V, v, hetale, hjoint, fun j => ?_⟩
  obtain ⟨hVj, instV, P, hzero, hfree, ⟨k⟩⟩ := hlocal j
  letI : HasDerivedCategory.{u + 1} (DifferentialStackModules (schemeStack (V j))) := instV
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)
  haveI : (SheafOfModules.isFiniteLocallyFree R).IsClosedUnderIsomorphisms := by
    refine ⟨fun {A B} e hA => ?_⟩
    have hA' := (ObjectProperty.prop_inf_iff (SheafOfModules.isLocallyFree R)
      (SheafOfModules.isFinitePresentation R) A).mp hA
    exact (ObjectProperty.prop_inf_iff (SheafOfModules.isLocallyFree R)
      (SheafOfModules.isFinitePresentation R) B).mpr
      ⟨(SheafOfModules.isLocallyFree R).prop_of_iso e hA'.1,
        (SheafOfModules.isFinitePresentation R).prop_of_iso e hA'.2⟩
  let ρj : Retract ((dmStackDerivedPullback (v j) hX hVj).obj M)
      (DerivedCategory.Q.obj P) :=
    { i := (dmStackDerivedPullback (v j) hX hVj).map ρ.i ≫ k.hom
      r := k.inv ≫ (dmStackDerivedPullback (v j) hX hVj).map ρ.r
      retract := by
        have hmap : (dmStackDerivedPullback (v j) hX hVj).map ρ.i ≫
            (dmStackDerivedPullback (v j) hX hVj).map ρ.r =
              (dmStackDerivedPullback (v j) hX hVj).map (ρ.i ≫ ρ.r) :=
          ((dmStackDerivedPullback (v j) hX hVj).map_comp ρ.i ρ.r).symm
        calc ((dmStackDerivedPullback (v j) hX hVj).map ρ.i ≫ k.hom) ≫
              (k.inv ≫ (dmStackDerivedPullback (v j) hX hVj).map ρ.r)
            = (dmStackDerivedPullback (v j) hX hVj).map ρ.i ≫
                (k.hom ≫ k.inv) ≫ (dmStackDerivedPullback (v j) hX hVj).map ρ.r := by
              simp only [Category.assoc]
          _ = (dmStackDerivedPullback (v j) hX hVj).map ρ.i ≫
                (dmStackDerivedPullback (v j) hX hVj).map ρ.r := by
              rw [k.hom_inv_id, Category.id_comp]
          _ = (dmStackDerivedPullback (v j) hX hVj).map (ρ.i ≫ ρ.r) := hmap
          _ = (dmStackDerivedPullback (v j) hX hVj).map (𝟙 M) := by rw [ρ.retract]
          _ = 𝟙 ((dmStackDerivedPullback (v j) hX hVj).obj M) :=
              (dmStackDerivedPullback (v j) hX hVj).map_id M }
  obtain ⟨N, hNzero, hNfree, ⟨eN⟩⟩ :=
    HodgeAtoms.exists_twoTerm_of_retract (Fl := SheafOfModules.isFiniteLocallyFree R)
      (hext := fun S hS h1 h3 =>
        HodgeAtoms.isFiniteLocallyFree_of_shortExact
          (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor) (S := S) hS h1 h3)
      (hret := fun {A B} ρ' hB => isFiniteLocallyFree_of_retract_dm hVj ρ' hB)
      P hzero hfree ρj
  exact ⟨hVj, instV, N, hNzero, hNfree, ⟨eN⟩⟩

end HodgeAtoms
