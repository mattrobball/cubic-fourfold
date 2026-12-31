module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.fibre_iso.cohomology_iso
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The genus-zero hypothesis makes the first cohomology of the structure sheaf vanish. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology.structure_h1"]
theorem genusZeroCurve_structure_sheaf_h1_vanishing
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K))) :
    Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) := by
  classical
  have hcomp : Limits.pullback.fst (X ↘ Spec (.of K)) (𝟙 (Spec (.of K))) ≫
        (X ↘ Spec (.of K)) =
      Limits.pullback.snd (X ↘ Spec (.of K)) (𝟙 (Spec (.of K))) := by
    rw [← Category.comp_id (Limits.pullback.snd (X ↘ Spec (.of K)) (𝟙 (Spec (.of K))))]
    exact Limits.pullback.condition
  letI : (Limits.pullback (X ↘ Spec (.of K)) (𝟙 (Spec (.of K)))).Over (Spec (.of K)) :=
    ⟨Limits.pullback.snd (X ↘ Spec (.of K)) (𝟙 (Spec (.of K)))⟩
  haveI : (asIso (Limits.pullback.fst (X ↘ Spec (.of K)) (𝟙 (Spec (.of K))))).hom.IsOver
      (Spec (.of K)) := ⟨by
    show (Limits.pullback.fst (X ↘ Spec (.of K)) (𝟙 (Spec (.of K)))) ≫ (X ↘ Spec (.of K)) =
      Limits.pullback.snd (X ↘ Spec (.of K)) (𝟙 (Spec (.of K)))
    exact hcomp⟩
  obtain ⟨e1⟩ := nonempty_cohomology_trivial_linearEquiv_of_iso K
    (asIso (Limits.pullback.fst (X ↘ Spec (.of K)) (𝟙 (Spec (.of K))))) 1
  rw [InvertibleSheaf.trivial_obj, InvertibleSheaf.trivial_obj] at e1
  letI := Scheme.Modules.cohomologyBaseModule K
    (Limits.pullback (X ↘ Spec (.of K)) (𝟙 (Spec (.of K)))) (SheafOfModules.free PUnit) 1
  letI := Scheme.Modules.cohomologyBaseModule K
    (Limits.pullback (X ↘ Spec (.of K)) (𝟙 (Spec (.of K))))
    (SheafOfModules.unit (Limits.pullback (X ↘ Spec (.of K)) (𝟙 (Spec (.of K)))).ringCatSheaf) 1
  letI := Scheme.Modules.cohomologyBaseModule K X
    (SheafOfModules.free PUnit) 1
  letI := Scheme.Modules.cohomologyBaseModule K X
    (SheafOfModules.unit X.ringCatSheaf) 1
  have eu1 := Scheme.Modules.cohomologyBaseLinearEquivOfIso K
    (TauCeti.SheafOfModules.freePUnitIsoUnit
      (Limits.pullback (X ↘ Spec (.of K)) (𝟙 (Spec (.of K)))).ringCatSheaf) 1
  have eu2 := Scheme.Modules.cohomologyBaseLinearEquivOfIso K
    (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf) 1
  have transport : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B]
      [Module K A] [Module K B] (e : A ≃ₗ[K] B),
      Subsingleton A → Subsingleton B := by
    intro A B _ _ _ _ e h
    haveI := h
    exact ⟨fun a b ↦ by
      have hh := congrArg e (Subsingleton.elim (e.symm a) (e.symm b))
      simpa using hh⟩
  exact transport eu2 (transport e1 (transport eu1.symm
    (hgenus.cohomology_fiber K (𝟙 (Spec (.of K))))))

end HodgeAtoms
