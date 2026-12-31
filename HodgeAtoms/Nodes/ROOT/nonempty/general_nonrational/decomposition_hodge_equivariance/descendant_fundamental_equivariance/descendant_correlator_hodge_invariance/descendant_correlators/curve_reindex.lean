module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_family_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Genus zero is preserved by reindexing markings. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.GenusZero.reindex"]
theorem MarkedCurveFamily.GenusZero.reindex {T : Scheme.{u}} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {F : MarkedCurveFamily T n} (hF : F.GenusZero) :
    (F.reindex σ).GenusZero := by
  intro V f hf P' e he hm
  refine hF V f hf (P'.reindex σ.symm.toEmbedding) e he (fun j => ?_)
  have hj := hm (σ.symm j)
  rw [MarkedCurveFamily.reindex_marking, Equiv.apply_symm_apply] at hj
  exact hj

/-- Reindexing markings on the fibre of genus-zero marked curve families over a
fixed scheme. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveSections.reindexFibreFunctor"]
def MarkedCurveSections.reindexFibreFunctor {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) :
    (markedCurveFamilies n).obj ⟨op T⟩ ⥤ (markedCurveFamilies n).obj ⟨op T⟩ where
  obj X := ⟨⟨X.obj.of.reindex σ⟩, X.property.reindex σ⟩
  map φ := ObjectProperty.homMk
    ((Core.isoMk ((MarkedCurveFamily.reindexFunctor σ).mapIso φ.1.iso)).hom)
  map_id X := by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply MarkedCurveFamily.hom_ext
    rfl
  map_comp φ ψ := by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply MarkedCurveFamily.hom_ext
    rfl

/-- Reindexing markings on families with an extra section, transported through
the shrink-homs equivalence to the marked curve stack fibres. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveSections.reindexFamilyFunctor"]
def MarkedCurveSections.reindexFamilyFunctor {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) : MarkedCurveSections.Family n T ⥤
      MarkedCurveSections.Family n T :=
  ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩) ⋙
    MarkedCurveSections.reindexFibreFunctor σ T ⋙
    ShrinkHoms.functor ((markedCurveFamilies n).obj ⟨op T⟩)

/-- Reindexing markings on curves with an extra section: the family is reindexed,
the extra section point is unchanged. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveSections.reindexCurveFunctor"]
def MarkedCurveSections.reindexCurveFunctor {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) : MarkedCurveSections.Curve n T ⥤
      MarkedCurveSections.Curve n T where
  obj X := Functor.elementsMk _ ((MarkedCurveSections.reindexFamilyFunctor σ T).obj X.obj)
    X.val
  map {X Y} φ := ⟨(MarkedCurveSections.reindexFamilyFunctor σ T).map φ.hom, by
    have hfam : MarkedCurveSections.familyHom
        ((MarkedCurveSections.reindexFamilyFunctor σ T).map φ.hom) =
        MarkedCurveSections.familyHom φ.hom := by
      have step1 : (ShrinkHoms.inverse _).map
            ((MarkedCurveSections.reindexFamilyFunctor σ T).map φ.hom) =
          (MarkedCurveSections.reindexFibreFunctor σ T).map
            ((ShrinkHoms.inverse _).map φ.hom) :=
        shrinkHoms_inverse_map_functor_map _
      have step2 : ((MarkedCurveSections.reindexFibreFunctor σ T).map
            ((ShrinkHoms.inverse _).map φ.hom)).hom.iso.hom.1 =
          ((ShrinkHoms.inverse _).map φ.hom).hom.iso.hom.1 := rfl
      exact (congrArg (fun ψ => ψ.hom.iso.hom.1) step1).trans step2
    change (MarkedCurveSections.sections n T).map
        ((MarkedCurveSections.reindexFamilyFunctor σ T).map φ.hom) X.val = Y.val
    apply SplitEpi.ext
    apply InducedCategory.hom_ext
    change X.val.section_.hom ≫
      (MarkedCurveSections.familyHom
        ((MarkedCurveSections.reindexFamilyFunctor σ T).map φ.hom)).left.hom =
      Y.val.section_.hom
    rw [hfam]
    exact congrArg (fun s => s.section_.hom) φ.map_val⟩
  map_id X := Functor.Elements.hom_ext
    ((MarkedCurveSections.reindexFamilyFunctor σ T).map_id X.obj)
  map_comp φ ψ := Functor.Elements.hom_ext
    ((MarkedCurveSections.reindexFamilyFunctor σ T).map_comp φ.hom ψ.hom)

end HodgeAtoms.Stack
