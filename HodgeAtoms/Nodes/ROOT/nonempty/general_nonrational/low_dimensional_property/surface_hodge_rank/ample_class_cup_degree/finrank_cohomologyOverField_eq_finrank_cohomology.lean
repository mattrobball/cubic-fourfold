module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The dimension over `k` of the `i`th cohomology group over the field agrees with the
dimension of the native sheaf cohomology group. -/
@[blueprint "finrank_cohomologyOverField_eq_finrank_cohomology"]
theorem finrank_cohomologyOverField_eq_finrank_cohomology.{u}
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (M : Y.Modules) (i : ℕ) :
    Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M i) =
      Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i) := by
  have scalarEndo_eq : ∀ (M : Y.Modules) (r : Γ(Y, ⊤)),
      Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo M r = M.globalSectionsSmul r := by
    intro M r
    ext U s
    simp only [Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo,
      AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_app]
    rfl
  have fieldScalar_eq : ∀ a : k,
      Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (Y ↘ Spec (.of k)) a =
        AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections k Y a := by
    intro a
    have happ : (Y ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp) = (Y ↘ Spec (.of k)).appTop :=
      (congrArg (fun φ : Γ(Y, (Y ↘ Spec (.of k)) ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens)) ⟶ Γ(Y, ⊤) ↦
        (Y ↘ Spec (.of k)).app ⊤ ≫ φ)
        (Y.presheaf.map_id (Opposite.op (⊤ : Y.Opens)))).trans (Category.comp_id _)
    simp only [Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar,
      AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply,
      CommRingCat.hom_comp, RingHom.comp_apply]
    rw [happ]
  have key_succ : ∀ (n : ℕ) (M : Y.Modules),
      Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M (n + 1)) =
        Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M (n + 1)) := by
    intro n M
    let eH : (Stacks.Hgroup Y.ringCatSheaf ⊤ (n + 1) M : Type u) ≃+
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M (n + 1) :=
      (((Stacks.AlgebraicGeometry.hgroupNatIso (X := Y) ⊤ n).app M).addCommGroupIsoToAddEquiv).trans
        ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso
          M (n + 1)).addCommGroupIsoToAddEquiv)
    have eH_map : ∀ (φ : M ⟶ M) (y : Stacks.Hgroup Y.ringCatSheaf ⊤ (n + 1) M),
        eH ((Stacks.Hfunctor Y.ringCatSheaf ⊤ (n + 1)).map φ y) =
          (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor Y (n + 1)).map φ (eH y) := by
      intro φ y
      have h1 := CategoryTheory.NatTrans.naturality_apply
        (Stacks.AlgebraicGeometry.hgroupNatIso (X := Y) ⊤ n).hom φ y
      have h2 := AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap
        (X := Y) (M := M) (N := M) φ (n + 1)
        (((Stacks.AlgebraicGeometry.hgroupNatIso (X := Y) ⊤ n).app M).hom y)
      exact (congrArg _ h1).trans h2
    let eLin : Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M (n + 1) ≃ₗ[k]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M (n + 1) :=
      { toAddEquiv :=
          (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (Y ↘ Spec (.of k)) M (n + 1)).trans
            (eH)
        map_smul' := fun a x => by
          have hφ : Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo M
              (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (Y ↘ Spec (.of k)) a) =
              M.globalSectionsSmul
                (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections k Y a) := by
            rw [scalarEndo_eq, fieldScalar_eq]
          have step1 : eH (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup
                k (Y ↘ Spec (.of k)) M (n + 1) (a • x)) =
              (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor Y (n + 1)).map
                (M.globalSectionsSmul
                  (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections k Y a))
                (eH (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup
                  k (Y ↘ Spec (.of k)) M (n + 1) x)) := by
            rw [Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup_smul, hφ]
            exact eH_map _ _
          change eH (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup
                k (Y ↘ Spec (.of k)) M (n + 1) (a • x)) =
              a • (eH (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup
                k (Y ↘ Spec (.of k)) M (n + 1) x))
          rw [step1, ← AlgebraicGeometry.Scheme.Modules.cohomology_smul,
            ← AlgebraicGeometry.Scheme.Modules.base_smul_cohomology] }
    exact eLin.finrank_eq
  have key0 : Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M 0) =
      Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 0) := by
    let eΓ : (↑((Stacks.AlgebraicGeometry.restrictScalarsOverBase k (Y ↘ Spec (.of k))).obj
          ((SheafOfModules.evaluation Y.ringCatSheaf
            (Opposite.op (⊤ : Y.Opens))).obj M)) : Type u) ≃ₗ[k] Γ(M, ⊤) :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun a s => by
          show (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (Y ↘ Spec (.of k)) a) • s =
            (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections k Y a) • s
          rw [fieldScalar_eq] }
    rw [(AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv k Y M).finrank_eq,
      ← eΓ.finrank_eq]
    exact (Stacks.AlgebraicGeometry.cohomologyOverFieldZeroLinearIso k (Y ↘ Spec (.of k)) M).toLinearEquiv.finrank_eq
  cases i with
  | zero => exact key0
  | succ n => exact key_succ n M

end HodgeAtoms
