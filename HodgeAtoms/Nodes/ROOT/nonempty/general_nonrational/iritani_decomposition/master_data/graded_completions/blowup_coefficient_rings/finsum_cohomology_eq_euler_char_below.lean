module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Degree
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import TauCeti.Algebra.Category.ModuleCat.Finrank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- On a proper scheme of dimension at most one over a field, the alternating sum over all degrees
of the dimensions of the cohomology groups of any sheaf of modules, in the StacksFrontier form, is
the degree-two truncated Euler characteristic in the TauCeti form. -/
theorem finsum_cohomologyOverField_eq_eulerCharBelow {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hdim : topologicalKrullDim X ≤ 1)
    (M : X.Modules) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k
      (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M n) : ℤ)) =
      Scheme.Modules.eulerCharBelow k X M 2 := by
  have scalarEndo_eq : ∀ (M : X.Modules) (r : Γ(X, ⊤)),
      Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo M r = M.globalSectionsSmul r := by
    intro M r
    ext U s
    simp only [Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo, Scheme.Modules.globalSectionsSmul_app]
    rfl
  have fieldScalar_eq : ∀ a : k,
      Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (X ↘ Spec (.of k)) a =
        Scheme.Modules.baseRingToGlobalSections k X a := by
    intro a
    have happ : (X ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp) = (X ↘ Spec (.of k)).appTop :=
      (congrArg (fun φ : Γ(X, (X ↘ Spec (.of k)) ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens)) ⟶ Γ(X, ⊤) ↦
        (X ↘ Spec (.of k)).app ⊤ ≫ φ)
        (X.presheaf.map_id (op (⊤ : X.Opens)))).trans (Category.comp_id _)
    simp only [Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar,
      Scheme.Modules.baseRingToGlobalSections_apply, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [happ]
  let eH1 : ∀ M : X.Modules, (Stacks.Hgroup X.ringCatSheaf ⊤ 1 M : Type u) ≃+
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 1 := fun M =>
    (((Stacks.AlgebraicGeometry.hgroupNatIso (X := X) ⊤ 0).app M).addCommGroupIsoToAddEquiv).trans
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso M 1).addCommGroupIsoToAddEquiv)
  have eH1_map : ∀ (M : X.Modules) (φ : M ⟶ M) (y : Stacks.Hgroup X.ringCatSheaf ⊤ 1 M),
      eH1 M ((Stacks.Hfunctor X.ringCatSheaf ⊤ 1).map φ y) =
        (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor X 1).map φ (eH1 M y) := by
    intro M φ y
    have h1 := CategoryTheory.NatTrans.naturality_apply
      (Stacks.AlgebraicGeometry.hgroupNatIso (X := X) ⊤ 0).hom φ y
    have h2 := AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap
      (X := X) (M := M) (N := M) φ 1
      (((Stacks.AlgebraicGeometry.hgroupNatIso (X := X) ⊤ 0).app M).hom y)
    exact (congrArg _ h1).trans h2
  have key1 : ∀ M : X.Modules,
      Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M 1) =
        Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 1) := by
    intro M
    let eLin : Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M 1 ≃ₗ[k]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 1 :=
      { toAddEquiv := (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (X ↘ Spec (.of k)) M 1).trans (eH1 M)
        map_smul' := fun a x => by
          have hφ : Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo M
              (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (X ↘ Spec (.of k)) a) =
              M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X a) := by
            rw [scalarEndo_eq, fieldScalar_eq]
          have step1 : (eH1 M) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (X ↘ Spec (.of k)) M 1 (a • x)) =
              (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor X 1).map
                (M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X a))
                ((eH1 M) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (X ↘ Spec (.of k)) M 1 x)) := by
            rw [Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup_smul, hφ]
            exact eH1_map M _ _
          change (eH1 M) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (X ↘ Spec (.of k)) M 1 (a • x)) =
            a • ((eH1 M) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (X ↘ Spec (.of k)) M 1 x))
          rw [step1, ← AlgebraicGeometry.Scheme.Modules.cohomology_smul,
            ← AlgebraicGeometry.Scheme.Modules.base_smul_cohomology] }
    exact eLin.finrank_eq
  have key0 : ∀ M : X.Modules,
      Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M 0) =
        Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 0) := by
    intro M
    let eΓ : (↑((Stacks.AlgebraicGeometry.restrictScalarsOverBase k (X ↘ Spec (.of k))).obj
          ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).obj M)) : Type u) ≃ₗ[k] Γ(M, ⊤) :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun a s => by
          show (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (X ↘ Spec (.of k)) a) • s =
            (Scheme.Modules.baseRingToGlobalSections k X a) • s
          rw [fieldScalar_eq] }
    rw [(AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv k X M).finrank_eq,
      ← eΓ.finrank_eq]
    exact (Stacks.AlgebraicGeometry.cohomologyOverFieldZeroLinearIso k (X ↘ Spec (.of k)) M).toLinearEquiv.finrank_eq
  have hzero : ∀ (M : X.Modules) (n : ℕ), 1 < n →
      Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M n) = 0 := by
    intro M n hn
    exact ModuleCat.finrank_eq_zero_of_isZero
      (Stacks.AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le k (X ↘ Spec (.of k)) M
        (d := 1) (i := n) hdim hn)
  have hsupp : ∀ M : X.Modules,
      Function.support (fun n : ℕ => (-1 : ℤ) ^ n *
        (Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M n) : ℤ)) ⊆
        ({0, 1} : Finset ℕ) := by
    intro M n hn
    by_contra hmem
    have hn2 : 1 < n := by
      by_contra hle
      have hle1 : n ≤ 1 := by omega
      interval_cases n <;> simp_all
    apply hn
    simp [hzero M n hn2]
  rw [finsum_eq_sum_of_support_subset _ (hsupp M)]
  simp only [Finset.sum_pair (show (0 : ℕ) ≠ 1 by norm_num)]
  erw [Scheme.Modules.eulerCharBelow_two, key0 M, key1 M]
  simp
  ring

end HodgeAtoms.BlowupCoefficientRings
