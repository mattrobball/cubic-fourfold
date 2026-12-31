module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_presentation_of_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The derived dual of a two-term complex of finite locally free modules in degrees zero and
one, read over the structure sheaf, has étale local perfect presentations in degrees minus one
and zero. -/
@[blueprint "etale_local_perfect_presentation_of_two_term_derived_dual"]
theorem etaleLocalPerfectPresentation_derivedDual
    (M : StackInGroupoids.{u}) (hM : IsDeligneMumford M)
    {A B : DifferentialStackModules M} (δ : A ⟶ B)
    (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) A)
    (hB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) B)
    (K : Der[M]) (eKD : K ≅ DerivedCategory.Q.obj
      (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide))) :
    letI := (derivedSheafMonoidalClosed (Ret[M])).some
    etaleLocalPerfectPresentation M.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence M hM).inverse.obj ((ihom K).obj (𝟙_ Der[M]))) (-1) 0 := by
  letI mc₁ : MonoidalClosed Der[M] := (derivedSheafMonoidalClosed (Ret[M])).some
  let Dc := HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)
  have hD0 : ∀ i : ℤ, (i < 0 ∨ 1 < i) → IsZero (Dc.X i) := fun i hi =>
    HomologicalComplex.isZero_double_X δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide) i
      (by omega) (by omega)
  have hDf : ∀ i : ℤ, 0 ≤ i → i ≤ 1 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (Ret[M])) (Dc.X i) := by
    intro i h1 h2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
        (HomologicalComplex.doubleXIso₀ δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)).symm
        hA
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
        (HomologicalComplex.doubleXIso₁ δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)
          (by decide)).symm hB
  have hDz : ∀ n : ℤ, (n < -1 ∨ 0 < n) → IsZero
      (((sheafCochainDual (Ret[M])).obj (Opposite.op Dc)).X n) := by
    intro n hn
    have hz : IsZero (Dc.X (-n)) := hD0 (-n) (by omega)
    have hihom : IsZero ((ihom (Dc.X (-n))).obj (𝟙_ (DifferentialStackModules M))) := by
      rw [IsZero.iff_id_eq_zero]
      apply MonoidalClosed.uncurry_injective
      exact ((tensorRight _).map_isZero hz).eq_of_src _ _
    exact hihom.of_iso (CochainComplex.scaleDifferentialXIso _ (fun k => (k + 1).negOnePow) n)
  have hDfree : ∀ n : ℤ, -1 ≤ n → n ≤ 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (Ret[M]))
      (((sheafCochainDual (Ret[M])).obj (Opposite.op Dc)).X n) := by
    intro n h1 h2
    have hf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) (Dc.X (-n)) :=
      hDf (-n) (by omega) (by omega)
    have : HasPullbacks (AlgebraicSpaceEtaleObject M.toSchPseudofunctor) :=
      etaleSite_hasPullbacks _
    have : (Dc.X (-n)).IsLocallyFree := hf.1
    have : (Dc.X (-n)).IsFinitePresentation := hf.2
    exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
      (CochainComplex.scaleDifferentialXIso _ (fun k => (k + 1).negOnePow) n).symm
      (SheafOfModules.isFiniteLocallyFree_ihom_unit (Dc.X (-n)))
  have : HasPullbacks (AlgebraicSpaceEtaleObject M.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have hD := derivedSheafDual_of_bounded_finite_locally_free (Ret[M]) Dc 0 1 hD0 hDf
  let eAdj := (((derivedSheafMonoidalClosedData (Ret[M])).closed
    (DerivedCategory.Q.obj Dc)).adj.rightAdjointUniq
      (mc₁.closed (DerivedCategory.Q.obj Dc)).adj).app (𝟙_ Der[M])
  have eE : (ihom K).obj (𝟙_ Der[M]) ≅ DerivedCategory.Q.obj
      ((sheafCochainDual (Ret[M])).obj (Opposite.op Dc)) :=
    ((MonoidalClosed.internalHom.flip).obj (𝟙_ Der[M])).mapIso eKD.symm.op ≪≫ eAdj.symm ≪≫ hD
  exact etaleLocalPerfectPresentation_of_finiteLocallyFree_complex M hM
    ((sheafCochainDual (Ret[M])).obj (Opposite.op Dc)) (-1) 0 hDz hDfree _ ⟨eE⟩

/-- The derived dual of an object quasi-isomorphic to a two-term complex of finite locally
free modules in degrees zero and one is isomorphic to the derived dual complex. -/
theorem derivedDualIso_twoTermComplex
    (M : StackInGroupoids.{u})
    {A B : DifferentialStackModules M} (δ : A ⟶ B)
    (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) A)
    (hB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) B)
    (K : Der[M]) (eKD : K ≅ DerivedCategory.Q.obj
      (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide))) :
    letI := (derivedSheafMonoidalClosed (Ret[M])).some
    Nonempty ((ihom K).obj (𝟙_ Der[M]) ≅ DerivedCategory.Q.obj
      ((sheafCochainDual (Ret[M])).obj (Opposite.op
        (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide))))) := by
  letI mc₁ : MonoidalClosed Der[M] := (derivedSheafMonoidalClosed (Ret[M])).some
  let Dc := HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)
  have hD0 : ∀ i : ℤ, (i < 0 ∨ 1 < i) → IsZero (Dc.X i) := fun i hi =>
    HomologicalComplex.isZero_double_X δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide) i
      (by omega) (by omega)
  have hDf : ∀ i : ℤ, 0 ≤ i → i ≤ 1 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (Ret[M])) (Dc.X i) := by
    intro i h1 h2
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
        (HomologicalComplex.doubleXIso₀ δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)).symm
        hA
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
        (HomologicalComplex.doubleXIso₁ δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)
          (by decide)).symm hB
  have hD := derivedSheafDual_of_bounded_finite_locally_free (Ret[M]) Dc 0 1 hD0 hDf
  let eAdj := (((derivedSheafMonoidalClosedData (Ret[M])).closed
    (DerivedCategory.Q.obj Dc)).adj.rightAdjointUniq
      (mc₁.closed (DerivedCategory.Q.obj Dc)).adj).app (𝟙_ Der[M])
  have eE : (ihom K).obj (𝟙_ Der[M]) ≅ DerivedCategory.Q.obj
      ((sheafCochainDual (Ret[M])).obj (Opposite.op Dc)) :=
    ((MonoidalClosed.internalHom.flip).obj (𝟙_ Der[M])).mapIso eKD.symm.op ≪≫ eAdj.symm ≪≫ hD
  exact ⟨eE⟩

/-- The dual comparison of a monoidal functor, followed by the dual of an inverse base change,
is invertible at an object quasi-isomorphic to a two-term complex of finite locally free
modules. -/
@[blueprint "is_iso_dual_comparison_of_two_term_complex"]
theorem isIso_dualComparison_of_two_term
    (M : StackInGroupoids.{u})
    {A B : DifferentialStackModules M} (δ : A ⟶ B)
    (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) A)
    (hB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) B)
    (hM : IsDeligneMumford M) (K : Der[M]) (eKD : K ≅ DerivedCategory.Q.obj
      (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)))
    {D : Type*} [Category D] [MonoidalCategory D] [MonoidalClosed D] :
    letI := (derivedSheafMonoidalClosed (Ret[M])).some
    ∀ (F : Der[M] ⥤ D) [F.Monoidal] (KT : D) (bc : F.obj K ⟶ KT) [IsIso bc],
      IsIso (monoidalInternalDualComparison F K ≫
        (MonoidalClosed.pre (inv bc)).app (𝟙_ D)) := by
  intro F _ KT bc _
  letI : MonoidalClosed Der[M] := (derivedSheafMonoidalClosed (Ret[M])).some
  have : HasPullbacks (AlgebraicSpaceEtaleObject M.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have hD0 : ∀ i : ℤ, (i < 0 ∨ 1 < i) → IsZero ((HomologicalComplex.double δ
      (show (ComplexShape.up ℤ).Rel 0 1 from by decide)).X i) := fun i hi =>
    HomologicalComplex.isZero_double_X δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide) i
      (by omega) (by omega)
  have hDf : ∀ i : ℤ, 0 ≤ i → i ≤ 1 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (Ret[M])) ((HomologicalComplex.double δ
        (show (ComplexShape.up ℤ).Rel 0 1 from by decide)).X i) := by
    intro i h1 h2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
        (HomologicalComplex.doubleXIso₀ δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)).symm
        hA
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
        (HomologicalComplex.doubleXIso₁ δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)
          (by decide)).symm hB
  obtain ⟨p⟩ := derivedQ_exactPairing_of_bounded_finite_locally_free (Ret[M])
    (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)) 0 1 hD0 hDf
  letI := p
  letI pK := exactPairingCongr (Iso.refl (DerivedCategory.Q.obj
    ((sheafCochainDual (Ret[M])).obj (Opposite.op (HomologicalComplex.double δ
      (show (ComplexShape.up ℤ).Rel 0 1 from by decide)))))) eKD
  have := monoidalInternalDualComparison_isIso F K (DerivedCategory.Q.obj
    ((sheafCochainDual (Ret[M])).obj (Opposite.op (HomologicalComplex.double δ
      (show (ComplexShape.up ℤ).Rel 0 1 from by decide)))))
  have : IsIso (MonoidalClosed.pre (inv bc)) :=
    inferInstanceAs (IsIso (MonoidalClosed.internalHom.map (inv bc).op))
  infer_instance

/-- The sheaf cochain dual of a two-term complex of finite locally free modules in degrees
zero and one vanishes outside degrees minus one and zero, and is finite locally free in
degrees minus one and zero. -/
theorem sheafCochainDual_double_bounds
    (M : StackInGroupoids.{u})
    {A B : DifferentialStackModules M} (δ : A ⟶ B)
    (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) A)
    (hB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) B) :
    (∀ n : ℤ, (n < -1 ∨ 0 < n) → IsZero
      (((sheafCochainDual (Ret[M])).obj (Opposite.op
        (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)))).X n)) ∧
    (∀ n : ℤ, -1 ≤ n → n ≤ 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (Ret[M]))
      (((sheafCochainDual (Ret[M])).obj (Opposite.op
        (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)))).X n)) := by
  let Dc := HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)
  have hD0 : ∀ i : ℤ, (i < 0 ∨ 1 < i) → IsZero (Dc.X i) := fun i hi =>
    HomologicalComplex.isZero_double_X δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide) i
      (by omega) (by omega)
  have hDf : ∀ i : ℤ, 0 ≤ i → i ≤ 1 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (Ret[M])) (Dc.X i) := by
    intro i h1 h2
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
        (HomologicalComplex.doubleXIso₀ δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)).symm
        hA
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
        (HomologicalComplex.doubleXIso₁ δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)
          (by decide)).symm hB
  refine ⟨fun n hn => ?_, fun n h1 h2 => ?_⟩
  · have hz : IsZero (Dc.X (-n)) := hD0 (-n) (by omega)
    have hihom : IsZero ((ihom (Dc.X (-n))).obj (𝟙_ (DifferentialStackModules M))) := by
      rw [IsZero.iff_id_eq_zero]
      apply MonoidalClosed.uncurry_injective
      exact ((tensorRight _).map_isZero hz).eq_of_src _ _
    exact hihom.of_iso (CochainComplex.scaleDifferentialXIso _ (fun k => (k + 1).negOnePow) n)
  · have hf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) (Dc.X (-n)) :=
      hDf (-n) (by omega) (by omega)
    have hpb : HasPullbacks (AlgebraicSpaceEtaleObject M.toSchPseudofunctor) :=
      etaleSite_hasPullbacks _
    have hlf : (Dc.X (-n)).IsLocallyFree := hf.1
    have hfp : (Dc.X (-n)).IsFinitePresentation := hf.2
    exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
      (CochainComplex.scaleDifferentialXIso _ (fun k => (k + 1).negOnePow) n).symm
      (SheafOfModules.isFiniteLocallyFree_ihom_unit (Dc.X (-n)))

end HodgeAtoms.Stack
