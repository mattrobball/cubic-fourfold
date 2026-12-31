module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import TauCeti.Algebra.Homology.Bifunctor.Support
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Monoidal
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

set_option synthInstance.maxSize 512 in
/-- Tensoring a bounded finite locally free model with a single quasi-coherent
module shifts its bounds by the degree of that module. -/
theorem boundedTensorSingleModel {C : Type u} [SmallCategory C] [HasPullbacks C]
    [HasBinaryProducts C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (a b : ℤ) (hz : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hf : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (K.X i))
    (M : SheafOfModules.{u} (ringCatSheaf R)) (hM : M.IsQuasicoherent) (q : ℤ) :
    letI := derived_monoidal_structure R
    ∃ L : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
      (∀ n, n < a + q ∨ b + q < n → IsZero (L.X n)) ∧
      (∀ n, (L.X n).IsQuasicoherent) ∧
      Nonempty (DerivedCategory.Q.obj K ⊗ (DerivedCategory.singleFunctor _ q).obj M ≅
        DerivedCategory.Q.obj L) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let := derived_monoidal_structure R
  let N := (CochainComplex.singleFunctor A q).obj M
  let L := HomologicalComplex.tensorObj K N
  have hterm (n : ℤ) : L.X n ≅ K.X (n - q) ⊗ M := by
    refine HomologicalComplex.mapBifunctorSingleSummandIso K N (curriedTensor A)
      (.up ℤ) (n - q) q n (sub_add_cancel n q) ?_ ≪≫
      (tensorLeft (K.X (n - q))).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) q M)
    intro p r h hne
    change p + r = n at h
    have hr : r ≠ q := by omega
    exact (tensorLeft (K.X p)).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) q M r hr)
  have hflat (i : ℤ) : Flat R (K.X i) := by
    by_cases hi : i < a ∨ b < i
    · exact Sheaf.isZero_flat R _ (hz i hi)
    exact Sheaf.isFiniteLocallyFree_flat R _ (hf i (by omega) (by omega))
  have hK : K.IsKFlat := FlatKResolution.bounded_above_flat R K b
    (fun i hi => hz i (.inr hi)) hflat
  refine ⟨L, fun n hn => ?_, fun n => ?_, ⟨?_⟩⟩
  · exact ((tensorRight M).map_isZero (hz (n - q) (by omega))).of_iso (hterm n)
  · have : (K.X (n - q)).IsQuasicoherent := by
      by_cases hi : n - q < a ∨ b < n - q
      · exact Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
          (M := K.X (n - q)) (hz _ hi)
      have : (K.X (n - q)).IsLocallyFree := (hf _ (by omega) (by omega)).1
      infer_instance
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
      (hterm n).symm (by infer_instance)
  · let P := ((FlatKResolution.exists R).1 N).some
    have := P.quasi_iso
    have : IsIso (DerivedCategory.Q.map P.toK) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ P.toK).mpr P.quasi_iso
    let f := HomologicalComplex.tensorHom (𝟙 K) P.toK
    have : IsIso (DerivedCategory.Q.map f) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mpr
        ((CochainComplex.isKFlat_iff_quasiIso_id_tensorHom K).mp hK P.toK)
    exact (tensorLeft (DerivedCategory.Q.obj K)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ A q).app M ≪≫
        (asIso (DerivedCategory.Q.map P.toK)).symm) ≪≫
      ringedSiteDerivedFlatTensorIso R K P.P ⟨hK, hflat⟩ ⟨P.kFlat, P.flat_terms⟩ ≪≫
      asIso (DerivedCategory.Q.map f)

end HodgeAtoms.Stack
