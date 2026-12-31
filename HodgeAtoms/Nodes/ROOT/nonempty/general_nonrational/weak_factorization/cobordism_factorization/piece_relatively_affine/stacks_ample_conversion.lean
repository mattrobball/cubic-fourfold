module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)

namespace HodgeAtoms

/-- TauCeti ampleness of a line-bundle class implies Stacks ampleness of the
underlying invertible module: the Stacks tensor powers of the module have the same
line-bundle classes as the TauCeti tensor powers, so the affine nonvanishing loci
from TauCeti ampleness transport along the resulting isomorphisms. -/
theorem stacksIsAmple_of_tauCetiIsAmple {X : Scheme.{0}} (L : InvertibleSheaf X)
    [Stacks.Ample.IsInvertibleModule X L.obj]
    (hL : (LineBundleClass.mk L).IsAmple) : Stacks.Ample.IsAmple X L.obj := by
  have hTauInv : ∀ (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M],
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
    intro M _
    have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
        Nonempty (M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :=
      fun x => Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X M x
    choose V hxV he using hloc
    let τ : TauCeti.SheafOfModules.LocalTrivializations.{0, 0, 0} M :=
      TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem X V hxV
        (fun x => (Classical.choice (he x)).symm)
    exact τ.isInvertible
  have hPowClass : ∀ n : ℕ,
      ∃ (hK : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj (n : ℤ))),
        LineBundleClass.mk ⟨Stacks.Ample.tensorPowModule X L.obj (n : ℤ), hK⟩ =
          (LineBundleClass.mk L) ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj 0) := hTauInv _
      refine ⟨h0, ?_⟩
      rw [pow_zero]
      exact (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff).mpr
        ⟨Stacks.Ample.tensorPowModuleZeroIso X L.obj⟩
    | succ k ih =>
      obtain ⟨hk, hk_eq⟩ := ih
      have hs : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ)) := hTauInv _
      refine ⟨hs, ?_⟩
      let e1 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))
            (Stacks.Ample.tensorPowModule X L.obj 1) :=
        TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
          (Stacks.Ample.tensorPowModuleOneIso X L.obj).symm
      let e2 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))
            (Stacks.Ample.tensorPowModule X L.obj 1) ≅
          Stacks.Ample.tensorPowModule X L.obj ((k : ℤ) + 1) := by
        letI := Stacks.SheafInternalHom.schemeMonoidalCategory X
        let e1' : (Stacks.Ample.tensorPowModule X L.obj (k : ℤ) ⊗
            Stacks.Ample.tensorPowModule X L.obj 1) ≅
            ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
                (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj
              (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))).obj
              (Stacks.Ample.tensorPowModule X L.obj 1) :=
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _
        let e2' : ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
                (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj
              (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))).obj
              (Stacks.Ample.tensorPowModule X L.obj 1) ≅
            (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
              ((Stacks.Ample.tensorPowModule X L.obj (k : ℤ)).val ⊗
                (Stacks.Ample.tensorPowModule X L.obj 1).val) :=
          eqToIso (by
            change (Stacks.SheafOfModules.Tensor.sheafification _).obj
              (Stacks.PresheafOfModules.tensorObj _ _) = _
            rw [Stacks.SheafOfModules.Tensor.sheafification_def]
            rfl)
        exact (e1' ≪≫ e2' ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf _ _).symm).symm ≪≫
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _ ≪≫
          Stacks.Ample.tensorPowModuleAddIso X L.obj (k : ℤ) 1
      let e3 : Stacks.Ample.tensorPowModule X L.obj ((k : ℤ) + 1) ≅
          Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ) :=
        eqToIso (by congr 1)
      let eTau : (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
            ⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hk⟩ L).obj ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj :=
        TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso
            ⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hk⟩ L ≪≫
          SheafOfModules.tensorUnderlyingIso
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj).symm
      rw [pow_succ, ← hk_eq, ← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
      exact ((TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mpr
        ⟨eTau ≪≫ e1 ≪≫ e2 ≪≫ e3⟩).symm
  refine (Stacks.Ample.isAmple_iff X L.obj).mpr ⟨hL.compactSpace, fun x => ?_⟩
  obtain ⟨n, hn, hforall⟩ := hL.exists_pos_forall_mk_eq x
  obtain ⟨s, hx, haff⟩ := hforall (L.objTensorPow n)
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow L n)
  obtain ⟨hK, hKeq⟩ := hPowClass n
  haveI : Stacks.Ample.IsInvertibleModule X (L.objTensorPow n).obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  obtain ⟨ep⟩ := (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mp
    (show LineBundleClass.mk (L.objTensorPow n) =
      LineBundleClass.mk ⟨Stacks.Ample.tensorPowModule X L.obj (n : ℤ), hK⟩ by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow, hKeq])
  refine ⟨n, hn, ep.hom.app ⊤ s, (L.objTensorPow n).obj.nonvanishingLocus s, ?_, hx, haff⟩
  rw [Stacks.Ample.nonvanishingLocus_congr ep s]
  obtain ⟨h', hlocus⟩ :=
    HodgeAtoms.stacksInvertible_exists_tauCetiInvertible_and_nonvanishingLocus_eq
      X (L.objTensorPow n).obj
  rw [← hlocus s]

end HodgeAtoms
