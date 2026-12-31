module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step.ample_has_affine_section_basis
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import StacksFrontier.AlgebraicGeometry.AmpleNoetherianDimensionOne.Basic
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TopologicalSpace

universe u

private lemma tauCeti_isInvertible_of_stacks (X : Scheme.{u}) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
  have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty (M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :=
    fun x => Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X M x
  choose V hxV he using hloc
  let τ : TauCeti.SheafOfModules.LocalTrivializations.{u, u, u} M :=
    TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem X V hxV
      (fun x => (Classical.choice (he x)).symm)
  exact τ.isInvertible

private noncomputable def stacksTensorToTauCetiIso (X : Scheme.{u}) (A B : X.Modules) :
    letI := Stacks.SheafInternalHom.schemeMonoidalCategory X
    (A ⊗ B) ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf A B := by
  letI := Stacks.SheafInternalHom.schemeMonoidalCategory X
  let e1 : (A ⊗ B) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj A).obj B :=
    (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A).app B
  let e2 : ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj A).obj B ≅
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (A.val ⊗ B.val) :=
    eqToIso (by
      change (Stacks.SheafOfModules.Tensor.sheafification _).obj
        (Stacks.PresheafOfModules.tensorObj A.val B.val) = _
      rw [Stacks.SheafOfModules.Tensor.sheafification_def]
      rfl)
  exact e1 ≪≫ e2 ≪≫ (TauCeti.SheafOfModules.tensorProductIso X.sheaf A B).symm

private lemma nonvanishingLocus_eq_stacks_nonvanishingLocus (X : Scheme.{u}) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (s : Γ(M, ⊤)) :
    (M.nonvanishingLocus s : Set X) = Stacks.Ample.nonvanishingLocus M s := by
  ext y
  obtain ⟨V, hyV, ⟨e⟩⟩ := Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X M y
  let t : Stacks.SheafDescent.Trivialization X.presheaf M.val V :=
    { θ := fun W h =>
        { toFun := fun m => e.hom.val.app (op (Over.mk h)) m
          invFun := fun r => e.inv.val.app (op (Over.mk h)) r
          map_add' := map_add _
          map_smul' := fun r a => (e.hom.val.app (op (Over.mk h))).hom.map_smul r a
          left_inv := fun m =>
            congrArg (fun φ => φ.val.app (op (Over.mk h)) m) e.hom_inv_id
          right_inv := fun r =>
            congrArg (fun φ => φ.val.app (op (Over.mk h)) r) e.inv_hom_id }
      θ_naturality := fun {W W'} h h' m => by
        exact congrArg (fun φ => φ m)
          (e.hom.val.naturality (Over.homMk h' (rfl) : Over.mk (h' ≫ h) ⟶ Over.mk h).op) }
  have hStacks : y ∈ Stacks.Ample.nonvanishingLocus M s ↔
      IsUnit (X.presheaf.germ V y hyV (Stacks.NonvanishingOpen.trivTop t s)) :=
    Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit t s hyV
  let eFree : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V :=
    TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over V) ≪≫ e.symm
  have hTau : y ∈ M.nonvanishingLocus s ↔
      IsUnit (X.presheaf.germ V y hyV
        (Scheme.Modules.trivializationCoordinate M eFree (𝟙 V) (M.presheaf.map V.leTop.op s))) := by
    rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (by trivial),
      ← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE le_top) y hyV s]
    exact Scheme.Modules.span_germ_eq_top_iff_isUnit M eFree (𝟙 V) (M.presheaf.map V.leTop.op s) hyV
  have hcoord : Scheme.Modules.trivializationCoordinate M eFree (𝟙 V) (M.presheaf.map V.leTop.op s) =
      Stacks.NonvanishingOpen.trivTop t s := by
    rw [Scheme.Modules.trivializationCoordinate_apply]
    have hIso : Scheme.Modules.trivializationCoordinateIso M eFree = e := by
      simp [eFree]
    rw [hIso]
    rfl
  rw [SetLike.mem_coe, hTau, hcoord, ← hStacks]

/-- Public form of `tauCeti_isInvertible_of_stacks` and
`nonvanishingLocus_eq_stacks_nonvanishingLocus`: from Stacks invertibility, the obtained
TauCeti invertibility instance computes the same nonvanishing locus. -/
theorem HodgeAtoms.stacksInvertible_exists_tauCetiInvertible_and_nonvanishingLocus_eq
    (X : Scheme.{u}) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] :
    ∃ h : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M,
      ∀ s : Γ(M, ⊤),
        (@AlgebraicGeometry.Scheme.Modules.nonvanishingLocus X M h ⊤ s : Set X) =
          Stacks.Ample.nonvanishingLocus M s := by
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
    tauCeti_isInvertible_of_stacks X M
  exact ⟨inferInstance,
    fun s => nonvanishingLocus_eq_stacks_nonvanishingLocus X M s⟩

/-- Tensor-power class computation: the Stacks tensor power of the underlying module
of a TauCeti invertible sheaf, repackaged in TauCeti, has line-bundle class the
corresponding power of the original class. -/
theorem HodgeAtoms.tensorPowModule_mk_eq_pow (X : Scheme.{u})
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    [Stacks.Ample.IsInvertibleModule X L.obj] (k : ℕ) :
    ∃ hK : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)),
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
          (⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hK⟩ :
            TauCeti.AlgebraicGeometry.InvertibleSheaf X) =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ k := by
  induction k with
  | zero =>
    have h0 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        (Stacks.Ample.tensorPowModule X L.obj 0) :=
      tauCeti_isInvertible_of_stacks X _
    refine ⟨h0, ?_⟩
    rw [pow_zero]
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff).mpr
      ⟨Stacks.Ample.tensorPowModuleZeroIso X L.obj⟩
  | succ k ih =>
    obtain ⟨hk, hk_eq⟩ := ih
    have hs : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        (Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ)) :=
      tauCeti_isInvertible_of_stacks X _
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
      exact (stacksTensorToTauCetiIso X _ _).symm ≪≫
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

/- The cited Stacks result supplies a single ample invertible sheaf on each reduced
   Noetherian separated one-dimensional scheme. The existing project predicate records
   the affine nonvanishing-section basis property of that sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step"]
theorem HodgeAtoms.reduced_dimension_one_affine_section_basis_stacks_step
    (X : Scheme.{u}) [hred : AlgebraicGeometry.IsReduced X] [hnoeth : AlgebraicGeometry.IsNoetherian X]
    [hsep : X.IsSeparated] (hdim : topologicalKrullDim X = 1) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      HodgeAtoms.HasAffineSectionBasis X L := by
  obtain ⟨L_mod, hL_inv, hL_ample⟩ :=
    Stacks.AmpleNoetherianDimensionOne.exists_isAmple_of_isNoetherian_of_topologicalKrullDim_le_one
      X hdim.le
  have : Stacks.Ample.IsInvertibleModule X L_mod := hL_inv
  have hL_stacks : Stacks.Ample.IsAmple X L_mod :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple X L_mod).mpr hL_ample
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    ⟨L_mod, tauCeti_isInvertible_of_stacks X L_mod⟩
  have hPowClass : ∀ n : ℕ,
      let K_mod := Stacks.Ample.tensorPowModule X L_mod (n : ℤ)
      ∃ (hK : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X K_mod),
        TauCeti.AlgebraicGeometry.LineBundleClass.mk ⟨K_mod, hK⟩ =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n := by
    intro n
    exact HodgeAtoms.tensorPowModule_mk_eq_pow X L n
  have hAmple : (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple := by
    refine ⟨hL_stacks.1, fun x => ?_⟩
    obtain ⟨n, hn, s, U, hU, hxU, hUaff⟩ := hL_stacks.2 x
    obtain ⟨hK, hKeq⟩ := hPowClass n
    let K : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
      ⟨Stacks.Ample.tensorPowModule X L_mod (n : ℤ), hK⟩
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X K.obj := hK
    have hloc : K.obj.nonvanishingLocus s = U := by
      ext y
      rw [nonvanishingLocus_eq_stacks_nonvanishingLocus X K.obj s, ← hU]
    refine ⟨n, hn, K, hKeq, s, ?_, ?_⟩
    · rw [hloc]; exact hxU
    · rw [hloc]; exact hUaff
  exact ⟨L, HodgeAtoms.isAmple_hasAffineSectionBasis X L hAmple⟩

end
