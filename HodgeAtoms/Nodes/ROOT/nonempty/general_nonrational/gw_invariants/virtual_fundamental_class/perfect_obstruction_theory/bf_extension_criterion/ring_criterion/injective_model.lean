module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# A cochain map that vanishes in the derived category after truncation

Let `n : K ⟶ L` be a map of cochain complexes, with `K` in degrees `≤ 0`, whose composite with the
truncation `L ⟶ τ_{≥ -1} L` vanishes in the derived category. Then a map from `L` to a complex in
degrees `≥ -1` that induces an isomorphism on `H^{-1}` becomes null-homotopic on `K`, and the null
homotopy is a single map `K^0 ⟶ E^{-1}`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A cochain map that is zero in the derived category and whose target has injective terms in
degrees bounded below is null-homotopic. -/
private theorem nonempty_homotopy_zero_of_Q_map_eq_zero [HasDerivedCategory.{w} A]
    {K E : CochainComplex A ℤ} [E.IsKInjective] (f : K ⟶ E)
    (hf : DerivedCategory.Q.map f = 0) : Nonempty (Homotopy f 0) := by
  have h : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f = 0 := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective _ E).injective
    rw [Functor.map_zero]
    have e := NatIso.naturality_2 (DerivedCategory.quotientCompQhIso A) f
    rw [hf, zero_comp, comp_zero] at e
    exact e.symm
  exact ⟨HomotopyCategory.homotopyOfEq f 0 (h.trans (Functor.map_zero _ _ _).symm)⟩

/-- A null-homotopy of a map from a complex in degrees `≤ 0` to a complex in degrees `≥ -1` is
given by its component in degree zero. -/
private theorem homotopy_component {K E : CochainComplex A ℤ} [K.IsStrictlyLE 0]
    [E.IsStrictlyGE (-1)] {f : K ⟶ E} (H : Homotopy f 0) :
    f.f (-1) = K.d (-1) 0 ≫ H.hom 0 (-1) ∧ f.f 0 = H.hom 0 (-1) ≫ E.d (-1) 0 := by
  have r₁ : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have r₂ : (ComplexShape.up ℤ).Rel (-2) (-1) := by simp
  have r₃ : (ComplexShape.up ℤ).Rel 0 1 := by simp
  constructor
  · have h := H.comm (-1)
    rw [dNext_eq H.hom r₁, prevD_eq H.hom r₂] at h
    rw [h, (E.isZero_of_isStrictlyGE (-1) (-2) (by omega)).eq_of_tgt (H.hom (-1) (-2)) 0]
    simp
  · have h := H.comm 0
    rw [dNext_eq H.hom r₃, prevD_eq H.hom r₁] at h
    rw [h, (K.isZero_of_isStrictlyLE 0 1 (by omega)).eq_of_tgt (K.d 0 1) 0]
    simp

/-- If a map `n : K ⟶ L` of complexes, with `K` in degrees `≤ 0`, dies in the derived category after
truncating `L` in degrees `≥ -1`, then there are a map `κ` from `L` to a complex `E` in degrees
`≥ -1`, an isomorphism on `H^{-1}`, and a map `h : K^0 ⟶ E^{-1}` which is a null-homotopy of
`n ≫ κ`. -/
theorem exists_nullhomotopy_of_truncGE_comp_eq_zero [EnoughInjectives A]
    [HasDerivedCategory.{w} A] {K L : CochainComplex A ℤ} [K.IsStrictlyLE 0] (n : K ⟶ L)
    (hz : DerivedCategory.Q.map n ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj L) = 0) :
    ∃ (E : CochainComplex A ℤ) (_ : E.IsStrictlyGE (-1)) (κ : L ⟶ E) (_ : QuasiIsoAt κ (-1))
      (h : K.X 0 ⟶ E.X (-1)),
      n.f (-1) ≫ κ.f (-1) = K.d (-1) 0 ≫ h ∧ n.f 0 ≫ κ.f 0 = h ≫ E.d (-1) 0 := by
  obtain ⟨R, -, hR⟩ :=
    Stacks.CochainComplex.exists_injectiveResolution_isStrictlyGE (-1) (L.truncGE (-1))
  have hinj : ∀ i, Injective (R.cocomplex.X i) := R.injective
  have hK : R.cocomplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective R.cocomplex (-1)
  have hq₁ : QuasiIsoAt (L.πTruncGE (-1)) (-1) :=
    CochainComplex.quasiIsoAt_πTruncGE L (-1) (-1) le_rfl
  have hq₂ : QuasiIso R.ι := R.quasiIso
  let κ : L ⟶ R.cocomplex := L.πTruncGE (-1) ≫ R.ι
  have hq : QuasiIsoAt κ (-1) := quasiIsoAt_comp _ _ _
  have hGE : DerivedCategory.TStructure.t.IsGE (DerivedCategory.Q.obj R.cocomplex) (-1) := by
    infer_instance
  have hzero : DerivedCategory.Q.map (n ≫ κ) = 0 := by
    rw [Functor.map_comp, ← DerivedCategory.TStructure.t.π_descTruncGE
      (DerivedCategory.Q.map κ) (-1), ← Category.assoc]
    exact (congrArg (· ≫ _) hz).trans zero_comp
  obtain ⟨H⟩ := nonempty_homotopy_zero_of_Q_map_eq_zero (n ≫ κ) hzero
  obtain ⟨h₁, h₂⟩ := homotopy_component H
  exact ⟨R.cocomplex, hR, κ, hq, H.hom 0 (-1), h₁, h₂⟩

/-- The value of `H^{-1}` of a complex in degrees `≥ -1` as a kernel. If `κ : L ⟶ E` induces an
isomorphism on `H^{-1}` and `E` is in degrees `≥ -1`, then any `J ≅ H^{-1}(L)` embeds in `E^{-1}`
as the kernel of the differential, compatibly with cycles. -/
theorem exists_kernel_embedding_of_quasiIsoAt {L E : CochainComplex A ℤ} [E.IsStrictlyGE (-1)]
    (κ : L ⟶ E) [QuasiIsoAt κ (-1)] {J : A} (e : L.homology (-1) ≅ J) :
    ∃ (ι : J ⟶ E.X (-1)) (w : ι ≫ E.d (-1) 0 = 0),
      Mono ι ∧ (ShortComplex.mk ι (E.d (-1) 0) w).Exact ∧
        L.homologyπ (-1) ≫ e.hom ≫ ι = L.iCycles (-1) ≫ κ.f (-1) := by
  have r₁ : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  have r₂ : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  have hd : E.d (-2) (-1) = 0 :=
    (E.isZero_of_isStrictlyGE (-1) (-2) (by omega)).eq_of_src _ _
  have hπ : IsIso (E.homologyπ (-1)) := E.isIso_homologyπ (-2) (-1) r₂ hd
  have hκ : IsIso (HomologicalComplex.homologyMap κ (-1)) :=
    (quasiIsoAt_iff_isIso_homologyMap κ (-1)).1 inferInstance
  let u : J ⟶ E.cycles (-1) :=
    e.inv ≫ HomologicalComplex.homologyMap κ (-1) ≫ inv (E.homologyπ (-1))
  have hu : IsIso u := inferInstance
  have hw : (u ≫ E.iCycles (-1)) ≫ E.d (-1) 0 = 0 := by
    rw [Category.assoc, E.iCycles_d, comp_zero]
  refine ⟨u ≫ E.iCycles (-1), hw, inferInstance, ?_, ?_⟩
  · have hS : (ShortComplex.mk (E.iCycles (-1)) (E.d (-1) 0) (E.iCycles_d (-1) 0)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (E.cyclesIsKernel (-1) 0 r₁)
    let i : ShortComplex.mk (u ≫ E.iCycles (-1)) (E.d (-1) 0) hw ≅
        ShortComplex.mk (E.iCycles (-1)) (E.d (-1) 0) (E.iCycles_d (-1) 0) :=
      ShortComplex.isoMk (@asIso A _ J (E.cycles (-1)) u hu) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp)
    exact (ShortComplex.exact_iff_of_iso i).2 hS
  · have h := HomologicalComplex.homologyπ_naturality κ (-1)
    calc L.homologyπ (-1) ≫ e.hom ≫ u ≫ E.iCycles (-1)
        = (L.homologyπ (-1) ≫ HomologicalComplex.homologyMap κ (-1)) ≫
            inv (E.homologyπ (-1)) ≫ E.iCycles (-1) := by simp [u]
      _ = HomologicalComplex.cyclesMap κ (-1) ≫ E.iCycles (-1) := by
          rw [h, Category.assoc, IsIso.hom_inv_id_assoc]
      _ = L.iCycles (-1) ≫ κ.f (-1) := HomologicalComplex.cyclesMap_i κ (-1)

end HodgeAtoms.Stack
