module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Triangulated.Functor
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public section

open CategoryTheory Limits
open scoped ZeroObject

namespace HodgeAtoms.Stack

universe w₁ v₁ w₂ v₂

/-- Abstract finite-interval step: a triangulated functor commuting with shifts that sends every
`P`-module placed in degree zero to `Q` cohomology in every degree sends every object with
cohomology in a bounded interval `[a, q]` and `P` cohomology in the interval to `Q` cohomology in
every output degree, provided `Q` is closed under isomorphisms, kernels,
cokernels and extensions and holds for the zero object. This is the induction step of Stacks
Project, Derived Categories of Spaces, Lemma 75.6.1 (Tag 08FA)(1), generalised over the output
degree so the long exact sequence can use adjacent degrees. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_induction"]
theorem derivedDirectImagePreservesOfFiniteInterval_of_single
    {A : Type w₁} [Category.{v₁} A] {B : Type w₂} [Category.{v₂} B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {F : DerivedCategory A ⥤ DerivedCategory B} [F.CommShift ℤ] [F.IsTriangulated]
    {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    {Q : ObjectProperty B} [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderKernels]
    [Q.IsClosedUnderCokernels] [Q.IsClosedUnderExtensions]
    (hQzero : Q (0 : B))
    (hsingle : ∀ (M : A), P M → ∀ i : ℤ, Q ((DerivedCategory.homologyFunctor B i).obj
      (F.obj ((DerivedCategory.singleFunctor A 0).obj M)))) :
    ∀ (a q : ℤ) (K : DerivedCategory A), K.IsGE a → K.IsLE q →
      (∀ i : ℤ, a ≤ i → i ≤ q → P ((DerivedCategory.homologyFunctor A i).obj K)) →
      ∀ j : ℤ, Q ((DerivedCategory.homologyFunctor B j).obj (F.obj K)) := by
  -- Concentrated case: an object in a single degree `m` is its cohomology placed in degree `m`,
  -- which is the degree-zero single shifted by `-m`; the single hypothesis covers every degree.
  have hOne : ∀ (m : ℤ) (E : DerivedCategory A), E.IsGE m → E.IsLE m →
      P ((DerivedCategory.homologyFunctor A m).obj E) →
      ∀ r : ℤ, Q ((DerivedCategory.homologyFunctor B r).obj (F.obj E)) := by
    intro m E hGE hLE hPm r
    haveI : E.IsGE m := hGE
    haveI : E.IsLE m := hLE
    obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E m
    have hPY : P Y := by
      have eYY : (DerivedCategory.homologyFunctor A m).obj E ≅ Y :=
        ((DerivedCategory.homologyFunctor A m).mapIso e).trans
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso A m).app Y)
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso eYY hPm
    have eSingle : ((DerivedCategory.singleFunctor A 0).obj Y)⟦(-m : ℤ)⟧ ≅
        (DerivedCategory.singleFunctor A m).obj Y :=
      ((DerivedCategory.singleFunctors A).shiftIso (-m) m 0 (by ring)).app Y
    have eF : F.obj ((DerivedCategory.singleFunctor A m).obj Y) ≅
        (F.obj ((DerivedCategory.singleFunctor A 0).obj Y))⟦(-m : ℤ)⟧ :=
      (F.mapIso eSingle.symm).trans ((F.commShiftIso (-m)).app _)
    have eH2 : (DerivedCategory.homologyFunctor B r).obj
        ((F.obj ((DerivedCategory.singleFunctor A 0).obj Y))⟦(-m : ℤ)⟧) ≅
        (DerivedCategory.homologyFunctor B (r - m)).obj
          (F.obj ((DerivedCategory.singleFunctor A 0).obj Y)) :=
      ((DerivedCategory.homologyFunctor B 0).shiftIso (-m) r (r - m) (by ring)).app _
    have eH : (DerivedCategory.homologyFunctor B r).obj (F.obj E) ≅
        (DerivedCategory.homologyFunctor B (r - m)).obj
          (F.obj ((DerivedCategory.singleFunctor A 0).obj Y)) :=
      ((DerivedCategory.homologyFunctor B r).mapIso ((F.mapIso e).trans eF)).trans eH2
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso eH.symm (hsingle Y hPY (r - m))
  -- Induction on the interval length, with the output degree generalised.
  have key : ∀ (k : ℕ) (a : ℤ) (K : DerivedCategory A), K.IsGE a →
      K.IsLE (a + (k : ℤ)) →
      (∀ i : ℤ, a ≤ i → i ≤ a + (k : ℤ) →
        P ((DerivedCategory.homologyFunctor A i).obj K)) →
      ∀ r : ℤ, Q ((DerivedCategory.homologyFunctor B r).obj (F.obj K)) := by
    intro k
    induction k with
    | zero =>
      intro a K hGE hLE hP r
      have hLEa : K.IsLE a := by simpa using hLE
      exact hOne a K hGE hLEa (hP a le_rfl (by simp)) r
    | succ k ih =>
      intro a K hGE hLE hP r
      have hcast : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by push_cast; ring
      rw [hcast] at hLE hP
      haveI : K.IsGE a := hGE
      haveI : K.IsLE (a + (k : ℤ) + 1) := hLE
      have hPL : ∀ j : ℤ, a ≤ j → j ≤ a + (k : ℤ) →
          P ((DerivedCategory.homologyFunctor A j).obj
            ((DerivedCategory.TStructure.t.truncLT (a + (k : ℤ) + 1)).obj K)) := by
        intro j hj1 hj2
        haveI : IsIso ((DerivedCategory.homologyFunctor A j).map
            ((DerivedCategory.TStructure.t.truncLTι (a + (k : ℤ) + 1)).app K)) :=
          DerivedCategory.isIso_homologyFunctor_map_truncLTι_app K (show j < a + (k : ℤ) + 1 by omega)
        exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
          (asIso ((DerivedCategory.homologyFunctor A j).map
            ((DerivedCategory.TStructure.t.truncLTι (a + (k : ℤ) + 1)).app K))).symm
          (hP j hj1 (by omega))
      have hPR : P ((DerivedCategory.homologyFunctor A (a + (k : ℤ) + 1)).obj
          ((DerivedCategory.TStructure.t.truncGE (a + (k : ℤ) + 1)).obj K)) := by
        haveI : IsIso ((DerivedCategory.homologyFunctor A (a + (k : ℤ) + 1)).map
            ((DerivedCategory.TStructure.t.truncGEπ (a + (k : ℤ) + 1)).app K)) :=
          DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app K le_rfl
        exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
          (asIso ((DerivedCategory.homologyFunctor A (a + (k : ℤ) + 1)).map
            ((DerivedCategory.TStructure.t.truncGEπ (a + (k : ℤ) + 1)).app K)))
          (hP (a + (k : ℤ) + 1) (by omega) le_rfl)
      have hLGE : ((DerivedCategory.TStructure.t.truncLT (a + (k : ℤ) + 1)).obj K).IsGE a :=
        inferInstance
      have hLLE : ((DerivedCategory.TStructure.t.truncLT (a + (k : ℤ) + 1)).obj K).IsLE
          (a + (k : ℤ)) := inferInstance
      have hRGE : ((DerivedCategory.TStructure.t.truncGE (a + (k : ℤ) + 1)).obj K).IsGE
          (a + (k : ℤ) + 1) := inferInstance
      have hRLE : ((DerivedCategory.TStructure.t.truncGE (a + (k : ℤ) + 1)).obj K).IsLE
          (a + (k : ℤ) + 1) := inferInstance
      have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished (a + (k : ℤ) + 1) K
      set TF := F.mapTriangle.obj
        ((DerivedCategory.TStructure.t.triangleLTGE (a + (k : ℤ) + 1)).obj K) with hTFdef
      have hTF : TF ∈ Pretriangulated.distinguishedTriangles := F.map_distinguished _ hT
      have hFL : ∀ s : ℤ, Q ((DerivedCategory.homologyFunctor B s).obj TF.obj₁) :=
        fun s => ih a _ hLGE hLLE hPL s
      have hFR : ∀ s : ℤ, Q ((DerivedCategory.homologyFunctor B s).obj TF.obj₃) :=
        fun s => hOne (a + (k : ℤ) + 1) _ hRGE hRLE hPR s
      have ex1 := DerivedCategory.HomologySequence.exact₁ TF hTF (r - 1) r (by ring)
      have ex2 := DerivedCategory.HomologySequence.exact₂ TF hTF r
      have ex3 := DerivedCategory.HomologySequence.exact₃ TF hTF r (r + 1) (by ring)
      have hδα : DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring) ≫
          (DerivedCategory.homologyFunctor B r).map TF.mor₁ = 0 :=
        DerivedCategory.HomologySequence.δ_comp TF hTF (r - 1) r (by ring)
      have hαβ : (DerivedCategory.homologyFunctor B r).map TF.mor₁ ≫
          (DerivedCategory.homologyFunctor B r).map TF.mor₂ = 0 := by
        simp only [← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ _ hTF,
          Functor.map_zero]
      have hβδ : (DerivedCategory.homologyFunctor B r).map TF.mor₂ ≫
          DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring) = 0 :=
        DerivedCategory.HomologySequence.comp_δ TF hTF r (r + 1) (by ring)
      -- The short exact sequence of cokernel, middle homology, kernel.
      have hfSβ : Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
          ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα ≫
          (DerivedCategory.homologyFunctor B r).map TF.mor₂ = 0 := by
        rw [← cancel_epi (Limits.cokernel.π
          (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))), ← Category.assoc,
          Limits.cokernel.π_desc, Limits.comp_zero]
        exact hαβ
      have hzeroS : Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
          ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα ≫
          Limits.kernel.lift (DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring))
            ((DerivedCategory.homologyFunctor B r).map TF.mor₂) hβδ = 0 := by
        rw [← cancel_epi (Limits.cokernel.π
          (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))), ← Category.assoc,
          Limits.cokernel.π_desc,
          ← cancel_mono (Limits.kernel.ι
            (DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring))),
          Category.assoc, Limits.kernel.lift_ι, hαβ]
        simp
      let S : ShortComplex B := ShortComplex.mk
        (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
          ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα)
        (Limits.kernel.lift (DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring))
          ((DerivedCategory.homologyFunctor B r).map TF.mor₂) hβδ)
        hzeroS
      have hτ1mono : Mono (Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
          (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
            ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) hfSβ) := by
        haveI h1 : Mono (Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
            (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
              ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) hfSβ ≫
            Limits.kernel.ι ((DerivedCategory.homologyFunctor B r).map TF.mor₂)) := by
          rw [Limits.kernel.lift_ι]
          exact ex1.mono_cokernelDesc
        exact mono_of_mono _ (Limits.kernel.ι ((DerivedCategory.homologyFunctor B r).map TF.mor₂))
      have hτ1epi : Epi (Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
          (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
            ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) hfSβ) := by
        haveI : Epi (Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
            ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hαβ) := ex2.epi_kernelLift
        have hfact : Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
            ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hαβ =
            Limits.cokernel.π (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring)) ≫
            Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
              (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
                ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) hfSβ := by
          rw [← cancel_mono (Limits.kernel.ι
            ((DerivedCategory.homologyFunctor B r).map TF.mor₂)),
            Limits.kernel.lift_ι, Category.assoc, Limits.kernel.lift_ι, Limits.cokernel.π_desc]
        haveI : Epi (Limits.cokernel.π (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring)) ≫
            Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
              (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
                ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) hfSβ) := by
          rw [← hfact]; infer_instance
        exact epi_of_epi (Limits.cokernel.π
          (DerivedCategory.HomologySequence.δ TF (r - 1) r (sub_add_cancel r 1))) _
      haveI : IsIso (Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
          (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
            ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) hfSβ) :=
        isIso_of_mono_of_epi _
      haveI : Mono (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
          ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) := ex1.mono_cokernelDesc
      haveI : Epi (Limits.kernel.lift (DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring))
          ((DerivedCategory.homologyFunctor B r).map TF.mor₂) hβδ) := ex3.epi_kernelLift
      have hexactS : S.Exact := by
        let φ : S ⟶ ShortComplex.kernelSequence
            ((DerivedCategory.homologyFunctor B r).map TF.mor₂) :=
          { τ₁ := Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
              (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
                ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) hfSβ
            τ₂ := 𝟙 _
            τ₃ := Limits.kernel.ι (DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring))
            comm₁₂ := by
              show Limits.kernel.lift ((DerivedCategory.homologyFunctor B r).map TF.mor₂)
                  (Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
                    ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα) hfSβ ≫
                Limits.kernel.ι ((DerivedCategory.homologyFunctor B r).map TF.mor₂) =
                Limits.cokernel.desc (DerivedCategory.HomologySequence.δ TF (r - 1) r (by ring))
                  ((DerivedCategory.homologyFunctor B r).map TF.mor₁) hδα ≫ 𝟙 _
              rw [Limits.kernel.lift_ι, Category.comp_id]
            comm₂₃ := by
              show 𝟙 _ ≫ (DerivedCategory.homologyFunctor B r).map TF.mor₂ =
                Limits.kernel.lift (DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring))
                  ((DerivedCategory.homologyFunctor B r).map TF.mor₂) hβδ ≫
                  Limits.kernel.ι (DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring))
              rw [Limits.kernel.lift_ι, Category.id_comp] }
        haveI : Epi φ.τ₁ := hτ1epi
        haveI : Mono φ.τ₃ := inferInstanceAs (Mono (Limits.kernel.ι
          (DerivedCategory.HomologySequence.δ TF r (r + 1) (by ring))))
        haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 S.X₂))
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
          (ShortComplex.kernelSequence_exact _)
      have hshort : S.ShortExact := ShortComplex.ShortExact.mk' hexactS inferInstance inferInstance
      have hQ1 : Q S.X₁ := Q.prop_cokernel _ (hFR (r - 1)) (hFL r)
      have hQ3 : Q S.X₃ := Q.prop_kernel _ (hFR r) (hFL (r + 1))
      exact Q.prop_X₂_of_shortExact hshort hQ1 hQ3
  intro a q K hGE hLE hP j
  by_cases hq : q < a
  · haveI : K.IsGE a := hGE
    haveI : K.IsLE q := hLE
    have hzK : Limits.IsZero K := DerivedCategory.TStructure.t.isZero K q a hq
    have hzF : Limits.IsZero (F.obj K) := F.map_isZero hzK
    have hzH : Limits.IsZero ((DerivedCategory.homologyFunctor B j).obj (F.obj K)) :=
      (DerivedCategory.homologyFunctor B j).map_isZero hzF
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso hzH.isoZero.symm hQzero
  · have hk : a + ((q - a).toNat : ℤ) = q := by
      have h1 : ((q - a).toNat : ℤ) = q - a := Int.toNat_of_nonneg (by omega)
      omega
    have hLE' : K.IsLE (a + ((q - a).toNat : ℤ)) := by rw [hk]; exact hLE
    exact key (q - a).toNat a K hGE hLE' (fun i hi1 hi2 => hP i hi1 (by omega)) j

end HodgeAtoms.Stack
