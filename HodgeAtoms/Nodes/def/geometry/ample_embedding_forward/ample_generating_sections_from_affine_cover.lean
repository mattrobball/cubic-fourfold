module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.AffineGenerators

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Over any commutative ring `A`, a finite affine section cover of a positive power of an invertible sheaf can be refined to
sections whose ratios generate the coordinate rings of the covered affine opens. -/
@[blueprint "ample_generating_sections_from_affine_cover"]
theorem ampleGeneratingSections_fromAffineCover (A : Type u) [CommRing A] (X : Scheme.{u})
    [X.Over (Spec (.of A))] [LocallyOfFiniteType (X ↘ Spec (.of A))]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (m₀ : ℕ) (_hm₀ : 0 < m₀) (M₀ : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (_hM₀ : TauCeti.AlgebraicGeometry.LineBundleClass.mk M₀ =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ m₀)
    (s : Fin (q + 1) → Γ(M₀.obj, ⊤))
    (hs_affine : ∀ i, IsAffineOpen (M₀.obj.nonvanishingLocus (s i)))
    (hs_cover : ∀ x : X, ∃ i : Fin (q + 1), x ∈ M₀.obj.nonvanishingLocus (s i)) :
    ∃ (m n : ℕ) (_hm : 0 < m) (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
      (_hM : TauCeti.AlgebraicGeometry.LineBundleClass.mk M =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ m)
      (t : Fin (n + 1) → Γ(M.obj, ⊤)),
      ∀ x : X, ∃ i : Fin (n + 1), x ∈ M.obj.nonvanishingLocus (t i) ∧
        IsAffineOpen (M.obj.nonvanishingLocus (t i)) ∧
        Subring.closure
          (Set.range ((Scheme.ΓSpecIso (.of A)).inv ≫ (X ↘ Spec (.of A)).appTop ≫
              X.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op).hom ∪
            {f : Γ(X, M.obj.nonvanishingLocus (t i)) | ∃ a : Fin (n + 1),
              f • M.obj.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op (t i) =
                M.obj.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op (t a)}) = ⊤ := by
  classical
  let cA : A →+* Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (X ↘ Spec (.of A)).appTop).hom
  have hc : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom cA) = (X ↘ Spec (.of A)) := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫
      (X ↘ Spec (.of A)).appTop) = (X ↘ Spec (.of A))
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  haveI : LocallyOfFiniteType (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom cA)) := by
    rw [hc]; infer_instance
  let sU : ULift (Fin (q + 1)) → Γ(M₀.obj, ⊤) := fun i ↦ s i.down
  have hs_affineU : ∀ i, IsAffineOpen (M₀.obj.nonvanishingLocus (sU i)) :=
    fun i ↦ hs_affine i.down
  have hcoverU : ⨆ i, M₀.obj.nonvanishingLocus (sU i) = ⊤ :=
    top_unique fun x _ ↦ by
      obtain ⟨i, hi⟩ := hs_cover x
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨ULift.up i, hi⟩
  obtain ⟨K, hKfin, f, hf, N, hN, t_ext, ht_ext⟩ :=
    M₀.exists_affine_generators_common_tensorPow sU cA hs_affineU hcoverU
  haveI : ∀ i, Finite (K i) := hKfin
  let J := ULift (Fin (q + 1)) ⊕ Σ i, K i
  let u : J → Γ((M₀.objTensorPow N).obj, ⊤) :=
    Sum.elim (fun i ↦ Scheme.Modules.tensorPowSection (sU i) N) (fun p ↦ t_ext p.1 p.2)
  haveI : Finite J := inferInstance
  letI : Fintype J := Fintype.ofFinite J
  have hcard : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨Sum.inl (ULift.up 0)⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card J = n + 1 := ⟨Fintype.card J - 1, by omega⟩
  let eFin : J ≃ Fin (n + 1) :=
    (Fintype.equivFin J).trans (Equiv.cast (congrArg Fin hn))
  let tfin : Fin (n + 1) → Γ((M₀.objTensorPow N).obj, ⊤) := fun j ↦ u (eFin.symm j)
  have htfin_inl : ∀ i, tfin (eFin (Sum.inl i)) =
      Scheme.Modules.tensorPowSection (sU i) N := fun i ↦ by simp [tfin, u]
  have htfin_inr : ∀ i k, tfin (eFin (Sum.inr ⟨i, k⟩)) = t_ext i k := fun i k ↦ by
    simp [tfin, u]
  refine ⟨m₀ * N, n, Nat.mul_pos _hm₀ hN, M₀.objTensorPow N, ?_, tfin, ?_⟩
  · rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow, _hM₀, ← pow_mul]
  · intro x
    obtain ⟨i, hi⟩ := hs_cover x
    have hU : (M₀.objTensorPow N).obj.nonvanishingLocus (tfin (eFin (Sum.inl (ULift.up i))))
        = M₀.obj.nonvanishingLocus (s i) := by
      rw [htfin_inl]
      exact Scheme.Modules.nonvanishingLocus_tensorPowSection (s i) hN
    refine ⟨eFin (Sum.inl (ULift.up i)), ?_, ?_, ?_⟩
    · rw [hU]; exact hi
    · rw [hU]; exact hs_affine i
    · rw [hU]
      set S : Set Γ(X, M₀.obj.nonvanishingLocus (s i)) :=
        Set.range ((Scheme.ΓSpecIso (.of A)).inv ≫ (X ↘ Spec (.of A)).appTop ≫
            X.presheaf.map (M₀.obj.nonvanishingLocus (s i)).leTop.op).hom ∪
          {f : Γ(X, M₀.obj.nonvanishingLocus (s i)) | ∃ a : Fin (n + 1),
            f • (M₀.objTensorPow N).obj.presheaf.map (M₀.obj.nonvanishingLocus (s i)).leTop.op
                (tfin (eFin (Sum.inl (ULift.up i)))) =
              (M₀.objTensorPow N).obj.presheaf.map (M₀.obj.nonvanishingLocus (s i)).leTop.op
                (tfin a)} with hS
      have hφ : ∀ a : A, ((X.presheaf.map (homOfLE le_top).op).hom.comp cA) a =
          ((Scheme.ΓSpecIso (.of A)).inv ≫ (X ↘ Spec (.of A)).appTop ≫
            X.presheaf.map (M₀.obj.nonvanishingLocus (s i)).leTop.op).hom a := by
        intro a
        have hmorph : (homOfLE (le_top : M₀.obj.nonvanishingLocus (s i) ≤ ⊤) :
            M₀.obj.nonvanishingLocus (s i) ⟶ ⊤) =
            TopologicalSpace.Opens.leTop (M₀.obj.nonvanishingLocus (s i)) :=
          Subsingleton.elim _ _
        simp [cA, RingHom.comp_apply, hmorph]
      have hratio : ∀ k, f (ULift.up i) k • (M₀.objTensorPow N).obj.presheaf.map
            (M₀.obj.nonvanishingLocus (s i)).leTop.op (tfin (eFin (Sum.inl (ULift.up i))))
          = (M₀.objTensorPow N).obj.presheaf.map (M₀.obj.nonvanishingLocus (s i)).leTop.op
            (tfin (eFin (Sum.inr ⟨ULift.up i, k⟩))) := by
        intro k
        rw [htfin_inl, htfin_inr]
        show f (ULift.up i) k • (TauCeti.tensorPow M₀.obj N).presheaf.map
            (M₀.obj.nonvanishingLocus (s i)).leTop.op
            (Scheme.Modules.tensorPowSection (s i) N)
          = (TauCeti.tensorPow M₀.obj N).presheaf.map
            (M₀.obj.nonvanishingLocus (s i)).leTop.op (t_ext (ULift.up i) k)
        rw [Scheme.Modules.map_tensorPowSection]
        exact (ht_ext.map_eq (L := M₀) (ULift.up i) k).symm
      have hfmem : ∀ k, f (ULift.up i) k ∈ Subring.closure S := by
        intro k
        exact Subring.subset_closure
          (Set.mem_union_right
            (Set.range ((Scheme.ΓSpecIso (.of A)).inv ≫ (X ↘ Spec (.of A)).appTop ≫
              X.presheaf.map (M₀.obj.nonvanishingLocus (s i)).leTop.op).hom)
            ⟨eFin (Sum.inr ⟨ULift.up i, k⟩), hratio k⟩)
      have hmem : ∀ p : MvPolynomial (K (ULift.up i)) A,
          MvPolynomial.eval₂Hom ((X.presheaf.map (homOfLE le_top).op).hom.comp cA)
            (f (ULift.up i)) p ∈
            Subring.closure S := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a =>
            rw [MvPolynomial.eval₂Hom_C, hφ a]
            exact Subring.subset_closure (Set.mem_union_left
              {f : Γ(X, M₀.obj.nonvanishingLocus (s i)) | ∃ a : Fin (n + 1),
                f • (M₀.objTensorPow N).obj.presheaf.map
                    (M₀.obj.nonvanishingLocus (s i)).leTop.op
                    (tfin (eFin (Sum.inl (ULift.up i)))) =
                  (M₀.objTensorPow N).obj.presheaf.map (M₀.obj.nonvanishingLocus (s i)).leTop.op
                    (tfin a)} ⟨a, rfl⟩)
        | add p q ihp ihq =>
            rw [map_add]; exact add_mem ihp ihq
        | mul_X p k ih =>
            rw [map_mul, MvPolynomial.eval₂Hom_X']
            exact mul_mem ih (hfmem k)
      apply le_antisymm le_top
      intro y _
      obtain ⟨p, hp⟩ := hf (ULift.up i) y
      rw [← hp]; exact hmem p

end HodgeAtoms
