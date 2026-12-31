module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import all TauCeti.AlgebraicGeometry.LineBundle.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory

universe u

namespace HodgeAtoms

variable {X : Scheme.{u}}

/-- The nonvanishing locus of a tensor product of two sections of invertible sheaves is the
intersection of their nonvanishing loci. -/
theorem nonvanishingLocus_tmulRight {A B : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X A]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X B]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (A ⊗ B)] {U : X.Opens}
    (t : Γ(A, U)) (e : Γ(B, U)) :
    (A ⊗ B).nonvanishingLocus (Scheme.Modules.tmulRight A e t) =
      A.nonvanishingLocus t ⊓ B.nonvanishingLocus e := by
  open Scheme.Modules in
  apply le_antisymm
  · intro y hy
    have hyU : y ∈ U := nonvanishingLocus_le _ hy
    constructor
    · obtain ⟨V, g, hyV⟩ := exists_mem_trivialization A y
      let i : U ⊓ V ⟶ U := homOfLE inf_le_left
      let k : U ⊓ V ⟶ V := homOfLE inf_le_right
      have hy' : y ∈ U ⊓ V := ⟨hyU, hyV⟩
      obtain ⟨c, hc⟩ : ∃ c, A.presheaf.map i.op t =
          c • A.presheaf.map k.op (trivializationGenerator A g) :=
        ⟨_, eq_trivializationCoordinate_smul_map_trivializationGenerator A g k _⟩
      have h1 : y ∈ (A ⊗ B).nonvanishingLocus
          ((A ⊗ B).presheaf.map i.op (tmulRight A e t)) := by
        rw [nonvanishingLocus_map]; exact ⟨hy', hy⟩
      rw [map_tmulRight, hc, LinearMap.map_smul, nonvanishingLocus_smul] at h1
      have h2 : y ∈ A.nonvanishingLocus (A.presheaf.map i.op t) := by
        rw [hc, nonvanishingLocus_smul, nonvanishingLocus_map,
          nonvanishingLocus_trivializationGenerator]
        exact ⟨h1.1, hy', hyV⟩
      rw [nonvanishingLocus_map] at h2
      exact h2.2
    · obtain ⟨V, g, hyV⟩ := exists_mem_trivialization B y
      let i : U ⊓ V ⟶ U := homOfLE inf_le_left
      let k : U ⊓ V ⟶ V := homOfLE inf_le_right
      have hy' : y ∈ U ⊓ V := ⟨hyU, hyV⟩
      obtain ⟨c, hc⟩ : ∃ c, B.presheaf.map i.op e =
          c • B.presheaf.map k.op (trivializationGenerator B g) :=
        ⟨_, eq_trivializationCoordinate_smul_map_trivializationGenerator B g k _⟩
      have h1 : y ∈ (A ⊗ B).nonvanishingLocus
          ((A ⊗ B).presheaf.map i.op (tmulRight A e t)) := by
        rw [nonvanishingLocus_map]; exact ⟨hy', hy⟩
      rw [map_tmulRight, hc, tmulRight_smul, nonvanishingLocus_smul] at h1
      have h2 : y ∈ B.nonvanishingLocus (B.presheaf.map i.op e) := by
        rw [hc, nonvanishingLocus_smul, nonvanishingLocus_map,
          nonvanishingLocus_trivializationGenerator]
        exact ⟨h1.1, hy', hyV⟩
      rw [nonvanishingLocus_map] at h2
      exact h2.2
  · let i : (A.nonvanishingLocus t ⊓ B.nonvanishingLocus e : X.Opens) ⟶ U :=
      homOfLE (inf_le_left.trans (nonvanishingLocus_le t))
    refine (le_nonvanishingLocus_iff _ i).mpr fun W' j ↦ ?_
    have hfun : (fun r : Γ(X, W') ↦ r • (A ⊗ B).presheaf.map (j ≫ i).op (tmulRight A e t)) =
        tmulRight A (B.presheaf.map (j ≫ i).op e) ∘
          fun r : Γ(X, W') ↦ r • A.presheaf.map (j ≫ i).op t := by
      funext r
      rw [Function.comp_apply, map_tmulRight]
      exact (LinearMap.map_smul _ r _).symm
    rw [hfun]
    refine (bijective_tmulRight A _ fun W'' k ↦ ?_).comp
      ((le_nonvanishingLocus_iff t i).mp inf_le_left W' j)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← Category.assoc]
    exact (le_nonvanishingLocus_iff e i).mp inf_le_right W'' (k ≫ j)

/-- Every positive tensor power of an invertible sheaf carries a global section with the same
nonvanishing locus as a given global section of the sheaf. -/
theorem exists_tensorPower_section_same_locus
    (K : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s : Γ(K.obj, ⊤)) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (K' : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s' : Γ(K'.obj, ⊤)),
      TauCeti.AlgebraicGeometry.LineBundleClass.mk K' =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk K) ^ d ∧
      K'.obj.nonvanishingLocus s' = K.obj.nonvanishingLocus s := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨K, s, (pow_one _).symm, rfl⟩
  | succ d _ ih =>
    obtain ⟨K', s', hc, hl⟩ := ih
    let φ := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso K' K
    have hinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (K'.obj ⊗ K.obj) :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso φ
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct K' K).property
    refine ⟨TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct K' K,
      φ.symm.hom.app ⊤ (Scheme.Modules.tmulRight K'.obj s s'), ?_, ?_⟩
    · rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct, hc, pow_succ]
    · rw [Scheme.Modules.nonvanishingLocus_hom_app, nonvanishingLocus_tmulRight, hl, inf_idem]

end HodgeAtoms
