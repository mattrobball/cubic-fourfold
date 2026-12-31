module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Picard
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms


@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard.twist_tensor_add"]
theorem projectiveSpaceTwistTensorAdd (a b : ℤ) :
    Nonempty
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        ⟨Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) a,
          projectiveSpaceTwistInvertible a⟩
        ⟨Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) b,
          projectiveSpaceTwistInvertible b⟩).obj ≅
        Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (a + b)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hx : ∀ j : Fin 6, MvPolynomial.X j ∈ 𝒜 1 := fun j =>
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
  have hadj : Algebra.adjoin (𝒜 0) (Set.range (MvPolynomial.X (R := ℂ) (σ := Fin 6))) = ⊤ := by
    rw [eq_top_iff]
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
      exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C c,
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.isHomogeneous_C (Fin 6) c)⟩ : 𝒜 0)
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hcover := Proj.iSup_basicOpen_eq_top' 𝒜
    (MvPolynomial.X (R := ℂ) (σ := Fin 6)) (fun j => ⟨1, hx j⟩) hadj
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj]
  exact ⟨AlgebraicGeometry.Proj.twistingSheaf.tensorProductIso
    (MvPolynomial.X (R := ℂ) (σ := Fin 6)) hx hcover a b⟩

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard.invertible_sheaf_classification"]
theorem projectiveSpaceInvertibleSheafClassification
    (M : (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).Modules)
    (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) M) :
    ∃! k : ℤ, Nonempty (M ≅ Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let 𝒮 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 6 → ℂ)
  let b := Pi.basisFun ℂ (Fin 6)
  let eAlg := SymmetricAlgebra.equivMvPolynomial b
  let f : 𝒮 →+*ᵍ 𝒜 :=
    { toRingHom := eAlg.toRingHom
      map_mem := fun {i} {x} hx => by
        dsimp only [𝒜]
        rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial ℂ (Fin 6 → ℂ) b i]
        exact ⟨x, hx, rfl⟩ }
  let g : 𝒜 →+*ᵍ 𝒮 :=
    { toRingHom := eAlg.symm.toRingHom
      map_mem := fun {i} {y} hy => by
        dsimp only [𝒜] at hy
        rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial ℂ (Fin 6 → ℂ) b i] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        simpa [eAlg] using hx }
  let eProj : Proj 𝒜 ≅ Proj 𝒮 :=
    Proj.mapIso f g eAlg.apply_symm_apply eAlg.symm_apply_apply
  have hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒮).map f :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective f eAlg.surjective
  have heHom : eProj.hom = Proj.map f hf := Proj.mapIso_hom f g _ _
  have hTwist (k : ℤ) :
      (Scheme.Modules.pullback eProj.hom).obj (Proj.twistingSheaf 𝒮 k) ≅
        Proj.twistingSheaf 𝒜 k :=
    (Scheme.Modules.pullbackCongr heHom).app (Proj.twistingSheaf 𝒮 k) ≪≫
      asIso (Proj.pullbackTwistingSheafMap f hf k)
  have hPullInv (X : (Proj 𝒜).Modules) :
      (Scheme.Modules.pullback eProj.hom).obj ((Scheme.Modules.pullback eProj.inv).obj X) ≅ X :=
    (Scheme.Modules.pullbackComp eProj.hom eProj.inv).app X ≪≫
      (Scheme.Modules.pullbackCongr eProj.hom_inv_id).app X ≪≫
      (Scheme.Modules.pullbackId _).app X
  have hInvPull (Y : (Proj 𝒮).Modules) :
      (Scheme.Modules.pullback eProj.inv).obj ((Scheme.Modules.pullback eProj.hom).obj Y) ≅ Y :=
    (Scheme.Modules.pullbackComp eProj.inv eProj.hom).app Y ≪≫
      (Scheme.Modules.pullbackCongr eProj.inv_hom_id).app Y ≪≫
      (Scheme.Modules.pullbackId _).app Y
  have hV : 2 ≤ Module.finrank ℂ (Fin 6 → ℂ) := by
    rw [Module.finrank_fin_fun]
    decide
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf (Proj 𝒮) :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback eProj.inv).obj ⟨M, hM⟩
  obtain ⟨k, ⟨hk⟩⟩ := TauCeti.SymmetricAlgebra.exists_iso_twistingSheaf hV L
  refine ⟨k, ⟨(hPullInv M).symm ≪≫ (Scheme.Modules.pullback eProj.hom).mapIso hk ≪≫ hTwist k⟩, ?_⟩
  intro l ⟨hl⟩
  have hkl : Proj.twistingSheaf 𝒜 k ≅ Proj.twistingSheaf 𝒜 l :=
    ((hPullInv M).symm ≪≫ (Scheme.Modules.pullback eProj.hom).mapIso hk ≪≫ hTwist k).symm ≪≫ hl
  have hklS : Proj.twistingSheaf 𝒮 k ≅ Proj.twistingSheaf 𝒮 l :=
    (hInvPull _).symm ≪≫
      (Scheme.Modules.pullback eProj.inv).mapIso (hTwist k ≪≫ hkl ≪≫ (hTwist l).symm) ≪≫
      hInvPull _
  exact ((TauCeti.SymmetricAlgebra.nonempty_iso_twistingSheaf_iff_eq hV k l).mp ⟨hklS⟩).symm

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard"]
theorem projectiveSpacePicard :
    ∃ e : ℤ ≃ TauCeti.AlgebraicGeometry.LineBundleClass
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)),
      (∀ k : ℤ, e k = TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ⟨Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k,
          projectiveSpaceTwistInvertible k⟩) ∧
      (∀ a b : ℤ, e (a + b) = e a * e b) := by
  classical
  let L : ℤ → TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) :=
    fun k ↦ ⟨Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k,
      projectiveSpaceTwistInvertible k⟩
  let q : ℤ → TauCeti.AlgebraicGeometry.LineBundleClass
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) :=
    fun k ↦ TauCeti.AlgebraicGeometry.LineBundleClass.mk (L k)
  have hq_injective : Function.Injective q := by
    intro a b hab
    obtain ⟨k, _hk, huniq⟩ :=
      projectiveSpaceInvertibleSheafClassification (L a).obj (L a).property
    have ha : a = k := huniq a ⟨Iso.refl _⟩
    have hb : b = k :=
      huniq b (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hab)
    exact ha.trans hb.symm
  have hq_surjective : Function.Surjective q := by
    intro c
    obtain ⟨M, rfl⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective c
    obtain ⟨k, hk, _⟩ :=
      projectiveSpaceInvertibleSheafClassification M.obj M.property
    refine ⟨k, TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr ?_⟩
    obtain ⟨e⟩ := hk
    exact ⟨e.symm⟩
  let e := Equiv.ofBijective q ⟨hq_injective, hq_surjective⟩
  refine ⟨e, fun k ↦ rfl, ?_⟩
  intro a b
  change TauCeti.AlgebraicGeometry.LineBundleClass.mk (L (a + b)) =
    TauCeti.AlgebraicGeometry.LineBundleClass.mk (L a) *
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (L b)
  rw [← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
  apply TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
  obtain ⟨eab⟩ := projectiveSpaceTwistTensorAdd a b
  exact ⟨eab.symm⟩

end HodgeAtoms
