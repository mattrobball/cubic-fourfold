module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Tower
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Localization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.RingTheory.Localization.Module
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.TowerBaseChange

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The Stacks associated-module twisting sheaf and the TauCeti local-fractions twisting sheaf
are isomorphic for nonnegative twists. -/
theorem stacksTwistingSheaf_nonempty_iso_tauCeti {S : Type u} {σ : Type u}
    [CommRing S] [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮] (d : ℕ) :
    Nonempty ((Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheafModule 𝒮
        ((d : ℕ) : ℤ) : (AlgebraicGeometry.Proj 𝒮).Modules) ≅
      AlgebraicGeometry.Proj.twistingSheaf 𝒮 ((d : ℕ) : ℤ)) := by
  let M : (Proj 𝒮).Modules :=
    Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheafModule 𝒮 ((d : ℕ) : ℤ)
  let L := Proj.twistingSheaf 𝒮 ((d : ℕ) : ℤ)
  let e (x : ProjectiveSpectrum 𝒮) :=
    LocalizedModule.equivLocalization x.asHomogeneousIdeal.toIdeal.primeCompl
  have hshift (a : S) (i j : ℕ) (h : (j : ℤ) = (i : ℤ) + (d : ℤ)) :
      a ∈ Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading 𝒮 ((d : ℕ) : ℤ)
          (i : ℤ) ↔ a ∈ 𝒮 j := by
    rw [Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading_apply, ← h,
      Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.integerGrading_natCast,
      Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.mem_homogeneousSubmodule]
  let f (V : (Proj 𝒮).Opens) : Γ(M, V) →+ Γ(L, V) :=
    { toFun := fun a => ⟨fun x => e x.val (a.val x), by
        intro x
        obtain ⟨W, hx, j, i, r, s, hr, hs, h, hw⟩ := a.property x
        refine ⟨W, hx, j, i, i + d, by omega, ⟨r, (hshift r i (i + d) (by omega)).mp hr⟩,
          ⟨s, hs⟩, h, fun y => ?_⟩
        exact (congrArg (e y.val) (hw y)).trans (LocalizedModule.equivLocalization_mk _ _ _)⟩
      map_zero' := by
        apply Subtype.ext
        exact funext fun x => (e x.val).map_zero
      map_add' := fun a b => by
        apply Subtype.ext
        exact funext fun x => (e x.val).map_add (a.val x) (b.val x) }
  let g (V : (Proj 𝒮).Opens) : Γ(L, V) →+ Γ(M, V) :=
    { toFun := fun a => ⟨fun x => (e x.val).symm (a.val x), by
        intro x
        obtain ⟨W, hx, j, i, k, hk, r, s, h, hw⟩ := a.property x
        refine ⟨W, hx, j, i, r.val, s.val, (hshift r.val i k hk).mpr r.property, s.property,
          h, fun y => ?_⟩
        exact (congrArg (e y.val).symm (hw y)).trans
          (LocalizedModule.equivLocalization_symm_mk _ _ _)⟩
      map_zero' := by
        apply Subtype.ext
        exact funext fun x => (e x.val).symm.map_zero
      map_add' := fun a b => by
        apply Subtype.ext
        exact funext fun x => (e x.val).symm.map_add (a.val x) (b.val x) }
  let φ : M ⟶ L := Scheme.Modules.homMk f (by
    intro V r a
    apply Subtype.ext
    exact funext fun x => (e x.val).map_smul (r.val x).val (a.val x))
    (fun _ _ _ _ => rfl)
  let ψ : L ⟶ M := Scheme.Modules.homMk g (by
    intro V r a
    apply Subtype.ext
    exact funext fun x => (e x.val).symm.map_smul (r.val x).val (a.val x))
    (fun _ _ _ _ => rfl)
  refine ⟨Scheme.Modules.isoMk φ ψ ?_ ?_⟩
  · intro V a
    apply Subtype.ext
    exact funext fun x => (e x.val).symm_apply_apply (a.val x)
  · intro V a
    apply Subtype.ext
    exact funext fun x => (e x.val).apply_symm_apply (a.val x)

/-- The polynomial projective space over a field, with coordinates indexed by `ULift (Fin (n+1))`,
is a projective tower over `Spec K` with its twisting sheaf. -/
theorem isProjectiveTower_projMvPolynomial (K : Type u) [Field K] (n : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K
    let p : AlgebraicGeometry.Proj A ⟶ AlgebraicGeometry.Spec (CommRingCat.of K) :=
      AlgebraicGeometry.Proj.toSpecZero A ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin (n + 1))) K).symm.toRingHom)
    Stacks.Chow.IsProjectiveTower n p (AlgebraicGeometry.Proj.twistingSheaf A 1) := by
  classical
  let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K
  let B := Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K n
  let p : AlgebraicGeometry.Proj A ⟶ AlgebraicGeometry.Spec (CommRingCat.of K) :=
    AlgebraicGeometry.Proj.toSpecZero A ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom
      (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin (n + 1))) K).symm.toRingHom)
  show Stacks.Chow.IsProjectiveTower n p (AlgebraicGeometry.Proj.twistingSheaf A 1)
  let eAtoB : MvPolynomial (ULift.{u} (Fin (n + 1))) K ≃ₐ[K]
      MvPolynomial (Fin (n + 1)) K := MvPolynomial.renameEquiv K Equiv.ulift
  let g : B →+*ᵍ A :=
    { toRingHom := eAtoB.symm.toRingHom
      map_mem := fun {i x} hx =>
        (MvPolynomial.mem_homogeneousSubmodule i _).2
          ((MvPolynomial.mem_homogeneousSubmodule i _).1 hx |>.rename_isHomogeneous) }
  let gInv : A →+*ᵍ B :=
    { toRingHom := eAtoB.toRingHom
      map_mem := fun {i x} hx =>
        (MvPolynomial.mem_homogeneousSubmodule i _).2
          ((MvPolynomial.mem_homogeneousSubmodule i _).1 hx |>.rename_isHomogeneous) }
  have hcomp : ∀ x : MvPolynomial (Fin (n + 1)) K, gInv (g x) = x := by
    intro x
    change eAtoB (eAtoB.symm x) = x
    exact eAtoB.apply_symm_apply x
  have hcomp' : ∀ x : MvPolynomial (ULift.{u} (Fin (n + 1))) K, g (gInv x) = x := by
    intro x
    change eAtoB.symm (eAtoB x) = x
    exact eAtoB.symm_apply_apply x
  have hgg : g.comp gInv = GradedRingHom.id A := by
    apply GradedRingHom.ext
    intro x
    exact hcomp' x
  have hgg' : gInv.comp g = GradedRingHom.id B := by
    apply GradedRingHom.ext
    intro x
    exact hcomp x
  have hgIrr : HomogeneousIdeal.irrelevant A ≤ (HomogeneousIdeal.irrelevant B).map g :=
    HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range g
      (fun d hd h hh => ⟨gInv h, hcomp' h⟩)
  have hgInvIrr : HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map gInv :=
    HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range gInv
      (fun d hd h hh => ⟨g h, hcomp h⟩)
  haveI : IsIso (AlgebraicGeometry.Proj.map g hgIrr) :=
    Stacks.AlgebraicGeometry.Proj.isIso_map hgIrr hgInvIrr hgg' hgg
  let e : AlgebraicGeometry.Proj A ≅ AlgebraicGeometry.Proj B :=
    asIso (AlgebraicGeometry.Proj.map g hgIrr)
  have hscalar :
      Stacks.ProjectiveCohomology.polyDegreeZeroHom K n ≫
          CommRingCat.ofHom g.gradedZeroRingHom =
        CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin (n + 1))) K).symm.toRingHom := by
    rw [Stacks.ProjectiveCohomology.polyDegreeZeroHom_eq_ofHom_algebraMap]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    apply Subtype.ext
    change (MvPolynomial.renameEquiv K Equiv.ulift.symm)
      (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) K) = MvPolynomial.C r
    simp
  have he : e.hom ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n = p := by
    have hmap := AlgebraicGeometry.Proj.map_toSpecZero g hgIrr
    have hproj : Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n =
        AlgebraicGeometry.Proj.toSpecZero B ≫
          AlgebraicGeometry.Spec.map (Stacks.ProjectiveCohomology.polyDegreeZeroHom K n) := by
      rw [Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.projToSpecCoeff_eq_projModelToSpec K n,
        Stacks.ProjectiveCohomology.projModelToSpec_eq]
    change AlgebraicGeometry.Proj.map g hgIrr ≫
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n = p
    rw [hproj, ← Category.assoc]
    rw [hmap]
    rw [Category.assoc]
    rw [← AlgebraicGeometry.Spec.map_comp]
    rw [hscalar]
  have hcoverB : ⨆ i : Fin (n + 1),
      AlgebraicGeometry.Proj.basicOpen B (MvPolynomial.X i) = ⊤ :=
    Stacks.ProjectiveSpace.iSup_basicOpen_X_eq_top K (Fin (n + 1))
  have hLX : IsIso (AlgebraicGeometry.Proj.pullbackTwistingSheafMap g hgIrr 1) :=
    AlgebraicGeometry.Proj.isIso_pullbackTwistingSheafMap g hgIrr
      (fun i : Fin (n + 1) => MvPolynomial.X i)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hcoverB 1
  let eL : AlgebraicGeometry.Proj.twistingSheaf A 1 ≅
      (Scheme.Modules.pullback (AlgebraicGeometry.Proj.map g hgIrr)).obj
        (AlgebraicGeometry.Proj.twistingSheaf B 1) :=
    (asIso (AlgebraicGeometry.Proj.pullbackTwistingSheafMap g hgIrr 1)).symm
  obtain ⟨τB⟩ := stacksTwistingSheaf_nonempty_iso_tauCeti
    (S := MvPolynomial (Fin (n + 1)) K)
    (σ := Submodule K (MvPolynomial (Fin (n + 1)) K)) B 1
  let eL' : AlgebraicGeometry.Proj.twistingSheaf A 1 ≅
      (Scheme.Modules.pullback (AlgebraicGeometry.Proj.map g hgIrr)).obj
        (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheafModule B 1) :=
    eL ≪≫ (Scheme.Modules.pullback (AlgebraicGeometry.Proj.map g hgIrr)).mapIso τB.symm
  exact Stacks.Chow.IsProjectiveTower.of_iso_left e he eL'
    (Stacks.WeilDeRham.isProjectiveTower_projToSpecCoeff K n)

end HodgeAtoms.Stack
