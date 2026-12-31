module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.isogeny_factorization
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.FaithfullyFlat
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace HodgeAtoms

/-- A split torus is smooth over its base. -/
private theorem IsSplitTorusOver.smooth {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) : Smooth T.X.hom := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  haveI : Finite I := hI
  have hsplit : TauCeti.GroupScheme.IsSplitTorus (splitTorusOver S I) := by
    rw [splitTorusOver_def]
    haveI : AddGroup.FG (I →₀ ℤ) := AddGroup.fg_iff_mul_fg.mpr inferInstance
    exact TauCeti.GroupScheme.isSplitTorus_diagonalizable (S := S) (I →₀ ℤ)
  exact TauCeti.GroupScheme.IsSplitTorus.smooth (hsplit.of_iso e.symm)

/-- Over a field, the first factor of an isogeny of commutative group schemes is surjective as
soon as the positive powers of the middle term are. -/
private theorem surjective_of_isIsogeny_comp_over_field {k : Type u} [Field k]
    {A B C : Grp (Over (Spec (.of k)))} (hA : IsCommMonObj A.X) (hB : IsCommMonObj B.X)
    (r : A ⟶ B) (i : B ⟶ C) (hi : TauCeti.GroupScheme.IsIsogeny i)
    (hri : TauCeti.GroupScheme.IsIsogeny (r ≫ i))
    (hpow : ∀ n : ℕ, 0 < n → Surjective ((𝟙 B.X) ^ n : B.X ⟶ B.X).left) :
    Surjective r.hom.hom.left := by
  have := hA
  have := hB
  have := hi.isFinite
  have := hi.flat
  have := hri.surjective
  have : IsLocallyNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : LocallyOfFinitePresentation (kernel i).X.hom := inferInstance
  have : Surjective (kernel i).X.hom := by
    refine ⟨fun s => ⟨(η : 𝟙_ (Over (Spec (.of k))) ⟶ (kernel i).X).left s, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, Over.w (η : 𝟙_ (Over (Spec (.of k))) ⟶ (kernel i).X)]
    rfl
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨s0⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  let n := (kernel i).X.hom.finrank s0
  have hn : 0 < n :=
    (Scheme.Hom.one_le_finrank_iff_surjective (kernel i).X.hom).2 inferInstance s0
  let j := (r ≫ i).hom.hom.left
  let P : Over (Spec (.of k)) := Over.mk (pullback.fst j i.hom.hom.left ≫ A.X.hom)
  let a : P ⟶ A.X := Over.homMk (pullback.fst j i.hom.hom.left) rfl
  let b : P ⟶ B.X := Over.homMk (pullback.snd j i.hom.hom.left) (by
    change pullback.snd j i.hom.hom.left ≫ B.X.hom = pullback.fst j i.hom.hom.left ≫ A.X.hom
    rw [← Over.w i.hom.hom, ← Category.assoc, ← pullback.condition, Category.assoc]
    exact congrArg (pullback.fst j i.hom.hom.left ≫ ·) (Over.w (r ≫ i).hom.hom))
  have hab : a ≫ (r ≫ i).hom.hom = b ≫ i.hom.hom :=
    Over.OverMorphism.ext pullback.condition
  have hy : (b / (a ≫ r.hom.hom)) ≫ i.hom.hom = 1 := by
    rw [GrpObj.div_comp, Category.assoc, ← Grp.comp_hom_hom, hab, div_self']
  have hx : (b / (a ≫ r.hom.hom)) ^ n = 1 := by
    have h1 := point_pow_finrank_eq_one (kernel i) P n
      (fun u => congrArg _ (Subsingleton.elim _ _))
      (TauCeti.GroupScheme.kernelLift (f := i) _ hy)
    have h2 := congrArg (· ≫ (kernel.ι i).hom.hom) h1
    simp only [MonObj.pow_comp, MonObj.one_comp, TauCeti.GroupScheme.kernelLift_ι] at h2
    exact h2
  have hbn : b ^ n = (a ^ n) ≫ r.hom.hom := by
    let := Hom.commGroup (G := B.X) (X := P)
    rw [div_pow, div_eq_one] at hx
    rw [MonObj.pow_comp]
    exact hx
  have hbn' : b ≫ ((𝟙 B.X) ^ n : B.X ⟶ B.X) = (a ^ n) ≫ r.hom.hom := by
    rw [MonObj.comp_pow, Category.comp_id, hbn]
  have : Surjective b.left := by
    change Surjective (pullback.snd j i.hom.hom.left)
    have : Surjective j := hri.surjective
    infer_instance
  have := hpow n hn
  have : Surjective ((a ^ n).left ≫ r.hom.hom.left) := by
    have h := congrArg CommaMorphism.left hbn'
    change b.left ≫ ((𝟙 B.X) ^ n : B.X ⟶ B.X).left = (a ^ n).left ≫ r.hom.hom.left at h
    rw [← h]
    infer_instance
  exact Surjective.of_comp (a ^ n).left r.hom.hom.left

/-- A homomorphism of split tori whose composite with an isogeny is an isogeny is itself an
isogeny. -/
@[blueprint "HodgeAtoms.IsSplitTorusOver.isIsogeny_of_comp"]
theorem IsSplitTorusOver.isIsogeny_of_comp {S : Scheme.{u}} {A B C : Grp (Over S)}
    (hA : IsSplitTorusOver A) (hB : IsSplitTorusOver B) (r : A ⟶ B) (i : B ⟶ C)
    (hi : TauCeti.GroupScheme.IsIsogeny i) (hri : TauCeti.GroupScheme.IsIsogeny (r ≫ i)) :
    TauCeti.GroupScheme.IsIsogeny r := by
  have := hA.isCommMonObj
  have := hB.isCommMonObj
  have := hA.locallyOfFinitePresentation
  have := hB.locallyOfFinitePresentation
  have := hA.smooth
  have := hB.smooth
  have := hi.isFinite
  have : IsFinite r.hom.hom.left := by
    have : IsFinite (r.hom.hom.left ≫ i.hom.hom.left) := hri.isFinite
    exact IsFinite.of_comp r.hom.hom.left i.hom.hom.left
  have : LocallyOfFinitePresentation r.hom.hom.left := by
    have : LocallyOfFinitePresentation (r.hom.hom.left ≫ B.X.hom) := by
      rw [Over.w]; infer_instance
    exact locallyOfFinitePresentation_of_comp r.hom.hom.left B.X.hom
  have : Surjective r.hom.hom.left := by
    refine ⟨fun x => ?_⟩
    let s := B.X.hom x
    let p := S.fromSpecResidueField s
    let F := Over.pullback p
    have hcA : IsCommMonObj (F.obj A.X) := inferInstance
    have hcB : IsCommMonObj (F.obj B.X) := inferInstance
    have hri' : TauCeti.GroupScheme.IsIsogeny (F.mapGrp.map r ≫ F.mapGrp.map i) := by
      rw [← F.mapGrp.map_comp]
      exact hri.baseChange p
    have hpow : ∀ n : ℕ, 0 < n → Surjective ((𝟙 (F.obj B.X)) ^ n : F.obj B.X ⟶ F.obj B.X).left := by
      intro n hn
      have h : F.map ((𝟙 B.X) ^ n) = (𝟙 (F.obj B.X)) ^ n := by
        rw [← F.map_id]
        exact map_pow (F.homMonoidHom) _ n
      rw [← h]
      exact MorphismProperty.overPullbackMap p _ (hB.finite_flat_surjective_pow hn).2.2
    have hs : Surjective (F.map r.hom.hom).left :=
      surjective_of_isIsogeny_comp_over_field hcA hcB (F.mapGrp.map r) (F.mapGrp.map i)
        (hi.baseChange p) hri' hpow
    obtain ⟨x', hx'⟩ : x ∈ Set.range (B.X.hom.fiberι s) := by
      rw [Scheme.Hom.range_fiberι]
      rfl
    obtain ⟨y, hy⟩ := hs.surj x'
    refine ⟨pullback.fst A.X.hom p y, ?_⟩
    have h : (F.map r.hom.hom).left ≫ pullback.fst B.X.hom p =
        pullback.fst A.X.hom p ≫ r.hom.hom.left := by
      simp [F]
    rw [← hx', ← hy]
    exact (congrArg (fun q => q y) h).symm
  have : Flat r.hom.hom.left :=
    CategoryTheory.Over.Hom.flat_left_of_finite_of_surjective r.hom.hom
  rw [TauCeti.GroupScheme.isIsogeny_iff]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end HodgeAtoms
