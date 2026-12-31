module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.operations.map.api
import HodgeAtoms.Nodes.«def».scheme_grr.family_flat_gysin
import HodgeAtoms.Nodes.«def».scheme_grr.family_gysin_cap
import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.Coproduct
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinMapComposition
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.FlatPullbackClassOpenImmersion
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CapFundamentalFormula
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedRestrictionFlatCommute
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.FlatPullback
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent

/-! # The Gysin map of a disjoint union -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace HodgeAtoms.SchemeGRR

/-- Let a regular closed immersion `i : N ⟶ X` of codimension `r` be given, where `N` is the
disjoint union of finitely many schemes `Z x`. The Gysin map of `i` along `g : V ⟶ X` is the sum of
the Gysin maps of the restrictions of `i` to the schemes `Z x`. -/
theorem regularGysinAlong_disjoint (C : ChowSituation.{u}) {N X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : N ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) {J : Type} [Fintype J] (Z : J → Scheme.{u})
    (ι : ∀ x, Z x ⟶ N) (hι : Nonempty (IsColimit (Cofan.mk N ι)))
    [∀ x, IsClosedImmersion (ι x ≫ i)] (hx : ∀ x, IsRegularClosedImmersionOfCodim (ι x ≫ i) r)
    (g : V ⟶ X) [LocallyOfFiniteType g] (p : ∀ x, pullback (ι x ≫ i) g ⟶ pullback i g)
    [∀ x, IsProper (p x)] (hp : ∀ x, p x ≫ pullback.fst i g = pullback.fst (ι x ≫ i) g ≫ ι x)
    (hp' : ∀ x, p x ≫ pullback.snd i g = pullback.snd (ι x ≫ i) g)
    (a : DirectSum ℤ fun j : ℤ => TensorProduct ℤ ℚ (chowGroup C (g ≫ sX) j)) :
    regularGysinAlong C sX i hreg g a =
      ∑ x, rationalProperChowPushforward C (pullback.fst (ι x ≫ i) g ≫ (ι x ≫ i) ≫ sX)
        (pullback.fst i g ≫ i ≫ sX) (f := p x) (by rw [reassoc_of% (hp x), Category.assoc])
        (regularGysinAlong C sX (ι x ≫ i) (hx x) g a) := by
  classical
  haveI hcol : IsColimit (Cofan.mk N ι) := hι.some
  obtain ⟨e, hιe⟩ : ∃ e : (∐ Z) ≅ N, ∀ x, Sigma.ι Z x ≫ e.hom = ι x :=
    ⟨(colimit.isColimit (Discrete.functor Z)).coconePointUniqueUpToIso hcol,
      fun x => colimit.comp_coconePointUniqueUpToIso_hom hcol (⟨x⟩ : Discrete J)⟩
  haveI : ∀ x, IsOpenImmersion (ι x) := by
    intro x
    rw [← hιe x]
    infer_instance
  have hple : ∀ y, p y = (pullbackRightPullbackFstIso i g (ι y)).inv ≫
      pullback.snd (ι y) (pullback.fst i g) := by
    intro y
    have e1 : (pullbackRightPullbackFstIso i g (ι y)).inv ≫
        pullback.fst (ι y) (pullback.fst i g) = pullback.fst (ι y ≫ i) g := by
      rw [← pullbackRightPullbackFstIso_hom_fst]
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have e2 : (pullbackRightPullbackFstIso i g (ι y)).inv ≫
        pullback.snd (ι y) (pullback.fst i g) ≫ pullback.snd i g =
          pullback.snd (ι y ≫ i) g := by
      rw [← pullbackRightPullbackFstIso_hom_snd]
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply pullback.hom_ext
    · rw [hp y]
      simp only [Category.assoc]
      rw [← pullback.condition, ← Category.assoc, e1]
    · rw [hp' y]
      simp only [Category.assoc]
      rw [e2]
  haveI : ∀ x, IsOpenImmersion (p x) := by
    intro x
    rw [hple x]
    infer_instance
  have hpS : ∀ x, p x ≫ (pullback.fst i g ≫ i ≫ sX) =
      pullback.fst (ι x ≫ i) g ≫ (ι x ≫ i) ≫ sX := by
    intro x
    rw [reassoc_of% (hp x), Category.assoc]
  have hιinv : ∀ (z : J) (w : Z z), e.inv (ι z w) = Sigma.ι Z z w := by
    intro z w
    rw [← hιe z]
    simp
  have hdisjι : Pairwise fun x y => Disjoint (Set.range (ι x)) (Set.range (ι y)) := by
    intro x y hxy
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hpoint : Sigma.ι Z x a = Sigma.ι Z y b := by
      rw [← hιinv x a, ← hιinv y b, hb]
    exact hxy (congrArg Sigma.fst ((sigmaι_eq_iff Z x y a b).mp hpoint))
  have hdisjp : Pairwise fun x y => Disjoint (Set.range (p x)) (Set.range (p y)) := by
    intro x y hxy
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : pullback.fst i g (p x a) ∈ Set.range (ι x) := by
      refine ⟨pullback.fst (ι x ≫ i) g a, ?_⟩
      simp only [← Scheme.Hom.comp_apply, hp x]
    have h2 : pullback.fst i g (p x a) ∈ Set.range (ι y) := by
      refine ⟨pullback.fst (ι y ≫ i) g b, ?_⟩
      rw [← hb]
      simp only [← Scheme.Hom.comp_apply, hp y]
    exact Set.disjoint_left.mp (hdisjι hxy) h1 h2
  have hcover : ∀ η : ↥(pullback i g), ∃ x, η ∈ Set.range (p x) := by
    intro η
    have hmem : e.inv (pullback.fst i g η) ∈ ⨆ x, (Sigma.ι Z x).opensRange := by
      rw [Stacks.AlgebraicGeometry.iSup_opensRange_sigmaι_of_small]
      exact trivial
    obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
    obtain ⟨a, ha'⟩ := Scheme.Hom.mem_opensRange.mp hx
    have ha : ι x a = pullback.fst i g η := by
      rw [← hιe x]
      show e.hom (Sigma.ι Z x a) = pullback.fst i g η
      rw [ha']
      simp
    have hη : η ∈ Set.range (pullback.snd (ι x) (pullback.fst i g)) := by
      have h1 : η ∈ (pullback.snd (ι x) (pullback.fst i g)).opensRange := by
        rw [Scheme.Hom.opensRange_pullbackSnd]
        exact ⟨a, ha⟩
      exact Scheme.Hom.mem_opensRange.mp h1
    obtain ⟨w₁, rfl⟩ := hη
    exact ⟨x, (pullbackRightPullbackFstIso i g (ι x)).hom w₁, by rw [hple x]; simp⟩
  have hcover' : ∀ η : ↥(pullback i g), ∃ x : ULift.{u} J, η ∈ Set.range (p x.down) := by
    intro η
    obtain ⟨x, hx⟩ := hcover η
    exact ⟨ULift.up x, hx⟩
  have hdisjp' : Pairwise fun x' y' : ULift.{u} J =>
      Disjoint (Set.range (p x'.down)) (Set.range (p y'.down)) := by
    intro x' y' hxy
    exact hdisjp (fun h => hxy (ULift.ext_iff.mpr h))
  have hclopen := isClopenDecomposition_of_isOpenImmersion_cover
    (fun x : ULift.{u} J => p x.down) hcover' hdisjp'
  -- The Gysin class of `ι y ≫ i` is the composite of the flat class of `ι y` with that of `i`.
  have hclass : ∀ y, regularNormalGysinClass C ((ι y ≫ i) ≫ sX) sX (ι y ≫ i) rfl (hx y) =
      BivariantClass.copy C (gysinSystemOfInvertible C) ((ι y ≫ i) ≫ sX) sX rfl
        (comp_comp_structureMorphism_eq (Category.assoc (ι y) i sX).symm rfl)
        (comp_comp_structureMorphism_eq (Category.assoc (ι y) i sX).symm rfl) (by simp)
        (bivariantCompositeOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX) sX (ι y) i
          (Category.assoc (ι y) i sX).symm rfl (-((0 : ℕ) : ℤ)) (r : ℤ)
          (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
            (ι y) (Category.assoc (ι y) i sX).symm)
          (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)) := by
    intro y
    haveI : IsLocallyNoetherian (Z y) := LocallyOfFiniteType.isLocallyNoetherian ((ι y ≫ i) ≫ sX)
    haveI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    have hlci_i : Stacks.AlgebraicGeometry.IsLocalCompleteIntersectionMorphism i :=
      Stacks.AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_isRegularImmersion i
        (IsRegularClosedImmersionOfCodim.isRegularImmersion i hreg)
    have hlci_iy : Stacks.AlgebraicGeometry.IsLocalCompleteIntersectionMorphism (ι y ≫ i) :=
      Stacks.AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_isRegularImmersion (ι y ≫ i)
        (IsRegularClosedImmersionOfCodim.isRegularImmersion (ι y ≫ i) (hx y))
    have hlci_ιy : Stacks.AlgebraicGeometry.IsLocalCompleteIntersectionMorphism (ι y) :=
      Stacks.AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_isOpenImmersion (ι y)
    have h_i : GysinMapExists i := GysinMapExists.of_isImmersion i
    have h_iy : GysinMapExists (ι y ≫ i) := GysinMapExists.of_isImmersion (ι y ≫ i)
    obtain ⟨hF, hcomp⟩ := lciGysinMap_comp C ((ι y ≫ i) ≫ sX) (i ≫ sX) sX
      (Category.assoc (ι y) i sX).symm rfl hlci_ιy hlci_i h_iy h_i
    have hn : (-((0 : ℕ) : ℤ)) + (r : ℤ) = (r : ℤ) := by simp
    have heq : (regularNormalGysinClass C ((ι y ≫ i) ≫ sX) sX (ι y ≫ i) rfl (hx y)).toCompleted C =
        (BivariantClass.copy C (gysinSystemOfInvertible C) ((ι y ≫ i) ≫ sX) sX rfl
          (comp_comp_structureMorphism_eq (Category.assoc (ι y) i sX).symm rfl)
          (comp_comp_structureMorphism_eq (Category.assoc (ι y) i sX).symm rfl) hn
          (bivariantCompositeOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX) sX (ι y) i
            (Category.assoc (ι y) i sX).symm rfl (-((0 : ℕ) : ℤ)) (r : ℤ)
            (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
              (ι y) (Category.assoc (ι y) i sX).symm)
            (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg))).toCompleted C := by
      rw [← lciGysinMap_eq_toCompleted_regularNormalGysinClass C sX (ι y ≫ i) (hx y) hlci_iy h_iy,
        hcomp,
        lciGysinMap_eq_toCompleted_flatPullback C ((ι y ≫ i) ≫ sX) (i ≫ sX) (ι y)
          (Category.assoc (ι y) i sX).symm hlci_ιy hF 0 (relativeDimension_of_isOpenImmersion (ι y)),
        ← flatPullbackBivariantClassOfIsOpenImmersionOfInvertible_eq,
        lciGysinMap_eq_toCompleted_regularNormalGysinClass C sX i hreg hlci_i h_i,
        completedBivariantCompositeOfInvertible_toCompleted C ((ι y ≫ i) ≫ sX) (i ≫ sX) sX (ι y) i
          (Category.assoc (ι y) i sX).symm rfl hn _ _]
    have hseq := congrFun (congrArg
      (completedBivariantSequenceOfInvertible C ((ι y ≫ i) ≫ sX) sX (ι y ≫ i)
        (comp_comp_structureMorphism_eq (Category.assoc (ι y) i sX).symm rfl)) heq) (r : ℤ)
    rw [completedBivariantSequenceOfInvertible_toCompleted_self,
      completedBivariantSequenceOfInvertible_toCompleted_self] at hseq
    exact hseq
  -- Restricting the Gysin image to the `y`-th piece is the Gysin image of `ι y ≫ i`.
  have hcap : ∀ (y : J) (n : ℤ) (α : chowGroup C (g ≫ sX) n),
      chowGroupRestrict C (pullback.fst i g ≫ i ≫ sX) (pullback.fst (ι y ≫ i) g ≫ (ι y ≫ i) ≫ sX)
          (p y) (hpS y) (n - (r : ℤ))
          ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g n α) =
        (regularNormalGysinClass C ((ι y ≫ i) ≫ sX) sX (ι y ≫ i) rfl (hx y)).cap g n α := by
    intro y n α
    set γi : BivariantClass C (gysinSystemOfInvertible C) (i ≫ sX) sX i rfl (r : ℤ) :=
      regularNormalGysinClass C (i ≫ sX) sX i rfl hreg with hγi
    set β0 : chowGroup C (pullback.fst i g ≫ i ≫ sX) (n - (r : ℤ)) := γi.cap g n α with hβ0
    have hfιy : ι y ≫ (i ≫ sX) = (ι y ≫ i) ≫ sX := (Category.assoc (ι y) i sX).symm
    have hcopy : (BivariantClass.copy C (gysinSystemOfInvertible C) ((ι y ≫ i) ≫ sX) sX rfl
          (comp_comp_structureMorphism_eq hfιy rfl)
          (comp_comp_structureMorphism_eq hfιy rfl) (by simp : (-((0 : ℕ) : ℤ)) + (r : ℤ) = (r : ℤ))
          (bivariantCompositeOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX) sX (ι y) i hfιy rfl
            (-((0 : ℕ) : ℤ)) (r : ℤ)
            (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
              (ι y) hfιy) γi)).cap g n α ≍
        (bivariantCompositeOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX) sX (ι y) i hfιy rfl
            (-((0 : ℕ) : ℤ)) (r : ℤ)
            (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
              (ι y) hfιy) γi).cap g n α := by
      rw [BivariantClass.copy_cap_eq rfl _ _ (by simp : (-((0 : ℕ) : ℤ)) + (r : ℤ) = (r : ℤ)),
        chowPushforwardOfIso_congr_apply C _ _ (pullback.congrHom rfl rfl).hom (𝟙 _)
          (by apply pullback.hom_ext <;> simp [pullback.congrHom]) _ (Category.id_comp _) _,
        chowPushforwardOfIso_id]
      exact chowGroupDegreeEquiv_heq C _ _ _
    have hcomp : (bivariantCompositeOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX) sX (ι y) i hfιy rfl
            (-((0 : ℕ) : ℤ)) (r : ℤ)
            (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
              (ι y) hfιy) γi).cap g n α ≍
        properChowPushforward C (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
          (pullback.fst (ι y ≫ i) g ≫ (ι y ≫ i) ≫ sX)
          (pullbackRightPullbackFstIso i g (ι y)).hom
          (pullbackRightPullbackFstIso_hom_comp_fst_comp ((ι y ≫ i) ≫ sX) (ι y) i g)
          ((n - (r : ℤ)) - (-((0 : ℕ) : ℤ))) (properPushforwardDescends C _ _ _ _ _)
          ((flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
              (ι y) hfιy).cap (pullback.fst i g) (n - (r : ℤ)) β0) := by
      have h1 : (bivariantCompositeOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX) sX (ι y) i hfιy rfl
              (-((0 : ℕ) : ℤ)) (r : ℤ)
              (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
                (ι y) hfιy) γi).cap g n α =
          chowGroupDegreeEquiv C (pullback.fst (ι y ≫ i) g ≫ (ι y ≫ i) ≫ sX)
            (by ring : n - (r : ℤ) - (-((0 : ℕ) : ℤ)) = n - ((-((0 : ℕ) : ℤ)) + (r : ℤ)))
            (bivariantCompositeCap C (gysinSystemOfInvertible C) ((ι y ≫ i) ≫ sX) (i ≫ sX) sX
              (ι y) i hfιy rfl (properPushforwardDescends C) (-((0 : ℕ) : ℤ)) (r : ℤ)
              (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
                (ι y) hfιy) γi g n α) := by
        show (bivariantComposite C (gysinSystemOfInvertible C) ((ι y ≫ i) ≫ sX) (i ≫ sX) sX
            (ι y) i hfιy rfl (-((0 : ℕ) : ℤ)) (r : ℤ)
            (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
              (ι y) hfιy) γi _ _).cap g n α = _
        rw [bivariantComposite_cap]
      rw [h1]
      exact chowGroupDegreeEquiv_heq C _ _ _
    have hflat : (flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX)
            (i ≫ sX) (ι y) hfιy).cap (pullback.fst i g) (n - (r : ℤ)) β0 ≍
        chowGroupRestrict C (pullback.fst i g ≫ i ≫ sX)
          (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
          (pullback.snd (ι y) (pullback.fst i g))
          (pullbackSnd_comp_structureMorphism_eq C ((ι y ≫ i) ≫ sX) (i ≫ sX) (ι y) hfιy
            (pullback.fst i g)) (n - (r : ℤ)) β0 := by
      rw [flatPullbackBivariantClassOfIsOpenImmersionOfInvertible_eq,
        flatPullbackBivariantClassOfInvertible_cap]
      refine (flatPullbackBivariantCap_heq C ((ι y ≫ i) ≫ sX) (i ≫ sX) (ι y) hfιy 0
        (relativeDimension_of_isOpenImmersion (ι y)) _ (pullback.fst i g) (n - (r : ℤ)) β0).trans ?_
      have hcast := cast_flatPullbackChow_eq_chowGroupRestrict C (pullback.fst i g ≫ i ≫ sX)
        (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
        (pullback.snd (ι y) (pullback.fst i g))
        (pullbackSnd_comp_structureMorphism_eq C ((ι y ≫ i) ≫ sX) (i ≫ sX) (ι y) hfιy
          (pullback.fst i g)) (n - (r : ℤ)) (by simp)
        (flatPullbackDescends C _ _ _ _ _ _ (n - (r : ℤ))) β0
      rw [← hcast]
      exact (rec_heq_of_heq (by simp : (n - (r : ℤ)) + ((0 : ℕ) : ℤ) = n - (r : ℤ)) HEq.rfl).symm
    have hflatdeg : chowGroupDegreeEquiv C (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
          (by simp : (n - (r : ℤ)) - (-((0 : ℕ) : ℤ)) = n - (r : ℤ))
          ((flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
              (ι y) hfιy).cap (pullback.fst i g) (n - (r : ℤ)) β0) =
        chowGroupRestrict C (pullback.fst i g ≫ i ≫ sX)
          (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
          (pullback.snd (ι y) (pullback.fst i g))
          (pullbackSnd_comp_structureMorphism_eq C ((ι y ≫ i) ≫ sX) (i ≫ sX) (ι y) hfιy
            (pullback.fst i g)) (n - (r : ℤ)) β0 :=
      eq_of_heq ((chowGroupDegreeEquiv_heq C _ _ _).trans hflat)
    have hpush : properChowPushforward C (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
          (pullback.fst (ι y ≫ i) g ≫ (ι y ≫ i) ≫ sX)
          (pullbackRightPullbackFstIso i g (ι y)).hom
          (pullbackRightPullbackFstIso_hom_comp_fst_comp ((ι y ≫ i) ≫ sX) (ι y) i g)
          (n - (r : ℤ)) (properPushforwardDescends C _ _ _ _ _)
          (chowGroupRestrict C (pullback.fst i g ≫ i ≫ sX)
            (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
            (pullback.snd (ι y) (pullback.fst i g))
            (pullbackSnd_comp_structureMorphism_eq C ((ι y ≫ i) ≫ sX) (i ≫ sX) (ι y) hfιy
              (pullback.fst i g)) (n - (r : ℤ)) β0) =
        chowGroupRestrict C (pullback.fst i g ≫ i ≫ sX) (pullback.fst (ι y ≫ i) g ≫ (ι y ≫ i) ≫ sX)
          (p y) (hpS y) (n - (r : ℤ)) β0 := by
      have e1 : properChowPushforward C (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
            (pullback.fst (ι y ≫ i) g ≫ (ι y ≫ i) ≫ sX)
            (pullbackRightPullbackFstIso i g (ι y)).hom
            (pullbackRightPullbackFstIso_hom_comp_fst_comp ((ι y ≫ i) ≫ sX) (ι y) i g)
            (n - (r : ℤ)) (properPushforwardDescends C _ _ _ _ _) =
          chowPushforwardOfIso C (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
            (pullback.fst (ι y ≫ i) g ≫ (ι y ≫ i) ≫ sX)
            (pullbackRightPullbackFstIso i g (ι y)).hom
            (pullbackRightPullbackFstIso_hom_comp_fst_comp ((ι y ≫ i) ≫ sX) (ι y) i g)
            (n - (r : ℤ)) := rfl
      rw [e1, chowPushforwardOfIso_hom_eq_chowGroupRestrict, chowGroupRestrict_comp,
        chowGroupRestrict_congr C _ _ _ _ _ (p y) (hple y).symm (hpS y)]
    rw [hclass y]
    refine eq_of_heq ((hcopy.trans (hcomp.trans ?_)).symm)
    refine (properChowPushforward_heq_congr C
      (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
      (pullback.fst (ι y ≫ i) g ≫ (ι y ≫ i) ≫ sX)
      (pullbackRightPullbackFstIso i g (ι y)).hom
      (pullbackRightPullbackFstIso_hom_comp_fst_comp ((ι y ≫ i) ≫ sX) (ι y) i g)
      (by simp : (n - (r : ℤ)) - (-((0 : ℕ) : ℤ)) = n - (r : ℤ))
      (properPushforwardDescends C _ _ _ _ _) (properPushforwardDescends C _ _ _ _ _)
      _ (chowGroupDegreeEquiv C (pullback.fst (ι y) (pullback.fst i g) ≫ (ι y ≫ i) ≫ sX)
        (by simp : (n - (r : ℤ)) - (-((0 : ℕ) : ℤ)) = n - (r : ℤ))
        ((flatPullbackBivariantClassOfIsOpenImmersionOfInvertible C ((ι y ≫ i) ≫ sX) (i ≫ sX)
            (ι y) hfιy).cap (pullback.fst i g) (n - (r : ℤ)) β0))
      ((chowGroupDegreeEquiv_heq C _ (by simp : (n - (r : ℤ)) - (-((0 : ℕ) : ℤ)) = n - (r : ℤ)) _).symm)).trans
      (heq_of_eq ?_)
    rw [hflatdeg]
    exact hpush
  -- The integral identity on one degree.
  have key : ∀ (n : ℤ) (α : chowGroup C (g ≫ sX) n),
      (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g n α =
        ∑ x, properChowPushforward C (pullback.fst (ι x ≫ i) g ≫ (ι x ≫ i) ≫ sX)
          (pullback.fst i g ≫ i ≫ sX) (p x) (hpS x) (n - (r : ℤ))
          (properPushforwardDescends C _ _ _ _ _)
          ((regularNormalGysinClass C ((ι x ≫ i) ≫ sX) sX (ι x ≫ i) rfl (hx x)).cap g n α) := by
    intro n α
    have hz : (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g n α -
        ∑ x, properChowPushforward C (pullback.fst (ι x ≫ i) g ≫ (ι x ≫ i) ≫ sX)
          (pullback.fst i g ≫ i ≫ sX) (p x) (hpS x) (n - (r : ℤ))
          (properPushforwardDescends C _ _ _ _ _)
          ((regularNormalGysinClass C ((ι x ≫ i) ≫ sX) sX (ι x ≫ i) rfl (hx x)).cap g n α) = 0 := by
      refine eq_zero_of_chowGroupRestrict_eq_zero C (pullback.fst i g ≫ i ≫ sX)
        (fun x : ULift.{u} J => pullback.fst (ι x.down ≫ i) g ≫ (ι x.down ≫ i) ≫ sX)
        (fun x => p x.down) (fun x => hpS x.down) hclopen (n - (r : ℤ)) _ ?_
      intro y
      rw [map_sub, hcap y.down n α]
      have hsum : chowGroupRestrict C (pullback.fst i g ≫ i ≫ sX)
            (pullback.fst (ι y.down ≫ i) g ≫ (ι y.down ≫ i) ≫ sX) (p y.down) (hpS y.down) (n - (r : ℤ))
          (∑ x, properChowPushforward C (pullback.fst (ι x ≫ i) g ≫ (ι x ≫ i) ≫ sX)
            (pullback.fst i g ≫ i ≫ sX) (p x) (hpS x) (n - (r : ℤ))
            (properPushforwardDescends C _ _ _ _ _)
            ((regularNormalGysinClass C ((ι x ≫ i) ≫ sX) sX (ι x ≫ i) rfl (hx x)).cap g n α)) =
          (regularNormalGysinClass C ((ι y.down ≫ i) ≫ sX) sX (ι y.down ≫ i) rfl (hx y.down)).cap g n α := by
        rw [map_sum]
        have hterm : ∀ x ∈ Finset.univ, x ≠ y.down →
            chowGroupRestrict C (pullback.fst i g ≫ i ≫ sX)
                (pullback.fst (ι y.down ≫ i) g ≫ (ι y.down ≫ i) ≫ sX) (p y.down) (hpS y.down) (n - (r : ℤ))
              (properChowPushforward C (pullback.fst (ι x ≫ i) g ≫ (ι x ≫ i) ≫ sX)
                (pullback.fst i g ≫ i ≫ sX) (p x) (hpS x) (n - (r : ℤ))
                (properPushforwardDescends C _ _ _ _ _)
                ((regularNormalGysinClass C ((ι x ≫ i) ≫ sX) sX (ι x ≫ i) rfl (hx x)).cap g n α)) = 0 := by
          intro x _ hxy
          exact chowGroupRestrict_properChowPushforward_of_disjoint C _ _ _ _ _ _ _
            (hdisjp hxy) _ _ _
        rw [Finset.sum_eq_single y.down hterm (fun hy => absurd (Finset.mem_univ y.down) hy)]
        exact chowGroupRestrict_properChowPushforward_self C _ _ _ _ _ _ _
      rw [hsum, sub_self]
    exact sub_eq_zero.mp hz
  -- Passing to rational classes, one generator at a time.
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n t =>
      induction t using TensorProduct.inductionOn with
      | tmul q α =>
          rw [regularGysinAlong_of_tmul C sX i hreg g n q α]
          simp only [regularGysinAlong_of_tmul, rationalProperChowPushforward_of_tmul]
          rw [← map_sum]
          refine congrArg (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (pullback.fst i g ≫ i ≫ sX) j)
            (n - (r : ℤ))) ?_
          rw [← TensorProduct.tmul_sum]
          exact congrArg (q ⊗ₜ[ℤ] ·) (key n α)
      | add x y hx hy => simp [map_add, hx, hy, Finset.sum_add_distrib]
  | add x y hx hy => simp [map_add, Finset.sum_add_distrib, hx, hy]

end HodgeAtoms.SchemeGRR
