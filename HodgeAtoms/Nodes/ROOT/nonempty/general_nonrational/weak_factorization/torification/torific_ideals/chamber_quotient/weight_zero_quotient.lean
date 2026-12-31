module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.good_quotient_factorization.c.global_invariants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading

/-!
# The quotient of the spectrum of a monoid algebra by the multiplicative group

If the monomials of a monoid `S` are functions of pure weights, then the good quotient of the
spectrum of the algebra of `S` is the spectrum of the algebra of the submonoid of weight zero.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- Let `h` be a ring isomorphism from the algebra of a monoid `S` to a graded ring whose piece of
degree zero is the image of an injective homomorphism `q`, such that the monomial of `x` has degree
`wt x`. The algebra of the submonoid of degree zero is isomorphic to the source of `q`. -/
private theorem exists_bijective_weight_zero {S S₀ : Type} [AddCommMonoid S] [AddCommMonoid S₀]
    {j₀ : S₀ →+ S} (hj₀ : Function.Injective j₀) {wt : S →+ ℤ}
    (hwt : ∀ x, wt x = 0 ↔ x ∈ Set.range j₀) {A₀ A : Type} [CommRing A₀] [CommRing A] [Algebra A₀ A]
    (hinj : Function.Injective (algebraMap A₀ A)) (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜]
    (h𝒜 : ∀ a, a ∈ 𝒜 0 ↔ ∃ r, algebraMap A₀ A r = a) (h : AddMonoidAlgebra ℂ S →+* A)
    (hh : Function.Bijective h) (hconst : ∀ r : ℂ, ∃ y, algebraMap A₀ A y = h (.single 0 r))
    (hdeg : ∀ x, h (.single x 1) ∈ 𝒜 (wt x)) :
    ∃ G : AddMonoidAlgebra ℂ S₀ →+* A₀, Function.Bijective G ∧
      ∀ x, algebraMap A₀ A (G x) = h (AddMonoidAlgebra.mapDomainRingHom ℂ j₀ x) := by
  have hdeg' : ∀ x (r : ℂ), h (.single x r) ∈ 𝒜 (wt x) := fun x r => by
    have h1 : (.single x r : AddMonoidAlgebra ℂ S) = .single 0 r * .single x 1 := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [h1, map_mul]
    have h2 := SetLike.mul_mem_graded ((h𝒜 _).mpr (hconst r)) (hdeg x)
    rwa [zero_add] at h2
  have hmap : ∀ (m : S₀) (r : ℂ), AddMonoidAlgebra.mapDomainRingHom ℂ j₀ (.single m r) =
      .single (j₀ m) r := fun m r =>
    (AddMonoidAlgebra.mapDomainRingHom_apply ℂ j₀ _).trans AddMonoidAlgebra.mapDomain_single
  -- monomials of weight zero have degree zero
  have h1 : ∀ x, h (AddMonoidAlgebra.mapDomainRingHom ℂ j₀ x) ∈
      (algebraMap A₀ A).range := fun x => by
    refine (h𝒜 _).mp ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | single m r =>
      rw [hmap, ← (hwt (j₀ m)).mpr ⟨m, rfl⟩]
      exact hdeg' _ _
  let e : A₀ ≃+* (algebraMap A₀ A).range := RingEquiv.ofBijective (algebraMap A₀ A).rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), (algebraMap A₀ A).rangeRestrict_surjective⟩
  let G : AddMonoidAlgebra ℂ S₀ →+* A₀ := (e.symm : _ →+* A₀).comp
    ((h.comp (AddMonoidAlgebra.mapDomainRingHom ℂ j₀)).codRestrict (algebraMap A₀ A).range h1)
  have hG : ∀ x, algebraMap A₀ A (G x) = h (AddMonoidAlgebra.mapDomainRingHom ℂ j₀ x) := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, h1 x⟩)
  refine ⟨G, ⟨fun x y hxy => ?_, fun a => ?_⟩, hG⟩
  · have h2 : Function.Injective (AddMonoidAlgebra.mapDomainRingHom ℂ j₀) :=
      AddMonoidAlgebra.mapDomain_injective hj₀
    exact h2 (hh.1 (by rw [← hG, ← hG, hxy]))
  · -- the component of degree zero of a combination of monomials
    have h3 : ∀ y, ∃ x, GradedRing.proj 𝒜 0 (h y) =
        h (AddMonoidAlgebra.mapDomainRingHom ℂ j₀ x) := fun y => by
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by rw [map_zero, map_zero, map_zero, map_zero]⟩
      | add y z hy hz =>
        obtain ⟨u, hu⟩ := hy
        obtain ⟨v, hv⟩ := hz
        exact ⟨u + v, by rw [map_add, map_add, hu, hv, map_add, map_add]⟩
      | single m r =>
        by_cases hm : wt m = 0
        · obtain ⟨n, rfl⟩ := (hwt m).mp hm
          refine ⟨.single n r, ?_⟩
          rw [hmap, GradedRing.proj_apply]
          exact DirectSum.decompose_of_mem_same 𝒜 (hm ▸ hdeg' (j₀ n) r)
        · refine ⟨0, ?_⟩
          rw [map_zero, map_zero, GradedRing.proj_apply]
          exact DirectSum.decompose_of_mem_ne 𝒜 (hdeg' m r) hm
    obtain ⟨y, hy⟩ := hh.2 (algebraMap A₀ A a)
    obtain ⟨x, hx⟩ := h3 y
    refine ⟨x, hinj ?_⟩
    rw [hG, ← hx, hy, GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_same 𝒜 ((h𝒜 _).mpr ⟨a, rfl⟩)

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- Let the affine scheme `Y` with an action of `𝔾ₘ` and good quotient `QY` be the spectrum of the
algebra of a monoid `S`, such that the monomial of `x` has weight `wt x`. Then `QY` is the spectrum
of the algebra of the submonoid `S₀` of weight zero, compatibly with the quotient morphism. -/
theorem exists_iso_quotient_weight_zero {S S₀ : Type} [AddCommMonoid S] [AddCommMonoid S₀]
    {j₀ : S₀ →+ S} (hj₀ : Function.Injective j₀) {wt : S →+ ℤ}
    (hwt : ∀ x, wt x = 0 ↔ x ∈ Set.range j₀) (Y QY : Over 𝐒) [IsAffine Y.left] [IsAffine QY.left]
    [actY : ModObj 𝔾 Y] (q : Y ⟶ QY) (hq : actY.smul ≫ q = snd 𝔾 Y ≫ q)
    (hgood : affineGoodQuotient 𝔾 Y QY actY q hq)
    (κ : Y.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) [IsIso κ]
    (hκ : κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = Y.hom)
    (hw : ∀ x, IsWeightFunction ℂ Y (wt x) (weightedSpecPullback κ (AddMonoidAlgebra.single x 1))) :
    ∃ κ₀ : QY.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀)), IsIso κ₀ ∧
      κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QY.hom ∧
      κ ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j₀)) = q.left ≫ κ₀ := by
  let : Algebra Γ(QY.left, ⊤) Γ(Y.left, ⊤) := q.left.appTop.hom.toAlgebra
  have hinj : Function.Injective (algebraMap Γ(QY.left, ⊤) Γ(Y.left, ⊤)) :=
    (goodQuotientGlobalInvariants 𝔾 Y QY actY q hq hgood).1
  obtain ⟨𝒜, _, h𝒜₀, h𝒜⟩ :=
    exists_weight_grading ℂ Y QY q (congrArg Over.Hom.left hq) hgood fun _ => rfl
  let h : AddMonoidAlgebra ℂ S →+* Γ(Y.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫ κ.appTop).hom
  have hh : ∀ x, h x = weightedSpecPullback κ x := fun x => (weightedSpecPullback_apply κ x).symm
  have hκi : IsIso κ.appTop := by
    change IsIso (κ.app ⊤)
    infer_instance
  have hi := IsIso.comp_isIso' (f := (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv)
    (Iso.isIso_inv _) hκi
  have hbij : Function.Bijective h := ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫ κ.appTop)
  have hconst : ∀ r : ℂ, q.left.appTop (weightedSpecPullback (R := CommRingCat.of ℂ) QY.hom r) =
      h (AddMonoidAlgebra.single 0 r) := fun r => by
    rw [← weightedSpecPullback_precomp, Over.w, ← hκ, weightedSpecPullback_comp, hh]
    rfl
  obtain ⟨G, hG, hGh⟩ := exists_bijective_weight_zero hj₀ hwt hinj 𝒜 h𝒜₀ h hbij
    (fun r => ⟨_, hconst r⟩) fun x => (h𝒜 _ _).mpr (by rw [hh]; exact hw x)
  have hiso : IsIso (CommRingCat.ofHom G) := (ConcreteCategory.isIso_iff_bijective _).mpr hG
  have hκ₀ : ∀ x, weightedSpecPullback (QY.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom G)) x =
      G x := fun x => (weightedSpecPullback_comp _ _ _).trans (weightedSpecPullback_toSpecΓ _)
  refine ⟨QY.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom G), inferInstance, ?_, ?_⟩
  · refine hom_ext_weightedSpecPullback fun r => hinj ?_
    rw [weightedSpecPullback_comp, hκ₀]
    refine (hGh _).trans (Eq.trans ?_ (hconst r).symm)
    refine congrArg h ?_
    refine ((AddMonoidAlgebra.mapDomainRingHom_apply ℂ j₀ _).trans
      AddMonoidAlgebra.mapDomain_single).trans ?_
    rw [map_zero]
    rfl
  · refine hom_ext_weightedSpecPullback fun r => ?_
    rw [weightedSpecPullback_comp, weightedSpecPullback_precomp, hκ₀, ← hh]
    exact (hGh r).symm

end HodgeAtoms
