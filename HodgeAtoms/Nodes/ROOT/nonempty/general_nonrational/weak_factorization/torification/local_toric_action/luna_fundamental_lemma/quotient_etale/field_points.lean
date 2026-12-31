module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.FiniteType

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

set_option hygiene false in
local notation "𝐓" => (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K))

/-- The multiplicative group scheme over a field is of finite type. -/
theorem locallyOfFiniteType_multiplicativeGroupScheme (K : Type u) [Field K] :
    LocallyOfFiniteType (multiplicativeGroupScheme K).X.hom := by
  let j := (groupSchemePointsMulEquiv (R := K)
    (A := MonoidAlgebra K multiplicativeCharacterGroup.{u}) multiplicativeCharacterGroup).symm
    (WithConv.toConv (AlgHom.id K _))
  have hj : IsIso j.left := by
    dsimp only [j]
    rw [groupSchemePointsMulEquiv_symm_apply_left]
    have e : CommRingCat.ofHom (RingHomClass.toRingHom
        (AlgHom.id K (MonoidAlgebra K multiplicativeCharacterGroup.{u}))) = 𝟙 (CommRingCat.of
        (MonoidAlgebra K multiplicativeCharacterGroup.{u})) := rfl
    change IsIso (Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (AlgHom.id K (MonoidAlgebra K multiplicativeCharacterGroup.{u})))) ≫ eqToHom _)
    rw [e, Spec.map_id]
    infer_instance
  have hfin : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap K (MonoidAlgebra K multiplicativeCharacterGroup.{u})))) := by
    refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr ?_
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have h : (multiplicativeGroupScheme K).X.hom = inv j.left ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (MonoidAlgebra K multiplicativeCharacterGroup.{u}))) :=
    (IsIso.eq_inv_comp j.left).mpr (Over.w j)
  rw [h]
  exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance hfin

variable (K : Type u) [Field K]

private theorem specMap_algebraMap_self :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- Every closed point of a scheme locally of finite type over an algebraically closed field `K`
is the image of a `K`-point. -/
theorem exists_fieldPoint_of_mem_closedPoints [IsAlgClosed K]
    (W : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType W.hom] (w : W.left)
    (hw : w ∈ closedPoints W.left) :
    ∃ x : 𝐓 ⟶ W,
      x.left (IsLocalRing.closedPoint K) = w := by
  let y := (pointEquivClosedPoint W.hom).symm ⟨w, hw⟩
  refine ⟨Over.homMk y.1 (y.2.trans (specMap_algebraMap_self K).symm), ?_⟩
  exact congrArg Subtype.val ((pointEquivClosedPoint W.hom).apply_symm_apply ⟨w, hw⟩)

/-- `K`-points of a scheme locally of finite type over an algebraically closed field `K` with the
same image are equal. -/
theorem fieldPoint_ext [IsAlgClosed K]
    (W : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType W.hom]
    {x y : 𝐓 ⟶ W}
    (h : x.left (IsLocalRing.closedPoint K) = y.left (IsLocalRing.closedPoint K)) : x = y := by
  have hw : ∀ z : 𝐓 ⟶ W,
      z.left ≫ W.hom = 𝟙 _ := fun z => (Over.w z).trans (specMap_algebraMap_self K)
  have h1 : (⟨x.left, hw x⟩ : { p : Spec (CommRingCat.of K) ⟶ W.left // p ≫ W.hom = 𝟙 _ }) =
      ⟨y.left, hw y⟩ :=
    (pointEquivClosedPoint W.hom).injective (Subtype.ext h)
  apply Over.OverMorphism.ext
  exact congrArg Subtype.val h1

/-- A function vanishes at a `K`-point exactly when the point lies outside its basic open. -/
theorem fieldPoint_appTop_eq_zero_iff {V : Over (Spec (CommRingCat.of K))}
    (x : 𝐓 ⟶ V) (f : Γ(V.left, ⊤)) :
    x.left.appTop f = 0 ↔ x.left (IsLocalRing.closedPoint K) ∉ V.left.basicOpen f := by
  let T : Over (Spec (CommRingCat.of K)) :=
    𝐓
  have hsub : ∀ z : Spec (CommRingCat.of K), z = IsLocalRing.closedPoint K := fun z =>
    Subsingleton.elim (α := PrimeSpectrum K) z (IsLocalRing.closedPoint K)
  have : IsReduced T.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
  rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen_top]
  constructor
  · intro h hmem
    have : IsLocalRing.closedPoint K ∈ x.left ⁻¹ᵁ V.left.basicOpen f := hmem
    rw [h] at this
    exact this
  · intro h
    ext z
    rw [hsub z]
    exact iff_of_false h id

/-- The `K`-point of a scheme over `K` defined by a section of its structure map. -/
theorem exists_unit_to_fieldPoint :
    ∃ w : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
      𝐓,
      toUnit 𝐓 ≫ w = 𝟙 𝐓 := by
  refine ⟨Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _
    rw [specMap_algebraMap_self, Category.id_comp]), ?_⟩
  apply Over.OverMorphism.ext
  have h := Over.w (toUnit 𝐓)
  change (toUnit 𝐓).left ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap K K)) at h
  rw [Category.comp_id, specMap_algebraMap_self] at h
  change (toUnit 𝐓).left ≫ 𝟙 _ = 𝟙 _
  rw [Category.comp_id, h]
  rfl

/-- If all functions vanishing on a closed `𝔾ₘ`-orbit of an affine scheme vanish at a `K`-point,
then the point is a translate of the base point of the orbit. -/
theorem exists_smul_eq_of_closed_orbit [IsAlgClosed K] (V : Over (Spec (CommRingCat.of K)))
    [IsAffine V.left] [LocallyOfFiniteType V.hom] [ModObj (multiplicativeGroupScheme K).X V]
    (p : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ V)
    (hclosed : IsClosed
      (Set.range (TauCeti.orbitMap (multiplicativeGroupScheme K).X p).left.base))
    (f : 𝐓 ⟶ V)
    (hf : ∀ h : Γ(V.left, ⊤),
      (∀ g : 𝐓 ⟶
        (multiplicativeGroupScheme K).X, (g • (toUnit 𝐓 ≫ p)).left.appTop h = 0) →
      f.left.appTop h = 0) :
    ∃ g : 𝐓 ⟶
      (multiplicativeGroupScheme K).X, f = g • (toUnit 𝐓 ≫ p) := by
  let o := TauCeti.orbitMap (multiplicativeGroupScheme K).X p
  let pt0 : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have horbit : ∀ g : 𝐓 ⟶
      (multiplicativeGroupScheme K).X, (g • (toUnit 𝐓 ≫ p)).left pt0 = o.left (g.left pt0) := by
    intro g
    have h : g ≫ o = g • (toUnit 𝐓 ≫ p) :=
      TauCeti.comp_orbitMap (multiplicativeGroupScheme K).X g p
    rw [← h]
    rfl
  have hmem : f.left pt0 ∈ Set.range o.left.base := by
    by_contra hn
    obtain ⟨h, hle, hfh⟩ := (isAffineOpen_top V.left).exists_basicOpen_le
      (V := ⟨(Set.range o.left.base)ᶜ, hclosed.isOpen_compl⟩) ⟨f.left pt0, hn⟩ trivial
    refine (fieldPoint_appTop_eq_zero_iff K f h).mp (hf h fun g => ?_) hfh
    refine (fieldPoint_appTop_eq_zero_iff K _ h).mpr fun hg => ?_
    exact hle hg ⟨g.left pt0, (horbit g).symm⟩
  have hGft := locallyOfFiniteType_multiplicativeGroupScheme K
  have : JacobsonSpace (multiplicativeGroupScheme K).X.left :=
    LocallyOfFiniteType.jacobsonSpace (multiplicativeGroupScheme K).X.hom
  have hcl : IsClosed ({f.left pt0} : Set V.left) := by
    have := ((pointEquivClosedPoint V.hom) ⟨f.left,
      (Over.w f).trans (specMap_algebraMap_self K)⟩).2
    exact this
  obtain ⟨c, hc⟩ := hmem
  obtain ⟨c', hc', hccl⟩ := nonempty_inter_closedPoints
    (Z := o.left.base ⁻¹' {f.left pt0}) ⟨c, hc⟩
    ((hcl.preimage o.left.continuous).isLocallyClosed)
  obtain ⟨g, hg⟩ := exists_fieldPoint_of_mem_closedPoints K (multiplicativeGroupScheme K).X c' hccl
  refine ⟨g, fieldPoint_ext K V ?_⟩
  rw [horbit g, hg]
  exact hc'.symm

end HodgeAtoms
