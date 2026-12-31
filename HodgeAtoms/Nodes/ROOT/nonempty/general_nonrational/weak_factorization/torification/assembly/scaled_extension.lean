module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.linear
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Extending points of an affine scheme with a multiplicative group action over a valuation ring

Let the multiplicative group act on an affine scheme `W`. A point of `W` with values in an
algebraically closed field with a valuation ring `O`, at which the invariant functions have values
in `O` and some function of positive weight does not vanish, has a translate that extends to a point
with values in `O` at which some function of positive weight is one.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- Pullback of functions along the morphism of spectra of an injective ring homomorphism is
injective. -/
theorem appTop_specMap_injective {R S : CommRingCat} (f : R ⟶ S)
    (hf : Function.Injective f) : Function.Injective (Spec.map f).appTop := by
  intro a b hab
  have h1 := fun c => ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) c
  apply (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
  apply hf
  exact (h1 a).symm.trans ((congrArg (Scheme.ΓSpecIso S).hom hab).trans (h1 b))

/-- A morphism from the spectrum of a ring to an affine scheme is given by the pullback of
functions. -/
theorem eq_specMap_comp_isoSpec_inv {R : CommRingCat} {W : Scheme} [IsAffine W]
    (f : Spec R ⟶ W) :
    f = Spec.map (f.appTop ≫ (Scheme.ΓSpecIso R).hom) ≫ W.isoSpec.inv := by
  rw [← cancel_mono W.isoSpec.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Spec.map_comp, SpecMap_ΓSpecIso_hom]
  exact Scheme.toSpecΓ_naturality f

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)

/-- Let the multiplicative group act on an affine scheme `W` of finite type over a field, and let
`O` be a valuation ring of an algebraically closed field `F`. A point `φ` of `W` with values in `F`
such that the invariant functions have values in `O` at `φ` and some function of positive weight
does not vanish at `φ` has a translate that extends to a point with values in `O`, at which some
function of positive weight has value one. -/
theorem exists_translate_extension (W : Over 𝐒) [IsAffine W.left] [LocallyOfFiniteType W.hom]
    [ModObj 𝔾 W] {F : Type} [Field F] [IsAlgClosed F] [Algebra K F] (O : ValuationSubring F)
    (hKO : ∀ c : K, algebraMap K F c ∈ O)
    (φ : (Spec (CommRingCat.of F)).asOver 𝐒 ⟶ W)
    (h0 : ∀ a, IsWeightFunction K W 0 a →
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom (φ.left.appTop a) ∈ O)
    (h1 : ∃ (d : ℤ) (a : Γ(W.left, ⊤)), 0 < d ∧ IsWeightFunction K W d a ∧
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom (φ.left.appTop a) ≠ 0) :
    ∃ (t : (Spec (CommRingCat.of F)).asOver 𝐒 ⟶ 𝔾)
      (ψ : Spec (CommRingCat.of O) ⟶ W.left),
      Spec.map (CommRingCat.ofHom O.subtype) ≫ ψ = (t • φ).left ∧
      ∃ (d : ℤ) (a : Γ(W.left, ⊤)), 0 < d ∧ IsWeightFunction K W d a ∧ ψ.appTop a = 1 := by
  classical
  let ev : Γ(W.left, ⊤) →+* F := (φ.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom
  -- the grading by weights
  obtain ⟨Q, q, hinv, hQ, -, -, hgood⟩ := exists_affineGoodQuotient_of_isAffine K W
  let : Algebra Γ(Q.left, ⊤) Γ(W.left, ⊤) := q.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, -, h𝒜⟩ := exists_weight_grading K W Q q hinv hgood fun r => rfl
  -- finitely many generators
  have hft : W.hom.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  let algS : Algebra Γ(𝐒, ⊤) Γ(W.left, ⊤) := W.hom.appTop.hom.toAlgebra
  obtain ⟨s, hs⟩ : ∃ s : Finset Γ(W.left, ⊤),
      Algebra.adjoin Γ(𝐒, ⊤) (s : Set Γ(W.left, ⊤)) = ⊤ := hft.out
  obtain ⟨d₁, a₁, hd₁, ha₁, hv₁⟩ := h1
  let I : Finset (Γ(W.left, ⊤) × ℤ) := insert (a₁, d₁) (s.biUnion fun g =>
    (DirectSum.decompose 𝒜 g).support.image fun d => ((DirectSum.decompose 𝒜 g d : _), d))
  have hI : ∀ i ∈ I, IsWeightFunction K W i.2 i.1 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha₁
    · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hg
      exact (h𝒜 d _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 g d))
  obtain ⟨u, hu, j, hj, hjd, hju⟩ := exists_scaling O I (fun i => ev i.1) (fun i => i.2)
    ⟨(a₁, d₁), Finset.mem_insert_self _ _, hd₁, hv₁⟩ (fun i hi j hj hid hjd => by
      have h2 := ((hI i hi).pow j.2.natAbs).mul ((hI j hj).pow i.2.natAbs)
      have h3 : (j.2.natAbs : ℤ) * i.2 + (i.2.natAbs : ℤ) * j.2 = 0 := by
        rw [Int.natAbs_of_nonneg hjd.le, Int.ofNat_natAbs_of_nonpos hid]
        ring
      rw [h3] at h2
      have h4 := h0 _ h2
      change ev (i.1 ^ j.2.natAbs * j.1 ^ i.2.natAbs) ∈ O at h4
      rwa [map_mul, map_pow, map_pow] at h4)
  -- the translate
  let e := multiplicativeGroupSchemePointsMulEquiv (R := K) (A := F)
  let t := e.symm u
  let ev' : Γ(W.left, ⊤) →+* F :=
    ((t • φ).left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom
  have hev : ∀ {d : ℤ} {a : Γ(W.left, ⊤)}, IsWeightFunction K W d a →
      ev' a = ((u ^ d : Fˣ) : F) * ev a := by
    intro d a ha
    have h2 := isWeightFunction_iff.mp ha F t φ (ev a)
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of F)).hom_inv_id _).symm
    rw [show multiplicativeGroupSchemePointsMulEquiv (R := K) (A := F) t = u from
      e.apply_symm_apply u] at h2
    refine (congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).hom h2).trans ?_
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of F)).inv_hom_id _
  have hconst : ∀ c : Γ(𝐒, ⊤), ev' (W.hom.appTop c) ∈ O := by
    intro c
    have h2 : (t • φ).left ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
      Over.w (t • φ)
    have h3 : (t • φ).left.appTop (W.hom.appTop c) =
        (Spec.map (CommRingCat.ofHom (algebraMap K F))).appTop c := by
      rw [← h2, Scheme.Hom.comp_appTop]
      rfl
    have h4 : ev' (W.hom.appTop c) = algebraMap K F ((Scheme.ΓSpecIso _).hom c) :=
      (congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).hom h3).trans
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality _) c)
    rw [h4]
    exact hKO _
  have hall : ∀ a, ev' a ∈ O := by
    let A : Subalgebra Γ(𝐒, ⊤) Γ(W.left, ⊤) :=
      { O.toSubring.comap ev' with algebraMap_mem' := hconst }
    have h2 : Algebra.adjoin Γ(𝐒, ⊤) (s : Set Γ(W.left, ⊤)) ≤ A := by
      refine Algebra.adjoin_le fun g hg => ?_
      change ev' g ∈ O
      rw [← DirectSum.sum_support_decompose 𝒜 g, map_sum]
      refine sum_mem fun d hd => ?_
      have hi : ((DirectSum.decompose 𝒜 g d : Γ(W.left, ⊤)), d) ∈ I :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hd⟩)
      rw [hev (hI _ hi)]
      exact hu _ hi
    intro a
    exact h2 (hs ▸ Algebra.mem_top)
  -- the extension
  let r : Γ(W.left, ⊤) →+* O := ev'.codRestrict O hall
  let ψ : Spec (CommRingCat.of O) ⟶ W.left :=
    Spec.map (CommRingCat.ofHom r) ≫ W.left.isoSpec.inv
  have hψ : Spec.map (CommRingCat.ofHom O.subtype) ≫ ψ = (t • φ).left := by
    refine Eq.trans ?_ (eq_specMap_comp_isoSpec_inv (t • φ).left).symm
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  refine ⟨t, ψ, hψ, j.2, j.1, hjd, hI j hj, ?_⟩
  apply appTop_specMap_injective (CommRingCat.ofHom O.subtype) Subtype.val_injective
  apply (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv.injective
  have h2 : (Spec.map (CommRingCat.ofHom O.subtype)).appTop (ψ.appTop j.1) =
      (t • φ).left.appTop j.1 := by
    rw [← hψ, Scheme.Hom.comp_appTop]
    rfl
  rw [h2, map_one, map_one]
  exact (hev (hI j hj)).trans hju

end HodgeAtoms
