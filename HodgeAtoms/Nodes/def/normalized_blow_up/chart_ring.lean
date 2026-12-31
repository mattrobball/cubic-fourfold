module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import Hironaka.Scheme.BlowUp.Glue.Trivial
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.PushforwardCokernelVanishing
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalHomeomorphism

/-!
# The functions on a chart of a normalized blow-up

The normalized blow-up of an ideal on a normal scheme is an isomorphism away from the ideal, so the
functions on the chart of `m` become functions on the base after multiplication by a power of `m`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The normalized blow-up of an ideal on a normal scheme is an isomorphism over the complement of
the support of the ideal. -/
theorem IsNormalizedBlowUp.isIso_morphismRestrict {X X' : Scheme.{u}} [IsIntegral X]
    [Stacks.AlgebraicGeometry.IsNormal X] {I : X.IdealSheafData} {f : X' ⟶ X}
    (hf : IsNormalizedBlowUp I f) (hne : (I.support.compl : Set X).Nonempty) :
    IsIso (f ∣_ I.support.compl) := by
  have hblow := hf.isIntegral_blowUp
  obtain ⟨hint, -, ν, hν, hbir, rfl⟩ := (isNormalizedBlowUp_iff I f).mp hf
  let S : X.Opens := I.support.compl
  let V : I.blowUp.Opens := I.blowUpπ ⁻¹ᵁ S
  have hπ : IsIso (I.blowUpπ ∣_ S) := Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  have hV : Nonempty V := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨inv (I.blowUpπ ∣_ S) ⟨x, hx⟩⟩
  have hdom : IsDominant ν := hbir.isDominant
  have hVν : Nonempty (ν ⁻¹ᵁ V) := by
    obtain ⟨⟨v, hv⟩⟩ := hV
    obtain ⟨_, hy, x, rfl⟩ := ν.denseRange.inter_open_nonempty V V.isOpen ⟨v, hv⟩
    exact ⟨⟨x, hy⟩⟩
  have hnorm : Stacks.AlgebraicGeometry.IsNormal V.toScheme :=
    Stacks.AlgebraicGeometry.isNormal_of_isOpenImmersion ((I.blowUpπ ∣_ S) ≫ S.ι)
  have hint1 : IsIntegral V.toScheme := inferInstance
  have hint2 : IsIntegral (ν ⁻¹ᵁ V).toScheme := inferInstance
  have hνV : IsIso (ν ∣_ V) :=
    Stacks.AlgebraicGeometry.isIso_of_isIntegralHom_of_isBirational_of_isNormal (ν ∣_ V)
      (Stacks.AlgebraicGeometry.isBirational_morphismRestrict ν hbir V)
  have h1 : (ν ≫ I.blowUpπ) ∣_ S = (ν ∣_ V) ≫ (I.blowUpπ ∣_ S) := morphismRestrict_comp _ _ _
  exact h1 ▸ IsIso.comp_isIso' hνV hπ

/-- Let `f : X' ⟶ X` be the normalized blow-up of an ideal on a normal scheme. A function on the
locus where a function `m` of the ideal generates the pulled back ideal is the pullback of a
function on the base after multiplication by a power of the pullback of `m`. -/
theorem IsNormalizedBlowUp.exists_pow_mul_eq_appLE {X X' : Scheme.{u}} [IsIntegral X]
    [Stacks.AlgebraicGeometry.IsNormal X] {I : X.IdealSheafData} {f : X' ⟶ X}
    (hf : IsNormalizedBlowUp I f) (U : X.affineOpens) {m : Γ(X, U.1)} (hm : m ∈ I.ideal U)
    {O : X'.Opens} (hO : (O : Set X') = generatorLocus I f U m) (hle : O ≤ f ⁻¹ᵁ U.1)
    (e : Γ(X', O)) :
    ∃ (k : ℕ) (a : Γ(X, U.1)), f.appLE U.1 O hle m ^ k * e = f.appLE U.1 O hle a := by
  have hint : IsIntegral X' := ((isNormalizedBlowUp_iff I f).mp hf).1
  rcases (O : Set X').eq_empty_or_nonempty with hO0 | hne
  · have : Subsingleton Γ(X', O) := CommRingCat.subsingleton_of_isTerminal
      (X'.sheaf.isTerminalOfEqEmpty (TopologicalSpace.Opens.ext hO0))
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  have hm0 := hf.appLE_ne_zero U hm hO.le hne hle
  let D : X.Opens := X.basicOpen m
  -- the preimage of the locus where `m` is invertible lies in the generator locus
  have hDO : f ⁻¹ᵁ D ≤ O := by
    intro x hx
    refine hO.ge ((mem_generatorLocus_iff I f U m x).mpr ⟨X.basicOpen_le m hx, fun n _ => ?_⟩)
    have h1 : x ∈ X'.basicOpen (f.app U.1 m) := (f.preimage_basicOpen m).le hx
    exact ((X'.mem_basicOpen _ x _).mp h1).dvd
  have hDne : Nonempty (f ⁻¹ᵁ D) := by
    by_contra h
    have h1 : X'.basicOpen (f.app U.1 m) = ⊥ := by
      rw [← f.preimage_basicOpen]
      exact TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty'.mp h)
    have h2 : f.app U.1 m = 0 := (basicOpen_eq_bot_iff _).mp h1
    apply hm0
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, h2, map_zero]
  have hDS : D ≤ I.support.compl := by
    intro x hx hxS
    have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (X.basicOpen_le m hx)).mp hxS
    exact (X.mem_zeroLocus_iff _ _).mp h1 m hm hx
  have hiso : IsIso (f ∣_ I.support.compl) := hf.isIso_morphismRestrict (by
    obtain ⟨x, hx⟩ := hDne
    exact ⟨f x, hDS hx⟩)
  have hisoD : IsIso (f.app D) :=
    Stacks.GlueSquishFactor.isIso_app_of_isIso_morphismRestrict f I.support.compl D hDS
  -- the function on that preimage is a fraction
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (f.app D)).2
    (X'.presheaf.map (homOfLE hDO).op e)
  have hloc : IsLocalization.Away m Γ(X, D) := U.2.isLocalization_basicOpen m
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers m) b
  refine ⟨k, a, ?_⟩
  have hinj : Function.Injective (X'.presheaf.map (homOfLE hDO).op) :=
    map_injective_of_isIntegral X' (homOfLE hDO)
  apply hinj
  have hres : ∀ c : Γ(X, U.1), X'.presheaf.map (homOfLE hDO).op (f.appLE U.1 O hle c) =
      f.app D (algebraMap Γ(X, U.1) Γ(X, D) c) := by
    intro c
    have h1 : f.appLE U.1 O hle ≫ X'.presheaf.map (homOfLE hDO).op =
        X.presheaf.map (homOfLE (X.basicOpen_le m)).op ≫ f.app D := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
    exact ConcreteCategory.congr_hom h1 c
  rw [map_mul, map_pow, hres, hres, ← hb, ← map_pow, ← map_mul]
  congr 1
  rw [mul_comm, ← map_pow]
  exact ha

end HodgeAtoms
