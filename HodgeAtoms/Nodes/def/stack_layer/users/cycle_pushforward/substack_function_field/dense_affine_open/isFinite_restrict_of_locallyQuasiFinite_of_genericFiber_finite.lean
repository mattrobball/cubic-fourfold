module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Fibers.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.exists_nonempty_open_locallyQuasiFinite_of_genericFiber_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.exists_isAffineOpen_of_finite_maximal_points
import Mathlib.AlgebraicGeometry.FunctionField

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Finite-neighbourhood step of Stacks Project, Lemma 29.52.1 (Tag 02NW), part (3).
A locally finite type, quasi-separated morphism with finite generic fibre is finite on some
open neighbourhood of that fibre, over some open neighbourhood of the generic point. The whole
preimage need not be finite: the open immersion `G_m → A¹` is finite on `G_m` itself, not on
`A¹`. -/
@[blueprint "isFinite_restrict_of_locallyQuasiFinite_of_genericFiber_finite"]
theorem exists_finite_neighborhood_of_genericFiber_finite
    {X U : Scheme.{u}} [IsIntegral U] (f : X ⟶ U)
    [LocallyOfFiniteType f] [QuasiSeparated f]
    (hgf : IsFinite (Limits.pullback.snd f (U.fromSpecResidueField (genericPoint U)))) :
    ∃ V : U.Opens, (genericPoint U : U) ∈ V ∧
      ∃ W : X.Opens, (∀ x : X, f.base x = genericPoint U → x ∈ W) ∧
        ∃ hW : W ≤ f ⁻¹ᵁ V, IsFinite (f.resLE V W hW) := by
  classical
  have hfib : IsFinite (f.fiberToSpecResidueField (genericPoint U)) := hgf
  have hpre : (f ⁻¹' {(genericPoint U : U)}).Finite :=
    f.finite_preimage_singleton_of_isFinite_fiberToSpecResidueField _
  -- Every point over the generic point is maximal in `X`.
  have hmax : ∀ x : X, f x = genericPoint U → ∀ y : X, y ⤳ x → y = x := by
    intro x hx y hyx
    have hyη : f y = genericPoint U := by
      have h1 : f y ⤳ f x := hyx.map f.continuous
      rw [hx] at h1
      exact (h1.antisymm ((genericPoint_spec U).specializes (Set.mem_univ _))).eq
    have hq : f.QuasiFiniteAt x := by
      have : IsFinite (f.fiberToSpecResidueField (f x)) := by rw [hx]; exact hfib
      exact f.quasiFiniteAt_of_isFinite_fiberToSpecResidueField
    have hopen := Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hq
    let y' : f.fiber (f x) := (f.fiberHomeo (f x)).symm ⟨y, by simp [hyη, hx]⟩
    have hy' : f.fiberι (f x) y' = y := f.fiberι_fiberHomeo_symm _ _
    have hspec : y' ⤳ f.asFiber x := by
      rw [← (f.fiberι (f x)).isEmbedding.isInducing.specializes_iff, hy', f.fiberι_asFiber]
      exact hyx
    have hmem : y' ∈ ({f.asFiber x} : Set _) := hspec.mem_open hopen rfl
    rw [Set.mem_singleton_iff] at hmem
    rw [← hy', hmem, f.fiberι_asFiber]
  obtain ⟨A, hA, hηA, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : U.Opens)) (x := genericPoint U) (by simp)
  have : Nonempty A := ⟨⟨genericPoint U, hηA⟩⟩
  -- One affine open of `f⁻¹(A)` holds the whole generic fibre.
  have hB : ∃ B : X.Opens, IsAffineOpen B ∧ B ≤ f ⁻¹ᵁ A ∧
      ∀ x : X, f x = genericPoint U → x ∈ B := by
    have : IsAffine A.toScheme := hA
    have : QuasiSeparatedSpace (f ⁻¹ᵁ A).toScheme :=
      quasiSeparatedSpace_of_quasiSeparated (f ∣_ A)
    let s : Finset (f ⁻¹ᵁ A).toScheme := hpre.toFinset.subtype (· ∈ f ⁻¹ᵁ A)
    have hsA : ∀ x : X, f x = genericPoint U → x ∈ f ⁻¹ᵁ A := fun x hx => by
      rw [Scheme.Hom.mem_preimage, hx]
      exact hηA
    have hs : ∀ p ∈ s, f p.1 = genericPoint U := by
      intro p hp
      simpa using hpre.mem_toFinset.mp (Finset.mem_subtype.mp hp)
    have hmax₀ : ∀ p ∈ s, ∀ q : (f ⁻¹ᵁ A).toScheme, q ⤳ p → q = p := by
      intro p hp q hq
      have hq' : (f ⁻¹ᵁ A).ι q ⤳ (f ⁻¹ᵁ A).ι p := hq.map (f ⁻¹ᵁ A).ι.continuous
      exact (f ⁻¹ᵁ A).ι.isOpenEmbedding.injective (hmax _ (hs p hp) _ hq')
    obtain ⟨W₀, hW₀, hW₀s⟩ := exists_isAffineOpen_of_finite_maximal_points s hmax₀
    refine ⟨(f ⁻¹ᵁ A).ι ''ᵁ W₀, hW₀.image_of_isOpenImmersion _, ?_, ?_⟩
    · simpa using Scheme.Hom.image_le_opensRange (f ⁻¹ᵁ A).ι W₀
    · intro x hx
      have hp : (⟨x, hsA x hx⟩ : (f ⁻¹ᵁ A).toScheme) ∈ s :=
        Finset.mem_subtype.mpr (hpre.mem_toFinset.mpr hx)
      exact ⟨_, hW₀s _ hp, rfl⟩
  obtain ⟨B, hBaff, hBA, hBpts⟩ := hB
  obtain ⟨r, hr0, hrfin⟩ :=
    exists_finite_awayMap_appLE_of_genericFiber_finite f hgf hA hηA hBaff hBA
  have hWV : X.basicOpen (f.appLE A B hBA r) ≤ f ⁻¹ᵁ U.basicOpen r := by
    rw [Scheme.basicOpen_appLE]
    exact inf_le_right
  have hηV : (genericPoint U : U) ∈ U.basicOpen r := by
    rw [hA.mem_basicOpen_iff_notMem_primeIdealOf ⟨genericPoint U, hηA⟩ r,
      hA.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    simpa using hr0
  have hfin : IsFinite (f.resLE (U.basicOpen r) (X.basicOpen (f.appLE A B hBA r)) hWV) := by
    let _ := hA.isLocalization_basicOpen r
    let _ := hBaff.isLocalization_basicOpen (f.appLE A B hBA r)
    have hfinite : (f.appLE (U.basicOpen r) (X.basicOpen (f.appLE A B hBA r)) hWV).hom.Finite := by
      rw [hA.appLE_eq_away_map f hBaff hBA r, CommRingCat.hom_ofHom]
      exact (RingHom.finite_respectsIso.isLocalization_away_iff
        Γ(U, U.basicOpen r) Γ(X, X.basicOpen (f.appLE A B hBA r)) (f.appLE A B hBA).hom r).mp hrfin
    have : IsAffine (U.basicOpen r).toScheme := hA.basicOpen r
    have : IsAffine (X.basicOpen (f.appLE A B hBA r)).toScheme := hBaff.basicOpen _
    rw [set_option backward.isDefEq.respectTransparency.types false in
      HasAffineProperty.iff_of_isAffine (P := @IsFinite)]
    exact ⟨inferInstance,
      (RingHom.finite_respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f _ _ hWV)).mpr hfinite⟩
  refine ⟨U.basicOpen r, hηV, X.basicOpen (f.appLE A B hBA r), ?_, hWV, hfin⟩
  intro x hx
  rw [Scheme.basicOpen_appLE]
  refine ⟨hBpts x hx, ?_⟩
  show x ∈ f ⁻¹ᵁ U.basicOpen r
  rw [Scheme.Hom.mem_preimage, hx]
  exact hηV

end HodgeAtoms.Stack
