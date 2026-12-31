module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.LocalRing.Length
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a flat morphism `π : A ⟶ B` of locally Noetherian schemes and a closed immersion
`i : B_U ⟶ B` with `B_U` reduced, at a generic point `a` of `A` lying over `i b₀ = π a`
and a point `c` of `A ×_B B_U` over `(a, b₀)`, the generic stalk lengths multiply:
`length 𝒪_{A,a} = length 𝒪_{B,π(a)} * length 𝒪_{A ×_B B_U, c}`. -/
@[blueprint "stack_rational_flat_pullback_comp.scheme_flat_stalk_length_mul"]
theorem scheme_flat_stalk_length_mul
    {A B B_U : Scheme.{u}} [IsLocallyNoetherian A] [IsLocallyNoetherian B]
    (π : A ⟶ B) [Flat π]
    (i : B_U ⟶ B) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced B_U]
    (a : A) (ha : a ∈ genericPoints A)
    (b₀ : B_U) (hb₀ : i b₀ = π a)
    (c : (Limits.pullback π i : Scheme.{u}))
    (hc₁ : Limits.pullback.fst π i c = a)
    (_hc₂ : Limits.pullback.snd π i c = b₀) :
    π a ∈ genericPoints B ∧
    c ∈ genericPoints (Limits.pullback π i : Scheme.{u}) ∧
    IsLocallyNoetherian (Limits.pullback π i) ∧
    ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A ‹_›) a : ℚ) =
      ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle B ‹_›) (π a) : ℚ) *
      ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle (Limits.pullback π i)
        (LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst π i))) c : ℚ) := by
  have hAU_noeth : IsLocallyNoetherian (Limits.pullback π i) :=
    LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst π i)
  have hπa_gen : π a ∈ genericPoints B := by
    rw [TauCeti.mem_genericPoints_iff]
    intro y hy
    obtain ⟨a', ha'a, hπa'⟩ := (Flat.generalizingMap π) hy
    have ha'_eq : a' = a := (TauCeti.mem_genericPoints_iff.mp ha) a' ha'a
    exact hπa'.symm.trans (congrArg π ha'_eq)
  have hc_gen : c ∈ genericPoints (Limits.pullback π i : Scheme.{u}) := by
    rw [TauCeti.mem_genericPoints_iff]
    intro c' hc'
    have hf : Limits.pullback.fst π i c' = Limits.pullback.fst π i c := by
      rw [hc₁]
      exact (TauCeti.mem_genericPoints_iff.mp ha) (Limits.pullback.fst π i c')
        (hc₁ ▸ hc'.map (Limits.pullback.fst π i).continuous)
    exact (Limits.pullback.fst π i).isClosedEmbedding.injective hf
  refine ⟨hπa_gen, hc_gen, hAU_noeth, ?_⟩
  let R := B.presheaf.stalk (π a)
  let S := A.presheaf.stalk a
  let : Algebra R S := (π.stalkMap a).hom.toAlgebra
  have : IsLocalHom (algebraMap R S) := by
    change IsLocalHom (π.stalkMap a).hom
    infer_instance
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (Flat.stalkMap π a)
  have hbc : Module.length S (TensorProduct R S R) =
      Module.length R R * Module.length S (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :=
    IsLocalRing.length_baseChange R S R
  have hrid : Module.length S (TensorProduct R S R) = Module.length S S :=
    (Algebra.TensorProduct.rid R S S).toLinearEquiv.length_eq
  rw [hrid] at hbc
  have hker_i : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) (π a) = IsLocalRing.maximalIdeal R := by
    have hker_eq : RingHom.ker (i.stalkMap b₀).hom = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) (i b₀) :=
      Scheme.Hom.ker_stalkMap_of_isClosedImmersion i b₀
    have hmax_i : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) (i b₀) = IsLocalRing.maximalIdeal (B.presheaf.stalk (i
        b₀)) := by
      rw [← hker_eq]
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (i.stalkMap b₀).hom)
      · intro x hx
        have hcoheight : Order.coheight (i b₀) = 0 := by
          rw [Order.coheight_eq_zero, isMax_iff_forall_not_lt]
          intro y hy
          have hsp : y ⤳ i b₀ := hy.le
          have hgen : i b₀ ∈ genericPoints B := hb₀.symm ▸ hπa_gen
          exact hy.ne ((TauCeti.mem_genericPoints_iff.mp hgen y hsp).symm)
        have hdim : ringKrullDim (B.presheaf.stalk (i b₀)) = 0 := by
          rw [ringKrullDim_stalk_eq_coheight, hcoheight]; rfl
        have : Ring.KrullDimLE 0 (B.presheaf.stalk (i b₀)) := by
          rw [Ring.krullDimLE_iff, hdim]; rfl
        have hx_nil : IsNilpotent x := by
          rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
          intro P hP
          have : P.IsPrime := hP
          have hmaxP : P.IsMaximal := inferInstance
          rw [IsLocalRing.eq_maximalIdeal hmaxP]
          exact hx
        have hfx_nil : IsNilpotent ((i.stalkMap b₀).hom x) := hx_nil.map _
        have : _root_.IsReduced (B_U.presheaf.stalk b₀) := isReduced_stalk_of_isReduced B_U b₀
        exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ hfx_nil)
    change (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) (π a) = IsLocalRing.maximalIdeal (B.presheaf.stalk (π a))
    rw [← hb₀]
    exact hmax_i
  have hker_fst : (Limits.pullback.fst π i).ker = i.ker.comap π :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback i (IsPullback.of_hasPullback π i)
  have hlen_c : Module.length ((Limits.pullback π i).presheaf.stalk c)
      ((Limits.pullback π i).presheaf.stalk c) =
      Module.length S (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
    have h1 := Scheme.Hom.length_stalk_of_isClosedImmersion (Limits.pullback.fst π i) c
    rw [hker_fst, Scheme.IdealSheafData.stalkIdeal_comap] at h1
    revert h1
    generalize Limits.pullback.fst π i c = a' at hc₁ ⊢
    subst hc₁
    intro h1
    rw [hker_i] at h1
    exact h1
  rw [← hlen_c] at hbc
  have hnat : (Module.length S S).toNat =
      (Module.length R R).toNat *
      (Module.length ((Limits.pullback π i).presheaf.stalk c)
        ((Limits.pullback π i).presheaf.stalk c)).toNat := by
    rw [hbc, ENat.toNat_mul]
  have hA_coef : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A ‹_›) a =
      ((Module.length S S).toNat : ℤ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, ha, S]
  have hB_coef : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle B ‹_›) (π a) =
      ((Module.length R R).toNat : ℤ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, hπa_gen, R]
  have hAU_coef : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle (Limits.pullback π i)
      hAU_noeth) c =
      ((Module.length ((Limits.pullback π i).presheaf.stalk c)
        ((Limits.pullback π i).presheaf.stalk c)).toNat : ℤ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, hc_gen]
  rw [hA_coef, hB_coef, hAU_coef]
  exact_mod_cast hnat

end HodgeAtoms.Stack
