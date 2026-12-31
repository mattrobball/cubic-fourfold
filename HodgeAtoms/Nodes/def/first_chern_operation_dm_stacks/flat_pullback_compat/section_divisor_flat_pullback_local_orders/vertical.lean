module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_dvr_scaling
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped WithZero

namespace HodgeAtoms.Stack

universe u

/-- For a dominant morphism `θ : U ⟶ V` of integral locally Noetherian schemes sending
a codimension-1 point `u` with DVR stalk to a codimension-1 point `v` with DVR stalk,
if the stalk map `θ.stalkMap u` does not kill a uniformizer `ϖ` of `O_{V, v}`, then
there is a nonzero ramification index `e : ℕ` such that `Scheme.ord` scales by `e`
along `θ.functionFieldMap`. -/
theorem ord_functionFieldMap_eq_mul_of_dvr
    {U V : Scheme.{u}} [IsIntegral U] [IsLocallyNoetherian U]
    [IsIntegral V] [IsLocallyNoetherian V]
    (θ : U ⟶ V) [IsDominant θ]
    (u : U) (hu : Order.coheight u = 1)
    (v : V) (hv : Order.coheight v = 1) (hθu : θ u = v)
    [IsDiscreteValuationRing (U.presheaf.stalk u)]
    [IsDiscreteValuationRing (V.presheaf.stalk v)]
    (ϖ : V.presheaf.stalk v) (hϖ : Irreducible ϖ)
    (hφϖ : (θ.stalkMap u).hom
      (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hθu.symm ϖ) ≠ 0) :
    ∃ e : ℕ, e ≠ 0 ∧
      ∀ (g : V.functionField), g ≠ 0 →
        Scheme.ord (Scheme.Hom.functionFieldMap θ g) u = (e : ℤ) * Scheme.ord g v := by
  have hDim_of_DVR : ∀ {A : Type u} [CommRing A] [IsDomain A]
      [IsDiscreteValuationRing A], Ring.KrullDimLE 1 A := by
    intro A _ _ _
    obtain ⟨ϖA, hϖA⟩ := IsDiscreteValuationRing.exists_irreducible A
    refine Ring.KrullDimLE.mk₁' (fun I hI hprime => ?_)
    obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖA
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp only [pow_zero] at hm
      exact hprime.ne_top' (by rw [hm]; exact Ideal.span_singleton_eq_top.mpr isUnit_one)
    have hϖmem : ϖA ∈ I := by
      have hmem : ϖA ^ m ∈ I := by
        rw [hm]
        exact Ideal.subset_span (Set.mem_singleton _)
      exact (hprime.pow_mem_iff_mem m (Nat.pos_of_ne_zero hm0)).mp hmem
    have hIeq : I = Ideal.span {ϖA} := by
      apply le_antisymm
      · rw [hm]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton ϖA)) m
            (Nat.pos_of_ne_zero hm0)))
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖmem)
    rw [hIeq, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖA).mp hϖA]
    exact IsLocalRing.maximalIdeal.isMaximal A
  let : Ring.KrullDimLE 1 (U.presheaf.stalk u) := hDim_of_DVR
  let : Ring.KrullDimLE 1 (V.presheaf.stalk v) := hDim_of_DVR
  let φst : V.presheaf.stalk v →+* U.presheaf.stalk u :=
    (θ.stalkMap u).hom.comp
      (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hθu.symm).toRingHom
  have : IsLocalHom (θ.stalkMap u).hom :=
    AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra θ u
  have : IsLocalHom (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hθu.symm).toRingHom :=
    ⟨fun x hx => by
      simpa using hx.map
        (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hθu.symm).symm.toRingHom⟩
  have : IsLocalHom φst := RingHom.isLocalHom_comp _ _
  obtain ⟨F, e, he, hFext, hFscale⟩ := dvrOrdFrac_scaling_of_localHom φst hϖ hφϖ
  let eV := FractionRing.algEquiv (V.presheaf.stalk v) V.functionField
  let eU := FractionRing.algEquiv (U.presheaf.stalk u) U.functionField
  let F' : V.functionField →+* U.functionField :=
    eU.toRingHom.comp (F.comp eV.symm.toRingHom)
  have hF'ext : ∀ z : V.presheaf.stalk v,
      F' (algebraMap (V.presheaf.stalk v) V.functionField z) =
        algebraMap (U.presheaf.stalk u) U.functionField (φst z) := by
    intro z
    change eU (F (eV.symm (algebraMap (V.presheaf.stalk v) V.functionField z))) =
      algebraMap (U.presheaf.stalk u) U.functionField (φst z)
    rw [eV.symm.commutes, hFext, eU.commutes]
  refine ⟨e, he, fun g hg => ?_⟩
  have hFg : F' g = Scheme.Hom.functionFieldMap θ g := by
    have hst : ∀ z : V.presheaf.stalk v,
        Scheme.Hom.functionFieldMap θ (algebraMap (V.presheaf.stalk v) V.functionField z) =
          algebraMap (U.presheaf.stalk u) U.functionField (φst z) := by
      intro z
      obtain ⟨W, hvW, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq V.presheaf z
      have : Nonempty W := ⟨⟨v, hvW⟩⟩
      have : Nonempty (θ ⁻¹ᵁ W) := ⟨⟨u, by simpa [hθu] using hvW⟩⟩
      have h1 : algebraMap (V.presheaf.stalk v) V.functionField
          (V.presheaf.germ W v hvW r) = V.germToFunctionField W r := by
        simp
      rw [h1]
      have h2 := congrArg (fun φ => φ.hom r)
        (AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap θ W)
      have h3 : (θ.stalkMap u).hom
          (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hθu.symm
            (V.presheaf.germ W v hvW r)) =
          U.presheaf.germ (θ ⁻¹ᵁ W) u (by simpa [hθu] using hvW) (θ.app W r) := by
        subst hθu
        exact congrArg (fun f => f.hom r) (AlgebraicGeometry.Scheme.Hom.germ_stalkMap θ W u hvW)
      have h4 : algebraMap (U.presheaf.stalk u) U.functionField
          (U.presheaf.germ (θ ⁻¹ᵁ W) u (by simpa [hθu] using hvW) (θ.app W r)) =
          U.germToFunctionField (θ ⁻¹ᵁ W) (θ.app W r) := by
        simp
      exact h2.trans (h4.symm.trans (congrArg (algebraMap (U.presheaf.stalk u) U.functionField) h3.symm))
    have heq : F' = (Scheme.Hom.functionFieldMap θ).hom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (V.presheaf.stalk v))
      ext z
      exact (hF'ext z).trans (hst z).symm
    exact congrArg (fun φ => φ g) heq
  have ordFrac_algEquiv : ∀ {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
      [Ring.KrullDimLE 1 A] {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]
      (eA : FractionRing A ≃ₐ[A] K) (y : FractionRing A),
      Ring.ordFrac A (eA y) = Ring.ordFrac A y := by
    intro A _ _ _ _ K _ _ _ eA y
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) y
    simp only [map_div₀, AlgEquiv.commutes, Ring.ordFrac_eq_ord]
  have hpow : U.ordHom u hu (Scheme.Hom.functionFieldMap θ g) = (V.ordHom v hv g) ^ e := by
    rw [← hFg]
    have hUord : U.ordHom u hu (F' g) = Ring.ordFrac (U.presheaf.stalk u) (F (eV.symm g)) := by
      show Ring.ordFrac (U.presheaf.stalk u) (eU (F (eV.symm g))) = _
      exact ordFrac_algEquiv eU _
    have hVord : V.ordHom v hv g = Ring.ordFrac (V.presheaf.stalk v) (eV.symm g) := by
      show Ring.ordFrac (V.presheaf.stalk v) g = _
      simpa using ordFrac_algEquiv eV (eV.symm g)
    rw [hUord, hVord]
    exact hFscale (eV.symm g)
  have hfg0 : Scheme.Hom.functionFieldMap θ g ≠ 0 := by
    intro h0
    exact hg ((Scheme.Hom.functionFieldMap θ).hom.injective (by rw [h0, map_zero]))
  rw [Scheme.ord_eq_unzero_ordHom hu hfg0, Scheme.ord_eq_unzero_ordHom hv hg]
  have hunz : WithZero.unzero ((map_ne_zero (U.ordHom u hu)).mpr hfg0) =
      (WithZero.unzero ((map_ne_zero (V.ordHom v hv)).mpr hg)) ^ e := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero, WithZero.coe_pow, WithZero.coe_unzero]
    exact hpow
  rw [hunz, toAdd_pow, nsmul_eq_mul]

/-- Scaling of `rationalSectionDivisor` under a dominant morphism of integral locally
Noetherian schemes whose stalk map sends a uniformizer to a nonzero element, given
local trivializations whose transition units pull back via `functionFieldMap`. -/
theorem rationalSectionDivisor_pullback_eq_mul_of_dvr
    {U V : Scheme.{u}} [IsIntegral U] [IsLocallyNoetherian U]
    [IsIntegral V] [IsLocallyNoetherian V]
    (θ : U ⟶ V) [IsDominant θ]
    (u : U) (hu : Order.coheight u = 1)
    (v : V) (hv : Order.coheight v = 1) (hθu : θ u = v)
    [IsDiscreteValuationRing (U.presheaf.stalk u)]
    [IsDiscreteValuationRing (V.presheaf.stalk v)]
    (ϖ : V.presheaf.stalk v) (hϖ : Irreducible ϖ)
    (hφϖ : (θ.stalkMap u).hom
      (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hθu.symm ϖ) ≠ 0)
    (MV : V.Modules) [SheafOfModules.isInvertible V MV]
    {OV : V.Opens}
    (eV : _root_.SheafOfModules.free (R := V.ringCatSheaf.over OV) PUnit ≅ MV.over OV)
    (hOV : Dense (OV : Set V))
    (MU : U.Modules) [SheafOfModules.isInvertible U MU]
    (eU : _root_.SheafOfModules.free (R := U.ringCatSheaf.over (θ ⁻¹ᵁ OV)) PUnit ≅
      MU.over (θ ⁻¹ᵁ OV))
    (hOU : Dense ((θ ⁻¹ᵁ OV) : Set U))
    (hcoeff : ∀ (WV : V.Opens) [Nonempty WV]
      (tV : _root_.SheafOfModules.free (R := V.ringCatSheaf.over WV) PUnit ≅ MV.over WV)
      (hvWV : v ∈ WV),
      ∃ (tU : _root_.SheafOfModules.free (R := U.ringCatSheaf.over (θ ⁻¹ᵁ WV)) PUnit ≅
          MU.over (θ ⁻¹ᵁ WV)),
        haveI : Nonempty (θ ⁻¹ᵁ WV) := ⟨⟨u, by simpa [hθu] using hvWV⟩⟩
        (Scheme.Modules.trivializationGeneratorRationalUnit MU eU hOU tU : U.functionField) =
          Scheme.Hom.functionFieldMap θ
            (Scheme.Modules.trivializationGeneratorRationalUnit MV eV hOV tV : V.functionField)) :
    ∃ e : ℕ, e ≠ 0 ∧
      (∀ (g : V.functionField), g ≠ 0 →
        Scheme.ord (Scheme.Hom.functionFieldMap θ g) u = (e : ℤ) * Scheme.ord g v) ∧
      HodgeAtoms.Chow.rationalSectionDivisor MU eU hOU u =
        (e : ℤ) * HodgeAtoms.Chow.rationalSectionDivisor MV eV hOV v := by
  obtain ⟨e, he, hord⟩ := ord_functionFieldMap_eq_mul_of_dvr θ u hu v hv hθu ϖ hϖ hφϖ
  refine ⟨e, he, hord, ?_⟩
  obtain ⟨WV, tV, hvWV⟩ := AlgebraicGeometry.Scheme.Modules.exists_mem_trivialization MV v
  have : Nonempty WV := ⟨⟨v, hvWV⟩⟩
  have huWV : u ∈ θ ⁻¹ᵁ WV := by simpa [hθu] using hvWV
  have : Nonempty (θ ⁻¹ᵁ WV) := ⟨⟨u, huWV⟩⟩
  obtain ⟨tU, hgen⟩ := hcoeff WV tV hvWV
  rw [HodgeAtoms.Chow.rationalSectionDivisor_apply MU eU hOU tU huWV,
    HodgeAtoms.Chow.rationalSectionDivisor_apply MV eV hOV tV hvWV,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, hgen, ← map_inv₀]
  exact hord _ (inv_ne_zero (Units.ne_zero _))

end HodgeAtoms.Stack
