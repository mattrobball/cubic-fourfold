module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flat families reflect inclusion of ideal sheaves

A jointly surjective family of flat morphisms detects inclusion of native ideal sheaves.
The proof reduces to the vanishing of an ideal sheaf on the closed subscheme of the larger
ideal, and checks vanishing on stalks, where flat local maps are faithfully flat.
-/

public section

universe u v

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace HodgeAtoms.FppfClosedSchemeDescent

/-- Inclusion of native ideal sheaves is detected by any jointly surjective flat family. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_order_reflection"]
theorem ideal_order_reflection
    {A : Type v} {T : Scheme.{u}} {Ta : A → Scheme.{u}}
    (p : ∀ a, Ta a ⟶ T) [∀ a, Flat (p a)]
    (hcover : ∀ t : T, ∃ a x, p a x = t)
    (I K : T.IdealSheafData)
    (h : ∀ a, I.comap (p a) ≤ K.comap (p a)) :
    I ≤ K := by
  -- An ideal sheaf whose pullbacks along a jointly surjective flat family vanish is zero:
  -- vanishing is checked on stalks, and flat local stalk maps are faithfully flat.
  have key : ∀ {Za : A → Scheme.{u}} (q : ∀ a, Za a ⟶ K.subscheme) [∀ a, Flat (q a)],
      (∀ z, ∃ a x, q a x = z) → ∀ J : K.subscheme.IdealSheafData,
        (∀ a, J.comap (q a) = ⊥) → J = ⊥ := by
    intro Za q _ hcover J h
    refine le_bot_iff.mp fun U s hs ↦ ?_
    rw [ideal_bot, Pi.bot_apply, Ideal.mem_bot]
    refine TopCat.Presheaf.section_ext K.subscheme.sheaf U.1 _ _ fun z hz ↦ ?_
    obtain ⟨a, y, rfl⟩ := hcover z
    have hinj : Function.Injective ((q a).stalkMap y) := by
      algebraize [((q a).stalkMap y).hom]
      have : Module.FaithfullyFlat (K.subscheme.presheaf.stalk (q a y))
          ((Za a).presheaf.stalk y) :=
        @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
          (Flat.stalkMap (q a) y) ((q a).toLRSHom.prop y)
      exact ‹RingHom.FaithfullyFlat _›.injective
    let ι := (J.comap (q a)).subschemeι
    have hs' : (ι ≫ q a).app U.1 s = 0 :=
      Scheme.Hom.ideal_ker_le _ U (le_def.mp (le_map_comap J (q a)) U hs)
    obtain ⟨V, hV, hyV, hVU⟩ :=
      exists_isAffineOpen_mem_and_subset (x := y) (U := (q a) ⁻¹ᵁ U.1) hz
    replace hVU : V ≤ (q a) ⁻¹ᵁ U.1 := hVU
    have hres : (Za a).presheaf.map (homOfLE hVU).op ((q a).app U.1 s) = 0 := by
      have hker : (Za a).presheaf.map (homOfLE hVU).op ((q a).app U.1 s) ∈
          ι.ker.ideal ⟨V, hV⟩ := by
        have hs'' : ι.app _ ((q a).app U.1 s) = 0 := hs'
        rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← CommRingCat.comp_apply, ι.naturality,
          CommRingCat.comp_apply, hs'', map_zero]
      rwa [ker_subschemeι, h a, ideal_bot, Pi.bot_apply, Ideal.mem_bot] at hker
    change K.subscheme.presheaf.germ _ _ hz s = K.subscheme.presheaf.germ _ _ hz 0
    apply hinj
    rw [Scheme.Hom.germ_stalkMap_apply, ← TopCat.Presheaf.germ_res_apply _ (homOfLE hVU) y hyV,
      hres, map_zero, map_zero, map_zero]
  -- `I ≤ K` iff `I` pulls back to zero on the closed subscheme cut out by `K`.
  have hKK : K.comap K.subschemeι ≤ ⊥ := by
    rw [← le_map_iff_comap_le, map_bot, ker_subschemeι]
  suffices hI : I.comap K.subschemeι = ⊥ by
    rw [← K.ker_subschemeι, ← map_bot, le_map_iff_comap_le, hI]
  refine key (fun a ↦ pullback.snd (p a) K.subschemeι) (fun z ↦ ?_) _
    fun a ↦ le_bot_iff.mp ?_
  · obtain ⟨a, x, hx⟩ := hcover (K.subschemeι z)
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
    exact ⟨a, w, hw⟩
  · calc (I.comap K.subschemeι).comap (pullback.snd (p a) K.subschemeι)
        = (I.comap (p a)).comap (pullback.fst (p a) K.subschemeι) := by
          rw [← comap_comp, ← comap_comp, pullback.condition]
      _ ≤ (K.comap (p a)).comap (pullback.fst (p a) K.subschemeι) := comap_mono _ (h a)
      _ = (K.comap K.subschemeι).comap (pullback.snd (p a) K.subschemeι) := by
          rw [← comap_comp, ← comap_comp, pullback.condition]
      _ ≤ ⊥ := by rw [le_bot_iff.mp hKK, comap_bot]

end HodgeAtoms.FppfClosedSchemeDescent
