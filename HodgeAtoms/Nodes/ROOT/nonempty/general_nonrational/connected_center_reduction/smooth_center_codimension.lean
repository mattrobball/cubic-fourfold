module

public import Hironaka.Scheme.Snc.RelativeDimensionConstant
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ResidueDegree
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Codimension is additive along a smooth connected closed subscheme of a smooth connected
scheme over a perfect field: if every generic point of `Z` has codimension `r` in `X`, then every
point of `Z` has finite codimension `m` in `Z` and codimension `m + r` in `X`. -/
theorem coheight_subscheme_add_codimension_of_smooth
    {k : Type*} [Field k] [PerfectField k]
    (X : Over (Spec (CommRingCat.of k)))
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ)
    (_hcodim : ∀ z : Z.subscheme, Order.coheight z = 0 →
      Order.coheight (Z.subschemeι z) = r) :
    ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z) := by
  -- A sum of a codimension and a dimension equaling a natural number splits into two naturals.
  have splitSum {c h : ℕ∞} {d : ℕ}
      (hs : (c : WithBot ℕ∞) + (h : WithBot ℕ∞) = (d : WithBot ℕ∞)) :
      ∃ a b : ℕ, ↑a = c ∧ ↑b = h ∧ a + b = d := by
    have hsE : (c : WithBot ℕ∞) + (h : WithBot ℕ∞) = (d : ℕ∞) := by
      simpa using hs
    obtain ⟨c', h', hc', hh', hadd⟩ := WithBot.add_eq_coe.mp hsE
    have hc_eq : c' = c := WithBot.coe_injective hc'
    have hh_eq : h' = h := WithBot.coe_injective hh'
    rw [hc_eq, hh_eq] at hadd
    have hc_ne : c ≠ ⊤ := by
      intro ht
      simp [ht] at hadd
    have hh_ne : h ≠ ⊤ := by
      intro ht
      simp [ht] at hadd
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hc_ne
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hh_ne
    have hab : a + b = d := by
      suffices hsum : ((a + b : ℕ) : ℕ∞) = d by
        exact WithTop.coe_injective hsum
      rw [Nat.cast_add, ha, hb]
      exact hadd
    exact ⟨a, b, ha, hb, hab⟩
  intro z
  have hIrrX : IrreducibleSpace X.left :=
    TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace X.hom
  have hIrrZ : IrreducibleSpace Z.subscheme :=
    TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace (Z.subschemeι ≫ X.hom)
  obtain ⟨dX, hdX⟩ :=
    AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace X.hom
  obtain ⟨dZ, hdZ⟩ :=
    AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace
      (Z.subschemeι ≫ X.hom)
  have : SmoothOfRelativeDimension dX X.hom := hdX
  have : SmoothOfRelativeDimension dZ (Z.subschemeι ≫ X.hom) := hdZ
  have : IrreducibleSpace X.left := hIrrX
  have : IrreducibleSpace Z.subscheme := hIrrZ
  have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of k)) := by
    change LocallyOfFiniteType X.hom
    infer_instance
  have : LocallyOfFiniteType (Z.subscheme ↘ Spec (CommRingCat.of k)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp (I := Z)]
    infer_instance
  -- Closed immersion: residue degree one, so the closure of a point has the same dimension in Z and in X.
  have hheight (w : Z.subscheme) : Order.height (Z.subschemeι w) = Order.height w :=
    TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero k Z.subschemeι
      (by
        rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]
        exact one_ne_zero)
  have hdimZ : topologicalKrullDim Z.subscheme = dZ :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (Z.subschemeι ≫ X.hom)
  have hdimX : topologicalKrullDim X.left = dX :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom
  have hsumZ :
      (Order.coheight z : WithBot ℕ∞) + (Order.height z : WithBot ℕ∞) = (dZ : WithBot ℕ∞) := by
    rw [← hdimZ]
    exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k z
  have hsumX :
      (Order.coheight (Z.subschemeι z) : WithBot ℕ∞) +
        (Order.height (Z.subschemeι z) : WithBot ℕ∞) = (dX : WithBot ℕ∞) := by
    rw [← hdimX]
    exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k (Z.subschemeι z)
  obtain ⟨m, kz, hm, hkz, hmk⟩ := splitSum hsumZ
  obtain ⟨mX, kX, hmX, hkX, hmkX⟩ := splitSum hsumX
  have hk_eq : kX = kz := by
    apply WithTop.coe_injective
    calc (kX : ℕ∞)
        = Order.height (Z.subschemeι z) := hkX
      _ = Order.height z := hheight z
      _ = kz := hkz.symm
  -- The generic point of Z has codimension 0 in Z and r in X, so dim X = dim Z + r.
  let η : Z.subscheme := genericPoint Z.subscheme
  have hη0 : Order.coheight η = 0 :=
    Order.IsMax.coheight_eq_zero TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hηr : Order.coheight (Z.subschemeι η) = r := _hcodim η hη0
  have hsumη :
      (Order.coheight η : WithBot ℕ∞) + (Order.height η : WithBot ℕ∞) = (dZ : WithBot ℕ∞) := by
    rw [← hdimZ]
    exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k η
  have hsumιη :
      (Order.coheight (Z.subschemeι η) : WithBot ℕ∞) +
        (Order.height (Z.subschemeι η) : WithBot ℕ∞) = (dX : WithBot ℕ∞) := by
    rw [← hdimX]
    exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k (Z.subschemeι η)
  obtain ⟨aη, bη, haη, hbη, habη⟩ := splitSum hsumη
  obtain ⟨aι, bι, haι, hbι, habι⟩ := splitSum hsumιη
  have haη0 : aη = 0 := by
    apply WithTop.coe_injective
    simpa [hη0] using haη
  have hbη_dim : bη = dZ := by
    simpa [haη0] using habη
  have haιr : aι = r := by
    apply WithTop.coe_injective
    simpa [hηr] using haι
  have hbι_dim : bι = dZ := by
    apply WithTop.coe_injective
    calc (bι : ℕ∞)
        = Order.height (Z.subschemeι η) := hbι
      _ = Order.height η := hheight η
      _ = bη := hbη.symm
      _ = dZ := by rw [hbη_dim]
  have hdX : dX = dZ + r := by
    rw [← habι, haιr, hbι_dim, add_comm]
  have hmX_eq : mX = m + r := by
    apply Nat.add_right_cancel
    calc mX + kz
        = mX + kX := by rw [hk_eq]
      _ = dX := hmkX
      _ = dZ + r := hdX
      _ = (m + kz) + r := by rw [← hmk]
      _ = m + r + kz := Nat.add_right_comm m kz r
  refine ⟨m, hm, ?_⟩
  rw [← hmX_eq]
  exact hmX

/-- A smooth irreducible closed subscheme of a smooth connected scheme over a perfect field has a
constant codimension: a natural number `r`, the codimension of its generic point, such that every
point of codimension `m` in the subscheme has codimension `m + r` in the ambient scheme. -/
theorem exists_codimension_of_smooth
    {k : Type*} [Field k] [PerfectField k]
    (X : Over (Spec (CommRingCat.of k)))
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [IrreducibleSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)] :
    ∃ r : ℕ, (r : ℕ∞) = Order.coheight (Z.subschemeι (genericPoint Z.subscheme)) ∧
      ∀ z : Z.subscheme, ∃ m : ℕ,
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z) := by
  have hIrrX : IrreducibleSpace X.left :=
    TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace X.hom
  obtain ⟨dX, hdX⟩ :=
    AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace X.hom
  have : SmoothOfRelativeDimension dX X.hom := hdX
  have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of k)) := by
    change LocallyOfFiniteType X.hom
    infer_instance
  have hdimX : topologicalKrullDim X.left = dX :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom
  have hsum :
      (Order.coheight (Z.subschemeι (genericPoint Z.subscheme)) : WithBot ℕ∞) +
        (Order.height (Z.subschemeι (genericPoint Z.subscheme)) : WithBot ℕ∞) =
          (dX : WithBot ℕ∞) := by
    rw [← hdimX]
    exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k _
  have hE : Order.coheight (Z.subschemeι (genericPoint Z.subscheme)) +
      Order.height (Z.subschemeι (genericPoint Z.subscheme)) = (dX : ℕ∞) := by
    exact_mod_cast hsum
  have hne : Order.coheight (Z.subschemeι (genericPoint Z.subscheme)) ≠ ⊤ := fun ht => by
    simp [ht] at hE
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨r, hr, coheight_subscheme_add_codimension_of_smooth X Z r fun z hz => ?_⟩
  have hzη : z = genericPoint Z.subscheme :=
    TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hz)
  rw [hzη, ← hr]

end HodgeAtoms
