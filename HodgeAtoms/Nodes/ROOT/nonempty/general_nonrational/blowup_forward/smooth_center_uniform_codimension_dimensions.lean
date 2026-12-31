module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Snc.RelativeDimensionConstant
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.smooth_center_codimension

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A smooth connected closed center with a pointwise codimension bound has one
codimension satisfying that bound. Its relative dimension is the ambient
relative dimension minus that codimension. -/
@[blueprint "smooth_center_uniform_codimension_dimensions"]
theorem smoothCenter_uniformCodimension_dimensions
    {k : Type*} [Field k] [PerfectField k]
    (X : Over (Spec (CommRingCat.of k)))
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (b : ℕ)
    (hpoint : ∀ z : I.subscheme, ∃ m r : ℕ, b ≤ r ∧
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    ∃ n r : ℕ, b ≤ r ∧ r ≤ n ∧ SmoothOfRelativeDimension n X.hom ∧
      SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.hom) ∧
      ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z) := by
  let : IrreducibleSpace X.left :=
    TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace X.hom
  let : IrreducibleSpace I.subscheme :=
    TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace (I.subschemeι ≫ X.hom)
  obtain ⟨r, hr, hcodim⟩ := exists_codimension_of_smooth X I
  let η := genericPoint I.subscheme
  have hη : Order.coheight η = 0 :=
    Order.IsMax.coheight_eq_zero TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  obtain ⟨m, d, hbd, hm, hmd⟩ := hpoint η
  have hm0 : m = 0 := by exact_mod_cast hm.trans hη
  have hdr : d = r := by
    have hcast : (d : ℕ∞) = r := by
      simpa only [hm0, Nat.zero_add] using hmd.trans hr.symm
    exact_mod_cast hcast
  obtain ⟨n, hn⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace X.hom
  obtain ⟨a, ha⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace (I.subschemeι ≫ X.hom)
  let : SmoothOfRelativeDimension n X.hom := hn
  let : SmoothOfRelativeDimension a (I.subschemeι ≫ X.hom) := ha
  have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of k)) := by
    change LocallyOfFiniteType X.hom
    infer_instance
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (CommRingCat.of k)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp (I := I)]
    infer_instance
  have hX : topologicalKrullDim X.left = n :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom
  have hZ : topologicalKrullDim I.subscheme = a :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (I.subschemeι ≫ X.hom)
  have hι : Order.height (I.subschemeι η) = Order.height η :=
    TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero k I.subschemeι
      (by rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]; exact one_ne_zero)
  have he : (Order.height η : WithBot ℕ∞) = a := by
    simpa [hη, hZ] using TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k η
  have hsum : ((r : ℕ∞) : WithBot ℕ∞) + (a : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    have hrη : (r : ℕ∞) = Order.coheight (I.subschemeι η) := hr
    simpa only [← hrη, hι, he, hX] using
      TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k (I.subschemeι η)
  have hsumE : (r : ℕ∞) + (a : ℕ∞) = (n : ℕ∞) := WithBot.coe_injective hsum
  have hsumN : r + a = n := by exact_mod_cast hsumE
  have hna : n - r = a := by omega
  exact ⟨n, r, hdr ▸ hbd, by omega, hn, hna ▸ ha, hcodim⟩

end HodgeAtoms

