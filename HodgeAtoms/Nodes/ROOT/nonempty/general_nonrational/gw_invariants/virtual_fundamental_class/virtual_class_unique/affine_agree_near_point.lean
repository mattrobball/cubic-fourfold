module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Spaces.AlgebraizationMorphismRigidity
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleTwoIsoAffineChart
import StacksFrontier.AlgebraicGeometry.Descent.LocallyRingedBigSites

public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry

/-- Agreement on all infinitesimal neighbourhoods of a closed subscheme
implies agreement on an open neighbourhood in a Noetherian affine scheme. -/
theorem affine_agree_near_point {X Y T : Scheme.{0}}
    [IsAffine X] [IsLocallyNoetherian X] [IsAffine Y]
    (i : T ⟶ X) [IsClosedImmersion i] (f g : X ⟶ Y)
    (h : ∀ n : ℕ, (i.ker ^ (n + 1)).subschemeι ≫ f = (i.ker ^ (n + 1)).subschemeι ≫ g) :
    ∃ W : X.Opens, i ⁻¹ᵁ W = ⊤ ∧ W.ι ≫ f = W.ι ≫ g := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let I : Ideal Γ(X, ⊤) := i.ker.ideal U
  have hm (s : Γ(Y, ⊤)) : f.appTop s - g.appTop s ∈ ⨅ n : ℕ, I ^ n := by
    apply Ideal.mem_iInf.mpr
    rintro (_ | n)
    · simp
    let j := (i.ker ^ (n + 1)).subschemeι
    have he : I ^ (n + 1) = RingHom.ker j.appTop.hom := by
      have e := Scheme.Hom.ker_apply j U
      dsimp only [j] at e
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ideal_pow] at e
      exact e
    rw [he, RingHom.mem_ker, map_sub, sub_eq_zero]
    have e := congrArg Scheme.Hom.appTop (h n)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at e
    exact ConcreteCategory.congr_hom e s
  have : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨r, hr, he⟩ := Stacks.Ideal.exists_mem_forall_mul_eq_self_of_mem_iInf_pow I
  have hi : i.appTop r = 0 := RingHom.mem_ker.mp (i.ideal_ker_le U hr)
  let W := X.basicOpen (1 - r)
  refine ⟨W, ?_, ?_⟩
  · rw [show W = _ from rfl, Scheme.preimage_basicOpen]
    change T.basicOpen (i.appTop (1 - r)) = ⊤
    rw [map_sub, map_one, hi, sub_zero, Scheme.basicOpen_one]
  have hu := Stacks.AlgebraicGeometry.Scheme.isUnit_appTop_of_range_subset_basicOpen W.ι
    (1 - r) (by rw [W.range_ι])
  apply Stacks.AlgebraicGeometry.hom_ext_of_isAffine_target
  change (W.ι ≫ f).appTop = (W.ι ≫ g).appTop
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  ext s
  change W.ι.appTop (f.appTop s) = W.ι.appTop (g.appTop s)
  rw [← sub_eq_zero, ← map_sub]
  apply hu.mul_left_cancel
  rw [mul_zero, ← map_mul, sub_mul, one_mul, he _ (hm s), sub_self, map_zero]

end HodgeAtoms.Stack
