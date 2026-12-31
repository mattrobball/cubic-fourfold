module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RecoveringMorphisms.Existence.PreimageOpen

public section

open CategoryTheory AlgebraicGeometry Opposite

set_option quotPrecheck false in
local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

namespace HodgeAtoms
universe u

/-- A coordinate representing functions avoiding one gives an open immersion
from the complement of one in the relative affine line. -/
theorem exists_openImmersion_of_coordinate_lifts {X S : Scheme.{u}} (π : X ⟶ S)
    (U : X.Opens) (c : Γ(X, U))
    (lift : ∀ {T : Scheme.{u}} (t : T ⟶ S) (w : Γ(T, ⊤)), IsUnit (w - 1) →
      ∃! m : T ⟶ X, m ≫ π = t ∧ ∃ e : ⊤ ≤ m ⁻¹ᵁ U, pb[m, U, ⊤, e] c = w) :
    let A := 𝔸(PUnit.{u+1}; S)
    let x : Γ(A, ⊤) := AffineSpace.coord S PUnit.unit
    let D := A.basicOpen (x - 1)
    ∃ z : D.toScheme ⟶ X, IsOpenImmersion z ∧ Set.range z = X.basicOpen (c - 1) ∧
      z ≫ π = D.ι ≫ (𝔸(PUnit.{u+1}; S) ↘ S) ∧
      ∃ e : ⊤ ≤ z ⁻¹ᵁ U, pb[z,U,⊤,e] c = D.ι.appTop x := by
  intro A x D
  let p : A ⟶ S := 𝔸(PUnit.{u+1}; S) ↘ S
  let B := X.basicOpen (c - 1)
  have hw : IsUnit (D.ι.appTop x - 1) := by
    change IsUnit (D.ι.appTop.hom x - 1)
    rw [← map_one D.ι.appTop.hom, ← map_sub,
      Stacks.AlgebraicGeometry.Scheme.isUnit_iff_basicOpen_eq_top,
      ← Scheme.preimage_basicOpen_top]
    exact D.ι_preimage_self
  obtain ⟨z, ⟨hz, ez, hc⟩, -⟩ := lift (D.ι ≫ p) _ hw
  have hzB : Set.range z ⊆ Set.range B.ι := by
    have h : IsUnit (pb[z,U,⊤,ez] (c - 1)) := by rw [map_sub, map_one, hc]; exact hw
    rw [Stacks.AlgebraicGeometry.Scheme.isUnit_iff_basicOpen_eq_top, Scheme.basicOpen_appLE,
      top_inf_eq] at h
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    exact h.ge (show y ∈ (⊤ : D.toScheme.Opens) from trivial)
  let l := IsOpenImmersion.lift B.ι z hzB
  have hl : l ≫ B.ι = z := IsOpenImmersion.lift_fac _ _ _
  have eb : ⊤ ≤ B.ι ⁻¹ᵁ U := fun y _ => X.basicOpen_le (c - 1) y.2
  let b := pb[B.ι,U,⊤,eb] c
  have hb : IsUnit (b - 1) := by
    unfold b
    rw [← map_one (pb[B.ι,U,⊤,eb]), ← map_sub,
      Stacks.AlgebraicGeometry.Scheme.isUnit_iff_basicOpen_eq_top,
      Scheme.basicOpen_appLE, top_inf_eq]
    exact B.ι_preimage_self
  let g : B.toScheme ⟶ A := AffineSpace.homOfVector (B.ι ≫ π) (fun _ : PUnit.{u+1} => b)
  have gp : g ≫ p = B.ι ≫ π := AffineSpace.homOfVector_over _ _
  have gx : g.appTop x = b := AffineSpace.homOfVector_appTop_coord _ _ _
  have hgD : Set.range g ⊆ Set.range D.ι := by
    have h : g ⁻¹ᵁ D = ⊤ := by
      unfold D
      rw [Scheme.preimage_basicOpen_top, map_sub, map_one, gx]
      exact B.toScheme.basicOpen_of_isUnit hb
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    exact h.ge (show y ∈ (⊤ : B.toScheme.Opens) from trivial)
  let k := IsOpenImmersion.lift D.ι g hgD
  have hk : k ≫ D.ι = g := IsOpenImmersion.lift_fac _ _ _
  have kl : k ≫ l = 𝟙 _ := by
    apply (cancel_mono B.ι).mp
    rw [Category.assoc, hl, Category.id_comp]
    have e : ⊤ ≤ (k ≫ z) ⁻¹ᵁ U := fun y _ => ez (show k y ∈ (⊤ : D.toScheme.Opens) from trivial)
    refine (lift (B.ι ≫ π) b hb).unique ⟨?_, e, ?_⟩ ⟨rfl, eb, rfl⟩
    · rw [Category.assoc, hz, ← Category.assoc, hk, gp]
    · rw [comp_appLE_top k z ez e, hc, ← gx, ← hk, Scheme.Hom.comp_appTop]
      exact congrArg (fun φ => φ.hom (D.ι.appTop x)) (k.appLE_eq_app (U := ⊤))
  have lk : l ≫ k = 𝟙 _ := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc, hk, Category.id_comp]
    refine AffineSpace.hom_ext ?_ ?_
    · change (l ≫ g) ≫ p = _
      rw [Category.assoc, gp, ← Category.assoc, hl, hz]
    · rintro ⟨⟩
      change (l ≫ g).appTop x = D.ι.appTop x
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gx]
      have el : ⊤ ≤ (l ≫ B.ι) ⁻¹ᵁ U := by rw [hl]; exact ez
      rw [← hc, ← appLE_top_congr hl el ez, comp_appLE_top l B.ι eb el]
      exact congrArg (fun φ => φ.hom b) (l.appLE_eq_app (U := ⊤)).symm
  let iso : D.toScheme ≅ B.toScheme := ⟨l,k,lk,kl⟩
  have : IsIso l := Iso.isIso_hom iso
  refine ⟨z, by rw [← hl]; infer_instance, Set.Subset.antisymm ?_ ?_, hz, ez, hc⟩
  · rw [Scheme.Opens.range_ι] at hzB
    exact hzB
  · change (B : Set X) ⊆ _
    rw [← B.range_ι]
    rintro _ ⟨y,rfl⟩
    exact ⟨k y, congrArg (fun m : B.toScheme ⟶ X => m y)
      (show k ≫ z = B.ι by rw [← hl, ← Category.assoc, kl, Category.id_comp])⟩

/-- The values of the bubble coordinate are represented by a smooth curve
with a global coordinate. The zero value gives a distinguished section. -/
theorem exists_smooth_coordinate_avoiding_one (S : Scheme.{u}) :
    ∃ (D : Scheme.{u}) (p : D ⟶ S) (x : Γ(D, ⊤)) (z : S ⟶ D),
      SmoothOfRelativeDimension 1 p ∧ IsUnit (x - 1) ∧ z ≫ p = 𝟙 S ∧ z.appTop x = 0 ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ S) (w : Γ(T, ⊤)), IsUnit (w - 1) →
        ∃! f : T ⟶ D, f ≫ p = t ∧ f.appTop x = w := by
  let A := 𝔸(PUnit.{u+1}; S)
  let π : A ⟶ S := 𝔸(PUnit.{u+1}; S) ↘ S
  let X : Γ(A, ⊤) := AffineSpace.coord S PUnit.unit
  let U := A.basicOpen (X - 1)
  let p := U.ι ≫ π
  let x := U.ι.appTop X
  have sm : SmoothOfRelativeDimension 1 π := by
    exact AffineSpace.smoothOfRelativeDimension_of_card_eq (n := PUnit.{u+1}) S (by simp)
  have hu : IsUnit (x - 1) := by
    change IsUnit (U.ι.appTop.hom X - 1)
    rw [← map_one U.ι.appTop.hom, ← map_sub,
      Stacks.AlgebraicGeometry.Scheme.isUnit_iff_basicOpen_eq_top, ← Scheme.preimage_basicOpen_top]
    exact U.ι_preimage_self
  have lift (T : Scheme.{u}) (t : T ⟶ S) (w : Γ(T, ⊤)) (hw : IsUnit (w - 1)) :
      ∃! f : T ⟶ U.toScheme, f ≫ p = t ∧ f.appTop x = w := by
    let g : T ⟶ A := AffineSpace.homOfVector t (fun _ : PUnit.{u+1} => w)
    have gx : g.appTop X = w := AffineSpace.homOfVector_appTop_coord _ _ _
    have gp : g ≫ π = t := AffineSpace.homOfVector_over _ _
    have hg : Set.range g ⊆ Set.range U.ι := by
      have h : g ⁻¹ᵁ U = ⊤ := by
        unfold U
        rw [Scheme.preimage_basicOpen_top, map_sub, map_one, gx]
        exact T.basicOpen_of_isUnit hw
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y,rfl⟩
      exact h.ge (show y ∈ (⊤ : T.Opens) from trivial)
    let f := IsOpenImmersion.lift U.ι g hg
    have hf : f ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · unfold p
      rw [← Category.assoc, hf, gp]
    · rw [← gx, ← hf, Scheme.Hom.comp_appTop]
      rfl
    · rintro y ⟨hy,ey⟩
      apply (cancel_mono U.ι).mp
      rw [hf]
      refine AffineSpace.hom_ext ?_ ?_
      · rw [Category.assoc]
        exact hy.trans gp.symm
      · rintro ⟨⟩
        change (y ≫ U.ι).appTop X = g.appTop X
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gx]
        exact ey
  obtain ⟨z,⟨hz,ez⟩,-⟩ := lift S (𝟙 S) 0 (by rw [zero_sub]; exact isUnit_one.neg)
  exact ⟨U.toScheme,p,x,z,inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (U.ι ≫ π)),
    hu,hz,ez,lift⟩

end HodgeAtoms
