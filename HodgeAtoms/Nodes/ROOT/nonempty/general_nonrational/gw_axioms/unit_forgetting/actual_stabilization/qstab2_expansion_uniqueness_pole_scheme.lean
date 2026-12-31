module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Polynomial.AlgebraMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_chart

/-!
# Functions away from a Cartier divisor on which a function has a simple pole
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial

namespace HodgeAtoms

universe u

/-- Let `X` be covered by `U` and an affine open `W` with `U ⊓ W` the basic open of a
nonzerodivisor `g`, and let `h` on `U` have an exact simple pole along `g = 0`. If
restriction to `g = 0` identifies `Γ(W) / g` with `Γ(X) / I`, then `Γ(U)` is `Γ(X)[h]`,
presented by the linear relations `f * h = φ f` with `f` in `I`. -/
theorem schemePoleChart_presentation (X : Scheme.{u}) (U W : X.Opens) (hcov : U ⊔ W = ⊤)
    (hW : IsAffineOpen W) (g : Γ(X, W)) (hUW : U ⊓ W = X.basicOpen g)
    (hg : g ∈ nonZeroDivisors Γ(X, W))
    (h : Γ(X, U)) (e : Γ(X, W)) (he : IsUnit e)
    (hh : X.presheaf.map (homOfLE (hUW ▸ inf_le_left : X.basicOpen g ≤ U)).op h *
        X.presheaf.map (homOfLE (X.basicOpen_le g)).op g =
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op e)
    (hinj : Function.Injective (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op))
    (I : Ideal Γ(X, ⊤))
    (hsurj : ∀ m : Γ(X, W), ∃ x : Γ(X, ⊤),
      g ∣ m - X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op x)
    (hker : ∀ x : Γ(X, ⊤), g ∣ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op x ↔ x ∈ I) :
    ∃ φ : I → Γ(X, ⊤),
      (∀ f : I, X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f * h =
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (φ f)) ∧
      Function.Surjective
        (eval₂RingHom (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom h) ∧
      RingHom.ker (eval₂RingHom (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom h) =
        Ideal.span (Set.range fun f : I => C (f : Γ(X, ⊤)) * Polynomial.X - C (φ f)) := by
  have hDU : X.basicOpen g ≤ U := hUW ▸ inf_le_left
  have hDW : X.basicOpen g ≤ W := X.basicOpen_le g
  let : Algebra Γ(X, ⊤) Γ(X, U) := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra
  let : Algebra Γ(X, ⊤) Γ(X, W) := (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.toAlgebra
  let : Algebra Γ(X, ⊤) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op).hom.toAlgebra
  have htriv : ∀ (V : X.Opens) (hV : X.basicOpen g ≤ V) (x : Γ(X, ⊤)),
      X.presheaf.map (homOfLE hV).op (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x) =
        X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op x := by
    intro V hV x
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  let β : Γ(X, U) →ₐ[Γ(X, ⊤)] Γ(X, X.basicOpen g) :=
    { (X.presheaf.map (homOfLE hDU).op).hom with commutes' := htriv U hDU }
  let γ : Γ(X, W) →ₐ[Γ(X, ⊤)] Γ(X, X.basicOpen g) :=
    { (X.presheaf.map (homOfLE hDW).op).hom with commutes' := htriv W hDW }
  let : Algebra Γ(X, W) Γ(X, X.basicOpen g) := (X.presheaf.map (homOfLE hDW).op).hom.toAlgebra
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hW.isLocalization_of_eq_basicOpen g
    (homOfLE hDW) rfl
  have hγ : Function.Injective γ := IsLocalization.injective (M := Submonoid.powers g)
    Γ(X, X.basicOpen g) (Submonoid.powers_le.mpr hg)
  have hglue : ∀ (b : Γ(X, U)) (m : Γ(X, W)), β b = γ m →
      ∃ x : Γ(X, ⊤), algebraMap Γ(X, ⊤) Γ(X, U) x = b ∧ algebraMap Γ(X, ⊤) Γ(X, W) x = m := by
    intro b m hbm
    let V : Bool → X.Opens := fun i => cond i U W
    let sf : (i : Bool) → Γ(X, V i) := fun i => Bool.rec (motive := fun i => Γ(X, V i)) m b i
    have hbm' : X.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op b =
        X.presheaf.map (homOfLE (inf_le_right : U ⊓ W ≤ W)).op m := by
      have h1 := congrArg (X.presheaf.map (homOfLE hUW.le).op) hbm
      change (X.presheaf.map (homOfLE hDU).op ≫ X.presheaf.map (homOfLE hUW.le).op) b =
        (X.presheaf.map (homOfLE hDW).op ≫ X.presheaf.map (homOfLE hUW.le).op) m at h1
      rwa [← Functor.map_comp, ← Functor.map_comp] at h1
    have hsym : X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op m =
        X.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op b := by
      have h1 := congrArg (X.presheaf.map (homOfLE (le_of_eq (inf_comm W U))).op) hbm'
      change (X.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op ≫
          X.presheaf.map (homOfLE (le_of_eq (inf_comm W U))).op) b =
        (X.presheaf.map (homOfLE (inf_le_right : U ⊓ W ≤ W)).op ≫
          X.presheaf.map (homOfLE (le_of_eq (inf_comm W U))).op) m at h1
      rw [← Functor.map_comp, ← Functor.map_comp] at h1
      exact h1.symm
    have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V sf := by
      intro i j
      cases i <;> cases j
      · rfl
      · exact hsym
      · exact hbm'
      · rfl
    have htop : (⊤ : X.Opens) ≤ iSup V := by
      rw [← hcov]
      exact sup_le (le_iSup V true) (le_iSup V false)
    obtain ⟨x, hx, -⟩ := X.sheaf.existsUnique_gluing' V ⊤ (fun i => homOfLE le_top) htop sf
      hcompat
    exact ⟨x, hx true, hx false⟩
  have hgD : IsUnit (γ g) := IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen g)) g
  have hpole : ∀ b : Γ(X, U), ∃ (k : ℕ) (m : Γ(X, W)), β b * γ g ^ k = γ m := by
    intro b
    obtain ⟨k, m, hm⟩ := IsLocalization.Away.surj (S := Γ(X, X.basicOpen g)) g (β b)
    exact ⟨k, m, hm⟩
  obtain ⟨φ, hφ, hs, hk⟩ := poleChart_presentation β γ hγ hglue hinj g hgD hpole h e he hh I
    hsurj hker
  exact ⟨φ, hφ, hs, hk⟩

end HodgeAtoms
