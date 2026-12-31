module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_symbols
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)
local notation "value" j:arg T:arg u:arg x:arg =>
  normalConeSectionValue j T u (Scheme.Modules.Hom.app (Scheme.Hom.conormalObjIsoPullbackKer j).inv ⊤
    (Scheme.Hom.pullbackSections j (Scheme.Hom.ker j).sheaf ⊤
      ((Scheme.Hom.ker j).sectionMk (Subtype.val x)
        ((Scheme.IdealSheafData.sections_eq_ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩).ge
          ((pow_one (IT j)).le (Subtype.property x))))))

/-- A point of a normal cone lifts to the normal cone after composition
with a polynomial zero section, with arbitrary vertical coordinates. -/
theorem coneSpecialization_zeroPoints {Z Q P : Scheme.{0}} [IsAffine Q] [IsAffine P]
    (i : Z ⟶ Q) (a : Z ⟶ P) [IsClosedImmersion i] [IsClosedImmersion a]
    (s : Q ⟶ P) (π : P ⟶ Q) (ha : i ≫ s = a)
    {σ : Type} [Fintype σ] (k : Γ(P, ⊤) ≃+* MvPolynomial σ Γ(Q, ⊤))
    (hs : ∀ x, MvPolynomial.eval (fun _ => 0) (k x) = s.appTop x)
    (hπ : ∀ x, k (π.appTop x) = MvPolynomial.C x)
    (T : Over Z) (c : T ⟶ Over.mk i.normalConeToBase) (v : σ → Γ(T.left, ⊤)) :
    ∃ d : T ⟶ Over.mk a.normalConeToBase,
      (∀ (x : ↥((IT i) ^ 1)) (y : ↥((IT a) ^ 1)), y.val = π.appTop x.val →
        value a T d y = value i T c x) ∧
      ∀ (l : σ) (y : ↥((IT a) ^ 1)), k y.val = MvPolynomial.X l → value a T d y = v l := by
  obtain ⟨p,hp,hx⟩ := (regularSpecialization_gradedPoints i T (fun x => value i T c x)).mp
    ⟨c, fun _ => rfl⟩
  have hj : ∀ x, x ∈ IT a → s.appTop.hom x ∈ IT i := by
    rw [← Scheme.Hom.ker_appTop_eq_ideal_ker, ← Scheme.Hom.ker_appTop_eq_ideal_ker, ← ha]
    intro x h
    exact h
  obtain ⟨q,hq,hh,hv⟩ := coneSpecialization_zeroSymbols (IT i) (IT a) k s.appTop.hom
    π.appTop.hom hs hπ hj p v
  obtain ⟨d,hd⟩ := (regularSpecialization_gradedPoints a T
    (fun x => q (Ideal.AssociatedGraded.mk _ 1 x))).mpr
      ⟨q, fun x => by rw [hq, hp, ← ha, ← Category.assoc]; rfl, fun _ => rfl⟩
  exact ⟨d, fun x y hy => (hd y).trans ((hh x y hy).trans (hx x)),
    fun l y hy => (hd y).trans (hv l y hy)⟩
end HodgeAtoms.Stack
