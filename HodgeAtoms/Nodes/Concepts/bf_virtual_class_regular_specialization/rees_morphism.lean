module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_reverse
import StacksFrontier.AlgebraicGeometry.Spaces.ThickeningAffineOverAffineBase.QuotientPushout

public section
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- The two stages of an ambient comparison give a smooth morphism on
double deformations, acting on each coefficient by the ambient map. -/
theorem regularSpecialization_reesMorphism {T X W Y A Z : Scheme.{0}}
    [IsAffine X] [IsAffine Y] [IsAffine A] (i : T ⟶ X) [IsClosedImmersion i]
    (b : Y ⟶ X) [Etale b] (n : W ⟶ Y) (q : W ⟶ T) (hn : IsPullback n q b i)
    {σ : Type} [Finite σ] (f : A ⟶ 𝔸(σ; Y)) [Etale f] (k : Z ⟶ A) (r : Z ⟶ W)
    (sq : IsPullback k r f (AffineSpace.homOfVector n (fun _ : σ => 0)))
    (p : A ⟶ X) (hp : p = f ≫ (𝔸(σ; Y) ↘ Y) ≫ b)
    (I : Ideal Γ(X, ⊤)) (K : Ideal Γ(A, ⊤)) (hK : I.map p.appTop.hom = K) :
    let J := RingHom.ker i.appTop.hom
    let L := RingHom.ker k.appTop.hom
    ∃ φ : doubleExtRees I J →+* doubleExtRees K L,
      Smooth (Spec.map (CommRingCat.ofHom φ)) ∧ φ (u I J) = u K L ∧ φ (v I J) = v K L ∧
      ∀ (x : doubleExtRees I J) (d : ℤ × ℤ), (φ x).val.coeff d = p.appTop (x.val.coeff d) := by
  subst K
  intro J L
  have : IsAffine T := isAffine_of_isAffineHom i
  have : IsClosedImmersion n := MorphismProperty.of_isPullback hn.flip inferInstance
  have hb : Smooth (Spec.map b.appTop) := by
    rw [show Spec.map b.appTop = Y.isoSpec.inv ≫ b ≫ X.isoSpec.hom by
      rw [← Scheme.isoSpec_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]]
    infer_instance
  obtain ⟨g, hg, eg⟩ := regularSpecialization_reesTransport b.appTop.hom hb I J
    (I.map b.appTop.hom) (RingHom.ker n.appTop.hom) rfl
    (Stacks.AlgebraicGeometry.ker_appTop_of_isPullback_isClosedImmersion hn).symm
  have e : p.appTop.hom = (f ≫ 𝔸(σ; Y) ↘ Y).appTop.hom.comp b.appTop.hom := by
    rw [hp, ← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  rw [e, ← Ideal.map_map]
  obtain ⟨h, hh, _, _, eh⟩ := regularSpecialization_reesReverse n f k r sq (I.map b.appTop.hom)
  let φ := h.comp g
  have coef (x : doubleExtRees I J) (d : ℤ × ℤ) :
      (φ x).val.coeff d = p.appTop (x.val.coeff d) := by
    rw [show φ x = h (g x) from rfl, eh, eg]
    exact DFunLike.congr_fun e.symm _
  refine ⟨φ, ?_, ?_, ?_, coef⟩
  · unfold φ
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance
  · apply Subtype.ext
    ext d
    refine (coef (u I J) d).trans ?_
    by_cases hd : (-1, 0) = d <;> simp [AddMonoidAlgebra.coeff_single, hd]
  · apply Subtype.ext
    ext d
    refine (coef (v I J) d).trans ?_
    by_cases hd : (0, -1) = d <;> simp [AddMonoidAlgebra.coeff_single, hd]

end HodgeAtoms.Stack
