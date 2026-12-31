module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution

public noncomputable section

open CategoryTheory Opposite
namespace HodgeAtoms.Stack.PresheafPolynomial
universe u v w
variable {C : Type v} [Category.{w} C] (A : Cᵒᵖ ⥤ CommRingCat.{u}) (E : Cᵒᵖ ⥤ Type u)

/-- Restriction on polynomial variables and coefficients. -/
theorem polynomial_map_generators {U V : Cᵒᵖ} (f : U ⟶ V) :
    (∀ a, (polynomial A E).map f (MvPolynomial.C a) = MvPolynomial.C (A.map f a)) ∧
    (∀ x, (polynomial A E).map f (MvPolynomial.X x) = MvPolynomial.X (E.map f x)) := by
  constructor
  · intro a
    change MvPolynomial.map (A.map f).hom (MvPolynomial.rename (E.map f)
      (MvPolynomial.C a)) = _
    rw [MvPolynomial.rename_C, MvPolynomial.map_C]
  · intro x
    change MvPolynomial.map (A.map f).hom (MvPolynomial.rename (E.map f)
      (MvPolynomial.X x)) = _
    rw [MvPolynomial.rename_X, MvPolynomial.map_X]

/-- The universal property allowing the map from the coefficient ring to vary. -/
theorem polynomial_homEquiv_exists (T : Cᵒᵖ ⥤ CommRingCat.{u}) :
    ∃ e : (polynomial A E ⟶ T) ≃ ((A ⟶ T) × (E ⟶ T ⋙ forget CommRingCat.{u})),
      ∀ (f : polynomial A E ⟶ T) (V : Cᵒᵖ),
        (∀ a, (e f).1.app V a = f.app V (MvPolynomial.C a)) ∧
        (∀ x, (e f).2.app V x = f.app V (MvPolynomial.X x)) := by
  let k (f : polynomial A E ⟶ T) := (freeObj A E).hom ≫ f
  let q (f : polynomial A E ⟶ T) : freeObj A E ⟶ Under.mk (k f) :=
    Under.homMk f (by rfl)
  let F : (polynomial A E ⟶ T) → ((A ⟶ T) × (E ⟶ T ⋙ forget CommRingCat.{u})) :=
    fun f => (k f, homEquiv A E (Under.mk (k f)) (q f))
  have hF : Function.Bijective F := by
    constructor
    · intro f g h
      refine NatTrans.ext (funext fun V => CommRingCat.hom_ext ?_)
      apply MvPolynomial.ringHom_ext (σ := E.obj V) (R := A.obj V)
      · intro a
        exact congrArg (fun p => p.1.app V a) h
      · intro x
        exact congrArg (fun p => p.2.app V x) h
    · rintro ⟨b, t⟩
      let l := (homEquiv A E (Under.mk b)).symm t
      refine ⟨l.right, Prod.ext (Under.w l) ?_⟩
      exact (homEquiv A E (Under.mk b)).apply_symm_apply t
  exact ⟨Equiv.ofBijective F hF, fun _ _ => ⟨fun _ => by rfl, fun _ => by rfl⟩⟩

end HodgeAtoms.Stack.PresheafPolynomial
