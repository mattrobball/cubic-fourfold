module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Algebra.Module.Submodule.Map

public section

namespace HodgeAtoms.Stack

universe u

/-- The expansion module of the inverse image ideals is semilinearly equivalent
to the original one. The two dual maps are transported by conjugation. -/
theorem expansionModule_semilinearEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R →+* S) {i : S →+* R} [RingHomInvPair e i] [RingHomInvPair i e]
    (I J : Ideal S) :
    ∃ E : expansionModule R (I.comap e) (J.comap e) ≃ₛₗ[e] expansionModule S I J,
      ∀ (f : I.comap e →ₗ[R] R) (g : J.comap e →ₗ[R] R),
        ∃ (F : I →ₗ[S] S) (G : J →ₗ[S] S),
          (∀ x : I.comap e, F ⟨e x, x.property⟩ = e (f x)) ∧
          (∀ y : J.comap e, G ⟨e y, y.property⟩ = e (g y)) ∧
          E (Submodule.Quotient.mk (f, g)) = Submodule.Quotient.mk (F, G) := by
  let t : R ≃ₛₗ[e] S := (RingHomInvPair.toRingEquiv e i).toSemilinearEquiv
  let u (K : Ideal S) : K.comap e ≃ₛₗ[e] K :=
    { toFun := fun x => ⟨e x, x.property⟩
      invFun := fun y => ⟨i y, by
        change e (i y) ∈ K
        rw [RingHomInvPair.comp_apply_eq]
        exact y.property⟩
      left_inv := fun x => Subtype.ext (RingHomInvPair.comp_apply_eq (x := x.val))
      right_inv := fun y => Subtype.ext (RingHomInvPair.comp_apply_eq (x := y.val))
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_mul e a x.val) }
  let d (K : Ideal S) : (K.comap e →ₗ[R] R) ≃ₛₗ[e] (K →ₗ[S] S) :=
    LinearEquiv.arrowCongr (σ₁₂' := e) (σ₂₁' := i) (u K) t
  have hd (K : Ideal S) (f : K.comap e →ₗ[R] R) (x : K.comap e) :
      d K f (u K x) = e (f x) := by
    change t (f ((u K).symm (u K x))) = e (f x)
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hsub (K : Ideal S) : d K (K.comap e).subtype = K.subtype := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (u K).surjective y
    exact hd K _ x
  let p : ((I.comap e →ₗ[R] R) × (J.comap e →ₗ[R] R)) ≃ₛₗ[e]
      ((I →ₗ[S] S) × (J →ₗ[S] S)) :=
    { toFun := fun z => (d I z.1, d J z.2)
      invFun := fun z => ((d I).symm z.1, (d J).symm z.2)
      left_inv := fun z => Prod.ext ((d I).symm_apply_apply _) ((d J).symm_apply_apply _)
      right_inv := fun z => Prod.ext ((d I).apply_symm_apply _) ((d J).apply_symm_apply _)
      map_add' := fun x y => Prod.ext (map_add (d I) x.1 y.1) (map_add (d J) x.2 y.2)
      map_smul' := fun a x => Prod.ext ((d I).map_smulₛₗ a x.1) ((d J).map_smulₛₗ a x.2) }
  let P := Submodule.span R {((I.comap e).subtype, (J.comap e).subtype)}
  let Q := Submodule.span S {(I.subtype, J.subtype)}
  have hp : P.map p.toLinearMap = Q := by
    unfold P Q
    rw [Submodule.map_span_singleton]
    exact congrArg (fun z => Submodule.span S {z}) (Prod.ext (hsub I) (hsub J))
  exact ⟨Submodule.Quotient.equiv P Q p hp, fun f g => ⟨d I f, d J g, hd I f, hd J g, rfl⟩⟩

end HodgeAtoms.Stack
