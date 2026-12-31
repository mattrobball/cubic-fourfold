module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.graded_polynomial

public section
open MvPolynomial
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- Stabilization commutes with passage to the upper axis. It suffices to compare the
base change on the old graded ring and on each new coordinate. -/
theorem regularSpecialization_upperStabilization {R R' : Type} [CommRing R] [CommRing R']
    {n : ℕ} (J : Ideal R) (J' : Ideal R')
    (K : Ideal (MvPolynomial (Fin n) R)) (K' : Ideal (MvPolynomial (Fin n) R'))
    (hK : K = J.map C ⊔ idealOfVars (Fin n) R)
    (hJK : J ≤ K.comap C) (hJK' : J' ≤ K'.comap C)
    (hX : ∀ i : Fin n, X i ∈ K ^ 1) (hX' : ∀ i : Fin n, X i ∈ K' ^ 1)
    (f : R →+* R') (hj : J ≤ J'.comap f) (hk : K ≤ K'.comap (MvPolynomial.map f))
    {T T' : Type} [CommRing T] [CommRing T']
    (E : T ≃+* K.AssociatedGraded) (E' : T' ≃+* K'.AssociatedGraded)
    (x : Fin n → T) (x' : Fin n → T') (z : J.AssociatedGraded → T) (z' : J'.AssociatedGraded → T')
    (ex : ∀ i, E (x i) = Ideal.AssociatedGraded.mk K 1 ⟨X i, hX i⟩)
    (ez : ∀ a, E (z a) = Ideal.AssociatedGraded.map C hJK a)
    (ex' : ∀ i, E' (x' i) = Ideal.AssociatedGraded.mk K' 1 ⟨X i, hX' i⟩)
    (ez' : ∀ a, E' (z' a) = Ideal.AssociatedGraded.map C hJK' a)
    (g : T →+* T') (gx : ∀ i, g (x i) = x' i)
    (gz : ∀ a, g (z a) = z' (Ideal.AssociatedGraded.map f hj a))
    {S S' : Type} [CommRing S] [CommRing S'] (F : S →+* T) (σ : S →+* S') (b : S' →+* T')
    (hb : b.comp σ = g.comp F) :
    (E'.toRingHom.comp b).comp σ =
      (Ideal.AssociatedGraded.map (MvPolynomial.map f) hk).comp (E.toRingHom.comp F) := by
  let φ : MvPolynomial (Fin n) J.AssociatedGraded →+* K.AssociatedGraded :=
    eval₂Hom (Ideal.AssociatedGraded.map C hJK) (fun i => Ideal.AssociatedGraded.mk K 1 ⟨X i, hX i⟩)
  have hc (a) : φ (C a) = Ideal.AssociatedGraded.map C hJK a := eval₂Hom_C _ _ _
  have hx (i) : φ (X i) = Ideal.AssociatedGraded.mk K 1 ⟨X i, hX i⟩ := eval₂Hom_X' _ _ _
  have surj := (SmoothAmbientConeGeometry.mvPolynomial_associatedGraded_bijective J K hK hJK hX φ hc hx).2
  let d := Ideal.AssociatedGraded.map (MvPolynomial.map f) hk
  have const : (Ideal.AssociatedGraded.map C hJK').comp (Ideal.AssociatedGraded.map f hj) =
      d.comp (Ideal.AssociatedGraded.map C hJK) := by
    apply Ideal.AssociatedGraded.ringHom_ext
    intro m a
    simp only [d, RingHom.comp_apply, Ideal.AssociatedGraded.map_mk]
    apply congrArg (Ideal.AssociatedGraded.mk K' m)
    exact Subtype.ext (MvPolynomial.map_C f _).symm
  have eq : ((E'.toRingHom.comp g).comp E.symm.toRingHom).comp φ = d.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change E' (g (E.symm (φ (C a)))) = d (φ (C a))
      rw [hc, ← ez, E.symm_apply_apply, gz, ez', ez]
      exact DFunLike.congr_fun const a
    · intro i
      change E' (g (E.symm (φ (X i)))) = d (φ (X i))
      rw [hx, ← ex, E.symm_apply_apply, gx, ex', ex]
      unfold d
      rw [Ideal.AssociatedGraded.map_mk]
      apply congrArg (Ideal.AssociatedGraded.mk K' 1)
      exact Subtype.ext (MvPolynomial.map_X f i).symm
  apply RingHom.ext
  intro a
  change E' (b (σ a)) = d (E (F a))
  rw [show b (σ a) = g (F a) from DFunLike.congr_fun hb a]
  obtain ⟨p,hp⟩ := surj (E (F a))
  have he : E' (g (E.symm (φ p))) = d (φ p) := DFunLike.congr_fun eq p
  rwa [hp, E.symm_apply_apply] at he

end HodgeAtoms.Stack
