module
public import TauCeti.RingTheory.Node.Basic
public import TauCeti.RingTheory.TrivSqZeroExt
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth

public section
open CategoryTheory AlgebraicGeometry Limits IsLocalRing TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- On the étale pullback of a smooth branch, one common coordinate
vanishes on every infinitesimal test based at the specified branch point. -/
theorem bigJFixed_test_axis {K R : Type} [Field K] [CommRing R] (a : R)
    (γ : R →+* K) (ha : γ a = 0) {Q X W : Scheme.{0}}
    (ρ : Q ⟶ Spec (.of K)) [Smooth ρ] (k : Q ⟶ X) (π : X ⟶ Spec (.of R))
    (hk : k ≫ π = ρ ≫ Spec.map (CommRingCat.ofHom γ))
    (g : W ⟶ X) [Etale g] (ψ : W ⟶ Spec (.of (NodeAlgebra R a)))
    (h : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = g ≫ π)
    (s : Spec (.of K) ⟶ Q) (w : Spec (.of K) ⟶ W) (hs : s ≫ k = w ≫ g) :
    let i := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
    ∃ l : Fin 2, ∀ (v : Spec (.of (TrivSqZeroExt K K)) ⟶ Q)
      (u : Spec (.of (TrivSqZeroExt K K)) ⟶ W), i ≫ v = s → i ≫ u = w →
      v ≫ k = u ≫ g → ∀ d : NodeAlgebra R a →+* TrivSqZeroExt K K,
      Spec.map (CommRingCat.ofHom d) = u ≫ ψ → d (coord a l) = 0 := by
  intro i
  let V := pullback k g
  let p := pullback.fst k g
  let q := pullback.snd k g
  let z := pullback.lift s w hs
  let x := z (closedPoint K)
  have : IsDomain (V.presheaf.stalk x) := isDomain_stalk_of_smooth (p ≫ ρ) x
  let j := V.fromSpecStalk x
  obtain ⟨f,hf⟩ := Spec.map_surjective (j ≫ q ≫ ψ)
  obtain ⟨b,hb⟩ := Spec.map_surjective (j ≫ p ≫ ρ)
  have eq : CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)) ≫ f = CommRingCat.ofHom γ ≫ b := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,hf,hb]
    change (j ≫ q ≫ ψ) ≫ Spec.algebraMap R (NodeAlgebra R a) = _
    simp only [Category.assoc,h,← hk]
    rw [← Category.assoc q g,← Category.assoc p k,pullback.condition]
  have zero : f.hom (coord a 0) * f.hom (coord a 1) = 0 := by
    rw [← map_mul,coord_zero_mul_coord_one]
    have e : f.hom (algebraMap R (NodeAlgebra R a) a) = b.hom (γ a) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) a
    rw [e,ha,map_zero]
  obtain ⟨l,hl⟩ : ∃ l, f.hom (coord a l) = 0 :=
    (mul_eq_zero.mp zero).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  refine ⟨l,?_⟩
  intro v u hv hu vu d hd
  let t := pullback.lift v u vu
  have red : i ≫ t = z := by
    apply pullback.hom_ext <;> simp [t,z,hv,hu]
  let r := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hc : i (closedPoint K) = closedPoint (TrivSqZeroExt K K) :=
    (isLocalHom_iff_comap_closedPoint r).mp ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩
  have hx : x = t (closedPoint (TrivSqZeroExt K K)) := by
    rw [← hc]
    exact congrArg (fun e : Spec (.of K) ⟶ V => e (closedPoint K)) red.symm
  obtain ⟨m,hm⟩ : ∃ m : V.presheaf.stalk x ⟶ CommRingCat.of (TrivSqZeroExt K K),
      Spec.map m ≫ V.fromSpecStalk x = t := by
    rw [hx]
    exact ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk t⟩
  have fe : f ≫ m = CommRingCat.ofHom d := by
    apply Spec.map_injective
    rw [Spec.map_comp,hf,hd,← Category.assoc,hm]
    exact pullback.lift_snd_assoc _ _ _ _
  have ev : m.hom (f.hom (coord a l)) = d (coord a l) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom fe) _
  rw [← ev,hl,map_zero]

end HodgeAtoms
