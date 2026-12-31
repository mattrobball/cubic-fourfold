module

public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.RingTheory.TrivSqZeroExt
import Mathlib.LinearAlgebra.Dual.Basis

public section
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace HodgeAtoms

/-- A split square-zero test moved by a scheme endomorphism at a fixed
rational point has a moved restriction to the ordinary dual numbers. -/
theorem bigJFixed_scalar_jet {K N : Type} [Field K] [AddCommGroup N] [Module K N]
    [Module (MulOpposite K) N] [IsCentralScalar K N] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ X)
    (e : X ⟶ X) (hs : s ≫ e = s)
    (v : Spec (.of (TrivSqZeroExt K N)) ⟶ X)
    (hp : v ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K N)))
    (hz : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K N).toRingHom) ≫ v = s)
    (hm : v ≫ e ≠ v) :
    ∃ u : Spec (.of (TrivSqZeroExt K K)) ⟶ X,
      u ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ∧
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ u = s ∧
      u ≫ e ≠ u := by
  let R := TrivSqZeroExt K N
  let r := (TrivSqZeroExt.fstHom K K N).toRingHom
  let z := Spec.map (CommRingCat.ofHom r)
  let x := s (closedPoint K)
  have hc : z (closedPoint K) = closedPoint R :=
    (isLocalHom_iff_comap_closedPoint r).mp ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩
  have factor (w : Spec (.of R) ⟶ X) (hw : z ≫ w = s) :
      ∃ a : X.presheaf.stalk x ⟶ CommRingCat.of R, Spec.map a ≫ X.fromSpecStalk x = w := by
    have hx : x = w (closedPoint R) := by
      rw [← hc]
      exact congrArg (fun f : Spec (.of K) ⟶ X => f (closedPoint K)) hw.symm
    unfold x at hx ⊢
    rw [hx]
    exact ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk w⟩
  obtain ⟨a,ha⟩ := factor v hz
  obtain ⟨b,hb⟩ := factor (v ≫ e) (by rw [← Category.assoc,show z ≫ v = s from hz,hs])
  by_contra bad
  apply hm
  have eq (l : N →ₗ[K] K) :
      b ≫ CommRingCat.ofHom (TrivSqZeroExt.map l).toRingHom =
        a ≫ CommRingCat.ofHom (TrivSqZeroExt.map l).toRingHom := by
    let t := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map l).toRingHom)
    have h₁ : (t ≫ v) ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) := by
      unfold t
      rw [Category.assoc,hp,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (TrivSqZeroExt.map_inl l)))
    have h₂ : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
        t ≫ v = s := by
      unfold t
      rw [← Category.assoc,← Spec.map_comp,← hz]
      exact congrArg (fun f => Spec.map f ≫ v)
        (CommRingCat.hom_ext (RingHom.ext (TrivSqZeroExt.fst_map l)))
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,hb,ha]
    exact (Category.assoc t v e).symm.trans
      (Classical.byContradiction fun ne => bad ⟨_,h₁,h₂,ne⟩)
  have ba : b = a := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro u
    have he (l : N →ₗ[K] K) : TrivSqZeroExt.map l (b.hom u) = TrivSqZeroExt.map l (a.hom u) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (eq l)) u
    apply TrivSqZeroExt.ext
    · simpa using congrArg TrivSqZeroExt.fst (he 0)
    · apply (Module.Free.chooseBasis K N).eval_injective
      apply LinearMap.ext
      intro l
      simpa using congrArg TrivSqZeroExt.snd (he l)
  rw [ba] at hb
  exact hb.symm.trans ha

end HodgeAtoms
