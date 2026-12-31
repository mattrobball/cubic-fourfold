module
public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.RingTheory.TrivSqZeroExt
import StacksFrontier.RingTheory.PowerSeries.BaseConstantCoeff

public section
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace HodgeAtoms

/-- All dual number tests at one rational point are realized on the
stalk, using a single identification of the coefficient fields. -/
theorem bigJFixed_residue_jet {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _) :
    let x := s (closedPoint K)
    let B := X.presheaf.stalk x
    let k := ResidueField B
    ∃ (θ : K ≃+* k) (τ : TrivSqZeroExt K K ≃+* TrivSqZeroExt k k),
      (∀ u, θ ((Scheme.stalkClosedPointTo s).hom u) = residue B u) ∧
      (∀ a, (τ a).fst = θ a.fst ∧ (τ a).snd = θ a.snd) ∧
      ∀ v : Spec (.of (TrivSqZeroExt K K)) ⟶ X,
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ v = s →
      ∃ d : B →+* TrivSqZeroExt k k, (∀ u, (d u).fst = residue B u) ∧
        Spec.map (CommRingCat.ofHom d) ≫ X.fromSpecStalk x =
          Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ v := by
  intro x B k
  let ε : B ⟶ CommRingCat.of K := Scheme.stalkClosedPointTo s
  have eq : Spec.map ε ≫ X.fromSpecStalk x = s := Scheme.Spec_stalkClosedPointTo_fromSpecStalk s
  obtain ⟨a,ha⟩ := Spec.map_surjective (X.fromSpecStalk x ≫ p)
  have ae : a ≫ ε = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,ha,← Category.assoc,eq,hs,Spec.map_id]
  obtain ⟨η,hη⟩ := Stacks.IsLocalRing.exists_residueFieldRingEquiv_of_surjective ε.hom
    (fun t => ⟨a.hom t,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ae) t⟩)
  let θ : K ≃+* k := η.symm
  let τ : TrivSqZeroExt K K ≃+* TrivSqZeroExt k k :=
    { toFun := fun a => TrivSqZeroExt.inl (θ a.fst) + TrivSqZeroExt.inr (θ a.snd)
      invFun := fun a => TrivSqZeroExt.inl (η a.fst) + TrivSqZeroExt.inr (η a.snd)
      left_inv := by intro t; apply TrivSqZeroExt.ext <;> simp [θ]
      right_inv := by intro t; apply TrivSqZeroExt.ext <;> simp [θ]
      map_add' := by intro a b; apply TrivSqZeroExt.ext <;> simp
      map_mul' := by intro a b; apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul] }
  refine ⟨θ,τ,?_,fun t => by simp [τ],?_⟩
  · intro u
    change η.symm (ε.hom u) = _
    rw [← hη, RingEquiv.symm_apply_apply]
  intro v hv
  let r := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hc : Spec.map (CommRingCat.ofHom r) (closedPoint K) = closedPoint (TrivSqZeroExt K K) :=
    (isLocalHom_iff_comap_closedPoint r).mp ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩
  have hx : x = v (closedPoint (TrivSqZeroExt K K)) := by
    rw [← hc]
    exact congrArg (fun f : Spec (.of K) ⟶ X => f (closedPoint K)) hv.symm
  obtain ⟨l,hl⟩ : ∃ l : X.presheaf.stalk x ⟶ CommRingCat.of (TrivSqZeroExt K K),
      Spec.map l ≫ X.fromSpecStalk x = v := by
    rw [hx]
    exact ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk v⟩
  have aug : l ≫ CommRingCat.ofHom r = ε := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp,Category.assoc,hl,eq]
    exact hv
  refine ⟨τ.toRingHom.comp l.hom,?_,?_⟩
  · intro u
    have h : (l.hom u).fst = ε.hom u :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom aug) u
    change (τ (l.hom u)).fst = _
    simp [τ,θ,h,← hη]
  · change Spec.map (l ≫ CommRingCat.ofHom τ.toRingHom) ≫ _ = _
    rw [Spec.map_comp,Category.assoc,hl]

end HodgeAtoms
