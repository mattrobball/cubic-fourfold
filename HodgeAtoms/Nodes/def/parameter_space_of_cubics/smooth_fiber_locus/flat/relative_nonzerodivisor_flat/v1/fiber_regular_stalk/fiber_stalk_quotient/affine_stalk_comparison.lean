module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison.restricted_fiber_chart
public import Mathlib.AlgebraicGeometry.Fiber

/-!
# Compatible affine coordinates for a morphism and its fibre

The fibre chart is a chart of the actual restricted scheme-theoretic fibre.
The same isomorphism of the middle stalk is used in both commuting squares.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Affine neighbourhoods, the actual fibre chart, and the three compatible
stalk-to-localization isomorphisms, without finiteness or flatness assumptions. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison"]
theorem affineStalkComparison {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    ∃ (V : S.Opens) (hV : IsAffineOpen V) (hs : f x ∈ V)
      (U : X.Opens) (hU : IsAffineOpen U) (hx : x ∈ U)
      (hUV : U ≤ f ⁻¹ᵁ V),
    let sV : V.toScheme := ⟨f x, hs⟩
    let xU : U.toScheme := ⟨x, hx⟩
    let R := Γ(S, V)
    let T := Γ(X, U)
    let h : R ⟶ T := f.appLE V U hUV
    letI : Algebra R T := h.hom.toAlgebra
    let eV : V.toScheme ≅ Spec R := hV.isoSpec
    let eU : U.toScheme ≅ Spec T := hU.isoSpec
    let p : PrimeSpectrum R := eV.hom sV
    let q : PrimeSpectrum T := eU.hom xU
    let a : Spec R ⟶ S := eV.inv ≫ V.ι
    let b : Spec T ⟶ X := eU.inv ≫ U.ι
    ∃ (ha : a p = f x) (hb : b q = x)
      (hpq : Ideal.comap h.hom q.asIdeal = p.asIdeal),
    let D := CommRingCat.of (p.asIdeal.ResidueField ⊗[R] T)
    let i : T ⟶ D := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
    let j := f.fiberι (f x)
    let W := j ⁻¹ᵁ U
    ∃ θ : W.toScheme ≅ Spec D,
      (j ∣_ U) ≫ eU.hom = θ.hom ≫ Spec.map i ∧
      ∃ hy : f.asFiber x ∈ W,
      let yW : W.toScheme := ⟨f.asFiber x, hy⟩
      let r : PrimeSpectrum D := θ.hom yW
      let c : Spec D ⟶ f.fiber (f x) := θ.inv ≫ W.ι
      ∃ (hc : c r = f.asFiber x)
        (hqr : Ideal.comap i.hom r.asIdeal = q.asIdeal),
      let α : S.presheaf.stalk (f x) ≅ CommRingCat.of (Localization.AtPrime p.asIdeal) :=
        S.presheaf.stalkCongr (.of_eq ha.symm) ≪≫ asIso (a.stalkMap p) ≪≫
          Spec.stalkIso R p
      let β : X.presheaf.stalk x ≅ CommRingCat.of (Localization.AtPrime q.asIdeal) :=
        X.presheaf.stalkCongr (.of_eq hb.symm) ≪≫ asIso (b.stalkMap q) ≪≫
          Spec.stalkIso T q
      let γ : (f.fiber (f x)).presheaf.stalk (f.asFiber x) ≅
          CommRingCat.of (Localization.AtPrime r.asIdeal) :=
        (f.fiber (f x)).presheaf.stalkCongr (.of_eq hc.symm) ≪≫
          asIso (c.stalkMap r) ≪≫ Spec.stalkIso D r
      let ψ : X.presheaf.stalk x ⟶ (f.fiber (f x)).presheaf.stalk (f.asFiber x) :=
        (X.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber x).symm)).hom ≫
          j.stalkMap (f.asFiber x)
      f.stalkMap x ≫ β.hom =
          α.hom ≫ CommRingCat.ofHom (Localization.localRingHom
            p.asIdeal q.asIdeal h.hom hpq.symm) ∧
        ψ ≫ γ.hom =
          β.hom ≫ CommRingCat.ofHom (Localization.localRingHom
            q.asIdeal r.asIdeal i.hom hqr.symm) := by
  have coordinateNaturality {Y Z : Scheme.{u}} (k : Y ⟶ Z)
      {R T : CommRingCat.{u}} (h : R ⟶ T)
      (a : Spec R ⟶ Z) (b : Spec T ⟶ Y)
      (sq : b ≫ k = Spec.map h ≫ a)
      (q : PrimeSpectrum T) (p : PrimeSpectrum R)
      (hp : Ideal.comap h.hom q.asIdeal = p.asIdeal)
      (y : Y) (z : Z) (hy : b q = y) (hz : k y = z) (ha : a p = z) :
      (Z.presheaf.stalkCongr (.of_eq hz.symm)).hom ≫ k.stalkMap y ≫
          (Y.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ b.stalkMap q ≫
          (Spec.stalkIso T q).hom =
        (Z.presheaf.stalkCongr (.of_eq ha.symm)).hom ≫ a.stalkMap p ≫
          (Spec.stalkIso R p).hom ≫ CommRingCat.ofHom
            (Localization.localRingHom p.asIdeal q.asIdeal h.hom hp.symm) := by
    subst z
    subst y
    have hp' : p = q.comap h.hom := PrimeSpectrum.ext hp.symm
    subst p
    have he := Scheme.Hom.stalkMap_congr_hom (b ≫ k) (Spec.map h ≫ a) sq q
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at he
    simp only [TopCat.Presheaf.stalkCongr_hom,
      TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at he ⊢
    rw [← Category.assoc (k.stalkMap _) (b.stalkMap _), he]
    rw [← Scheme.localRingHom_comp_stalkIso]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  obtain ⟨V, hV, hs, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) (by trivial)
  obtain ⟨U, hU, hx, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ V) hs
  refine ⟨V, hV, hs, U, hU, hx, hUV, ?_⟩
  intro sV xU R T h
  let : Algebra R T := h.hom.toAlgebra
  intro eV eU p q a b
  have ha : a p = f x := by
    change V.ι (eV.inv (eV.hom sV)) = f x
    rw [Scheme.hom_inv_apply]
    rfl
  have hb : b q = x := by
    change U.ι (eU.inv (eU.hom xU)) = x
    rw [Scheme.hom_inv_apply]
    rfl
  have hpq : Ideal.comap h.hom q.asIdeal = p.asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV hx)
  refine ⟨ha, hb, hpq, ?_⟩
  intro D i j W
  have chart : ∃ θ : W.toScheme ≅ Spec D,
      (j ∣_ U) ≫ eU.hom = θ.hom ≫ Spec.map i ∧
      ∃ hy : f.asFiber x ∈ W,
        Ideal.comap i.hom (θ.hom ⟨f.asFiber x, hy⟩).asIdeal = q.asIdeal := by
    exact ⟨_, (restrictedFiberChart f x V hV hs U hU hx hUV).2⟩
  obtain ⟨θ, hproj, hy, hqr⟩ := chart
  refine ⟨θ, hproj, hy, ?_⟩
  intro yW r c
  have hc : c r = f.asFiber x := by
    change W.ι (θ.inv (θ.hom yW)) = f.asFiber x
    rw [Scheme.hom_inv_apply]
    rfl
  refine ⟨hc, hqr, ?_⟩
  intro α β γ ψ
  have hchart : b ≫ f = Spec.map h ≫ a := by
    have he : (f.resLE V U hUV) ≫ eV.hom = eU.hom ≫ Spec.map h :=
      (Scheme.Opens.toSpecΓ_SpecMap_appLE f V U hUV).symm
    have he' : eU.inv ≫ f.resLE V U hUV = Spec.map h ≫ eV.inv := by
      apply (cancel_mono eV.hom).1
      rw [Category.assoc, he]
      simp [Category.assoc]
    change (eU.inv ≫ U.ι) ≫ f = Spec.map h ≫ (eV.inv ≫ V.ι)
    rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι f hUV,
      ← Category.assoc, he', Category.assoc]
  have hfiber : c ≫ j = Spec.map i ≫ b := by
    have he : θ.inv ≫ (j ∣_ U) = Spec.map i ≫ eU.inv := by
      apply (cancel_mono eU.hom).1
      rw [Category.assoc, hproj]
      simp [Category.assoc]
    change (θ.inv ≫ W.ι) ≫ j = Spec.map i ≫ (eU.inv ≫ U.ι)
    rw [Category.assoc, ← morphismRestrict_ι j U,
      ← Category.assoc, he, Category.assoc]
  constructor
  · simpa only [α, β, Iso.trans_hom, asIso_hom, Category.assoc,
      TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp] using
      coordinateNaturality f h a b hchart q p hpq x (f x) hb rfl ha
  · have hsecond := coordinateNaturality j i b c hfiber r q hqr
      (f.asFiber x) x hc (f.fiberι_asFiber x) hb
    simpa only [ψ, β, γ, Iso.trans_hom, asIso_hom, Category.assoc] using hsecond

end HodgeAtoms
