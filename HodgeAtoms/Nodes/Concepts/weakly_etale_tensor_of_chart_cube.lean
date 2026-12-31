module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Weakly
import HodgeAtoms.Nodes.Concepts.weakly_etale_tensor_of_chart_germs
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.StalkIdentityLocalCartier
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatAtPullbackMap

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u v

/-- Let `U₀ → X₀ ×_{S₀} V₀` be étale. Let `RS`, `RX`, `RV`, `RU` be rings which are weakly étale
over the local rings of the four schemes at the images of a point of `U₀`, in a commutative square
`RS → RX → RU`, `RS → RV → RU` whose three sides other than `RS → RX` are compatible with the maps
of local rings. If `RX → RU` is injective, then `RX ⊗[RS] RV → RU` is weakly étale. -/
@[blueprint "weakly_etale_tensor_of_chart_cube"]
theorem weaklyEtale_tensor_of_chart_cube {S₀ X₀ V₀ U₀ : Scheme.{u}} {d : X₀ ⟶ S₀} {p : V₀ ⟶ S₀}
    {k : U₀ ⟶ X₀} {m : U₀ ⟶ V₀} (comm : k ≫ d = m ≫ p) (hr : Etale (pullback.lift k m comm))
    (z : U₀) {RS RX RV RU : Type v} [CommRing RS] [CommRing RX] [CommRing RV] [CommRing RU]
    [Algebra RS RX] [Algebra RS RV] (βX : RX →+* RU) (βV : RV →+* RU)
    (hβ : βX.comp (algebraMap RS RX) = βV.comp (algebraMap RS RV))
    (hinj : Function.Injective βX)
    {HS HX HV HU : Type u} [CommRing HS] [CommRing HX] [CommRing HV] [CommRing HU]
    (eS : RS ≃+* HS) (eX : RX ≃+* HX) (eV : RV ≃+* HV) (eU : RU ≃+* HU)
    (ιS : S₀.presheaf.stalk (p (m z)) →+* RS) (ιX : X₀.presheaf.stalk (k z) →+* RX)
    (ιV : V₀.presheaf.stalk (m z) →+* RV) (ιU : U₀.presheaf.stalk z →+* RU)
    (hS : @Algebra.WeaklyEtale _ _ _ _ (eS.toRingHom.comp ιS).toAlgebra)
    (hX : @Algebra.WeaklyEtale _ _ _ _ (eX.toRingHom.comp ιX).toAlgebra)
    (hV : @Algebra.WeaklyEtale _ _ _ _ (eV.toRingHom.comp ιV).toAlgebra)
    (hU : @Algebra.WeaklyEtale _ _ _ _ (eU.toRingHom.comp ιU).toAlgebra)
    (hSV : (algebraMap RS RV).comp ιS = ιV.comp (p.stalkMap (m z)).hom)
    (hXU : βX.comp ιX = ιU.comp (k.stalkMap z).hom)
    (hVU : βV.comp ιV = ιU.comp (m.stalkMap z).hom)
    (φ : RX ⊗[RS] RV →+* RU) (hφX : φ.comp Algebra.TensorProduct.includeLeftRingHom = βX)
    (hφV : φ.comp Algebra.TensorProduct.includeRight.toRingHom = βV) :
    @Algebra.WeaklyEtale (RX ⊗[RS] RV) RU _ _ φ.toAlgebra := by
  have hs : d (k z) = p (m z) := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun h : U₀ ⟶ S₀ => h z) comm
  have hstalk : Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq d (k z) (p (m z)) hs ≫
      k.stalkMap z = p.stalkMap (m z) ≫ m.stalkMap z := by
    have h₁ := Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq_comp k d z (k z) (p (m z)) rfl hs
      ((Scheme.Hom.comp_apply k d z).trans hs)
    have h₂ := Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq_comp m p z (m z) (p (m z)) rfl rfl
      (Scheme.Hom.comp_apply m p z)
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq_rfl] at h₁ h₂
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq_rfl] at h₂
    exact h₁.symm.trans ((Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq_congr comm z _ _ _).trans
      h₂)
  have hSX : (algebraMap RS RX).comp ιS =
      ιX.comp (Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq d (k z) (p (m z)) hs).hom := by
    refine RingHom.ext fun a => hinj ?_
    have e₁ := RingHom.congr_fun hβ (ιS a)
    have e₂ := RingHom.congr_fun hSV a
    have e₃ := RingHom.congr_fun hVU ((p.stalkMap (m z)).hom a)
    have e₄ := RingHom.congr_fun hXU
      ((Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq d (k z) (p (m z)) hs).hom a)
    have e₅ := congrArg (fun h => ιU (h.hom a)) hstalk
    exact e₁.trans ((congrArg βV e₂).trans (e₃.trans (e₅.symm.trans e₄.symm)))
  have : Etale (pullback.lift k m comm) := hr
  refine weaklyEtale_tensor_of_chart_germs (IsPullback.of_hasPullback d p)
    (pullback.lift k m comm) k m (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    z (k z) (m z) (p (m z)) rfl rfl hs rfl eS eX eV eU ιS ιX ιV ιU hS hX hV hU hSX ?_ φ ?_ ?_
  · rw [Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq_rfl]; exact hSV
  · rw [Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq_rfl, hφX]; exact hXU
  · rw [Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq_rfl, hφV]; exact hVU

end HodgeAtoms
