module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.RingTheory.Etale.Weakly
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.StalkIdentityLocalCartier
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.LeftInvariantModel
import StacksFrontier.AlgebraicGeometry.ProEtale.Site.GeometricPointStalk
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingFibreProduct

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u v

/-- A ring map compatible with a map of local rings gives a commuting square on spectra, after
replacing the rings by isomorphic ones in the universe of the schemes. -/
private lemma spec_face_aux {X Y : Scheme.{u}} (f : X ⟶ Y) {L M : CommRingCat.{u}} (σ : L ⟶ M)
    (jY : Spec L ⟶ Y) (jX : Spec M ⟶ X) (hσ : Spec.map σ ≫ jY = jX ≫ f)
    {R A : Type v} [CommRing R] [CommRing A] {H K : Type u} [CommRing H] [CommRing K]
    (ιY : L →+* R) (eY : R ≃+* H) (ιX : M →+* A) (eX : A ≃+* K) (φ : R →+* A)
    (hφ : φ.comp ιY = ιX.comp σ.hom) :
    Spec.map (CommRingCat.ofHom ((eX.toRingHom.comp φ).comp eY.symm.toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (eY.toRingHom.comp ιY)) ≫ jY) =
      (Spec.map (CommRingCat.ofHom (eX.toRingHom.comp ιX)) ≫ jX) ≫ f := by
  have key : CommRingCat.ofHom (eY.toRingHom.comp ιY) ≫
      CommRingCat.ofHom ((eX.toRingHom.comp φ).comp eY.symm.toRingHom) =
      σ ≫ CommRingCat.ofHom (eX.toRingHom.comp ιX) := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun a => ?_
    change eX (φ (eY.symm (eY (ιY a)))) = eX (ιX (σ.hom a))
    rw [eY.symm_apply_apply]
    exact congrArg eX (RingHom.congr_fun hφ a)
  rw [← Category.assoc, ← Spec.map_comp, key, Spec.map_comp, Category.assoc, Category.assoc, hσ]

/-- The case of `spec_face_aux` for the stalk map of a morphism of schemes. -/
private lemma spec_germ_face {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y)
    {R A : Type v} [CommRing R] [CommRing A] {H K : Type u} [CommRing H] [CommRing K]
    (ιY : Y.presheaf.stalk y →+* R) (eY : R ≃+* H)
    (ιX : X.presheaf.stalk x →+* A) (eX : A ≃+* K) (φ : R →+* A)
    (hφ : φ.comp ιY =
      ιX.comp (Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq f x y h).hom) :
    Spec.map (CommRingCat.ofHom ((eX.toRingHom.comp φ).comp eY.symm.toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (eY.toRingHom.comp ιY)) ≫ Y.fromSpecStalk y) =
      (Spec.map (CommRingCat.ofHom (eX.toRingHom.comp ιX)) ≫ X.fromSpecStalk x) ≫ f :=
  spec_face_aux f _ _ _
    (Stacks.AlgebraicGeometry.GenericQuotientFlat.SpecMap_stalkMapOfEq_fromSpecStalk f x y h)
    ιY eY ιX eX φ hφ

/-- The spectrum of a weakly étale algebra over a local ring of a scheme is weakly étale over
the scheme. -/
private lemma weaklyEtale_spec_germ {X : Scheme.{u}} (x : X) {H : Type u} [CommRing H]
    (ι : X.presheaf.stalk x →+* H) (hι : @Algebra.WeaklyEtale _ _ _ _ ι.toAlgebra) :
    WeaklyEtale (Spec.map (CommRingCat.ofHom ι) ≫ X.fromSpecStalk x) := by
  have h₁ : WeaklyEtale (Spec.map (CommRingCat.ofHom ι)) :=
    (Stacks.AlgebraicGeometry.weaklyEtale_specMap_iff _).mpr hι
  have h₂ := Stacks.AlgebraicGeometry.weaklyEtale_fromSpecStalk X x
  infer_instance

/-- Let `P = X₀ ×_{S₀} V₀` and let `U₀ → P` be weakly étale. Let `RS`, `RX`, `RV`, `RU` be
rings which are weakly étale over the local rings of `S₀`, `X₀`, `V₀`, `U₀` at matching points,
with ring maps `RS → RX → RU` and `RS → RV → RU` compatible with the maps of local rings. Then
the induced map `RX ⊗[RS] RV → RU` is weakly étale. -/
@[blueprint "weakly_etale_tensor_of_chart_germs"]
theorem weaklyEtale_tensor_of_chart_germs {S₀ X₀ V₀ P U₀ : Scheme.{u}}
    {f : X₀ ⟶ S₀} {g : V₀ ⟶ S₀} {pX : P ⟶ X₀} {pV : P ⟶ V₀} (hP : IsPullback pX pV f g)
    (r : U₀ ⟶ P) [WeaklyEtale r] (a : U₀ ⟶ X₀) (b : U₀ ⟶ V₀) (ha : r ≫ pX = a) (hb : r ≫ pV = b)
    (z : U₀) (x : X₀) (y : V₀) (s : S₀) (hx : a z = x) (hy : b z = y) (hfx : f x = s)
    (hgy : g y = s)
    {RS RX RV RU : Type v} [CommRing RS] [CommRing RX] [CommRing RV] [CommRing RU]
    [Algebra RS RX] [Algebra RS RV]
    {HS HX HV HU : Type u} [CommRing HS] [CommRing HX] [CommRing HV] [CommRing HU]
    (eS : RS ≃+* HS) (eX : RX ≃+* HX) (eV : RV ≃+* HV) (eU : RU ≃+* HU)
    (ιS : S₀.presheaf.stalk s →+* RS) (ιX : X₀.presheaf.stalk x →+* RX)
    (ιV : V₀.presheaf.stalk y →+* RV) (ιU : U₀.presheaf.stalk z →+* RU)
    (hS : @Algebra.WeaklyEtale _ _ _ _ (eS.toRingHom.comp ιS).toAlgebra)
    (hX : @Algebra.WeaklyEtale _ _ _ _ (eX.toRingHom.comp ιX).toAlgebra)
    (hV : @Algebra.WeaklyEtale _ _ _ _ (eV.toRingHom.comp ιV).toAlgebra)
    (hU : @Algebra.WeaklyEtale _ _ _ _ (eU.toRingHom.comp ιU).toAlgebra)
    (hSX : (algebraMap RS RX).comp ιS =
      ιX.comp (Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq f x s hfx).hom)
    (hSV : (algebraMap RS RV).comp ιS =
      ιV.comp (Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq g y s hgy).hom)
    (φ : RX ⊗[RS] RV →+* RU)
    (hXU : (φ.comp Algebra.TensorProduct.includeLeftRingHom).comp ιX =
      ιU.comp (Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq a z x hx).hom)
    (hVU : (φ.comp Algebra.TensorProduct.includeRight.toRingHom).comp ιV =
      ιU.comp (Stacks.AlgebraicGeometry.Scheme.Hom.stalkMapOfEq b z y hy).hom) :
    @Algebra.WeaklyEtale (RX ⊗[RS] RV) RU _ _ φ.toAlgebra := by
  let αs : HS →+* HX := (eX.toRingHom.comp (algebraMap RS RX)).comp eS.symm.toRingHom
  let βs : HS →+* HV := (eV.toRingHom.comp (algebraMap RS RV)).comp eS.symm.toRingHom
  let instα : Algebra HS HX := αs.toAlgebra
  let instβ : Algebra HS HV := βs.toAlgebra
  have hα : ∀ t, eX (algebraMap RS RX t) = algebraMap HS HX (eS t) := by
    intro t
    change _ = eX (algebraMap RS RX (eS.symm (eS t)))
    rw [eS.symm_apply_apply]
  have hβ : ∀ t, eV (algebraMap RS RV t) = algebraMap HS HV (eS t) := by
    intro t
    change _ = eV (algebraMap RS RV (eS.symm (eS t)))
    rw [eS.symm_apply_apply]
  let eP := Stacks.AlgebraicGeometry.Space.tensorRingCongr eS eX eV hα hβ
  let φs : HX ⊗[HS] HV →+* HU := (eU.toRingHom.comp φ).comp eP.symm.toRingHom
  have hl : φs.comp Algebra.TensorProduct.includeLeftRingHom =
      (eU.toRingHom.comp (φ.comp Algebra.TensorProduct.includeLeftRingHom)).comp
        eX.symm.toRingHom := by
    refine RingHom.ext fun w => ?_
    change eU (φ (eP.symm (w ⊗ₜ 1))) = eU (φ (eX.symm w ⊗ₜ 1))
    rw [Stacks.AlgebraicGeometry.Space.tensorRingCongr_symm_tmul, map_one]
  have hr : φs.comp Algebra.TensorProduct.includeRight.toRingHom =
      (eU.toRingHom.comp (φ.comp Algebra.TensorProduct.includeRight.toRingHom)).comp
        eV.symm.toRingHom := by
    refine RingHom.ext fun w => ?_
    change eU (φ (eP.symm (1 ⊗ₜ w))) = eU (φ (1 ⊗ₜ eV.symm w))
    rw [Stacks.AlgebraicGeometry.Space.tensorRingCongr_symm_tmul, map_one]
  have wS := weaklyEtale_spec_germ s _ hS
  have wX := weaklyEtale_spec_germ x _ hX
  have wV := weaklyEtale_spec_germ y _ hV
  have wU := weaklyEtale_spec_germ z _ hU
  have hwe : @Algebra.WeaklyEtale _ _ _ _ φs.toAlgebra :=
    Stacks.AlgebraicGeometry.Space.tensorProductMap_weaklyEtale_of_cartesian_cube HS HX HV HU hP
      (Spec.map (CommRingCat.ofHom (eX.toRingHom.comp ιX)) ≫ X₀.fromSpecStalk x)
      (Spec.map (CommRingCat.ofHom (eS.toRingHom.comp ιS)) ≫ S₀.fromSpecStalk s)
      (Spec.map (CommRingCat.ofHom (eV.toRingHom.comp ιV)) ≫ V₀.fromSpecStalk y)
      ((Spec.map (CommRingCat.ofHom (eU.toRingHom.comp ιU)) ≫ U₀.fromSpecStalk z) ≫ r)
      (spec_germ_face f x s hfx ιS eS ιX eX _ hSX)
      (spec_germ_face g y s hgy ιS eS ιV eV _ hSV) φs
      (by
        rw [hl, Category.assoc _ r pX, ha]
        exact spec_germ_face a z x hx ιX eX ιU eU _ hXU)
      (by
        rw [hr, Category.assoc _ r pV, hb]
        exact spec_germ_face b z y hy ιV eV ιU eU _ hVU)
  exact Stacks.AlgebraicGeometry.Space.weaklyEtale_of_comp_ringEquiv φ eP.symm eU hwe

end HodgeAtoms
