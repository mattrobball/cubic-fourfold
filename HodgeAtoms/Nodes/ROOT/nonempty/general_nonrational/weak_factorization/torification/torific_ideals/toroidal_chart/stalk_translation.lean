module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Etale

/-!
# Germs of constants, translations and étale coordinates in stalks

General facts on the stalk of a scheme at the image of a point of an open subscheme.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The germ of a constant of the base ring, pulled back to a scheme mapping to the source of the
structure morphism. -/
theorem stalkMap_constant_germ {R : CommRingCat} {B V : Scheme} (s : V ⟶ B) (b : B ⟶ Spec R)
    (x : V) (c : R) :
    s.stalkMap x (b.stalkMap (s x) ((StructureSheaf.toStalk R (b (s x))).hom c)) =
      V.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) ((s ≫ b).appTop ((Scheme.ΓSpecIso R).inv c)) := by
  change s.stalkMap x (b.stalkMap (s x)
    ((Spec R).presheaf.germ ⊤ (b (s x)) (TopologicalSpace.Opens.mem_top _) ((Scheme.ΓSpecIso R).inv c))) = _
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact Scheme.Hom.germ_stalkMap_apply s _ x _ _

/-- A point of `B` with values in a field `K` which is a section of the structure morphism gives a
stalk whose residue field is `K`: every germ is a constant up to the maximal ideal. -/
theorem exists_sub_constant_mem_maximalIdeal {K : Type} [Field K] {B : Scheme}
    (b : B ⟶ Spec (CommRingCat.of K)) (s : Spec (CommRingCat.of K) ⟶ B) (hs : s ≫ b = 𝟙 _)
    (x : Spec (CommRingCat.of K)) (y : B.presheaf.stalk (s x)) :
    ∃ c : K, y - b.stalkMap (s x) ((StructureSheaf.toStalk (CommRingCat.of K) (b (s x))).hom c) ∈
      IsLocalRing.maximalIdeal (B.presheaf.stalk (s x)) := by
  have hbij : Function.Bijective
      (StructureSheaf.toStalk (CommRingCat.of K) x).hom := by
    have : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
    let : Algebra K ((Spec (CommRingCat.of K)).presheaf.stalk x) :=
      StructureSheaf.stalkAlgebra K x
    have : IsLocalization.AtPrime ((Spec (CommRingCat.of K)).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk K x
    change Function.Bijective (algebraMap K ((Spec (CommRingCat.of K)).presheaf.stalk x))
    exact IsField.localization_map_bijective (M := x.asIdeal.primeCompl)
      (Rₘ := (Spec (CommRingCat.of K)).presheaf.stalk x)
      (fun h => h x.asIdeal.zero_mem) (Field.toIsField K)
  obtain ⟨c, hc⟩ := hbij.2 (s.stalkMap x y)
  refine ⟨c, ?_⟩
  have h : s.stalkMap x (y - b.stalkMap (s x)
      ((StructureSheaf.toStalk (CommRingCat.of K) (b (s x))).hom c)) = 0 := by
    rw [map_sub, stalkMap_constant_germ, hs, sub_eq_zero]
    exact hc.symm
  rw [IsLocalRing.mem_maximalIdeal]
  intro hu
  have := hu.map (s.stalkMap x).hom
  rw [h] at this
  exact not_isUnit_zero this

/-- If `i : V ⟶ B` is an open immersion which intertwines endomorphisms `α` of `V` and `ψ` of `B`,
and `ψ` fixes `i x`, then the action of `ψ` on the germ at `i x` which restricts to a global
function `a` of `V` restricts to the germ of the pullback of `a` by `α`. -/
theorem stalkMap_germ_of_equivariant {B V : Scheme} (i : V ⟶ B) [IsOpenImmersion i] (α : V ⟶ V)
    (ψ : B ⟶ B) (h : α ≫ i = i ≫ ψ) (x : V) (hψ : ψ (i x) = i x) (a : Γ(V, ⊤))
    (ζ : B.presheaf.stalk (i x)) (hζ : i.stalkMap x ζ = V.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) a) :
    i.stalkMap x (ψ.stalkMap (i x) (eqToHom (congrArg B.presheaf.stalk hψ.symm) ζ)) =
      V.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (α.appTop a) := by
  have hU : i x ∈ i ''ᵁ ⊤ := ⟨x, trivial, rfl⟩
  set σ := (i.appIso ⊤).inv a with hσdef
  have hσa : i.app (i ''ᵁ ⊤) σ =
      V.presheaf.map (eqToHom (i.preimage_image_eq ⊤)).op a := by
    rw [hσdef, ← CommRingCat.comp_apply, Scheme.Hom.appIso_inv_app]
  have hσ : B.presheaf.germ (i ''ᵁ ⊤) (i x) hU σ = ζ := by
    apply (ConcreteCategory.bijective_of_isIso (i.stalkMap x)).injective
    rw [hζ, Scheme.Hom.germ_stalkMap_apply, hσa]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have htr : ∀ (y : B) (hy : i x = y) (hyU : y ∈ i ''ᵁ ⊤),
      eqToHom (congrArg B.presheaf.stalk hy) (B.presheaf.germ (i ''ᵁ ⊤) (i x) hU σ) =
        B.presheaf.germ (i ''ᵁ ⊤) y hyU σ := by
    rintro y rfl hyU
    rfl
  have hfg : ∀ (f g : V ⟶ B), f = g → ∀ (hf : f x ∈ i ''ᵁ ⊤) (hg : g x ∈ i ''ᵁ ⊤),
      V.presheaf.germ (f ⁻¹ᵁ (i ''ᵁ ⊤)) x hf (f.app (i ''ᵁ ⊤) σ) =
        V.presheaf.germ (g ⁻¹ᵁ (i ''ᵁ ⊤)) x hg (g.app (i ''ᵁ ⊤) σ) := by
    rintro f _ rfl _ _
    rfl
  have hψU : ψ (i x) ∈ i ''ᵁ ⊤ := by rw [hψ]; exact hU
  have hα : α.app (i ⁻¹ᵁ (i ''ᵁ ⊤)) (V.presheaf.map (eqToHom (i.preimage_image_eq ⊤)).op a) =
      V.presheaf.map ((TopologicalSpace.Opens.map α.base).map
        (eqToHom (i.preimage_image_eq ⊤))).op (α.appTop a) := by
    exact ConcreteCategory.congr_hom (α.naturality (eqToHom (i.preimage_image_eq ⊤)).op) a
  rw [← hσ, htr (ψ (i x)) hψ.symm hψU, Scheme.Hom.germ_stalkMap_apply]
  refine (Scheme.Hom.germ_stalkMap_apply i _ x hψU _).trans ?_
  refine Eq.trans (hfg (i ≫ ψ) (α ≫ i) h.symm hψU ?_) ?_
  · change i (α x) ∈ i ''ᵁ ⊤
    exact ⟨α x, trivial, rfl⟩
  change V.presheaf.germ _ x _ (α.app (i ⁻¹ᵁ (i ''ᵁ ⊤)) (i.app (i ''ᵁ ⊤) σ)) = _
  rw [hσa, hα]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

/-- The germ at a point of étale coordinates on an affine scheme is a formally étale ring map. -/
theorem formallyEtale_germ_of_etale {A : CommRingCat} {V : Scheme} [IsAffine V] (h : V ⟶ Spec A)
    [Etale h] (x : V) :
    ((Scheme.ΓSpecIso A).inv ≫ h.appTop ≫ V.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)).hom.FormallyEtale := by
  have h1 : RingHom.Etale h.appTop.hom := HasRingHomProperty.appTop @Etale h inferInstance
  have h2 : RingHom.Etale ((Scheme.ΓSpecIso A).inv ≫ h.appTop).hom :=
    RingHom.Etale.respectsIso.2 _ (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv h1
  have h3 : ((Scheme.ΓSpecIso A).inv ≫ h.appTop).hom.FormallyEtale := by
    let := ((Scheme.ΓSpecIso A).inv ≫ h.appTop).hom.toAlgebra
    have : Algebra.Etale A Γ(V, ⊤) := h2
    change Algebra.FormallyEtale A Γ(V, ⊤)
    infer_instance
  have h4 : (V.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)).hom.FormallyEtale := by
    let := (V.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)).hom.toAlgebra
    have := (isAffineOpen_top V).isLocalization_stalk ⟨x, trivial⟩
    exact Algebra.FormallyEtale.of_isLocalization
      ((isAffineOpen_top V).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl
  rw [← Category.assoc]
  exact h3.comp h4

end HodgeAtoms
