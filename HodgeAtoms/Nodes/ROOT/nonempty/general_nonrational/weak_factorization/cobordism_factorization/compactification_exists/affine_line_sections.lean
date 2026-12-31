module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-!
# Functions on the affine line over an affine open

For an affine open `V` of `Y`, the functions on the part of `Y × 𝔸¹` over `V` are the polynomials
in the coordinate over the functions on `V`; an ideal of the form `J + (t)` corresponds to
`J[t] + (t)`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Functions on the affine space over an affine scheme are polynomials in the coordinates. -/
theorem bijective_eval₂Hom_coord (n : Type u) (S : Scheme.{u}) [IsAffine S] :
    Function.Bijective (MvPolynomial.eval₂Hom (AffineSpace n S ↘ S).appTop.hom
      (AffineSpace.coord S)) := by
  have h1 : IsIso ((AffineSpace n S).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (AffineSpace n S ↘ S).appTop.hom (AffineSpace.coord S)))) := by
    rw [← AffineSpace.isoOfIsAffine_hom]
    infer_instance
  have h2 : IsAffine (AffineSpace n S) := .of_isIso (AffineSpace.isoOfIsAffine n S).hom
  have h3 : IsIso (Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (AffineSpace n S ↘ S).appTop.hom (AffineSpace.coord S)))) :=
    IsIso.of_isIso_comp_left (AffineSpace n S).toSpecΓ _
  exact isIso_SpecMap_iff.mp h3

/-- Pullback of functions along an open immersion is bijective over an open of its image. -/
private theorem appLE_top_bijective {Z X : Scheme.{u}} (j : Z ⟶ X) [IsOpenImmersion j]
    {E : X.Opens} (hF : ⊤ ≤ j ⁻¹ᵁ E) (hE : ∀ x ∈ E, ∃ z, j z = x) :
    Function.Bijective (j.appLE E ⊤ hF) := by
  obtain rfl : E = j ''ᵁ ⊤ := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := hE x hx
      exact ⟨z, trivial, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hF hz
  rw [← Scheme.Hom.appIso_hom']
  exact ConcreteCategory.bijective_of_isIso _

/-- The pullbacks of a function along equal morphisms are equal. -/
private theorem appLE_eq_of_hom_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by
  subst h
  rfl

/-- The coordinate of the affine line over `Y`, restricted to an open. -/
private noncomputable abbrev lineCoord (Y : Scheme.{u}) (W : (AffineSpace PUnit.{u + 1} Y).Opens) :
    Γ(AffineSpace PUnit.{u + 1} Y, W) :=
  (AffineSpace PUnit.{u + 1} Y).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
    (AffineSpace.coord Y PUnit.unit)

/-- The functions on the part of the affine line over `Y` lying over an affine open `V` are the
polynomials in the coordinate over the functions on `V`. -/
private theorem bijective_eval₂RingHom_lineCoord {Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) :
    Function.Bijective (Polynomial.eval₂RingHom ((AffineSpace PUnit.{u + 1} Y ↘ Y).app V).hom
      (lineCoord Y ((AffineSpace PUnit.{u + 1} Y ↘ Y) ⁻¹ᵁ V))) := by
  have hVa : IsAffine V.toScheme := hV
  let p := AffineSpace PUnit.{u + 1} Y ↘ Y
  let q := AffineSpace PUnit.{u + 1} V.toScheme ↘ V.toScheme
  let j := AffineSpace.map PUnit.{u + 1} V.ι
  have sq : IsPullback j q p V.ι := AffineSpace.isPullback_map V.ι
  have hj : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have hle : (⊤ : (AffineSpace PUnit.{u + 1} V.toScheme).Opens) ≤ j ⁻¹ᵁ p ⁻¹ᵁ V := by
    intro z _
    change p (j z) ∈ V
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact (q z).2
  have hE : ∀ x ∈ p ⁻¹ᵁ V, ∃ z, j z = x := by
    intro x hx
    refine ⟨sq.lift (p ⁻¹ᵁ V).ι (p ∣_ V) (morphismRestrict_ι p V).symm ⟨x, hx⟩, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg
      (fun g : (p ⁻¹ᵁ V).toScheme ⟶ AffineSpace PUnit.{u + 1} Y => g ⟨x, hx⟩) (sq.lift_fst _ _ _))
  let β := j.appLE (p ⁻¹ᵁ V) ⊤ hle
  have hβ : Function.Bijective β := appLE_top_bijective j hle hE
  let γ := V.ι.appLE V ⊤ (fun z _ => z.2)
  have hγ : Function.Bijective γ := appLE_top_bijective V.ι _ fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have h1 : p.app V ≫ β = γ ≫ q.appTop := by
    refine (Scheme.Hom.comp_appLE j p V ⊤ hle).symm.trans ?_
    refine (appLE_eq_of_hom_eq sq.w V ⊤ _ (fun z _ => (q z).2)).trans ?_
    refine (Scheme.Hom.appLE_comp_appLE q V.ι V ⊤ ⊤ (fun z _ => z.2) le_top).symm.trans ?_
    exact congrArg (γ ≫ ·) (Scheme.Hom.appLE_eq_app q)
  have h2 : β (lineCoord Y (p ⁻¹ᵁ V)) = AffineSpace.coord V.toScheme PUnit.unit := by
    refine Eq.trans ?_ (AffineSpace.map_appTop_coord V.ι PUnit.unit)
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
    refine ConcreteCategory.congr_hom ?_ _
    exact (Scheme.Hom.map_appLE j hle _).trans (Scheme.Hom.appLE_eq_app j)
  refine (Function.Bijective.of_comp_iff' hβ _).mp ?_
  have h3 : β ∘ Polynomial.eval₂RingHom (p.app V).hom (lineCoord Y (p ⁻¹ᵁ V)) =
      MvPolynomial.eval₂Hom q.appTop.hom (AffineSpace.coord V.toScheme) ∘
        (MvPolynomial.uniqueAlgEquiv Γ(V.toScheme, ⊤) PUnit.{u + 1}).symm ∘
          Polynomial.map γ.hom := by
    funext f
    change β.hom (f.eval₂ (p.app V).hom (lineCoord Y (p ⁻¹ᵁ V))) =
      MvPolynomial.eval₂ q.appTop.hom (AffineSpace.coord V.toScheme)
        ((MvPolynomial.uniqueAlgEquiv Γ(V.toScheme, ⊤) PUnit.{u + 1}).symm (f.map γ.hom))
    rw [Polynomial.hom_eval₂, MvPolynomial.eval₂_uniqueAlgEquiv_symm, Polynomial.eval₂_map]
    have h4 : β.hom.comp (p.app V).hom = q.appTop.hom.comp γ.hom := congrArg CommRingCat.Hom.hom h1
    exact congrArg₂ (fun φ c => f.eval₂ φ c) h4 h2
  rw [h3]
  refine (bijective_eval₂Hom_coord PUnit.{u + 1} V.toScheme).comp
    ((MvPolynomial.uniqueAlgEquiv Γ(V.toScheme, ⊤) PUnit.{u + 1}).symm.bijective.comp ?_)
  exact ⟨Polynomial.map_injective _ hγ.1, Polynomial.map_surjective _ hγ.2⟩

/-- Let `V` be an affine open of `Y` and `J` an ideal sheaf on `Y`. The functions on the part `U'` of
the affine line over `Y` lying over `V` are the polynomials over the functions on `V`, and the ideal
of `J + (t)` over `U'` becomes the ideal generated by `J` and the variable. -/
theorem exists_affineLine_ringEquiv_polynomial {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) :
    ∃ (U' : (AffineSpace PUnit.{u + 1} Y).affineOpens)
      (φ : Γ(AffineSpace PUnit.{u + 1} Y, U'.1) ≃+* Polynomial Γ(Y, V.1))
      (hU' : U'.1 = (AffineSpace PUnit.{u + 1} Y ↘ Y) ⁻¹ᵁ V.1),
      (∀ a : Γ(Y, V.1), φ ((AffineSpace PUnit.{u + 1} Y ↘ Y).appLE V.1 U'.1 hU'.le a) =
        Polynomial.C a) ∧
      Ideal.map φ.toRingHom (((J.comap (AffineSpace PUnit.{u + 1} Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit.{u + 1} Y))).ideal U') =
        (J.ideal V).map Polynomial.C ⊔ Ideal.span {Polynomial.X} := by
  let p := AffineSpace PUnit.{u + 1} Y ↘ Y
  let ψ := RingEquiv.ofBijective _ (bijective_eval₂RingHom_lineCoord V.2)
  have hC : ∀ a : Γ(Y, V.1), ψ.symm (p.appLE V.1 (p ⁻¹ᵁ V.1) le_rfl a) = Polynomial.C a := by
    intro a
    rw [RingEquiv.symm_apply_eq, Scheme.Hom.appLE_eq_app]
    exact (Polynomial.eval₂_C _ _).symm
  have hX : ψ.symm (lineCoord Y (p ⁻¹ᵁ V.1)) = Polynomial.X := by
    rw [RingEquiv.symm_apply_eq]
    exact (Polynomial.eval₂_X _ _).symm
  refine ⟨⟨p ⁻¹ᵁ V.1, V.2.preimage p⟩, ψ.symm, rfl, hC, ?_⟩
  rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup,
    Scheme.IdealSheafData.ideal_comap_of_le J p V ⟨p ⁻¹ᵁ V.1, V.2.preimage p⟩ le_rfl,
    ideal_comap_specIdealSheaf, Ideal.map_map, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  congr 1
  · exact congrArg (fun φ => Ideal.map φ (J.ideal V)) (RingHom.ext hC)
  · exact congrArg (fun x => Ideal.span {x}) hX

end HodgeAtoms
