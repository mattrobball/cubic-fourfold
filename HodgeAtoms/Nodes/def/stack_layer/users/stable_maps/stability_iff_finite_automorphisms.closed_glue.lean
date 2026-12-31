module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.RationalTail
public import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.UnionStructureSquare
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.SchemeTheoreticUnion

/-!
# Closed gluing along a subscheme and its complementary curve

For a reduced scheme `X` and a closed subscheme cut out by `I`, the complementary curve
(the scheme-theoretic closure of the complement of `I`) and `I` exhibit `X` as their pushout
along their scheme-theoretic intersection (Stacks, Tag 0C4J). Hence an automorphism of
`I.subscheme` fixing the inclusion of the intersection subscheme extends uniquely to an
automorphism of `X` that is the identity on the complementary curve. This is the
scheme-theoretic gluing step for the converse direction of
`def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms` (assessment #392,
step 5, algebraic part); deriving the fixing hypothesis from pointwise fixing is a separate
step.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- The pushout square exhibiting a reduced scheme as the union of a closed subscheme and
its complementary curve along their scheme-theoretic intersection. -/
theorem closedGlue_isPushout {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (I : X.IdealSheafData) :
    IsPushout
      (Scheme.IdealSheafData.inclusion (I := Stacks.AlgebraicGeometry.complementaryCurveIdeal I)
        (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_right)
      (Scheme.IdealSheafData.inclusion (I := I)
        (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_left)
      (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι I.subschemeι :=
  Stacks.AlgebraicGeometry.isPushout_subscheme_of_inf_eq_bot I (Stacks.AlgebraicGeometry.complementaryCurveIdeal I)
    (Stacks.Curves.inf_complementaryCurveIdeal_eq_bot I)

/-- An automorphism fixing a morphism composed with it also fixes it composed with its
inverse. -/
theorem closedGlue_incl_comp_inv {Y Z : Scheme.{u}} {i : Z ⟶ Y} {α : Aut Y}
    (hα : i ≫ α.asIso.hom = i) : i ≫ α.asIso.inv = i := by
  have h : (i ≫ α.asIso.hom) ≫ α.asIso.inv = i ≫ α.asIso.inv :=
    congrArg (· ≫ α.asIso.inv) hα
  rw [Category.assoc, CategoryTheory.Iso.hom_inv_id, Category.comp_id] at h
  exact h.symm

/-- Morphisms out of a reduced scheme are determined by their restrictions to a closed
subscheme and to its complementary curve. -/
theorem closedGlue_eq_of_subschemeι_comp_eq {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X]
    (I : X.IdealSheafData) {W : Scheme.{u}} {u v : X ⟶ W}
    (hJ : (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ u =
      (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ v)
    (hI : I.subschemeι ≫ u = I.subschemeι ≫ v) : u = v :=
  (closedGlue_isPushout I).hom_ext hJ hI

/-- The cocone compatibility for gluing an automorphism of `I.subscheme` fixing the
intersection inclusion with the identity on the complementary curve. -/
theorem closedGlue_inclusion_comp_eq {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (I : X.IdealSheafData)
    (α : Aut I.subscheme)
    (hα : Scheme.IdealSheafData.inclusion (I := I)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left ≫ α.asIso.hom =
      Scheme.IdealSheafData.inclusion (I := I)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left) :
    Scheme.IdealSheafData.inclusion (I := Stacks.AlgebraicGeometry.complementaryCurveIdeal I)
        (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_right ≫
        (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι =
      Scheme.IdealSheafData.inclusion (I := I)
        (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_left ≫
        (α.asIso.hom ≫ I.subschemeι) := by
  have hα' : Scheme.IdealSheafData.inclusion (I := I)
        (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_left ≫ α.asIso.hom =
      Scheme.IdealSheafData.inclusion (I := I)
        (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_left :=
    hα
  calc Scheme.IdealSheafData.inclusion (I := Stacks.AlgebraicGeometry.complementaryCurveIdeal I)
        (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_right ≫
        (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι
      = (I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι :=
        Scheme.IdealSheafData.inclusion_subschemeι le_sup_right
    _ = Scheme.IdealSheafData.inclusion (I := I)
          (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_left ≫ I.subschemeι :=
        (Scheme.IdealSheafData.inclusion_subschemeι le_sup_left).symm
    _ = (Scheme.IdealSheafData.inclusion (I := I)
          (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_left ≫ α.asIso.hom) ≫
          I.subschemeι := by
        rw [hα']
    _ = Scheme.IdealSheafData.inclusion (I := I)
          (J := I ⊔ Stacks.AlgebraicGeometry.complementaryCurveIdeal I) le_sup_left ≫
          (α.asIso.hom ≫ I.subschemeι) :=
        Category.assoc _ _ _

/-- **Closed gluing of automorphisms.** On a reduced scheme, an automorphism of a closed
subscheme that fixes the inclusion of its scheme-theoretic intersection with the
complementary curve extends uniquely to an automorphism of the whole scheme that is the
identity on the complementary curve and restricts to the given automorphism on the
subscheme. -/
theorem existsUnique_closedGlueAut {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (I : X.IdealSheafData)
    (α : Aut I.subscheme)
    (hα : Scheme.IdealSheafData.inclusion (I := I)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left ≫ α.asIso.hom =
      Scheme.IdealSheafData.inclusion (I := I)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left) :
    ∃! β : Aut X,
      (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ β.asIso.hom =
        (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ∧
      I.subschemeι ≫ β.asIso.hom = α.asIso.hom ≫ I.subschemeι := by
  have hP := closedGlue_isPushout I
  have hαinv : Scheme.IdealSheafData.inclusion (I := I)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left ≫ α.asIso.inv =
      Scheme.IdealSheafData.inclusion (I := I)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left :=
    closedGlue_incl_comp_inv hα
  have hw := closedGlue_inclusion_comp_eq I α hα
  have hw' := closedGlue_inclusion_comp_eq I α⁻¹ hαinv
  let φ := hP.desc (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι (α.asIso.hom ≫ I.subschemeι) hw
  let ψ := hP.desc (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι (α.asIso.inv ≫ I.subschemeι) hw'
  have hφJ : (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ φ =
      (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι :=
    hP.inl_desc _ _ _
  have hφI : I.subschemeι ≫ φ = α.asIso.hom ≫ I.subschemeι :=
    hP.inr_desc _ _ _
  have hψJ : (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ ψ =
      (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι :=
    hP.inl_desc _ _ _
  have hψI : I.subschemeι ≫ ψ = α.asIso.inv ≫ I.subschemeι :=
    hP.inr_desc _ _ _
  have hφψ : φ ≫ ψ = 𝟙 X := by
    apply closedGlue_eq_of_subschemeι_comp_eq I
    · calc (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ (φ ≫ ψ)
          = ((Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ φ) ≫ ψ :=
            (Category.assoc _ _ _).symm
        _ = (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ ψ := congrArg (· ≫ ψ) hφJ
        _ = (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι := hψJ
        _ = (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ 𝟙 X :=
            (Category.comp_id _).symm
    · calc I.subschemeι ≫ (φ ≫ ψ)
          = (I.subschemeι ≫ φ) ≫ ψ := (Category.assoc _ _ _).symm
        _ = (α.asIso.hom ≫ I.subschemeι) ≫ ψ := congrArg (· ≫ ψ) hφI
        _ = α.asIso.hom ≫ (I.subschemeι ≫ ψ) := Category.assoc _ _ _
        _ = α.asIso.hom ≫ (α.asIso.inv ≫ I.subschemeι) :=
            congrArg (α.asIso.hom ≫ ·) hψI
        _ = (α.asIso.hom ≫ α.asIso.inv) ≫ I.subschemeι :=
            (Category.assoc _ _ _).symm
        _ = 𝟙 I.subscheme ≫ I.subschemeι := by
            rw [CategoryTheory.Iso.hom_inv_id]
        _ = I.subschemeι := Category.id_comp _
        _ = I.subschemeι ≫ 𝟙 X := (Category.comp_id _).symm
  have hψφ : ψ ≫ φ = 𝟙 X := by
    apply closedGlue_eq_of_subschemeι_comp_eq I
    · calc (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ (ψ ≫ φ)
          = ((Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ ψ) ≫ φ :=
            (Category.assoc _ _ _).symm
        _ = (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ φ := congrArg (· ≫ φ) hψJ
        _ = (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι := hφJ
        _ = (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ 𝟙 X :=
            (Category.comp_id _).symm
    · calc I.subschemeι ≫ (ψ ≫ φ)
          = (I.subschemeι ≫ ψ) ≫ φ := (Category.assoc _ _ _).symm
        _ = (α.asIso.inv ≫ I.subschemeι) ≫ φ := congrArg (· ≫ φ) hψI
        _ = α.asIso.inv ≫ (I.subschemeι ≫ φ) := Category.assoc _ _ _
        _ = α.asIso.inv ≫ (α.asIso.hom ≫ I.subschemeι) :=
            congrArg (α.asIso.inv ≫ ·) hφI
        _ = (α.asIso.inv ≫ α.asIso.hom) ≫ I.subschemeι :=
            (Category.assoc _ _ _).symm
        _ = 𝟙 I.subscheme ≫ I.subschemeι := by
            rw [CategoryTheory.Iso.inv_hom_id]
        _ = I.subschemeι := Category.id_comp _
        _ = I.subschemeι ≫ 𝟙 X := (Category.comp_id _).symm
  refine ⟨⟨φ, ψ, hφψ, hψφ⟩, ⟨hφJ, hφI⟩, ?_⟩
  intro β hβ
  have hhom : β.asIso.hom = φ := by
    apply closedGlue_eq_of_subschemeι_comp_eq I
    · rw [hβ.1, hφJ]
    · rw [hβ.2, hφI]
  exact Aut.ext (CategoryTheory.Iso.ext hhom)

/-- The closed-glue extension is injective: an automorphism of the subscheme is recovered
from any extension to an automorphism of the whole scheme with the same underlying
morphism, by cancelling the closed immersion. -/
theorem closedGlueAut_eq_of_hom_eq {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (I : X.IdealSheafData)
    {α₁ α₂ : Aut I.subscheme} {β₁ β₂ : Aut X}
    (hβ₁I : I.subschemeι ≫ β₁.asIso.hom = α₁.asIso.hom ≫ I.subschemeι)
    (hβ₂I : I.subschemeι ≫ β₂.asIso.hom = α₂.asIso.hom ≫ I.subschemeι)
    (hβ : β₁.asIso.hom = β₂.asIso.hom) : α₁ = α₂ := by
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply (cancel_mono I.subschemeι).mp
  calc α₁.asIso.hom ≫ I.subschemeι = I.subschemeι ≫ β₁.asIso.hom := hβ₁I.symm
    _ = I.subschemeι ≫ β₂.asIso.hom := congrArg (I.subschemeι ≫ ·) hβ
    _ = α₂.asIso.hom ≫ I.subschemeι := hβ₂I

/-- A glued automorphism preserves every morphism that is invariant on the subscheme: if
the composite with the subscheme inclusion is unchanged by the subscheme automorphism,
then composing with the glued automorphism leaves the morphism unchanged. -/
theorem closedGlue_comp_eq_of_invariant {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (I : X.IdealSheafData)
    {α : Aut I.subscheme} {β : Aut X}
    (hβJ : (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ β.asIso.hom =
      (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι)
    (hβI : I.subschemeι ≫ β.asIso.hom = α.asIso.hom ≫ I.subschemeι)
    {W : Scheme.{u}} (f : X ⟶ W)
    (hf : α.asIso.hom ≫ I.subschemeι ≫ f = I.subschemeι ≫ f) :
    β.asIso.hom ≫ f = f := by
  apply closedGlue_eq_of_subschemeι_comp_eq I
  · calc (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ (β.asIso.hom ≫ f)
        = ((Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ β.asIso.hom) ≫ f :=
          (Category.assoc _ _ _).symm
      _ = (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ f := congrArg (· ≫ f) hβJ
  · calc I.subschemeι ≫ (β.asIso.hom ≫ f)
        = (I.subschemeι ≫ β.asIso.hom) ≫ f := (Category.assoc _ _ _).symm
      _ = (α.asIso.hom ≫ I.subschemeι) ≫ f := congrArg (· ≫ f) hβI
      _ = α.asIso.hom ≫ I.subschemeι ≫ f := Category.assoc _ _ _
      _ = I.subschemeι ≫ f := hf

/-- A glued automorphism preserves every morphism constant on the subscheme: if the
composite with the subscheme inclusion factors through the terminal scheme, then
composing with the glued automorphism leaves the morphism unchanged. -/
theorem closedGlue_comp_eq_of_constant {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (I : X.IdealSheafData)
    {α : Aut I.subscheme} {β : Aut X}
    (hβJ : (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ β.asIso.hom =
      (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι)
    (hβI : I.subschemeι ≫ β.asIso.hom = α.asIso.hom ≫ I.subschemeι)
    {W : Scheme.{u}} (f : X ⟶ W)
    (hc : ∃ c : (⊤_ Scheme.{u}) ⟶ W,
      I.subschemeι ≫ f = terminal.from I.subscheme ≫ c) :
    β.asIso.hom ≫ f = f := by
  obtain ⟨c, hc⟩ := hc
  apply closedGlue_comp_eq_of_invariant I hβJ hβI f
  calc α.asIso.hom ≫ I.subschemeι ≫ f
      = α.asIso.hom ≫ (terminal.from I.subscheme ≫ c) :=
        congrArg (α.asIso.hom ≫ ·) hc
    _ = (α.asIso.hom ≫ terminal.from I.subscheme) ≫ c :=
        (Category.assoc _ _ _).symm
    _ = terminal.from I.subscheme ≫ c :=
        congrArg (· ≫ c) (Subsingleton.elim _ _)
    _ = I.subschemeι ≫ f := hc.symm

end

end HodgeAtoms.Stack
