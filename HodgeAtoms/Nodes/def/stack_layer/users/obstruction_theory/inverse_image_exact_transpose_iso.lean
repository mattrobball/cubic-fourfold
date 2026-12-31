module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Yoneda

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- Step 2 of assessment #480 for `inverse_image_exact`, isolated. Given the
right Kan counit `αStar` (natural in the sheaf on the first site), a map
`η : Z2 ⟶ cStar.obj Z1` satisfying the unit-section equation of
`inverse_image_exact_unit_section`, an adjunction `adj : cInv ⊣ cStar`, and the
restriction bijectivity at the constant presheaf `Z` along `p1.op` (step 1,
taken here as an explicit hypothesis: whiskering along `p1.op` is bijective on
maps from the constant presheaf at `Z` to the underlying presheaf of any sheaf
on the first site), the transpose of `η` under `adj` is an isomorphism. No
assertion about the restriction bijectivity itself, and no Kan geometry beyond
the stated right Kan extension property, is made. -/
@[blueprint "def.stack_layer.users.obstruction_theory.inverse_image_exact_transpose_iso"]
theorem inverse_image_exact_transpose_iso
    {C1 C2 Sq : Type*} [Category C1] [Category C2] [Category Sq]
    {p1 : Sq ⥤ C1} {p2 : Sq ⥤ C2}
    {J1 : GrothendieckTopology C1} {J2 : GrothendieckTopology C2}
    [HasSheafify J1 AddCommGrpCat.{u}] [HasSheafify J2 AddCommGrpCat.{u}]
    {cStar : Sheaf J1 AddCommGrpCat.{u} ⥤ Sheaf J2 AddCommGrpCat.{u}}
    {cInv : Sheaf J2 AddCommGrpCat.{u} ⥤ Sheaf J1 AddCommGrpCat.{u}}
    (adj : cInv ⊣ cStar)
    {αStar : ∀ G : Sheaf J1 AddCommGrpCat.{u},
        p2.op ⋙ (sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G) ⟶
          p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u}).obj G}
    [∀ G : Sheaf J1 AddCommGrpCat.{u},
        ((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G)).IsRightKanExtension
          (αStar G)]
    (hαnat : ∀ {G G' : Sheaf J1 AddCommGrpCat.{u}} (f : G ⟶ G'),
        Functor.whiskerLeft p2.op
            ((sheafToPresheaf J2 AddCommGrpCat.{u}).map (cStar.map f)) ≫ αStar G' =
          αStar G ≫ Functor.whiskerLeft p1.op
            ((sheafToPresheaf J1 AddCommGrpCat.{u}).map f))
    (η : (constantSheaf J2 AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
        cStar.obj ((constantSheaf J1 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))))
    (hη : Functor.whiskerLeft p2.op
          (toSheafify J2 ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ≫
            (sheafToPresheaf J2 AddCommGrpCat.{u}).map η) ≫
          αStar ((constantSheaf J1 AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ))) =
        ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
            (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫
          ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
            (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
          Functor.whiskerLeft p1.op
            (toSheafify J1 ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))))
    (hres : ∀ G : Sheaf J1 AddCommGrpCat.{u},
        Function.Bijective
          (fun φ : (Functor.const C1ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
              (sheafToPresheaf J1 AddCommGrpCat.{u}).obj G =>
            Functor.whiskerLeft p1.op φ)) :
    IsIso ((adj.homEquiv
        ((constantSheaf J2 AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
        ((constantSheaf J1 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))).symm η) := by
  -- The composite bijection of assessment #480 step 2 sends `f` to
  -- `η ≫ cStar.map f`. Check after the two injective hom-equivalences.
  have hkey : ∀ (G : Sheaf J1 AddCommGrpCat.{u})
      (f : (constantSheaf J1 AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ G),
      ((sheafificationAdjunction J2 AddCommGrpCat.{u}).homEquiv
          ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) (cStar.obj G)).symm
        ((((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G)).homEquivOfIsRightKanExtension
            (αStar G) ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).symm
          (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
              (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫
            ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
              (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
            Functor.whiskerLeft p1.op
              ((sheafificationAdjunction J1 AddCommGrpCat.{u}).homEquiv
                ((Functor.const C1ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) G f))) =
        η ≫ cStar.map f := by
    intro G f
    apply ((sheafificationAdjunction J2 AddCommGrpCat.{u}).homEquiv
      ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) (cStar.obj G)).injective
    rw [Equiv.apply_symm_apply]
    conv_rhs => rw [Adjunction.homEquiv_apply]
    apply (((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G)).homEquivOfIsRightKanExtension
      (αStar G) ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).injective
    have hleft : (((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G)).homEquivOfIsRightKanExtension
          (αStar G) ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
        ((((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G)).homEquivOfIsRightKanExtension
            (αStar G) ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).symm
          (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
              (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫
            ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
              (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
            Functor.whiskerLeft p1.op
              ((sheafificationAdjunction J1 AddCommGrpCat.{u}).homEquiv
                ((Functor.const C1ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) G f))) =
        ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
            (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫
          ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
            (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
          Functor.whiskerLeft p1.op
            ((sheafificationAdjunction J1 AddCommGrpCat.{u}).homEquiv
              ((Functor.const C1ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) G f) :=
      Equiv.apply_symm_apply _ _
    rw [hleft]
    -- The right hand side, whiskered and composed with `αStar G`, by `hη` and
    -- naturality of `αStar`, is the same composite.
    have hright : Functor.whiskerLeft p2.op
          (toSheafify J2 ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ≫
            (sheafToPresheaf J2 AddCommGrpCat.{u}).map (η ≫ cStar.map f)) ≫ αStar G =
        ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
            (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫
          ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
            (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
          Functor.whiskerLeft p1.op
            ((sheafificationAdjunction J1 AddCommGrpCat.{u}).homEquiv
              ((Functor.const C1ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) G f) := by
      rw [Adjunction.homEquiv_apply]
      simp only [Functor.map_comp, Functor.whiskerLeft_comp, CategoryTheory.Category.assoc]
      rw [hαnat f, ← CategoryTheory.Category.assoc,
        ← CategoryTheory.Category.assoc, ← Functor.whiskerLeft_comp, hη]
      simp only [CategoryTheory.Category.assoc]
    exact hright.symm
  rw [CategoryTheory.isIso_iff_coyoneda_map_bijective]
  intro G
  -- Identify precomposition with the transpose, via adjunction naturality,
  -- with postcomposition by `η`.
  have hnat : ∀ x : (constantSheaf J1 AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ G,
      (adj.homEquiv ((constantSheaf J2 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) G)
        (((adj.homEquiv ((constantSheaf J2 AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)))
          ((constantSheaf J1 AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)))).symm η) ≫ x) = η ≫ cStar.map x := by
    intro x
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have hfun : (fun x : (constantSheaf J1 AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ G =>
      ((adj.homEquiv ((constantSheaf J2 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))
        ((constantSheaf J1 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))).symm η) ≫ x) =
      (fun y => (adj.homEquiv ((constantSheaf J2 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) G).symm y) ∘ (fun x => η ≫ cStar.map x) := by
    funext x
    simp only [Function.comp_apply]
    exact (adj.homEquiv ((constantSheaf J2 AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) G).eq_symm_apply.mpr (hnat x)
  rw [hfun]
  apply Function.Bijective.comp (Equiv.bijective _)
  -- The map `x ↦ η ≫ cStar.map x` is the composite bijection, by `hkey`.
  have hbA : Function.Bijective
      (fun f : (constantSheaf J1 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ G =>
        (sheafificationAdjunction J1 AddCommGrpCat.{u}).homEquiv
          ((Functor.const C1ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) G f) :=
    Equiv.bijective _
  have hbW := hres G
  -- Precomposition with the constant-identification isomorphisms is bijective.
  have hb1 : Function.Bijective
      (fun ψ : p1.op ⋙ (Functor.const C1ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u}).obj G =>
        ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫ ψ) := by
    apply Function.bijective_iff_has_inverse.mpr
    exact ⟨fun ψ => ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
        (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫ ψ, fun ψ => by
      show ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫
        (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫ ψ) = ψ
      rw [← CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.id_comp],
      fun ψ => by
      show ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
        (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫ ψ) = ψ
      rw [← CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.id_comp]⟩
  have hb2 : Function.Bijective
      (fun ψ : (Functor.const Sqᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u}).obj G =>
        ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫ ψ) := by
    apply Function.bijective_iff_has_inverse.mpr
    exact ⟨fun ψ => ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
        (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫ ψ, fun ψ => by
      show ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
        (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫ ψ) = ψ
      rw [← CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.id_comp],
      fun ψ => by
      show ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫
        (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫ ψ) = ψ
      rw [← CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.id_comp]⟩
  have hbR : Function.Bijective
      (fun ψ : p2.op ⋙ (Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u}).obj G =>
        (((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G)).homEquivOfIsRightKanExtension
          (αStar G) ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).symm ψ) :=
    Equiv.bijective _
  have hbS : Function.Bijective
      (fun θ : (Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          (sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G) =>
        ((sheafificationAdjunction J2 AddCommGrpCat.{u}).homEquiv
          ((Functor.const C2ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) (cStar.obj G)).symm θ) :=
    Equiv.bijective _
  have hchain : Function.Bijective
      (fun f : (constantSheaf J1 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ G => η ≫ cStar.map f) := by
    have hcomp := hbS.comp (hbR.comp (hb2.comp (hb1.comp (hbW.comp hbA))))
    rw [funext fun f => (hkey G f).symm]
    exact hcomp
  exact hchain

end HodgeAtoms.Stack
