module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.torsor_lift_equalizer_test

public section

open CategoryTheory AlgebraicGeometry Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- Evaluation at a section `s` of the first torsor identifies morphisms of the
quotient stack with sections of the second torsor having the same image in `P`. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.section_evaluation_bijective"]
theorem quotientStackHom_sectionEvaluation_bijective {S : Scheme.{u}} {G P T : Over S} [GrpObj G]
    [ModObj G P] {x y : QuotientStackObj G P T} (s : T ⟶ x.E) (hs : s ≫ x.π = 𝟙 T) :
    Function.Bijective
      (fun u : QuotientStackHom x y =>
        (⟨s ≫ u.u, by rw [Category.assoc, u.overT, hs],
          by rw [Category.assoc, u.commutes]⟩ :
          {t : T ⟶ y.E // t ≫ y.π = 𝟙 T ∧ t ≫ y.eps = s ≫ x.eps})) := by
  refine ⟨fun u v huv => ?_, fun ⟨t, htπ, htε⟩ => ?_⟩
  · -- Injectivity: equality at the section `s` tests equality of the underlying maps.
    have hval : s ≫ u.u = s ≫ v.u := congrArg Subtype.val huv
    apply QuotientStackHom.ext
    exact (torsor_eq_iff_section_comp_eq (G := G) x.π u.u v.u s hs).mpr hval
  · -- Surjectivity: the inverse map through the two trivializations.
    letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
    set Φx := fppfTorsorSectionTrivializationIso (G := G) x.π s hs with hΦx
    set Φy := fppfTorsorSectionTrivializationIso (G := G) y.π t htπ with hΦy
    haveI : IsModHom G Φx.hom := fppfTorsorSectionTrivializationIso_isModHom (G := G) x.π s hs
    haveI : IsModHom G Φy.hom := fppfTorsorSectionTrivializationIso_isModHom (G := G) y.π t htπ
    set a : x.E ⟶ y.E := Φx.inv ≫ Φy.hom with ha
    haveI haMod : IsModHom G a := inferInstanceAs (IsModHom G (Φx.inv ≫ Φy.hom))
    -- The unit scalar acts trivially on any point of a module object.
    have hunit : ∀ {Z E : Over S} [ModObj G E] (z : Z ⟶ E),
        (toUnit Z ≫ η[G]) • z = z := by
      intro Z E _ z
      have hone := ModObj.one_smul (M := G) E
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
      have hpair : CartesianMonoidalCategory.lift (toUnit Z ≫ η[G]) z =
          CartesianMonoidalCategory.lift (toUnit Z) z ≫ (η[G] ▷ E) := by
        ext <;> simp
      calc (toUnit Z ≫ η[G]) • z
          = CartesianMonoidalCategory.lift (toUnit Z ≫ η[G]) z ≫ γ[G, E] :=
            Hom.smul_def Z (toUnit Z ≫ η[G]) z
        _ = (CartesianMonoidalCategory.lift (toUnit Z) z ≫ (η[G] ▷ E)) ≫ γ[G, E] := by
            rw [hpair]
        _ = CartesianMonoidalCategory.lift (toUnit Z) z ≫ (η[G] ▷ E) ≫ γ[G, E] :=
            Category.assoc _ _ _
        _ = CartesianMonoidalCategory.lift (toUnit Z) z ≫ (λ_ E).hom := by
            rw [hone]
        _ = z := by simp
    -- At the section `s`, the inverse trivialization is the unit section.
    have hsinv : s ≫ Φx.inv =
        CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) (𝟙 T) := by
      apply (cancel_mono Φx.hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hhom : Φx.hom = MonoidalCategory.whiskerLeft G s ≫ γ[G, x.E] := by
        rw [hΦx]
        exact fppfTorsorSectionTrivializationIso_hom (G := G) x.π s hs
      rw [hhom, ← Category.assoc]
      have hwhis : CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) (𝟙 T) ≫
          MonoidalCategory.whiskerLeft G s =
          CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) s := by
        ext <;> simp
      rw [hwhis, ← Hom.smul_def]
      exact (hunit s).symm
    -- Hence the inverse map evaluates at `s` to `t`.
    have hΦyhom : Φy.hom ≫ y.π = snd G T := by
      rw [hΦy]
      exact fppfTorsorSectionTrivializationIso_hom_over (G := G) y.π t htπ
    have hΦxhom : Φx.hom ≫ x.π = snd G T := by
      rw [hΦx]
      exact fppfTorsorSectionTrivializationIso_hom_over (G := G) x.π s hs
    have heval : s ≫ a = t := by
      have hhom : Φy.hom = MonoidalCategory.whiskerLeft G t ≫ γ[G, y.E] := by
        rw [hΦy]
        exact fppfTorsorSectionTrivializationIso_hom (G := G) y.π t htπ
      calc s ≫ a = (s ≫ Φx.inv) ≫ Φy.hom := Category.assoc s Φx.inv Φy.hom
        _ = CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) (𝟙 T) ≫ Φy.hom := by
            rw [hsinv]
        _ = (toUnit T ≫ η[G]) • t := by
            have hwhis2 : CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) (𝟙 T) ≫
                MonoidalCategory.whiskerLeft G t =
                CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) t := by
              ext <;> simp
            calc CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) (𝟙 T) ≫ Φy.hom
                = CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) (𝟙 T) ≫
                    (MonoidalCategory.whiskerLeft G t ≫ γ[G, y.E]) := by rw [hhom]
              _ = (CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) (𝟙 T) ≫
                    MonoidalCategory.whiskerLeft G t) ≫ γ[G, y.E] :=
                  (Category.assoc _ _ _).symm
              _ = CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) t ≫ γ[G, y.E] := by
                  rw [hwhis2]
              _ = (toUnit T ≫ η[G]) • t :=
                  (Hom.smul_def T (toUnit T ≫ η[G]) t).symm
        _ = t := hunit t
    have hover : a ≫ y.π = x.π := by
      have hinv : Φx.inv ≫ snd G T = x.π := by
        rw [← hΦxhom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      calc a ≫ y.π = Φx.inv ≫ (Φy.hom ≫ y.π) := Category.assoc Φx.inv Φy.hom y.π
        _ = Φx.inv ≫ snd G T := by rw [hΦyhom]
        _ = x.π := hinv
    have hcomm : a ≫ y.eps = x.eps := by
      apply (torsor_eq_iff_section_comp_eq (G := G) x.π (a ≫ y.eps) x.eps s hs).mpr
      calc s ≫ (a ≫ y.eps) = (s ≫ a) ≫ y.eps := (Category.assoc s a y.eps).symm
        _ = t ≫ y.eps := by rw [heval]
        _ = s ≫ x.eps := htε
    refine ⟨⟨a, hover, inferInstanceAs (IsIso a), haMod, hcomm⟩, ?_⟩
    exact Subtype.ext heval

end HodgeAtoms.Stack
