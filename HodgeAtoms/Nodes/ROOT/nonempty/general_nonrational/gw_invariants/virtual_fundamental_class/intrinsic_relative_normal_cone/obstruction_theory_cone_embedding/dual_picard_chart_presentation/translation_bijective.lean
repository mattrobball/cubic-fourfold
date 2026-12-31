module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api

public section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The translation isomorphism `trivialQuotientStackObjAtTranslationIso` induces a bijection
between translations `e : T ⟶ G` satisfying `p = lift e p' ≫ γ[G, P]` and morphisms in `[P/G]`
over `T` from `trivialQuotientStackObjAt G P T p` to `trivialQuotientStackObjAt G P T p'`. -/
@[blueprint "HodgeAtoms.Stack.trivialQuotientStackObjAtTranslation_bijective"]
theorem trivialQuotientStackObjAtTranslation_bijective {S : Scheme.{u}} (G P T : Over S)
    [GrpObj G] [ModObj G P] [Smooth G.hom] (p p' : T ⟶ P) :
    Function.Bijective (fun e : {e : T ⟶ G // p = lift e p' ≫ γ[G, P]} =>
      (trivialQuotientStackObjAtTranslationIso G P T e.1 p p' e.2).hom) := by
  have hfree (a : T ⟶ G) :
      lift a (TauCeti.freeModι G T) ≫ (TauCeti.freeModObj G T).smul = lift a (𝟙 T) := by
    have hι : TauCeti.freeModι G T = lift (toUnit T ≫ η[G]) (𝟙 T) := by
      rw [TauCeti.freeModι_def]
      ext <;> simp
    have hsmul : (TauCeti.freeModObj G T).smul = (α_ G G T).inv ≫ (μ[G] ▷ T) := by
      exact TauCeti.freeMod_smul (A := G) T
    rw [hsmul, hι, ← Category.assoc, lift_lift_associator_inv, lift_whiskerRight]
    have hmul : lift a (toUnit T ≫ η[G]) ≫ μ[G] = a := by
      rw [← Hom.mul_def]
      show a * (1 : T ⟶ G) = a
      exact mul_one a
    rw [hmul]
  constructor
  · intro e₁ e₂ h
    apply Subtype.ext
    have hu :
        (trivialQuotientStackObjAtTranslationIso G P T e₁.1 p p' e₁.2).hom.u =
        (trivialQuotientStackObjAtTranslationIso G P T e₂.1 p p' e₂.2).hom.u :=
      congrArg (fun φ : trivialQuotientStackObjAt G P T p ⟶
          trivialQuotientStackObjAt G P T p' => φ.u) h
    have h1 :
        TauCeti.freeModι G T ≫
            (trivialQuotientStackObjAtTranslationIso G P T e₁.1 p p' e₁.2).hom.u =
        TauCeti.freeModι G T ≫
            (trivialQuotientStackObjAtTranslationIso G P T e₂.1 p p' e₂.2).hom.u := by
      rw [hu]
    rw [trivialQuotientStackObjAtTranslationIso_hom_u_section G P T e₁.1 p p' e₁.2,
      trivialQuotientStackObjAtTranslationIso_hom_u_section G P T e₂.1 p p' e₂.2,
      hfree e₁.1, hfree e₂.1] at h1
    have h2 := congrArg (fun k : T ⟶ G ⊗ T => k ≫ fst G T) h1
    simpa only [lift_fst] using h2
  · intro f
    let e : T ⟶ G := TauCeti.freeModι G T ≫ f.u ≫ fst G T
    have hf_u : TauCeti.freeModι G T ≫ f.u = lift e (𝟙 T) := by
      apply CartesianMonoidalCategory.hom_ext
      · calc (TauCeti.freeModι G T ≫ f.u) ≫ fst G T
            = TauCeti.freeModι G T ≫ (f.u ≫ fst G T) := by rw [Category.assoc]
          _ = e := rfl
          _ = lift e (𝟙 T) ≫ fst G T := (lift_fst e (𝟙 T)).symm
      · calc (TauCeti.freeModι G T ≫ f.u) ≫ snd G T
            = TauCeti.freeModι G T ≫ (f.u ≫ snd G T) := by rw [Category.assoc]
          _ = TauCeti.freeModι G T ≫ snd G T := by rw [f.overT]
          _ = 𝟙 T := (freeModι_trivialQuotientStackObjAt G P T p).1
          _ = lift e (𝟙 T) ≫ snd G T := (lift_snd e (𝟙 T)).symm
    have he : p = lift e p' ≫ γ[G, P] := by
      calc p = TauCeti.freeModι G T ≫ (trivialQuotientStackObjAt G P T p).eps :=
            (freeModι_trivialQuotientStackObjAt G P T p).2.symm
        _ = (TauCeti.freeModι G T ≫ f.u) ≫ (trivialQuotientStackObjAt G P T p').eps := by
            rw [Category.assoc, ← f.commutes]
        _ = lift e (𝟙 T) ≫ (trivialQuotientStackObjAt G P T p').eps := by rw [hf_u]
        _ = lift e (𝟙 T) ≫ ((G ◁ p') ≫ γ[G, P]) := rfl
        _ = (lift e (𝟙 T) ≫ (G ◁ p')) ≫ γ[G, P] := by rw [Category.assoc]
        _ = lift e p' ≫ γ[G, P] := by rw [lift_whiskerLeft, Category.id_comp]
    refine ⟨⟨e, he⟩, ?_⟩
    apply quotientStackHom_ext_of_section (Gp := G) (P := P) (T := T)
      (q₁ := trivialQuotientStackObjAt G P T p)
      (q₂ := trivialQuotientStackObjAt G P T p')
      (s₁ := TauCeti.freeModι G T)
      (hs₁ := (freeModι_trivialQuotientStackObjAt G P T p).1)
    rw [trivialQuotientStackObjAtTranslationIso_hom_u_section G P T e p p' he, hfree e]
    exact hf_u.symm

end HodgeAtoms.Stack
