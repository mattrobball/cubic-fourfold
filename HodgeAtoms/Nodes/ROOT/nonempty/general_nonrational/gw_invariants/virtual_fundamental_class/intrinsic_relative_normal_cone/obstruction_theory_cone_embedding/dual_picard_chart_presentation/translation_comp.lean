module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

/-- The translation isomorphisms of trivial-torsor objects compose: the translation by `e`
followed by the translation by `f` is the translation by `e * f`. -/
theorem trivialQuotientStackObjAtTranslation_comp {S : Scheme.{u}} (G P T : Over S)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    (e f : T ⟶ G) (p q r : T ⟶ P)
    (hp : p = lift e q ≫ γ[G, P])
    (hq : q = lift f r ≫ γ[G, P])
    (hpr : p = lift (e * f) r ≫ γ[G, P]) :
    (trivialQuotientStackObjAtTranslationIso G P T e p q hp).hom ≫
        (trivialQuotientStackObjAtTranslationIso G P T f q r hq).hom =
      (trivialQuotientStackObjAtTranslationIso G P T (e * f) p r hpr).hom := by
  letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
  let A := trivialQuotientStackObjAtTranslationIso G P T
  let s : T ⟶ G ⊗ T := TauCeti.freeModι G T
  let u₁ : G ⊗ T ⟶ G ⊗ T := (A e p q hp).hom.u
  let u₂ : G ⊗ T ⟶ G ⊗ T := (A f q r hq).hom.u
  let u₃ : G ⊗ T ⟶ G ⊗ T := (A (e * f) p r hpr).hom.u
  have h₁ : s ≫ u₁ = lift e s ≫ γ[G, G ⊗ T] :=
    trivialQuotientStackObjAtTranslationIso_hom_u_section G P T e p q hp
  have h₂ : s ≫ u₂ = lift f s ≫ γ[G, G ⊗ T] :=
    trivialQuotientStackObjAtTranslationIso_hom_u_section G P T f q r hq
  have h₃ : s ≫ u₃ = lift (e * f) s ≫ γ[G, G ⊗ T] :=
    trivialQuotientStackObjAtTranslationIso_hom_u_section G P T (e * f) p r hpr
  have hsmul₂ : γ[G, G ⊗ T] ≫ u₂ = (G ◁ u₂) ≫ γ[G, G ⊗ T] :=
    IsModHom.smul_hom (A := G) (f := u₂)
  apply quotientStackHom_ext_of_section (Gp := G) (P := P) (T := T)
    (q₁ := trivialQuotientStackObjAt G P T p)
    (q₂ := trivialQuotientStackObjAt G P T r)
    (s₁ := s) (hs₁ := (freeModι_trivialQuotientStackObjAt G P T p).1)
  change s ≫ (u₁ ≫ u₂) = s ≫ u₃
  calc s ≫ (u₁ ≫ u₂)
      = (s ≫ u₁) ≫ u₂ := (Category.assoc s u₁ u₂).symm
    _ = (lift e s ≫ γ[G, G ⊗ T]) ≫ u₂ := by rw [h₁]
    _ = lift e s ≫ (γ[G, G ⊗ T] ≫ u₂) := Category.assoc _ _ _
    _ = lift e s ≫ ((G ◁ u₂) ≫ γ[G, G ⊗ T]) := by rw [hsmul₂]
    _ = lift e (s ≫ u₂) ≫ γ[G, G ⊗ T] := by rw [lift_whiskerLeft_assoc]
    _ = lift e (lift f s ≫ γ[G, G ⊗ T]) ≫ γ[G, G ⊗ T] := by rw [h₂]
    _ = lift (e * f) s ≫ γ[G, G ⊗ T] := by
        rw [← Hom.smul_def, ← Hom.smul_def, smul_smul, ← Hom.smul_def]
    _ = s ≫ u₃ := h₃.symm

end HodgeAtoms.Stack

end
