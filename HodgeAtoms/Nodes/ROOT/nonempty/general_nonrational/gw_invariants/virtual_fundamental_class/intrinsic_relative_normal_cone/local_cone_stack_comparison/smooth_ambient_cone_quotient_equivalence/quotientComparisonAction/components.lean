module

public import Mathlib.CategoryTheory.NatIso

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

def isoOfCompositeComponents {C E : Type 1} [Category.{0} C] [Category.{0} E]
    (A : C ⥤ C) (P : C ⥤ E) (B : E ⥤ E)
    (e : ∀ a, P.obj (A.obj a) ≅ B.obj (P.obj a))
    (h : ∀ {a b} (u : a ⟶ b), P.map (A.map u) ≫ (e b).hom = (e a).hom ≫ B.map (P.map u)) :
    A ⋙ P ≅ P ⋙ B :=
  NatIso.ofComponents e (fun u => h u)

lemma isoOfCompositeComponents_app {C E : Type 1} [Category.{0} C] [Category.{0} E]
    (A : C ⥤ C) (P : C ⥤ E) (B : E ⥤ E)
    (e : ∀ a, P.obj (A.obj a) ≅ B.obj (P.obj a))
    (h : ∀ {a b} (u : a ⟶ b), P.map (A.map u) ≫ (e b).hom = (e a).hom ≫ B.map (P.map u))
    (a : C) : (isoOfCompositeComponents A P B e h).hom.app a = (e a).hom := by rfl

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison
