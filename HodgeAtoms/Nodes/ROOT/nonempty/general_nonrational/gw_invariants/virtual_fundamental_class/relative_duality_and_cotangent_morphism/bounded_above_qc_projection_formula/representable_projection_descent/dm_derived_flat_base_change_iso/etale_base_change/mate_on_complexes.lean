module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The mate of a derived square, evaluated on complexes
-/

public section

open CategoryTheory

namespace HodgeAtoms

variable {KA KB KA' KB' DA DB DA' DB' : Type*} [Category* KA] [Category* KB] [Category* KA']
  [Category* KB'] [Category* DA] [Category* DB] [Category* DA'] [Category* DB']

/-- Let `P ⊣ F` be an adjunction on complexes and `L ⊣ R` its derived adjunction, with comparisons
`lam : L Q ⟶ Q P` and `rho : Q F ⟶ R Q` compatible with the counits, and let `P' ⊣ F'`, `L' ⊣ R'`
be a second such system. Let `E`, `E'` be functors on complexes with derived versions `DE`, `DE'`,
and let `σ` be a derived comparison of the left adjoints which lies over the comparison `s` on
complexes. Then the mate of `σ` lies over the mate of `s`. -/
@[blueprint "derived_square_mate_on_complexes"]
theorem mateEquiv_app_of_complexes
    {QA : KA ⥤ DA} {QB : KB ⥤ DB} {QA' : KA' ⥤ DA'} {QB' : KB' ⥤ DB'}
    {P : KB ⥤ KA} {F : KA ⥤ KB} {L : DB ⥤ DA} {R : DA ⥤ DB} (a : P ⊣ F) (adj : L ⊣ R)
    (lam : QB ⋙ L ⟶ P ⋙ QA) (rho : F ⋙ QB ⟶ QA ⋙ R)
    (h : ∀ I, L.map (rho.app I) ≫ adj.counit.app (QA.obj I) =
      lam.app (F.obj I) ≫ QA.map (a.counit.app I))
    {P' : KB' ⥤ KA'} {F' : KA' ⥤ KB'} {L' : DB' ⥤ DA'} {R' : DA' ⥤ DB'} (a' : P' ⊣ F')
    (adj' : L' ⊣ R') (lam' : QB' ⋙ L' ⟶ P' ⋙ QA') (rho' : F' ⋙ QB' ⟶ QA' ⋙ R')
    (h' : ∀ I, L'.map (rho'.app I) ≫ adj'.counit.app (QA'.obj I) =
      lam'.app (F'.obj I) ≫ QA'.map (a'.counit.app I))
    {E : KA ⥤ KA'} {E' : KB ⥤ KB'} {DE : DA ⥤ DA'} {DE' : DB ⥤ DB'}
    (e : QA ⋙ DE ⟶ E ⋙ QA') (e' : QB ⋙ DE' ⟶ E' ⋙ QB')
    (s : E' ⋙ P' ⟶ P ⋙ E) (σ : DE' ⋙ L' ⟶ L ⋙ DE)
    (hσ : ∀ Y, σ.app (QB.obj Y) ≫ DE.map (lam.app Y) ≫ e.app (P.obj Y) =
      L'.map (e'.app Y) ≫ lam'.app (E'.obj Y) ≫ QA'.map (s.app Y)) (I : KA) :
    DE'.map (rho.app I) ≫ (mateEquiv adj adj' σ).app (QA.obj I) ≫ R'.map (e.app I) =
      e'.app (F.obj I) ≫ QB'.map ((mateEquiv a a' s).app I) ≫ rho'.app (E.obj I) := by
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have hl : L'.map (DE'.map (rho.app I) ≫ (mateEquiv adj adj' σ).app (QA.obj I) ≫
      R'.map (e.app I)) ≫ adj'.counit.app (QA'.obj (E.obj I)) =
        L'.map (e'.app (F.obj I)) ≫ lam'.app (E'.obj (F.obj I)) ≫
          QA'.map (s.app (F.obj I) ≫ E.map (a.counit.app I)) := by
    calc _ = L'.map (DE'.map (rho.app I)) ≫ (L'.map ((mateEquiv adj adj' σ).app (QA.obj I)) ≫
            adj'.counit.app (DE.obj (QA.obj I))) ≫ e.app I := by
          simp only [Functor.map_comp, Category.assoc]
          exact congrArg (fun f => L'.map (DE'.map (rho.app I)) ≫
            L'.map ((mateEquiv adj adj' σ).app (QA.obj I)) ≫ f)
              (adj'.counit_naturality (e.app I))
      _ = L'.map (DE'.map (rho.app I)) ≫ (σ.app (R.obj (QA.obj I)) ≫
            DE.map (adj.counit.app (QA.obj I))) ≫ e.app I :=
          congrArg (fun f => L'.map (DE'.map (rho.app I)) ≫ f ≫ e.app I)
            (mateEquiv_counit adj adj' σ (QA.obj I))
      _ = σ.app (QB.obj (F.obj I)) ≫ DE.map (L.map (rho.app I) ≫ adj.counit.app (QA.obj I)) ≫
            e.app I := by
          rw [Category.assoc, DE.map_comp, Category.assoc]
          exact σ.naturality_assoc (rho.app I) _
      _ = σ.app (QB.obj (F.obj I)) ≫ DE.map (lam.app (F.obj I)) ≫
            DE.map (QA.map (a.counit.app I)) ≫ e.app I := by
          rw [h, DE.map_comp, Category.assoc]
      _ = σ.app (QB.obj (F.obj I)) ≫ DE.map (lam.app (F.obj I)) ≫ e.app (P.obj (F.obj I)) ≫
            QA'.map (E.map (a.counit.app I)) :=
          congrArg (fun f => σ.app (QB.obj (F.obj I)) ≫ DE.map (lam.app (F.obj I)) ≫ f)
            (e.naturality (a.counit.app I))
      _ = (σ.app (QB.obj (F.obj I)) ≫ DE.map (lam.app (F.obj I)) ≫ e.app (P.obj (F.obj I))) ≫
            QA'.map (E.map (a.counit.app I)) := by
          simp only [Category.assoc]
      _ = _ := by
          rw [hσ, QA'.map_comp]
          simp only [Category.assoc]
  have hr : L'.map (e'.app (F.obj I) ≫ QB'.map ((mateEquiv a a' s).app I) ≫
      rho'.app (E.obj I)) ≫ adj'.counit.app (QA'.obj (E.obj I)) =
        L'.map (e'.app (F.obj I)) ≫ lam'.app (E'.obj (F.obj I)) ≫
          QA'.map (s.app (F.obj I) ≫ E.map (a.counit.app I)) := by
    rw [L'.map_comp, L'.map_comp, Category.assoc, Category.assoc, h']
    refine congrArg (L'.map (e'.app (F.obj I)) ≫ ·) ?_
    refine (lam'.naturality_assoc ((mateEquiv a a' s).app I) _).trans ?_
    refine congrArg (lam'.app (E'.obj (F.obj I)) ≫ ·) ?_
    exact (QA'.map_comp _ _).symm.trans (congrArg QA'.map (mateEquiv_counit a a' s I))
  exact hl.trans hr.symm

/-- In the situation of `mateEquiv_app_of_complexes`, the mate of the derived comparison is
invertible at the class of `I` as soon as the mate on complexes is invertible at `I`, the
comparisons for `E` and `E'` are invertible, and `I` and `E I` compute the two derived right
adjoints. -/
theorem isIso_mateEquiv_app_of_complexes
    {QA : KA ⥤ DA} {QB : KB ⥤ DB} {QA' : KA' ⥤ DA'} {QB' : KB' ⥤ DB'}
    {P : KB ⥤ KA} {F : KA ⥤ KB} {L : DB ⥤ DA} {R : DA ⥤ DB} (a : P ⊣ F) (adj : L ⊣ R)
    (lam : QB ⋙ L ⟶ P ⋙ QA) (rho : F ⋙ QB ⟶ QA ⋙ R)
    (h : ∀ I, L.map (rho.app I) ≫ adj.counit.app (QA.obj I) =
      lam.app (F.obj I) ≫ QA.map (a.counit.app I))
    {P' : KB' ⥤ KA'} {F' : KA' ⥤ KB'} {L' : DB' ⥤ DA'} {R' : DA' ⥤ DB'} (a' : P' ⊣ F')
    (adj' : L' ⊣ R') (lam' : QB' ⋙ L' ⟶ P' ⋙ QA') (rho' : F' ⋙ QB' ⟶ QA' ⋙ R')
    (h' : ∀ I, L'.map (rho'.app I) ≫ adj'.counit.app (QA'.obj I) =
      lam'.app (F'.obj I) ≫ QA'.map (a'.counit.app I))
    {E : KA ⥤ KA'} {E' : KB ⥤ KB'} {DE : DA ⥤ DA'} {DE' : DB ⥤ DB'}
    (e : QA ⋙ DE ⟶ E ⋙ QA') (e' : QB ⋙ DE' ⟶ E' ⋙ QB')
    (s : E' ⋙ P' ⟶ P ⋙ E) (σ : DE' ⋙ L' ⟶ L ⋙ DE)
    (hσ : ∀ Y, σ.app (QB.obj Y) ≫ DE.map (lam.app Y) ≫ e.app (P.obj Y) =
      L'.map (e'.app Y) ≫ lam'.app (E'.obj Y) ≫ QA'.map (s.app Y)) (I : KA)
    (hrho : IsIso (rho.app I)) (hrho' : IsIso (rho'.app (E.obj I))) (he : IsIso (e.app I))
    (he' : IsIso (e'.app (F.obj I))) (hs : IsIso ((mateEquiv a a' s).app I)) :
    IsIso ((mateEquiv adj adj' σ).app (QA.obj I)) := by
  have key := mateEquiv_app_of_complexes a adj lam rho h a' adj' lam' rho' h' e e' s σ hσ I
  have h1 : IsIso (DE'.map (rho.app I) ≫ (mateEquiv adj adj' σ).app (QA.obj I) ≫
      R'.map (e.app I)) := by
    rw [key]
    infer_instance
  have h2 := IsIso.of_isIso_comp_left (DE'.map (rho.app I))
    ((mateEquiv adj adj' σ).app (QA.obj I) ≫ R'.map (e.app I))
  exact IsIso.of_isIso_comp_right _ (R'.map (e.app I))

end HodgeAtoms
