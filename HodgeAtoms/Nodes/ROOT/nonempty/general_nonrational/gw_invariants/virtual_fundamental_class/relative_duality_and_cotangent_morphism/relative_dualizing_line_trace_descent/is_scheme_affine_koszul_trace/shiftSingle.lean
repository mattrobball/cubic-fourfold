module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

public section

open CategoryTheory

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

/-- A map to a one-term complex, shifted by one in the derived category, is the image of the shifted
map of complexes. -/
theorem shift_Q_map_single {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℤ} {a a' : ℤ}
    (h : 1 + a = a') {B : C} (x : K ⟶ (CochainComplex.singleFunctor C a').obj B) :
    (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (DerivedCategory.Q.map x) ≫
        ((DerivedCategory.singleFunctors C).shiftIso 1 a a' h).hom.app B =
      ((DerivedCategory.Q (C := C)).commShiftIso (1 : ℤ)).inv.app K ≫
        DerivedCategory.Q.map ((shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map x ≫
          ((CochainComplex.singleFunctors C).shiftIso 1 a a' h).hom.app B) := by
  have hs : ((DerivedCategory.singleFunctors C).shiftIso 1 a a' h).hom.app B =
      ((DerivedCategory.Q (C := C)).commShiftIso (1 : ℤ)).inv.app
        ((CochainComplex.singleFunctor C a').obj B) ≫
        DerivedCategory.Q.map (((CochainComplex.singleFunctors C).shiftIso 1 a a' h).hom.app B) := by
    simp [DerivedCategory.singleFunctors]
  rw [hs, Functor.map_comp]
  exact (((DerivedCategory.Q (C := C)).commShiftIso (1 : ℤ)).inv.naturality_assoc x _)

/-- An equation between maps to one-term complexes in the derived category that holds after a shift
comes from an equation for the shifted maps of complexes. -/
theorem Q_map_shift_single_comp {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℤ}
    {a a' b b' : ℤ} (h : 1 + a = a') (h' : 1 + b = b') {B T : C}
    (x : K ⟶ (CochainComplex.singleFunctor C a').obj B)
    (q : K ⟶ (CochainComplex.singleFunctor C b').obj T)
    (σ : (DerivedCategory.singleFunctor C a).obj B ⟶ (DerivedCategory.singleFunctor C b).obj T)
    (hσ : (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (DerivedCategory.Q.map x) ≫
        ((DerivedCategory.singleFunctors C).shiftIso 1 a a' h).hom.app B ≫ σ =
      (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (DerivedCategory.Q.map q) ≫
        ((DerivedCategory.singleFunctors C).shiftIso 1 b b' h').hom.app T) :
    DerivedCategory.Q.map ((shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map x ≫
          ((CochainComplex.singleFunctors C).shiftIso 1 a a' h).hom.app B) ≫ σ =
      DerivedCategory.Q.map ((shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map q ≫
          ((CochainComplex.singleFunctors C).shiftIso 1 b b' h').hom.app T) := by
  rw [← Category.assoc, shift_Q_map_single h x, shift_Q_map_single h' q, Category.assoc] at hσ
  exact (cancel_epi _).mp hσ

/-- If a map to a one-term complex is an isomorphism in the derived category, so is its shift. -/
theorem isIso_Q_map_shift_single {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℤ}
    {a a' : ℤ} (h : 1 + a = a') {B : C} (x : K ⟶ (CochainComplex.singleFunctor C a').obj B)
    [IsIso (DerivedCategory.Q.map x)] :
    IsIso (DerivedCategory.Q.map ((shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map x ≫
          ((CochainComplex.singleFunctors C).shiftIso 1 a a' h).hom.app B)) := by
  have : IsIso (((DerivedCategory.Q (C := C)).commShiftIso (1 : ℤ)).inv.app K ≫
      DerivedCategory.Q.map ((shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map x ≫
          ((CochainComplex.singleFunctors C).shiftIso 1 a a' h).hom.app B)) := by
    rw [← shift_Q_map_single h x]
    infer_instance
  exact IsIso.of_isIso_comp_left (((DerivedCategory.Q (C := C)).commShiftIso (1 : ℤ)).inv.app K) _

/-- A map of complexes over an additive functor that respects maps to one-term complexes still
respects them after a shift. -/
theorem shift_single_square {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
    (F : C' ⥤ C) [F.Additive] {K : CochainComplex C ℤ} {K' : CochainComplex C' ℤ} {a a' : ℤ}
    (h : 1 + a = a') {B : C} {B' : C'} (x : K ⟶ (CochainComplex.singleFunctor C a').obj B)
    (x' : K' ⟶ (CochainComplex.singleFunctor C' a').obj B')
    (ψ : K ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K') (b : B ⟶ F.obj B')
    (hx : ψ ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) a').hom.app B' =
      x ≫ (CochainComplex.singleFunctor C a').map b) :
    ((shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map ψ ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).inv.app K') ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((shiftFunctor (CochainComplex C' ℤ) (1 : ℤ)).map x' ≫
          ((CochainComplex.singleFunctors C').shiftIso 1 a a' h).hom.app B') ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) a).hom.app B' =
      ((shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map x ≫
          ((CochainComplex.singleFunctors C).shiftIso 1 a a' h).hom.app B) ≫
        (CochainComplex.singleFunctor C a).map b := by
  obtain rfl : a' = a + 1 := by omega
  have hc := congrArg (· ≫ eqToHom (show ((CochainComplex.singleFunctor C (a + 1)).obj (F.obj B')).X
    (a + 1) = ((CochainComplex.singleFunctor C a).obj (F.obj B')).X a by
      simp [CochainComplex.singleFunctor, HomologicalComplex.single]))
    (HomologicalComplex.congr_hom hx (a + 1))
  apply HomologicalComplex.to_single_hom_ext
  simp [CochainComplex.singleFunctor, HomologicalComplex.single, eqToHom_map,
    HomologicalComplex.singleMapHomologicalComplex] at hc ⊢
  simpa using hc

/-- Pulling back a map to a one-term complex, for functors related by a natural transformation. -/
theorem mapped_single_square {A A' X X' : Type*} [Category* A] [Category* A'] [Category* X]
    [Category* X'] [Abelian A] [Abelian A'] [Abelian X] [Abelian X'] (F : A ⥤ X) (F' : A' ⥤ X')
    (J : X ⥤ X') (G : A' ⥤ A) [F.Additive] [F'.Additive] [J.Additive] [G.Additive]
    (ρ : G ⋙ F ⋙ J ⟶ F') {K : CochainComplex A ℤ} {K' : CochainComplex A' ℤ} {a : ℤ}
    {B : A} {B' : A'} (x : K ⟶ (CochainComplex.singleFunctor A a).obj B)
    (x' : K' ⟶ (CochainComplex.singleFunctor A' a).obj B')
    (ψ : K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K') (b : B ⟶ G.obj B')
    (hx : ψ ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
        (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) a).hom.app B' =
      x ≫ (CochainComplex.singleFunctor A a).map b)
    (κ : (J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K')
    (hκ : ∀ i, κ.f i = J.map (F.map (ψ.f i)) ≫ ρ.app (K'.X i))
    (e : J.obj (F.obj B) ⟶ F'.obj B') (he : e = J.map (F.map b) ≫ ρ.app B') :
    (J.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
          (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) a).hom.app B) ≫
      (HomologicalComplex.singleMapHomologicalComplex J (ComplexShape.up ℤ) a).hom.app (F.obj B) ≫
        (CochainComplex.singleFunctor X' a).map e =
      κ ≫ (F'.mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
        (HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) a).hom.app B' := by
  subst he
  have hc : ψ.f a ≫ G.map (x'.f a ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a B').hom) =
      (x.f a ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a B).hom) ≫ b := by
    have := congrArg (· ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a (G.obj B')).hom)
      (HomologicalComplex.congr_hom hx a)
    simp [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self] at this ⊢
    exact this
  apply HomologicalComplex.to_single_hom_ext
  have hn := ρ.naturality (x'.f a ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a B').hom)
  have hd := congrArg (fun z => J.map (F.map z) ≫ ρ.app B') hc
  simp [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self, hκ] at hn hd ⊢
  rw [← reassoc_of% hn, reassoc_of% hd]

end HodgeAtoms
