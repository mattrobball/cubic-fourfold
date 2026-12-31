module

public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.BaseChangePastingOnRingedTopoi

public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

local instance pastePullbackHasLeftDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  (hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

/-- Associativity of the derived pullback composition isomorphisms of schemes. -/
theorem derivedPullbackComp_assoc
    {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    Functor.whiskerLeft L[c] (Scheme.Modules.derivedPullbackComp a b).hom ≫
        (Scheme.Modules.derivedPullbackComp (a ≫ b) c).hom =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (Scheme.Modules.derivedPullbackComp b c).hom L[a] ≫
        (Scheme.Modules.derivedPullbackComp a (b ≫ c)).hom := by
  have hComp : ∀ {A B E : Scheme.{u}} (u : A ⟶ B) (v : B ⟶ E)
      (K : CochainComplex E.Modules ℤ),
      (Scheme.Modules.derivedPullbackComp u v).hom.app (DerivedCategory.Q.obj K) ≫
          α[u ≫ v].app K =
        L[u].map (α[v].app K) ≫
          α[u].app (((Scheme.Modules.pullback v).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp u v)
              (ComplexShape.up ℤ)).hom.app K) := by
    intro A B E u v K
    simp [Scheme.Modules.derivedPullbackComp, Scheme.Modules.derivedPullbackCompComparison]
  exact Stacks.Cohomology.DerivedBaseChangeComposition.leftDerived_comparison_assoc
    (Q₀ := DerivedCategory.Q) (Q₁ := DerivedCategory.Q) (Q₂ := DerivedCategory.Q)
    (Q₃ := DerivedCategory.Q)
    α[c] α[b] α[a] α[b ≫ c] α[a ≫ b] α[a ≫ b ≫ c]
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp b c)
      (ComplexShape.up ℤ)).hom
    (Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp a b)
      (ComplexShape.up ℤ)).hom
    (Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp (a ≫ b) c)
      (ComplexShape.up ℤ)).hom
    (Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp a (b ≫ c))
      (ComplexShape.up ℤ)).hom
    (Scheme.Modules.derivedPullbackComp b c).hom
    (Scheme.Modules.derivedPullbackComp a b).hom
    (Scheme.Modules.derivedPullbackComp (a ≫ b) c).hom
    (Scheme.Modules.derivedPullbackComp a (b ≫ c)).hom
    (hComp b c) (hComp a b) (hComp (a ≫ b) c) (hComp a (b ≫ c)) (by
      ext K n
      have h := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
        a b c (K.X n)
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.associator_inv_app, Category.id_comp, HomologicalComplex.comp_f,
        Functor.mapHomologicalComplexCompIso_hom_app_f, Functor.comp_obj,
        Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_X] at h ⊢
      rw [h]
      simp)

/-- Horizontal pasting of the derived pullback square comparisons of schemes. -/
theorem derivedPullbackSquareIso_paste
    {S C S' C' S'' C'' : Scheme.{u}}
    (f : C ⟶ S) (f' : C' ⟶ S') (f'' : C'' ⟶ S'')
    (g : S' ⟶ S) (g' : C' ⟶ C) (h : S'' ⟶ S') (h' : C'' ⟶ C')
    (w : g' ≫ f = f' ≫ g) (w' : h' ≫ f' = f'' ≫ h)
    (w'' : (h' ≫ g') ≫ f = f'' ≫ (h ≫ g)) :
    (Functor.whiskerRight (Scheme.Modules.derivedPullbackComp h g).inv L[f''] ≫
        ((Functor.whiskerLeft L[g]
            (Scheme.Modules.derivedPullbackSquareIso f' f'' h h' ⟨w'⟩).hom ≫
          Functor.whiskerRight
            (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨w⟩).hom L[h']) ≫
          Functor.whiskerLeft L[f] (Scheme.Modules.derivedPullbackComp h' g').hom) :
        L[h ≫ g] ⋙ L[f''] ⟶ L[f] ⋙ L[h' ≫ g']) =
      (Scheme.Modules.derivedPullbackSquareIso f f'' (h ≫ g) (h' ≫ g') ⟨w''⟩).hom := by
  -- The square comparison, as an equation of isomorphisms (one unfolding step).
  have hSqIso : ∀ {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
      (g' : X' ⟶ X) (sq : CommSq g' f' f g),
      Scheme.Modules.derivedPullbackSquareIso f f' g g' sq =
        Scheme.Modules.derivedPullbackComp f' g ≪≫
          eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) sq.w.symm) ≪≫
          (Scheme.Modules.derivedPullbackComp g' f).symm :=
    fun _ _ _ _ _ => rfl
  -- Its components, read off over abstract functors.
  have hAbs : ∀ {A B : Scheme.{u}}
      {F G P Q : DerivedCategory A.Modules ⥤ DerivedCategory B.Modules}
      (u : F ≅ P) (e : P = Q) (v : G ≅ Q) (K : DerivedCategory A.Modules),
      (u ≪≫ eqToIso e ≪≫ v.symm).hom.app K =
        u.hom.app K ≫ (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans e).app K ≫ v.inv.app K := by
    intro A B F G P Q u e v K
    subst e
    simp
  have hSq : ∀ {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
      (g' : X' ⟶ X) (sq : CommSq g' f' f g) (K : DerivedCategory Y.Modules),
      (Scheme.Modules.derivedPullbackSquareIso f f' g g' sq).hom.app K =
        (Scheme.Modules.derivedPullbackComp f' g).hom.app K ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : X' ⟶ Y => L[j]) sq.w.symm)).app K ≫
          (Scheme.Modules.derivedPullbackComp g' f).inv.app K := by
    intro X Y X' Y' f f' g g' sq K
    rw [hSqIso]
    exact hAbs _ _ _ K
  -- Transport of the composition isomorphism along an equality in either argument.
  have hT1 : ∀ {A B E : Scheme.{u}} {u v : A ⟶ B} (p : u = v) (t : B ⟶ E)
      (M : DerivedCategory E.Modules),
      (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : A ⟶ B => L[j]) p)).app (L[t].obj M) ≫
          (Scheme.Modules.derivedPullbackComp v t).hom.app M =
        (Scheme.Modules.derivedPullbackComp u t).hom.app M ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : A ⟶ B => L[j ≫ t]) p)).app M := by
    intro A B E u v p t M
    subst p
    simp
  have hT2 : ∀ {A B E : Scheme.{u}} (t : A ⟶ B) {u v : B ⟶ E} (p : u = v)
      (M : DerivedCategory E.Modules),
      L[t].map ((Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : B ⟶ E => L[j]) p)).app M) ≫
          (Scheme.Modules.derivedPullbackComp t v).hom.app M =
        (Scheme.Modules.derivedPullbackComp t u).hom.app M ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : B ⟶ E => L[t ≫ j]) p)).app M := by
    intro A B E t u v p M
    subst p
    simp
  have key := Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal
    (P := L[f' ≫ g]) (P₂ := L[g' ≫ f]) (Q := L[f'' ≫ h]) (Q₂ := L[h' ≫ f'])
    (R := L[f'' ≫ (h ≫ g)]) (R₂ := L[(h' ≫ g') ≫ f]) (W := L[h' ≫ (f' ≫ g)])
    (Scheme.Modules.derivedPullbackComp h g) (Scheme.Modules.derivedPullbackComp h' g')
    (Scheme.Modules.derivedPullbackComp f' g) (Scheme.Modules.derivedPullbackComp g' f)
    (Scheme.Modules.derivedPullbackComp f'' h) (Scheme.Modules.derivedPullbackComp h' f')
    (Scheme.Modules.derivedPullbackComp f'' (h ≫ g))
    (Scheme.Modules.derivedPullbackComp (h' ≫ g') f)
    (Scheme.Modules.derivedPullbackComp (f'' ≫ h) g)
    (Scheme.Modules.derivedPullbackComp h' (g' ≫ f))
    (Scheme.Modules.derivedPullbackComp h' (f' ≫ g))
    (Scheme.Modules.derivedPullbackComp (h' ≫ f') g)
    (congrArg (fun j : C' ⟶ S => L[j]) w.symm)
    (congrArg (fun j : C'' ⟶ S' => L[j]) w'.symm)
    (congrArg (fun j : C'' ⟶ S => L[j]) w''.symm)
    (congrArg (fun j : C'' ⟶ S => L[j]) (show h' ≫ (f' ≫ g) = (h' ≫ g') ≫ f by
      rw [Category.assoc, w]))
    (congrArg (fun j : C'' ⟶ S => L[j]) (show f'' ≫ (h ≫ g) = h' ≫ (f' ≫ g) by
      rw [← Category.assoc, ← w', Category.assoc]))
    (Stacks.Cohomology.DerivedBaseChangePasting.app_of_whiskered_assoc
      (derivedPullbackComp_assoc f'' h g))
    (Stacks.Cohomology.DerivedBaseChangePasting.app_of_whiskered_assoc
      (derivedPullbackComp_assoc h' g' f))
    (Stacks.Cohomology.DerivedBaseChangePasting.app_of_whiskered_assoc
      (derivedPullbackComp_assoc h' f' g))
    (fun M => hT2 h' w.symm M) (fun M => hT1 w'.symm g M)
  ext M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [hSq f' f'' h h' ⟨w'⟩, hSq f f' g g' ⟨w⟩, hSq f f'' (h ≫ g) (h' ≫ g') ⟨w''⟩]
  simpa only [Category.assoc] using key M

/-- Pasting of the derived pushforward base-change transformations at an
arbitrary derived object, for two horizontally composable squares. -/
theorem derivedPushforwardBaseChange_paste
    {S C S' C' S'' C'' : Scheme.{u}}
    (f : C ⟶ S) (f' : C' ⟶ S') (f'' : C'' ⟶ S'')
    (g : S' ⟶ S) (g' : C' ⟶ C) (h : S'' ⟶ S') (h' : C'' ⟶ C')
    (w : g' ≫ f = f' ≫ g) (w' : h' ≫ f' = f'' ≫ h)
    (w'' : (h' ≫ g') ≫ f = f'' ≫ (h ≫ g)) (K : DerivedCategory C.Modules)
    [ih : (Functor.mapHomologicalComplex (pullback h) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := S''.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S'.Modules (ComplexShape.up ℤ))]
    [ig' : (Functor.mapHomologicalComplex (pullback g') (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := C'.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ))] :
    (Scheme.Modules.derivedPullbackComp h g).inv.app (R[f].obj K) ≫
        (@Functor.totalLeftDerived _ _ _ _ _ _
          (Functor.mapHomologicalComplex (pullback h) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
          DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _ ih).map
          ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).app K) ≫
        (Scheme.Modules.derivedPushforwardBaseChange f' f'' h h' ⟨w'⟩).app
          ((@Functor.totalLeftDerived _ _ _ _ _ _
            (Functor.mapHomologicalComplex (pullback g') (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
            DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _ ig').obj K) ≫
        R[f''].map ((Scheme.Modules.derivedPullbackComp h' g').hom.app K) =
      (Scheme.Modules.derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g') ⟨w''⟩).app K := by
  obtain rfl : ih = pastePullbackHasLeftDerivedFunctor h := Subsingleton.elim _ _
  obtain rfl : ig' = pastePullbackHasLeftDerivedFunctor g' := Subsingleton.elim _ _
  have hCell := derivedPullbackSquareIso_paste f f' f'' g g' h h' w w' w''
  have hGen : ∀ (L₁ : DerivedCategory S.Modules ⥤ DerivedCategory C.Modules)
      (R₁ : DerivedCategory C.Modules ⥤ DerivedCategory S.Modules)
      (L₂ : DerivedCategory S'.Modules ⥤ DerivedCategory C'.Modules)
      (R₂ : DerivedCategory C'.Modules ⥤ DerivedCategory S'.Modules)
      (L₃ : DerivedCategory S''.Modules ⥤ DerivedCategory C''.Modules)
      (R₃ : DerivedCategory C''.Modules ⥤ DerivedCategory S''.Modules)
      (G₁ : DerivedCategory S.Modules ⥤ DerivedCategory S'.Modules)
      (G₂ : DerivedCategory S'.Modules ⥤ DerivedCategory S''.Modules)
      (H₁ : DerivedCategory C.Modules ⥤ DerivedCategory C'.Modules)
      (H₂ : DerivedCategory C'.Modules ⥤ DerivedCategory C''.Modules)
      (G : DerivedCategory S.Modules ⥤ DerivedCategory S''.Modules)
      (H : DerivedCategory C.Modules ⥤ DerivedCategory C''.Modules)
      (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
      (α : G₁ ⋙ L₂ ⟶ L₁ ⋙ H₁) (β : G₂ ⋙ L₃ ⟶ L₂ ⋙ H₂)
      (u : G ⟶ G₁ ⋙ G₂) (v : H₁ ⋙ H₂ ⟶ H) (γ : G ⋙ L₃ ⟶ L₁ ⋙ H)
      (b₁ : R₁ ⋙ G₁ ⟶ H₁ ⋙ R₂) (b₂ : R₂ ⋙ G₂ ⟶ H₂ ⋙ R₃) (b₁₂ : R₁ ⋙ G ⟶ H ⋙ R₃)
      (hb₁ : b₁ = CategoryTheory.mateEquiv adj₁ adj₂ α)
      (hb₂ : b₂ = CategoryTheory.mateEquiv adj₂ adj₃ β)
      (hb₁₂ : b₁₂ = CategoryTheory.mateEquiv adj₁ adj₃ γ)
      (hCell : Functor.whiskerRight u L₃ ≫
        ((Functor.whiskerLeft G₁ β ≫ Functor.whiskerRight α H₂) ≫
          Functor.whiskerLeft L₁ v) = γ)
      (K : DerivedCategory C.Modules),
      u.app (R₁.obj K) ≫ G₂.map (b₁.app K) ≫ b₂.app (H₁.obj K) ≫
        R₃.map (v.app K) = b₁₂.app K := by
    intro L₁ R₁ L₂ R₂ L₃ R₃ G₁ G₂ H₁ H₂ G H adj₁ adj₂ adj₃ α β u v γ b₁ b₂ b₁₂
      hb₁ hb₂ hb₁₂ hCell K
    rw [hb₁, hb₂, hb₁₂]
    have h := congr_app (Stacks.AlgebraicGeometry.mateEquiv_vpaste adj₁ adj₂ adj₃ α β u v) K
    rw [hCell] at h
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj, Category.assoc] at h
    exact h.symm
  exact hGen L[f] R[f] L[f'] R[f'] L[f''] R[f''] L[g] L[h] L[g'] L[h'] L[h ≫ g]
    L[h' ≫ g']
    (Scheme.Modules.derivedAdjunction f) (Scheme.Modules.derivedAdjunction f')
    (Scheme.Modules.derivedAdjunction f'')
    (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨w⟩).hom
    (Scheme.Modules.derivedPullbackSquareIso f' f'' h h' ⟨w'⟩).hom
    (Scheme.Modules.derivedPullbackComp h g).inv
    (Scheme.Modules.derivedPullbackComp h' g').hom
    (Scheme.Modules.derivedPullbackSquareIso f f'' (h ≫ g) (h' ≫ g') ⟨w''⟩).hom
    (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩)
    (Scheme.Modules.derivedPushforwardBaseChange f' f'' h h' ⟨w'⟩)
    (Scheme.Modules.derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g') ⟨w''⟩)
    (Scheme.Modules.derivedPushforwardBaseChange_eq_mate f f' g g' ⟨w⟩)
    (Scheme.Modules.derivedPushforwardBaseChange_eq_mate f' f'' h h' ⟨w'⟩)
    (Scheme.Modules.derivedPushforwardBaseChange_eq_mate f f'' (h ≫ g) (h' ≫ g')
      ⟨w''⟩)
    hCell K

end AlgebraicGeometry.Scheme.Modules
