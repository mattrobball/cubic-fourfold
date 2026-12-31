module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_evaluation
public import TauCeti.Algebra.Homology.Adjunction
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_evaluation

/-!
# Derived and termwise pullback of complexes of modules along maps of ringed topoi

The statements are made for functors which are only equal to the pullback functors, so that they apply
to the pullback functors of modules on stacks without unfolding them.
-/

public section

open CategoryTheory Limits CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ

/-- The map between the complexes of values of two additive functors given by maps of the terms which
commute with the differentials. -/
def termwiseHom {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    (F F' : A ⥤ B) [F.Additive] [F'.Additive] (C : CochainComplex A ℤ)
    (f : ∀ n : ℤ, F.obj (C.X n) ⟶ F'.obj (C.X n))
    (hf : ∀ n : ℤ, F.map (C.d n (n + 1)) ≫ f (n + 1) = f n ≫ F'.map (C.d n (n + 1))) :
    (F.mapHomologicalComplex cochain).obj C ⟶ (F'.mapHomologicalComplex cochain).obj C where
  f n := f n
  comm' i k hik := by
    change i + 1 = k at hik
    subst k
    exact (hf i).symm

theorem termwiseHom_f {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    (F F' : A ⥤ B) [F.Additive] [F'.Additive] (C : CochainComplex A ℤ)
    (f : ∀ n : ℤ, F.obj (C.X n) ⟶ F'.obj (C.X n))
    (hf : ∀ n : ℤ, F.map (C.d n (n + 1)) ≫ f (n + 1) = f n ≫ F'.map (C.d n (n + 1))) (n : ℤ) :
    (termwiseHom F F' C f hf).f n = f n := by
  unfold termwiseHom
  rfl

/-- A composite of isomorphisms which starts and ends with images of identities and has the inverse of
`b` as its last factor, composed with `b`. -/
private theorem conjugate_hom_comp {A B : Type*} [Category* A] [Category* B] (F F' : A ⥤ B) {X : A}
    {Y Z : B} (a : F.obj X ⟶ Y) (m : Y ⟶ Z) (b : F'.obj X ⟶ Z) (ha : IsIso a) (hm : IsIso m)
    (hb : IsIso b) :
    (F.mapIso (Iso.refl X).symm ≪≫ @asIso _ _ _ _ a ha ≪≫ @asIso _ _ _ _ m hm ≪≫
      (@asIso _ _ _ _ b hb).symm ≪≫ F'.mapIso (Iso.refl X)).hom ≫ b = a ≫ m := by
  simp

variable {U V : Type u} [SmallCategory.{u} U] [SmallCategory.{u} V]
  {I : GrothendieckTopology U} {L : GrothendieckTopology V}
  {R : Sheaf I CommRingCat.{u}} {S : Sheaf L CommRingCat.{u}}
  [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
  [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
  (φ ψ : RingedToposMorphism R S)
  (Fp Fa : SheafOfModules.{u} (ringCatSheaf R) ⥤ SheafOfModules.{u} (ringCatSheaf S))
  (Lp La : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)) ⥤
    DerivedCategory (SheafOfModules.{u} (ringCatSheaf S)))
  (hFp : modulePullback R S φ = Fp) (hFa : modulePullback R S ψ = Fa)
  (hLp : ringedToposTotalLeftPullback R S φ = Lp) (hLa : ringedToposTotalLeftPullback R S ψ = La)
  (ip : (modulePullback R S φ).Additive) (ia : (modulePullback R S ψ).Additive)
  (jp : Fp.Additive) (ja : Fa.Additive)
  (cp : ∀ C : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ, Lp.obj (DerivedCategory.Q.obj C) ⟶
    DerivedCategory.Q.obj ((Fp.mapHomologicalComplex cochain).obj C))
  (hcp : HEq (fun C => (ringedToposPullbackCochainComparison R S φ).app C) cp)
  (ca : ∀ C : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ, La.obj (DerivedCategory.Q.obj C) ⟶
    DerivedCategory.Q.obj ((Fa.mapHomologicalComplex cochain).obj C))
  (hca : HEq (fun C => (ringedToposPullbackCochainComparison R S ψ).app C) ca)

include hFp hFa hLp hLa ip ia hcp hca

/-- The derived isomorphism given by maps of the terms, followed by the comparison with the termwise
pullback, is the comparison followed by the map of complexes given by the maps of the terms. -/
theorem derivedIso_hom_comp_comparison
    (C : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (f : ∀ n : ℤ, Fp.obj (C.X n) ⟶ Fa.obj (C.X n))
    (hf : ∀ n : ℤ, Fp.map (C.d n (n + 1)) ≫ f (n + 1) = f n ≫ Fa.map (C.d n (n + 1)))
    (i : Lp.obj (DerivedCategory.Q.obj C) ≅ La.obj (DerivedCategory.Q.obj C))
    (hi : ∃ (m : ((modulePullback R S φ).mapHomologicalComplex cochain).obj C ⟶
          ((modulePullback R S ψ).mapHomologicalComplex cochain).obj C)
        (_ : ∀ n, HEq (m.f n) (f n))
        (h₁ : IsIso ((ringedToposPullbackCochainComparison R S φ).app C))
        (h₂ : IsIso (DerivedCategory.Q.map m))
        (h₃ : IsIso ((ringedToposPullbackCochainComparison R S ψ).app C)),
      HEq ((ringedToposTotalLeftPullback R S φ).mapIso (Iso.refl (DerivedCategory.Q.obj C)).symm ≪≫
        @asIso _ _ _ _ ((ringedToposPullbackCochainComparison R S φ).app C) h₁ ≪≫
        @asIso _ _ _ _ (DerivedCategory.Q.map m) h₂ ≪≫
        (@asIso _ _ _ _ ((ringedToposPullbackCochainComparison R S ψ).app C) h₃).symm ≪≫
        (ringedToposTotalLeftPullback R S ψ).mapIso (Iso.refl (DerivedCategory.Q.obj C))) i) :
    i.hom ≫ ca C = cp C ≫ DerivedCategory.Q.map (termwiseHom Fp Fa C f hf) := by
  obtain ⟨m, hm, h₁, h₂, h₃, hi⟩ := hi
  subst hFp hFa hLp hLa
  cases eq_of_heq hcp
  cases eq_of_heq hca
  cases eq_of_heq hi
  have h : m = termwiseHom _ _ C f hf := HomologicalComplex.hom_ext _ _ fun n =>
    (eq_of_heq (hm n)).trans (termwiseHom_f _ _ C f hf n).symm
  subst h
  exact conjugate_hom_comp (ringedToposTotalLeftPullback R S φ) (ringedToposTotalLeftPullback R S ψ)
    (X := DerivedCategory.Q.obj C) _ _ _ h₁ h₂ h₃

omit ip in
/-- A map realizing the coinduction adjoint, in terms of the termwise direct image of the termwise
pullback and the counit of the module adjunction. -/
theorem coinductionAdjoint_termwise [(moduleDirectImage φ).Additive]
    (adj : Fp ⊣ moduleDirectImage φ)
    (hadj : HEq (modulePullbackDirectImageAdjunction R S φ) adj)
    {D : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
    {K : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))} {e : DerivedCategory.Q.obj D ≅ K}
    {k : Lp.obj K ⟶ La.obj K}
    {k₀ : (ringedToposTotalLeftPullback R S φ).obj K ⟶ (ringedToposTotalLeftPullback R S ψ).obj K}
    (hk : HEq k₀ k)
    {J : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} {l : K ⟶ DerivedCategory.Q.obj J}
    (hJ : J = ((moduleDirectImage φ).mapHomologicalComplex cochain).obj
      (((modulePullback R S ψ).mapHomologicalComplex cochain).obj D))
    {h : K ⟶ DerivedCategory.Q.obj (((moduleDirectImage φ).mapHomologicalComplex cochain).obj
      (((modulePullback R S ψ).mapHomologicalComplex cochain).obj D))} (hl : HEq l h)
    (hh : (ringedToposTotalLeftPullback R S φ).map h ≫ coinductionCochainEvaluation φ
        (((modulePullback R S ψ).mapHomologicalComplex cochain).obj D) =
      k₀ ≫ (ringedToposTotalLeftPullback R S ψ).map e.inv ≫
        (ringedToposPullbackCochainComparison R S ψ).app D) :
    ∃ hJ : J = ((moduleDirectImage φ).mapHomologicalComplex cochain).obj
        ((Fa.mapHomologicalComplex cochain).obj D),
      Lp.map (l ≫ eqToHom (congrArg DerivedCategory.Q.obj hJ)) ≫
          cp (((moduleDirectImage φ).mapHomologicalComplex cochain).obj
              ((Fa.mapHomologicalComplex cochain).obj D)) ≫
            DerivedCategory.Q.map ((adj.mapHomologicalComplex
              cochain).counit.app ((Fa.mapHomologicalComplex cochain).obj D)) =
        k ≫ La.map e.inv ≫ ca D := by
  subst hFp hFa hLp hLa
  cases eq_of_heq hadj
  cases eq_of_heq hcp
  cases eq_of_heq hca
  cases eq_of_heq hk
  refine ⟨hJ, ?_⟩
  subst hJ
  cases eq_of_heq hl
  rw [eqToHom_refl, Category.comp_id]
  exact hh

end HodgeAtoms
