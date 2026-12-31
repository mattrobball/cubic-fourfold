module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import StacksFrontier.AlgebraicGeometry.Perfect.Approximation.OpenSubscheme

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- A short exact quotient supported on a single invertible differential is acyclic. -/
theorem smoothAtlasFaceQuasiIso {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex (CochainComplex C ℤ))
    (hs : ∀ i, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).ShortExact)
    (hout : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (S.X₃.X i))
    (hd : IsIso (S.X₃.d 0 1)) : QuasiIso S.f := by
  apply ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mpr hs).quasiIso_f_iff.mpr
  intro i
  by_cases h : i = 0
  · subst i
    rw [S.X₃.exactAt_iff' (-1) 0 1 (by simp) (by simp)]
    apply (ShortComplex.exact_iff_mono _ (hout (-1) (by decide) (by decide) |>.eq_of_src _ _)).mpr
    exact (inferInstance : Mono (S.X₃.d 0 1))
  by_cases h' : i = 1
  · subst i
    rw [S.X₃.exactAt_iff' (0) 1 2 (by simp) (by simp)]
    apply (ShortComplex.exact_iff_epi _ (hout 2 (by decide) (by decide) |>.eq_of_tgt _ _)).mpr
    exact (inferInstance : Epi (S.X₃.d 0 1))
  exact HomologicalComplex.ExactAt.of_isZero (hout i h h')

/-- Test the face comparison on the two terms of the canonical truncation and
on the differential of the quotient. -/
theorem smoothAtlasFaceTruncatedQuasiIso
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {P Q : C ⥤ D} [P.Additive] [Q.Additive] (τ : P ⟶ Q) (K : CochainComplex C ℤ)
    (h₀ : Mono (τ.app (((K.truncLE 1).truncGE 0).X 0)))
    (h₁ : Mono (τ.app (((K.truncLE 1).truncGE 0).X 1)))
    (hd : IsIso ((cokernel ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
      ((K.truncLE 1).truncGE 0))).d 0 1)) :
    QuasiIso ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app ((K.truncLE 1).truncGE 0)) := by
  let L := (K.truncLE 1).truncGE 0
  let f := (τ.mapHomologicalComplex (ComplexShape.up ℤ)).app L
  have hz (i : ℤ) (hi : i ≠ 0) (hi' : i ≠ 1) : IsZero (L.X i) := by
    by_cases hn : i < 0
    · exact L.isZero_of_isStrictlyGE 0 i hn
    exact IsZero.of_iso ((K.truncLE 1).isZero_of_isStrictlyLE 1 i (by omega))
      ((K.truncLE 1).truncGEXIso 0 i (by omega))
  have : Mono f := by
    apply HomologicalComplex.mono_of_mono_f
    intro i
    by_cases h : i = 0
    · subst i
      exact h₀
    by_cases h' : i = 1
    · subst i
      exact h₁
    exact (P.map_isZero (hz i h h')).mono (τ.app (L.X i))
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact :=
    ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel (cokernelIsCokernel f)) (inferInstanceAs (Mono f))
      (inferInstanceAs (Epi (cokernel.π f)))
  apply smoothAtlasFaceQuasiIso S
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hs) _ hd
  intro i hi hi'
  exact IsZero.of_epi ((cokernel.π f).f i) (Q.map_isZero (hz i hi hi'))

/-- An exact-functor comparison that is a quasi-isomorphism on a complex
is invertible on every derived cohomology object of that complex. -/
theorem smoothAtlasFaceHomology
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {P Q : C ⥤ D} [P.Additive] [Q.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (τ : P ⟶ Q) (K : CochainComplex C ℤ) (i : ℤ)
    (h : QuasiIso ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app K)) :
    IsIso (τ.app ((DerivedCategory.homologyFunctor C i).obj (DerivedCategory.Q.obj K))) := by
  have hd : IsIso ((τ.mapDerivedCategory).app (DerivedCategory.Q.obj K)) := by
    rw [NatTrans.mapDerivedCategory_app_Q_obj]
    infer_instance
  have heq := Stacks.CategoryTheory.NatTrans.mapDerivedCategory_homology τ i
    (DerivedCategory.Q.obj K)
  let e := (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso P i).app
    (DerivedCategory.Q.obj K)
  refine @IsIso.of_isIso_comp_left _ _ _ _ _ e.hom (τ.app _) (by infer_instance) ?_
  change IsIso ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso P i).hom.app
    (DerivedCategory.Q.obj K) ≫ τ.app _)
  rw [← heq]
  infer_instance

end HodgeAtoms.Stack
