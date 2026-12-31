module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.open_extension.module_hom_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.open_extension.homology_restriction
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.Algebra.Homology.DerivedCategory.InjectiveRepresents

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "Ls[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
local notation "H0[" X "]" => DerivedCategory.homologyFunctor (Scheme.Modules X) 0
local notation "J0[" X "]" => DerivedCategory.singleFunctor (Scheme.Modules X) 0

open Scheme.Modules (pullbackComp derivedPullbackComp restrictFunctor restrictFunctorComp
  restrictFunctorIsoPullback)

/-- Maps between an object in degrees at most zero and one in degree zero are determined on
cohomology in degree zero. -/
private theorem hom_ext_homologyZero {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {X Z : DerivedCategory A} [X.IsLE 0] [Z.IsLE 0] [Z.IsGE 0] {f g : X ⟶ Z}
    (h : (DerivedCategory.homologyFunctor A 0).map f = (DerivedCategory.homologyFunctor A 0).map g) :
    f = g := by
  rw [← cancel_mono (DerivedCategory.isoSingleFunctorHomology Z 0).hom]
  apply DerivedCategory.hom_ext_of_isLE
  rw [Functor.map_comp, Functor.map_comp, h]

/-- The chase showing that the maps on degree zero cohomology are compatible with restriction. -/
private theorem compat_chase {A B : Type*} [Category* A] [Category* B] (R : B ⥤ A)
    {h₀ h₁ h₂ h₃ m₀ n₀ n₁ : A} {b₀ b₁ b₂ b₃ b₄ : B}
    (βE : h₀ ⟶ R.obj b₀) (cM : m₀ ⟶ R.obj b₁) (β0 : b₀ ⟶ b₁) (β0' : b₁ ⟶ b₀)
    (hβ : β0 ≫ β0' = 𝟙 _)
    (d : h₀ ⟶ h₁) (β1 : h₁ ⟶ m₀) (β1' : m₀ ⟶ h₁) (hβ1 : β1 ≫ β1' = 𝟙 _)
    (ψ : b₀ ⟶ b₂) (β2 : b₂ ⟶ b₃) (hj : b₃ ⟶ b₄)
    (Hψ : h₀ ⟶ h₂) (βN : h₂ ⟶ R.obj b₂) (dN : h₂ ⟶ h₃) (ψ' : h₁ ⟶ h₃)
    (β3 : h₃ ⟶ n₀) (hj' : n₀ ⟶ n₁) (cH : n₀ ⟶ R.obj b₃) (cN : n₁ ⟶ R.obj b₄)
    [Epi (d ≫ β1)]
    (h1 : d ≫ β1 ≫ cM = βE ≫ R.map β0) (h2 : dN ≫ β3 ≫ cH = βN ≫ R.map β2)
    (h3 : Hψ ≫ βN = βE ≫ R.map ψ) (h4 : Hψ ≫ dN = d ≫ ψ')
    (h5 : hj' ≫ cN = cH ≫ R.map hj) :
    cM ≫ R.map (β0' ≫ ψ ≫ β2 ≫ hj) = (β1' ≫ ψ' ≫ β3 ≫ hj') ≫ cN := by
  rw [← cancel_epi (d ≫ β1)]
  have e1 : (d ≫ β1) ≫ cM ≫ R.map (β0' ≫ ψ ≫ β2 ≫ hj) =
      βE ≫ R.map ψ ≫ R.map β2 ≫ R.map hj := by
    calc (d ≫ β1) ≫ cM ≫ R.map (β0' ≫ ψ ≫ β2 ≫ hj)
        = (d ≫ β1 ≫ cM) ≫ R.map (β0' ≫ ψ ≫ β2 ≫ hj) := by simp only [Category.assoc]
      _ = βE ≫ R.map ((β0 ≫ β0') ≫ ψ ≫ β2 ≫ hj) := by
          rw [h1]; simp only [Category.assoc, Functor.map_comp]
      _ = _ := by rw [hβ, Category.id_comp]; simp only [Functor.map_comp]
  have e2 : (d ≫ β1) ≫ (β1' ≫ ψ' ≫ β3 ≫ hj') ≫ cN = d ≫ (β1 ≫ β1') ≫ ψ' ≫ β3 ≫ hj' ≫ cN := by
    simp only [Category.assoc]
  rw [e1, e2, hβ1, Category.id_comp, h5, ← reassoc_of% h4, reassoc_of% h2, reassoc_of% h3]

/-- Maps from a complex in degrees at most zero to a module in degree zero, given on the affine
opens of a scheme and compatible with restriction, glue. -/
theorem existsUnique_hom_derivedPullback_of_affine {T : Scheme.{u}}
    (E : DerivedCategory T.Modules) [E.IsLE 0] (N : T.Modules)
    (ψ : ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] [IsAffine U],
      Ls[j].obj E ⟶ Ls[j].obj (J0[T].obj N))
    (hψ : ∀ {V U : Scheme.{u}} (i : V ⟶ U) (j : U ⟶ T) [IsOpenImmersion i] [IsOpenImmersion j]
      [IsAffine V] [IsAffine U],
      Ls[i].map (ψ j) ≫ (derivedPullbackComp i j).hom.app (J0[T].obj N) =
        (derivedPullbackComp i j).hom.app E ≫ ψ (i ≫ j)) :
    ∃! τ : E ⟶ J0[T].obj N, ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] [IsAffine U],
      Ls[j].map τ = ψ j := by
  obtain ⟨β, hβ⟩ := exists_homology_derivedPullback_restrict.{u} 0
  let HJ : ∀ X : Scheme.{u}, J0[X] ⋙ H0[X] ≅ 𝟭 _ := fun X =>
    DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0
  let q : ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j],
      (Ls[j].obj E ⟶ Ls[j].obj (J0[T].obj N)) →
        ((restrictFunctor j).obj (H0[T].obj E) ⟶ (restrictFunctor j).obj N) := fun {U} j _ φ =>
    (β j).inv.app E ≫ H0[U].map φ ≫ (β j).hom.app (J0[T].obj N) ≫
      (restrictFunctor j).map ((HJ T).hom.app N)
  have hq : ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] (τ : E ⟶ J0[T].obj N),
      q j (Ls[j].map τ) = (restrictFunctor j).map (H0[T].map τ ≫ (HJ T).hom.app N) := by
    intro U j _ τ
    have hn := (β j).hom.naturality τ
    have hn' : (β j).inv.app E ≫ H0[U].map (Ls[j].map τ) ≫ (β j).hom.app (J0[T].obj N) =
        (restrictFunctor j).map (H0[T].map τ) := by
      have hn2 : H0[U].map (Ls[j].map τ) ≫ (β j).hom.app (J0[T].obj N) =
          (β j).hom.app E ≫ (restrictFunctor j).map (H0[T].map τ) := hn
      rw [hn2]
      exact (β j).inv_hom_id_app_assoc E _
    calc q j (Ls[j].map τ) = ((β j).inv.app E ≫ H0[U].map (Ls[j].map τ) ≫
          (β j).hom.app (J0[T].obj N)) ≫ (restrictFunctor j).map ((HJ T).hom.app N) := by
          simp only [q, Category.assoc]
      _ = _ := by rw [hn', Functor.map_comp]
  have hinj : ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]
      (φ φ' : Ls[j].obj E ⟶ Ls[j].obj (J0[T].obj N)), q j φ = q j φ' → φ = φ' := by
    intro U j _ φ φ' h
    have := isLE_derivedPullback_openImmersion j E 0
    have := isLE_derivedPullback_openImmersion j (J0[T].obj N) 0
    have := isGE_derivedPullback_openImmersion j (J0[T].obj N) 0
    apply hom_ext_homologyZero
    have h1 := (cancel_epi _).mp h
    have h2 : H0[U].map φ ≫ ((β j).hom.app (J0[T].obj N) ≫
        (restrictFunctor j).map ((HJ T).hom.app N)) = H0[U].map φ' ≫
          ((β j).hom.app (J0[T].obj N) ≫ (restrictFunctor j).map ((HJ T).hom.app N)) := h1
    exact (cancel_mono _).mp h2
  obtain ⟨m, hm, hmu⟩ := existsUnique_hom_restrict_of_affine (H0[T].obj E) N
    (fun {U} j _ _ => q j (ψ j)) (fun {V U} i j _ _ _ _ => by
      have hE : (H0[V].map ((derivedPullbackComp i j).hom.app E) ≫ (β (i ≫ j)).hom.app E) ≫
          (restrictFunctorComp i j).hom.app (H0[T].obj E) =
          (β i).hom.app (Ls[j].obj E) ≫ (restrictFunctor i).map ((β j).hom.app E) := by
        rw [Category.assoc]; exact hβ i j E
      exact compat_chase (restrictFunctor i)
        ((β i).hom.app (Ls[j].obj E)) ((restrictFunctorComp i j).hom.app (H0[T].obj E))
        ((β j).hom.app E) ((β j).inv.app E) ((β j).hom_inv_id_app E)
        (H0[V].map ((derivedPullbackComp i j).hom.app E))
        ((β (i ≫ j)).hom.app E) ((β (i ≫ j)).inv.app E) ((β (i ≫ j)).hom_inv_id_app E)
        (H0[U].map (ψ j)) ((β j).hom.app (J0[T].obj N))
        ((restrictFunctor j).map ((HJ T).hom.app N))
        (H0[V].map (Ls[i].map (ψ j))) ((β i).hom.app (Ls[j].obj (J0[T].obj N)))
        (H0[V].map ((derivedPullbackComp i j).hom.app (J0[T].obj N))) (H0[V].map (ψ (i ≫ j)))
        ((β (i ≫ j)).hom.app (J0[T].obj N)) ((restrictFunctor (i ≫ j)).map ((HJ T).hom.app N))
        ((restrictFunctorComp i j).hom.app (H0[T].obj (J0[T].obj N)))
        ((restrictFunctorComp i j).hom.app N)
        (hβ i j E) (hβ i j (J0[T].obj N)) ((β i).hom.naturality (ψ j))
        (by rw [← Functor.map_comp, ← Functor.map_comp, hψ i j])
        ((restrictFunctorComp i j).hom.naturality ((HJ T).hom.app N)))
  obtain ⟨τ, hτ⟩ := (Stacks.DerivedCategory.bijective_homologyToSingle_of_isLE E N 0).2 m
  have hτ' : H0[T].map τ ≫ (HJ T).hom.app N = m := hτ
  refine ⟨τ, fun {U} j _ _ => hinj j _ _ ?_, fun τ' h' => ?_⟩
  · rw [hq, hτ']; exact hm j
  · refine (Stacks.DerivedCategory.bijective_homologyToSingle_of_isLE E N 0).1 ?_
    refine Eq.trans ?_ hτ.symm
    refine hmu _ fun {U} j _ _ => ?_
    exact (hq j τ').symm.trans (congrArg (q j) (h' j))

end HodgeAtoms
