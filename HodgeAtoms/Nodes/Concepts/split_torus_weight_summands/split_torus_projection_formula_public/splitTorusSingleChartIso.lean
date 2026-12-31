module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_fiber_product_global_functions
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerArbitraryIndex

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- Single-chart algebra: on one affine étale chart, the component of the morphism
out of the free presheaf prescribed by a family of sections is an isomorphism when
the chart evaluation identifies scalars and the family with the Laurent monomials. -/
@[blueprint "split_torus_single_chart_iso"]
theorem splitTorusSingleChartIso {S U : Scheme.{u}} (f : U ⟶ S) [IsAffine U] {r : ℕ}
    (Y : StackOver S)
    {N : SheafOfModules (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))}
    {σ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) → N.sections}
    {V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor}
    {ρ : (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V) ≃+* Γ(U, ⊤)}
    {E : N.val.obj (op V) ≃+
      Scheme.Γ.obj (op (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f))}
    (hsmul : ∀ (a : (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V))
        (x : N.val.obj (op V)),
      E (a • x) =
        (Scheme.Γ.map (pullback.snd (splitTorusOver S (ULift.{u} (Fin r))).X.hom f).op) (ρ a) *
          E x)
    (hmon : ∀ i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)),
      E ((σ i).eval (op V)) =
        (Scheme.Γ.map (pullback.fst (splitTorusOver S (ULift.{u} (Fin r))).X.hom f).op)
          (splitTorusMonomial S (fun j : Fin r => i.down.toAdd j))) :
    IsIso (((PresheafOfModules.toPresheaf
      (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
        (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V)) := by
  classical
  obtain ⟨e, he1, he2⟩ := splitTorusFiberProductGlobalFunctions_tracked (S := S) (U := U) f (r := r)
  have hfΛ : Function.Bijective
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        Multiplicative.toAdd i.down) := by
    constructor
    · intro i j h
      obtain ⟨x⟩ := i
      obtain ⟨y⟩ := j
      exact congrArg ULift.up h
    · intro χ
      exact ⟨ULift.up (Multiplicative.ofAdd χ), rfl⟩
  let eΛ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) ≃
      Multiplicative (Fin r →₀ ℤ) :=
    Equiv.ofBijective _ hfΛ
  have heΛ : ∀ i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)),
      eΛ i = Multiplicative.toAdd i.down := fun i => rfl
  have hsingle : ∀ (i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))) (a),
      e (E (a • (σ i).eval (op V))) =
        MonoidAlgebra.single (Multiplicative.toAdd i.down) (ρ a) := by
    intro i a
    rw [hsmul, hmon i, map_mul, he2, he1]
    have hidx : Multiplicative.ofAdd
        (Finsupp.equivFunOnFinite.symm (fun j : Fin r => i.down.toAdd j)) =
        Multiplicative.toAdd i.down := by
      have h1 : Finsupp.equivFunOnFinite.symm (fun j : Fin r => i.down.toAdd j) =
          Multiplicative.toAdd (Multiplicative.toAdd i.down) := by
        ext j
        rfl
      rw [h1]
      exact ofAdd_toAdd _
    rw [hidx, MonoidAlgebra.single_mul_single]
    simp
  have hφ : ∀ c : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
        ((ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V)),
      ConcreteCategory.hom (((PresheafOfModules.toPresheaf
        (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
          (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V)) c =
        Finsupp.linearCombination _ (fun i => (σ i).eval (op V)) c := by
    intro c
    exact Stacks.PresheafOfModules.freeConstDesc_app_apply σ (op V) c
  have hΨf : Function.Bijective (fun c : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
        ((ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V)) =>
      Finsupp.mapRange ρ (map_zero ρ) (Finsupp.equivMapDomain eΛ c)) := by
    have hρ : ∀ z : Multiplicative (Fin r →₀ ℤ) →₀
          ((ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V)),
        Finsupp.mapRange ρ.symm (map_zero ρ.symm) (Finsupp.mapRange ρ (map_zero ρ) z) = z := by
      intro z
      ext i
      simp only [Finsupp.mapRange_apply, RingEquiv.symm_apply_apply]
    have hρ' : ∀ z : Multiplicative (Fin r →₀ ℤ) →₀ Γ(U, ⊤),
        Finsupp.mapRange ρ (map_zero ρ) (Finsupp.mapRange ρ.symm (map_zero ρ.symm) z) = z := by
      intro z
      ext i
      simp only [Finsupp.mapRange_apply]
      exact ρ.apply_symm_apply _
    have hdom : ∀ z : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
          ((ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V)),
        Finsupp.equivMapDomain eΛ.symm (Finsupp.equivMapDomain eΛ z) = z := by
      intro z
      rw [← Finsupp.equivMapDomain_trans]
      simp
    have hdom' : ∀ z : Multiplicative (Fin r →₀ ℤ) →₀
          ((ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V)),
        Finsupp.equivMapDomain eΛ (Finsupp.equivMapDomain eΛ.symm z) = z := by
      intro z
      rw [← Finsupp.equivMapDomain_trans]
      simp
    constructor
    · intro x y hxy
      have h1 := congrArg (Finsupp.mapRange ρ.symm (map_zero ρ.symm)) hxy
      rw [hρ, hρ] at h1
      have h2 := congrArg (Finsupp.equivMapDomain eΛ.symm) h1
      rw [hdom, hdom] at h2
      exact h2
    · intro y
      refine ⟨Finsupp.equivMapDomain eΛ.symm
        (Finsupp.mapRange ρ.symm (map_zero ρ.symm) y), ?_⟩
      show Finsupp.mapRange ρ (map_zero ρ) (Finsupp.equivMapDomain eΛ
        (Finsupp.equivMapDomain eΛ.symm (Finsupp.mapRange ρ.symm (map_zero ρ.symm) y))) = y
      rw [hdom', hρ']
  have hΨ : Function.Bijective (fun c : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
        ((ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V)) =>
      MonoidAlgebra.ofCoeff (Finsupp.mapRange ρ (map_zero ρ) (Finsupp.equivMapDomain eΛ c))) :=
    MonoidAlgebra.coeffEquiv.symm.bijective.comp hΨf
  have hmain : ∀ c : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
        ((ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V)),
      e (E (ConcreteCategory.hom (((PresheafOfModules.toPresheaf
        (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
          (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V)) c)) =
        MonoidAlgebra.ofCoeff (Finsupp.mapRange ρ (map_zero ρ) (Finsupp.equivMapDomain eΛ c)) := by
    intro c
    refine Finsupp.induction c ?_ ?_
    · rw [hφ 0]
      simp
    · intro i a c _ _ ih
      calc e (E (ConcreteCategory.hom (((PresheafOfModules.toPresheaf
              (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
                (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V))
            (Finsupp.single i a + c)))
          = e (E (a • (σ i).eval (op V))) +
              e (E (ConcreteCategory.hom (((PresheafOfModules.toPresheaf
                (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
                  (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V)) c)) := by
            rw [hφ (Finsupp.single i a + c)]
            simp only [map_add, Finsupp.linearCombination_single, ← hφ c]
        _ = MonoidAlgebra.single (Multiplicative.toAdd i.down) (ρ a) +
              MonoidAlgebra.ofCoeff (Finsupp.mapRange ρ (map_zero ρ) (Finsupp.equivMapDomain eΛ c)) := by
            rw [hsingle i a, ih]
        _ = MonoidAlgebra.ofCoeff (Finsupp.mapRange ρ (map_zero ρ)
              (Finsupp.equivMapDomain eΛ (Finsupp.single i a + c))) := by
            simp only [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_add,
              Finsupp.mapRange_add', Finsupp.mapDomain_single, Finsupp.mapRange_single, heΛ,
              MonoidAlgebra.ofCoeff_add, MonoidAlgebra.ofCoeff_single]
  have hbij : Function.Bijective (ConcreteCategory.hom (((PresheafOfModules.toPresheaf
      (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
        (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V))) := by
    have heq : ∀ c : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
          ((ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V)),
        ConcreteCategory.hom (((PresheafOfModules.toPresheaf
          (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
            (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V)) c =
          E.symm (e.symm (MonoidAlgebra.ofCoeff (Finsupp.mapRange ρ (map_zero ρ)
            (Finsupp.equivMapDomain eΛ c)))) := by
      intro c
      calc ConcreteCategory.hom (((PresheafOfModules.toPresheaf
              (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
                (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V)) c
          = E.symm (e.symm (e (E (ConcreteCategory.hom (((PresheafOfModules.toPresheaf
              (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
                (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V)) c)))) := by
            simp
        _ = E.symm (e.symm (MonoidAlgebra.ofCoeff (Finsupp.mapRange ρ (map_zero ρ)
              (Finsupp.equivMapDomain eΛ c)))) := by
            rw [hmain c]
    rw [funext heq]
    exact (E.symm.toEquiv.bijective).comp ((e.symm.toEquiv.bijective).comp hΨ)
  exact (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr hbij

end HodgeAtoms
