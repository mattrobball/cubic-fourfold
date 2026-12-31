module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange.api

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- The degree-zero part of the extended augmentation of the Koszul complex. -/
theorem koszulAugmentation_extend_zero {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    let δ := dotProductEquiv A (Fin c) r
    let e := ComplexShape.embeddingDownNat
    ((TauCeti.koszulComplex δ).extendXIso e (i := 0) (i' := 0) rfl).inv ≫
        ((e.extendFunctor (ModuleCat.{u} A)).map (koszulAugmentationChainMap A (Fin c → A) δ) ≫
          (HomologicalComplex.extendSingleIso e (ModuleCat.of A (ULift.{u}
            (A ⧸ Ideal.span (Set.range δ)))) 0 0 rfl).hom).f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom =
      (koszulAugmentationChainMap A (Fin c → A) δ).f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom := by
  intro δ e
  simp [HomologicalComplex.extendMap_f _ e (i := 0) (i' := 0) rfl,
    HomologicalComplex.extendSingleIso_hom_f e _ 0 0 rfl]

/-- The map of Koszul complexes attached to a ring map is compatible with the augmentations. -/
theorem koszulRingMap_augmentation {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') {c : ℕ}
    (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (ψ : TauCeti.koszulComplex (dotProductEquiv A (Fin c) r) ⟶
        ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (TauCeti.koszulComplex (dotProductEquiv A' (Fin c) (φ ∘ r))))
    (hψ : ∀ (n : ℕ) (v : Fin n → Fin c → A), (ψ.f n).hom (exteriorPower.ιMulti A n v) =
          (exteriorPower.ιMulti A' n (fun i => φ ∘ v i) : ⋀[A']^n (Fin c → A'))) :
    ψ.f 0 ≫ (ModuleCat.restrictScalars φ).map
        ((koszulAugmentationChainMap A' (Fin c → A') (dotProductEquiv A' (Fin c) (φ ∘ r))).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom) =
      ((koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) r)).f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom) ≫
          quotientSpanRestrictLinear φ _ _ hI := by
  have aug {R : Type u} [CommRing R] (δ : Module.Dual R (Fin c → R)) (v : Fin 0 → Fin c → R) :
      ((koszulAugmentationChainMap R (Fin c → R) δ).f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom).hom
          (exteriorPower.ιMulti R 0 v) = ULift.up 1 := by
    apply ULift.ext
    refine (koszulAugmentationChainMap_f_zero_down_apply R (Fin c → R) δ _).trans ?_
    rw [koszulDegreeZeroAugmentation_def]
    simp [ExteriorAlgebra.ιMulti_zero_apply]
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  refine (congrArg (((koszulAugmentationChainMap A' (Fin c → A')
    (dotProductEquiv A' (Fin c) (φ ∘ r))).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom).hom) (hψ 0 v)).trans ?_
  refine (aug _ _).trans ?_
  refine Eq.trans ?_ (congrArg (quotientSpanRestrictLinear φ _ _ hI).hom (aug _ v)).symm
  refine Eq.trans ?_ (quotientSpanRestrictLinear_apply φ _ _ hI _).symm
  exact congrArg ULift.up (map_one (Ideal.quotientMap _ φ hI)).symm

/-- A map out of the top exterior power over `A` followed by a map to an `A'`-module agrees with the
map out of the top exterior power over `A'` when they agree on the wedge of the standard basis. -/
theorem koszulRingMap_top {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') {c : ℕ}
    (r : Fin c → A)
    (ψ : TauCeti.koszulComplex (dotProductEquiv A (Fin c) r) ⟶
        ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (TauCeti.koszulComplex (dotProductEquiv A' (Fin c) (φ ∘ r))))
    (hψ : ∀ (n : ℕ) (v : Fin n → Fin c → A), (ψ.f n).hom (exteriorPower.ιMulti A n v) =
          (exteriorPower.ιMulti A' n (fun i => φ ∘ v i) : ⋀[A']^n (Fin c → A')))
    {T : ModuleCat.{u} A} {T' : ModuleCat.{u} A'} (u : T ⟶ (ModuleCat.restrictScalars φ).obj T')
    (p : (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).X c ⟶ T)
    (p' : (TauCeti.koszulComplex (dotProductEquiv A' (Fin c) (φ ∘ r))).X c ⟶ T')
    (h : u.hom (p.hom (exteriorPower.ιMulti A c (fun j => Pi.single j 1))) =
      p'.hom (exteriorPower.ιMulti A' c (fun j => Pi.single j 1))) :
    ψ.f c ≫ (ModuleCat.restrictScalars φ).map p' = p ≫ u := by
  have he : (fun i : Fin c => φ ∘ (Pi.single i 1 : Fin c → A)) = fun i => Pi.single i 1 := by
    funext i k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  refine Module.Basis.ext_alternating (Pi.basisFun A (Fin c)) fun σ hσ => ?_
  let τ : Equiv.Perm (Fin c) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  have hv : (fun i => Pi.basisFun A (Fin c) (σ i)) =
      (fun j : Fin c => (Pi.single j 1 : Fin c → A)) ∘ τ := by
    funext i
    exact Pi.basisFun_apply A (Fin c) (σ i)
  rw [hv]
  refine (AlternatingMap.map_perm _ _ τ).trans (Eq.trans (congrArg _ ?_)
    (AlternatingMap.map_perm _ _ τ).symm)
  refine Eq.trans (congrArg p'.hom ((hψ c _).trans ?_)) h.symm
  exact congrArg (exteriorPower.ιMulti A' c) he

end HodgeAtoms
