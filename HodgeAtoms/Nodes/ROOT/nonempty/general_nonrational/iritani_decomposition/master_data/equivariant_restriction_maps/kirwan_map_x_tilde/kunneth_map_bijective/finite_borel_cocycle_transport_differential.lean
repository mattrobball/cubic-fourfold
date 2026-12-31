module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HodgeAtoms

/-- Transport of singular cochains along a continuous map and a ring isomorphism:
evaluate the complex cochain on the projected simplex, apply the ring isomorphism, and
the result commutes with the differential (alternating face sums). -/
@[blueprint "finite_borel_cocycle_transport_differential"]
theorem finiteBorelCocycleTransportDifferential
    (A : Type u) [CommRing A] (e : ℂ ≃+* A)
    {X : TopCat.{u}} {Y : TopCat.{0}} (g : C(↥X, ↥Y)) :
    ∃ transp : ∀ {m : ℕ},
        (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
          ModuleCat.of ℂ ℂ) →
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).X m ⟶
          ModuleCat.of A A),
      (∀ {m : ℕ} (θ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
            ModuleCat.of ℂ ℂ) (σ : (TopCat.toSSet.obj X) _⦋m⦌),
        TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj X) m
            (transp θ) σ =
          e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Y) m
            θ ((Y.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
              (g.comp ((X.toSSetObjEquiv (.op (SimplexCategory.mk m))) σ))))) ∧
      (∀ {m : ℕ} (θ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
            ModuleCat.of ℂ ℂ) (σ : (TopCat.toSSet.obj X) _⦋m + 1⦌),
        TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj X) (m + 1)
            ((((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).d (m + 1) m ≫
              (transp θ))) σ =
          e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Y)
              (m + 1)
            ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).d (m + 1) m ≫ θ))
            ((Y.toSSetObjEquiv (.op (SimplexCategory.mk (m + 1)))).symm
              (g.comp ((X.toSSetObjEquiv (.op (SimplexCategory.mk (m + 1)))) σ))))) ∧
      (∀ {m : ℕ} (θ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
            ModuleCat.of ℂ ℂ),
        ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).d (m + 1) m ≫ θ) = 0 →
          (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).d (m + 1) m ≫
            (transp θ)) = 0)) ∧
      (∀ {m : ℕ} (θ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
            ModuleCat.of ℂ ℂ),
        transp ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).d (m + 1) m ≫
            θ)) =
          (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).d (m + 1) m ≫
            (transp θ))) := by
  -- The projected simplex: compose with `g` at the level of continuous maps.
  let proj : ∀ {m : ℕ}, (TopCat.toSSet.obj X) _⦋m⦌ → (TopCat.toSSet.obj Y) _⦋m⦌ :=
    fun {m} σ => (Y.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
      (g.comp ((X.toSSetObjEquiv (.op (SimplexCategory.mk m))) σ))
  have hproj : ∀ {m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋m⦌),
      proj σ = (Y.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
        (g.comp ((X.toSSetObjEquiv (.op (SimplexCategory.mk m))) σ)) :=
    fun {m} σ => rfl
  -- Projection commutes with faces.
  have hface : ∀ {m : ℕ} (i : Fin (m + 2)) (σ : (TopCat.toSSet.obj X) _⦋m + 1⦌),
      proj ((TopCat.toSSet.obj X).δ i σ) = (TopCat.toSSet.obj Y).δ i (proj σ) := by
    intro m i σ
    apply (Y.toSSetObjEquiv (.op (SimplexCategory.mk m))).injective
    ext z
    simp only [hproj, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
      TopCat.toSSetObjEquiv_δ_apply]
  -- The transported cochain: prescribed values via the values equivalence.
  let transp : ∀ {m : ℕ},
      (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
        ModuleCat.of ℂ ℂ) →
      (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).X m ⟶
        ModuleCat.of A A) :=
    fun {m} θ =>
      (TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj X) m).symm
        (fun σ => e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.toSSet.obj Y) m θ (proj σ)))
  have htransp : ∀ {m : ℕ}
      (θ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
        ModuleCat.of ℂ ℂ) (σ : (TopCat.toSSet.obj X) _⦋m⦌),
      TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj X) m
          (transp θ) σ =
        e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Y) m
          θ (proj σ)) := by
    intro m θ σ
    exact congrFun ((TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
      (TopCat.toSSet.obj X) m).apply_symm_apply
        (fun σ => e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.toSSet.obj Y) m θ (proj σ)))) σ
  -- The differential commutes with transport: alternating face sums.
  have hd : ∀ {m : ℕ}
      (θ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
        ModuleCat.of ℂ ℂ) (σ : (TopCat.toSSet.obj X) _⦋m + 1⦌),
      TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj X) (m + 1)
          ((((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).d (m + 1) m ≫
            (transp θ))) σ =
        e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Y)
            (m + 1)
          ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).d (m + 1) m ≫ θ))
          (proj σ)) := by
    intro m θ σ
    rw [TauCeti.cochainValuesEquiv_d A (ModuleCat.of A A) (TopCat.toSSet.obj X) m
          (transp θ) σ,
        TauCeti.cochainValuesEquiv_d ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Y) m
          θ (proj σ)]
    simp only [htransp, hface, ← map_zsmul, ← map_sum]
  -- Cycles are carried to cycles.
  have hcycle : ∀ {m : ℕ}
      (θ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
        ModuleCat.of ℂ ℂ),
      ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).d (m + 1) m ≫ θ) = 0 →
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).d (m + 1) m ≫
          (transp θ)) = 0) := by
    intro m θ hθ
    have hz : (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj X) (m + 1))
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).d (m + 1) m ≫
          (transp θ)) = 0 := by
      funext σ
      rw [hd θ σ, hθ]
      simp
    have hcongr := congrArg (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
      (TopCat.toSSet.obj X) (m + 1)).symm hz
    simpa using hcongr
  -- Boundaries are carried to boundaries.
  have hboundary : ∀ {m : ℕ}
      (θ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).X m ⟶
        ModuleCat.of ℂ ℂ),
      transp ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).d (m + 1) m ≫
          θ)) =
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).d (m + 1) m ≫
          (transp θ)) := by
    intro m θ
    have heq : (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj X) (m + 1))
        (transp ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℂ ℂ)).d (m + 1) m ≫
          θ))) =
        (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
          (TopCat.toSSet.obj X) (m + 1))
          (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of A A)).d (m + 1) m ≫
            (transp θ)) := by
      funext σ
      rw [htransp, hd θ σ]
    have hcongr := congrArg (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
      (TopCat.toSSet.obj X) (m + 1)).symm heq
    simpa using hcongr
  refine ⟨transp, ?_, ?_, hcycle, hboundary⟩
  · intro m θ σ
    rw [← hproj]
    exact htransp θ σ
  · intro m θ σ
    rw [← hproj]
    exact hd θ σ

end HodgeAtoms
