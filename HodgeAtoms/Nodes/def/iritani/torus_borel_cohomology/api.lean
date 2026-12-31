module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A class of torus-equivariant Borel cohomology is compatible with restriction to smaller
finite models. -/
@[blueprint "HodgeAtoms.torusBorelCohomology_pullback_inclusion"]
theorem torusBorelCohomology_pullback_inclusion {ι Y : Type} [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] (x : torusBorelCohomology ι Y) {n m : ℕ} (h : n ≤ m) :
    ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y h).hom (x.val m) = x.val n :=
  x.property.1 n m h

/-- Membership in torus-equivariant Borel cohomology: compatibility under restriction to smaller
models and a uniform degree bound. -/
@[blueprint "HodgeAtoms.mem_torusBorelCohomology_iff"]
theorem mem_torusBorelCohomology_iff {ι Y : Type} [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    (x : ∀ n : ℕ, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) :
    x ∈ torusBorelCohomology ι Y ↔ (∀ n m (h : n ≤ m),
      ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y h).hom (x m) = x n) ∧
      ∃ N : ℕ, ∀ n k, N < k → (x n) k = 0 :=
  Iff.rfl

/-- The inclusion of finite torus Borel models pads every vector of the family by zero. -/
@[blueprint "HodgeAtoms.torusBorelInclusion_mk"]
theorem torusBorelInclusion_mk {ι Y : Type} [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    {n m : ℕ} (h : n ≤ m) (v : TorusVectors ι n) (y : Y) :
    (torusBorelInclusion ι Y h).hom (TauCeti.BalancedProduct.mk (ι → ℂˣ) v y) =
      TauCeti.BalancedProduct.mk (ι → ℂˣ) (E := TorusVectors ι m)
        (fun i => padNonzero h (v i)) y :=
  (rfl)

/-- The map of finite torus Borel models induced by equivariant maps sends a represented class
to the class of the represented images. -/
@[blueprint "HodgeAtoms.torusBorelDescend_mk"]
theorem torusBorelDescend_mk {ι κ Y Z : Type} [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z] (φ : (ι → ℂˣ) →* (κ → ℂˣ)) {n m : ℕ}
    (e : C(TorusVectors ι n, TorusVectors κ m))
    (he : ∀ t v, e (t • v) = φ t • e v) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) (v : TorusVectors ι n) (y : Y) :
    (torusBorelDescend φ e he f hf).hom (TauCeti.BalancedProduct.mk (ι → ℂˣ) v y) =
      TauCeti.BalancedProduct.mk (κ → ℂˣ) (e v) (f y) := by
  simp only [torusBorelDescend, TopCat.hom_ofHom, ContinuousMap.coe_mk]
  rfl

/-- Composites of maps of finite torus Borel models apply on represented classes by composing
the vector and space maps. -/
@[blueprint "HodgeAtoms.torusBorelDescend_comp_mk"]
theorem torusBorelDescend_comp_mk {ι κ μ Y Z W : Type} [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z] [TopologicalSpace W]
    [MulAction (μ → ℂˣ) W] (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ))
    {n m l : ℕ} (e₁ : C(TorusVectors ι n, TorusVectors κ m))
    (he₁ : ∀ t v, e₁ (t • v) = φ₁ t • e₁ v) (e₂ : C(TorusVectors κ m, TorusVectors μ l))
    (he₂ : ∀ t v, e₂ (t • v) = φ₂ t • e₂ v) (f₁ : C(Y, Z))
    (hf₁ : ∀ (t : ι → ℂˣ) (y : Y), f₁ (t • y) = φ₁ t • f₁ y) (f₂ : C(Z, W))
    (hf₂ : ∀ (t : κ → ℂˣ) (z : Z), f₂ (t • z) = φ₂ t • f₂ z) (v : TorusVectors ι n) (y : Y) :
    ((torusBorelDescend φ₁ e₁ he₁ f₁ hf₁) ≫ (torusBorelDescend φ₂ e₂ he₂ f₂ hf₂)).hom
        (TauCeti.BalancedProduct.mk (ι → ℂˣ) v y) =
      TauCeti.BalancedProduct.mk (μ → ℂˣ) (e₂ (e₁ v)) (f₂ (f₁ y)) := by
  change (torusBorelDescend φ₂ e₂ he₂ f₂ hf₂).hom
      ((torusBorelDescend φ₁ e₁ he₁ f₁ hf₁).hom (TauCeti.BalancedProduct.mk (ι → ℂˣ) v y)) = _
  rw [torusBorelDescend_mk, torusBorelDescend_mk]

/-- Inclusions of finite torus Borel models compose. -/
@[blueprint "HodgeAtoms.torusBorelInclusion_comp"]
theorem torusBorelInclusion_comp {ι Y : Type} [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) :
    torusBorelInclusion ι Y h ≫ torusBorelInclusion ι Y h' =
      torusBorelInclusion ι Y (h.trans h') := by
  ext p
  induction p using TauCeti.BalancedProduct.ind with
  | h v y =>
    change (torusBorelInclusion ι Y h').hom ((torusBorelInclusion ι Y h).hom
      (TauCeti.BalancedProduct.mk (ι → ℂˣ) v y)) = _
    rw [torusBorelInclusion_mk h v y]
    refine (torusBorelInclusion_mk h' _ y).trans
      (Eq.trans ?_ (torusBorelInclusion_mk (h.trans h') v y).symm)
    congr 1
    funext i
    apply Subtype.ext
    funext j
    rw [padNonzero_apply, padNonzero_apply]
    by_cases hj : j.val < n + 1
    · rw [dite_eq_left (show j.val < m + 1 by omega), dite_eq_left hj]
      erw [padNonzero_apply, dite_eq_left hj]
    · rw [dite_eq_right hj]
      by_cases hj' : j.val < m + 1
      · rw [dite_eq_left hj']
        erw [padNonzero_apply, dite_eq_right hj]
      · rw [dite_eq_right hj']

/-- The coordinatewise torus action on vector families applies coordinatewise. -/
@[blueprint "HodgeAtoms.torusVectors_smul_apply"]
theorem torusVectors_smul_apply {ι : Type} (n : ℕ) (t : ι → ℂˣ) (v : TorusVectors ι n) (i : ι) :
    (t • v) i = t i • v i := by
  rfl

end HodgeAtoms
