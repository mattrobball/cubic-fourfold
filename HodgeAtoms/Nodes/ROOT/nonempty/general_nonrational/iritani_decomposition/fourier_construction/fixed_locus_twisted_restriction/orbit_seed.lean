module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_pull
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false

/-- In the initial family there are no node terms. The prescribed isomorphism
on sections determines the restriction and keeps every marked evaluation. -/
theorem bigJFixed_orbit_seed {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (Y : SmoothProjectiveComplexVariety) (k : ℕ) (m : Fin 1 → ℕ)
    (u : Fin 0 ↪ Fin (m 0)) (v : ∀ w : Fin 0, Fin (m w.succ))
    (c : Fin k → Fin 1) (a : ∀ j, Fin (m (c j)))
    (ρ : Fin k → Fin (m 0))
    (hρ : ∀ l, (⟨c l,a l⟩ : Σ i, Fin (m i)) = ⟨0,ρ l⟩) :
    let I := StackInGroupoids.Hom Q.X (schemeStack Y.scheme)
    ∀ (T : I → D[Q.X]) (y : ∀ i, Fin (m i) → I) (z : Fin k → I)
      (A : D[Q.X]) (B : Fin 1 → D[Q.X])
      (w : ∀ i (s : I), Cell(Q.X,schemeStack Y.scheme;z i,s) → (A ⟶ T s))
      (b : ∀ i j (s : I), Cell(Q.X,schemeStack Y.scheme;y i j,s) → (B i ⟶ T s))
      (t : Fin 0 → I)
      (L : ∀ j, Cell(Q.X,schemeStack Y.scheme;y 0 (u j),t j))
      (R : ∀ j, Cell(Q.X,schemeStack Y.scheme;y j.succ (v j),t j))
      (x : A ⟶ A) (d : ∀ i, B i ⟶ B i) (opZ : ∀ j, T (t j) ⟶ T (t j))
      (i : A ≅ B 0),
    x ≫ i.hom = i.hom ≫ d 0 →
    (∀ l s (ε : Cell(Q.X,schemeStack Y.scheme;z l,s))
      (η : Cell(Q.X,schemeStack Y.scheme;y 0 (ρ l),s)), w l s ε = i.hom ≫ b 0 (ρ l) s η) →
    ∃ r : ∀ j, A ⟶ B j, bigJFixed_equivariant_normalization B (fun j => T (t j)) x d opZ r
      (fun j => b 0 (u j) (t j) (L j)) (fun j => b j.succ (v j) (t j) (R j)) ∧
      ∀ l s (ε : Cell(Q.X,schemeStack Y.scheme;z l,s))
        (η : Cell(Q.X,schemeStack Y.scheme;y (c l) (a l),s)),
        w l s ε = r (c l) ≫ b (c l) (a l) s η := by
  intro I T y z A B w b t L R x d opZ i comm hi
  let r : ∀ j, A ⟶ B j := Fin.cases (motive := fun j => A ⟶ B j) i.hom (fun j => j.elim0)
  have hr : r 0 = i.hom := rfl
  refine ⟨r,bigJFixed_equivariant_base B (fun j => T (t j)) x d opZ r _ _
    (by rw [hr]; infer_instance) (by rw [hr]; exact comm),?_⟩
  intro l s ε
  let P := fun q : Σ i, Fin (m i) =>
    ∀ η : Cell(Q.X,schemeStack Y.scheme; y q.1 q.2,s), w l s ε = r q.1 ≫ b q.1 q.2 s η
  change P ⟨c l,a l⟩
  rw [hρ]
  change ∀ η : Cell(Q.X,schemeStack Y.scheme; y 0 (ρ l),s), w l s ε = r 0 ≫ b 0 (ρ l) s η
  intro η
  rw [hr]
  exact hi l s ε η

end HodgeAtoms.Stack
