module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.bundle_summand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id

/-! # Descent of a summand of a descended bundle -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Let a bundle `E` on a covering atlas be a direct summand of a bundle `E'` which descends to
the target with its cell map. If the cell map of `E'` commutes with the projector and restricts to
`c` on `E`, then `E` descends with the cell map `c`. -/
theorem exists_bundle_of_summand_descent {F Q P : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom F Q) (p : StackInGroupoids.Hom P F)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t)
    (cart : IsTwoCartesianWithCell (F := F) (X := Q) (F' := P) (X' := F) t t p p cell)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck) (f : (map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (E E' : StackFiniteLocallyFreeModule F) (i : E.carrier ⟶ E'.carrier)
    (q : E'.carrier ⟶ E.carrier) (hi : i ≫ q = 𝟙 E.carrier)
    (c : (stackFiniteLocallyFree_pullback p E).carrier ⟶
      (stackFiniteLocallyFree_pullback p E).carrier)
    (c' : (stackFiniteLocallyFree_pullback p E').carrier ⟶
      (stackFiniteLocallyFree_pullback p E').carrier)
    (hc₁ : stackFiniteLocallyFree_pullbackMap p i ≫ c' =
      c ≫ stackFiniteLocallyFree_pullbackMap p i)
    (hc₂ : (stackFiniteLocallyFree_pullbackMap p q ≫ stackFiniteLocallyFree_pullbackMap p i) ≫ c' =
      c' ≫ stackFiniteLocallyFree_pullbackMap p q ≫ stackFiniteLocallyFree_pullbackMap p i)
    (D' : StackFiniteLocallyFreeModule Q)
    (e' : E'.carrier ≅ (stackFiniteLocallyFree_pullback t D').carrier)
    (he' : stackFiniteLocallyFree_pullbackMap p e'.hom ≫
        stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t p t cell D' =
      c' ≫ stackFiniteLocallyFree_pullbackMap p e'.hom) :
    ∃ (D : StackFiniteLocallyFreeModule Q)
      (e : E.carrier ≅ (stackFiniteLocallyFree_pullback t D).carrier),
      stackFiniteLocallyFree_pullbackMap p e.hom ≫
        stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t p t cell D =
      c ≫ stackFiniteLocallyFree_pullbackMap p e.hom := by
  let I := stackFiniteLocallyFree_pullbackMap p i
  let K := stackFiniteLocallyFree_pullbackMap p q
  have hc₁' : I ≫ c' = c ≫ I := hc₁
  have hc₂' : (K ≫ I) ≫ c' = c' ≫ K ≫ I := hc₂
  let φ := e'.inv ≫ (q ≫ i) ≫ e'.hom
  let κ := stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q)
    p t p t cell
  have hinv : stackFiniteLocallyFree_pullbackMap p e'.inv ≫
      stackFiniteLocallyFree_pullbackMap p e'.hom = 𝟙 _ := by
    rw [← stackFiniteLocallyFree_pullbackMap_comp, e'.inv_hom_id,
      stackFiniteLocallyFree_pullbackMap_id]
  have hφ' : stackFiniteLocallyFree_pullbackMap p φ = stackFiniteLocallyFree_pullbackMap p e'.inv ≫
      (K ≫ I) ≫ stackFiniteLocallyFree_pullbackMap p e'.hom := by
    dsimp only [φ, K, I]
    rw [stackFiniteLocallyFree_pullbackMap_comp, stackFiniteLocallyFree_pullbackMap_comp,
      stackFiniteLocallyFree_pullbackMap_comp]
  have hκ : κ D' = stackFiniteLocallyFree_pullbackMap p e'.inv ≫ c' ≫
      stackFiniteLocallyFree_pullbackMap p e'.hom := by
    rw [← he', ← Category.assoc, hinv, Category.id_comp]
  have hom_inv : stackFiniteLocallyFree_pullbackMap p e'.hom ≫
      stackFiniteLocallyFree_pullbackMap p e'.inv = 𝟙 _ := by
    rw [← stackFiniteLocallyFree_pullbackMap_comp, e'.hom_inv_id,
      stackFiniteLocallyFree_pullbackMap_id]
  have hφ : stackFiniteLocallyFree_pullbackMap p φ ≫ κ D' =
      κ D' ≫ stackFiniteLocallyFree_pullbackMap p φ := by
    rw [hφ', hκ]
    simp only [Category.assoc, reassoc_of% hom_inv]
    have h := congrArg (fun m => stackFiniteLocallyFree_pullbackMap p e'.inv ≫ m ≫
      stackFiniteLocallyFree_pullbackMap p e'.hom) hc₂'
    simpa only [Category.assoc] using h
  obtain ⟨ψ, hψ⟩ := exists_carrierMap_of_atlasMap (P := P) (F := F) (Q := Q) t p p cell cart
    cover D' D' φ hφ
  have hφφ : φ ≫ φ = φ := by
    dsimp only [φ]
    simp only [Category.assoc, e'.hom_inv_id_assoc, reassoc_of% hi]
  obtain ⟨D, j, s, hj, hs⟩ := exists_bundle_of_idempotent D' ψ
    (carrierMap_ext_of_atlas t cover (by
      rw [stackFiniteLocallyFree_pullbackMap_comp, hψ, hφφ]))
  have hjs : stackFiniteLocallyFree_pullbackMap t j ≫ stackFiniteLocallyFree_pullbackMap t s =
      𝟙 _ := by
    rw [← stackFiniteLocallyFree_pullbackMap_comp, hj, stackFiniteLocallyFree_pullbackMap_id]
  have hsj : stackFiniteLocallyFree_pullbackMap t s ≫ stackFiniteLocallyFree_pullbackMap t j =
      φ := by
    rw [← stackFiniteLocallyFree_pullbackMap_comp, hs, hψ]
  let e : E.carrier ≅ (stackFiniteLocallyFree_pullback t D).carrier :=
    { hom := i ≫ e'.hom ≫ stackFiniteLocallyFree_pullbackMap t s
      inv := stackFiniteLocallyFree_pullbackMap t j ≫ e'.inv ≫ q
      hom_inv_id := by
        simp only [Category.assoc, reassoc_of% hsj]
        dsimp only [φ]
        simp only [Category.assoc, e'.hom_inv_id_assoc, reassoc_of% hi, hi]
      inv_hom_id := by
        have h : stackFiniteLocallyFree_pullbackMap t j ≫ φ ≫
            stackFiniteLocallyFree_pullbackMap t s = 𝟙 _ := by
          rw [← hsj]
          simp only [Category.assoc, reassoc_of% hjs, hjs]
        simpa only [φ, Category.assoc] using h }
  refine ⟨D, e, ?_⟩
  have he : stackFiniteLocallyFree_pullbackMap p e.hom = I ≫
      stackFiniteLocallyFree_pullbackMap p e'.hom ≫
        stackFiniteLocallyFree_pullbackMap p (stackFiniteLocallyFree_pullbackMap t s) := by
    dsimp only [e, I]
    rw [stackFiniteLocallyFree_pullbackMap_comp, stackFiniteLocallyFree_pullbackMap_comp]
  have hn' := stackModuleCellMap_natural (W := P) (F := F) (Z := F) (X := Q)
    p t p t cell s
  calc stackFiniteLocallyFree_pullbackMap p e.hom ≫ κ D
    _ = I ≫ stackFiniteLocallyFree_pullbackMap p e'.hom ≫
        stackFiniteLocallyFree_pullbackMap p (stackFiniteLocallyFree_pullbackMap t s) ≫ κ D := by
      rw [he, Category.assoc, Category.assoc]
    _ = I ≫ (stackFiniteLocallyFree_pullbackMap p e'.hom ≫ κ D') ≫
        stackFiniteLocallyFree_pullbackMap p (stackFiniteLocallyFree_pullbackMap t s) := by
      rw [hn', Category.assoc]
    _ = (I ≫ c') ≫ stackFiniteLocallyFree_pullbackMap p e'.hom ≫
        stackFiniteLocallyFree_pullbackMap p (stackFiniteLocallyFree_pullbackMap t s) := by
      rw [he', Category.assoc, Category.assoc]
    _ = c ≫ stackFiniteLocallyFree_pullbackMap p e.hom := by
      rw [hc₁', he, Category.assoc]

end HodgeAtoms.Stack
