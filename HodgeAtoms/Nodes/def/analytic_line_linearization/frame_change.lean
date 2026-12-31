module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Transition units of a pullback comparison change with the frames. Let `a q : X₁ ⟶ Y` be
scheme morphisms, `φ : a^* L ⟶ q^* L` a morphism of modules, and `s i ∈ Γ(L, U i)` sections with
`s i = g i j • s j` on `U i ⊓ U j`, whose pullbacks along `q` cancel scalars. If `φ` sends the
pullback along `a` of `s j` to `c i j` times the pullback along `q` of `s i` on
`q⁻¹ U i ⊓ a⁻¹ U j`, then on the overlap of `q⁻¹ U i ⊓ a⁻¹ U j` and `q⁻¹ U i' ⊓ a⁻¹ U j'`,
`a^* g j j' * c i' j' = c i j * q^* g i i'`. -/
theorem pullbackComparison_frame_change
    {Y X₁ : Scheme.{u}} (a q : X₁ ⟶ Y) (L : Y.Modules)
    (φ : (Scheme.Modules.pullback a).obj L ⟶ (Scheme.Modules.pullback q).obj L)
    {I : Type*} (U : I → Y.Opens) (s : ∀ i, Γ(L, U i)) (g : ∀ i j, Γ(Y, U i ⊓ U j))
    (hg : ∀ i j, L.presheaf.map (TopologicalSpace.Opens.infLELeft (U i) (U j)).op (s i) =
      g i j • L.presheaf.map (TopologicalSpace.Opens.infLERight (U i) (U j)).op (s j))
    (hcancel : ∀ i {W : X₁.Opens} (hW : W ≤ q ⁻¹ᵁ U i) (α β : Γ(X₁, W)),
      α • q.pullbackSectionsLE L (U i) W hW (s i) =
        β • q.pullbackSectionsLE L (U i) W hW (s i) → α = β)
    (c : ∀ i j, Γ(X₁, q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j))
    (hc : ∀ i j, φ.app (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j)
        (a.pullbackSectionsLE L (U j) (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) inf_le_right (s j)) =
      c i j • q.pullbackSectionsLE L (U i) (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) inf_le_left (s i))
    (i i' j j' : I)
    (hU'a : (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j') ≤ a ⁻¹ᵁ (U j ⊓ U j'))
    (hU'q : (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j') ≤ q ⁻¹ᵁ (U i ⊓ U i')) :
    a.appLE (U j ⊓ U j') ((q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j')) hU'a (g j j') *
        X₁.presheaf.map (homOfLE inf_le_right).op (c i' j') =
      X₁.presheaf.map (homOfLE inf_le_left).op (c i j) *
        q.appLE (U i ⊓ U i') ((q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j')) hU'q (g i i') := by
  -- The overlap and its inclusions.
  have hj : (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j') ≤ a ⁻¹ᵁ U j :=
    inf_le_left.trans inf_le_right
  have hj' : (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j') ≤ a ⁻¹ᵁ U j' :=
    inf_le_right.trans inf_le_right
  have hi : (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j') ≤ q ⁻¹ᵁ U i :=
    inf_le_left.trans inf_le_left
  have hi' : (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j') ≤ q ⁻¹ᵁ U i' :=
    inf_le_right.trans inf_le_left
  apply hcancel i' hi'
  -- Route through the frames `j'` and `i'`.
  have e1 : φ.app _ (a.pullbackSectionsLE L (U j) _ hj (s j)) =
      (a.appLE (U j ⊓ U j') ((q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j')) hU'a (g j j') *
        X₁.presheaf.map (homOfLE inf_le_right).op (c i' j')) •
        q.pullbackSectionsLE L (U i') _ hi' (s i') := by
    rw [← Scheme.Hom.pullbackSectionsLE_map a L (U j) _ hj
        (TopologicalSpace.Opens.infLELeft (U j) (U j')) hU'a (s j), hg j j', map_smulₛₗ,
      Scheme.Hom.pullbackSectionsLE_map a L (U j') _ hj'
        (TopologicalSpace.Opens.infLERight (U j) (U j')) hU'a (s j'),
      Scheme.Modules.Hom.app_smul,
      ← Scheme.Hom.presheaf_map_pullbackSectionsLE a L (U j') (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j')
        inf_le_right (homOfLE (inf_le_right :
          (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j') ≤ q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j')) (s j'),
      Scheme.Modules.Hom.naturality_apply, hc i' j', Scheme.Modules.map_smul,
      Scheme.Hom.presheaf_map_pullbackSectionsLE, smul_smul]
  -- Route through the frames `j` and `i`.
  have e2 : φ.app _ (a.pullbackSectionsLE L (U j) _ hj (s j)) =
      (X₁.presheaf.map (homOfLE inf_le_left).op (c i j) *
        q.appLE (U i ⊓ U i') ((q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j')) hU'q (g i i')) •
        q.pullbackSectionsLE L (U i') _ hi' (s i') := by
    rw [← Scheme.Hom.presheaf_map_pullbackSectionsLE a L (U j) (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j)
        inf_le_right (homOfLE (inf_le_left :
          (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) ⊓ (q ⁻¹ᵁ U i' ⊓ a ⁻¹ᵁ U j') ≤ q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j)) (s j),
      Scheme.Modules.Hom.naturality_apply, hc i j, Scheme.Modules.map_smul,
      Scheme.Hom.presheaf_map_pullbackSectionsLE,
      ← Scheme.Hom.pullbackSectionsLE_map q L (U i) _ _
        (TopologicalSpace.Opens.infLELeft (U i) (U i')) hU'q (s i), hg i i', map_smulₛₗ,
      Scheme.Hom.pullbackSectionsLE_map q L (U i') _ hi'
        (TopologicalSpace.Opens.infLERight (U i) (U i')) hU'q (s i'), smul_smul]
  exact e1.symm.trans e2

end HodgeAtoms
