module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.step_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.quotient_iso_over
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- A family of geometric quotients of stable opens, over a separated target, is joined by
partial isomorphisms compatible with the quotient maps on the overlaps. -/
theorem exists_step_maps_of_geometric
    {V X : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)] (x : X ⟶ 𝐒) [IsSeparated x] (g : V ⟶ X) {m : ℕ}
    (terms : Fin (m + 1) → Σ P : V.Opens, Σ W : Over X, (Over.mk (P.ι ≫ g) ⟶ W))
    (geom : ∀ k : Fin (m + 1), letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (y : closedPoints V), y.val ∈ (terms k).1 →
          (t • y).val ∈ (terms k).1)
        (h : (terms k).2.2.left ≫ (terms k).2.1.hom ≫ x = (terms k).1.ι ≫ v),
        (quotients v normal).2.2.1 (terms k).1 stable ((terms k).2.1.hom ≫ x)
          (Over.homMk (terms k).2.2.left h))
    (j : Fin m) :
    ∃ f : (terms j.castSucc).2.1.left.PartialIso (terms j.succ).2.1.left,
      f.IsOver (terms j.castSucc).2.1.hom (terms j.succ).2.1.hom ∧
      ∃ h : Set.range (V.homOfLE (inf_le_left :
            (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤ (terms j.castSucc).1) ≫
              (terms j.castSucc).2.2.left) = Set.range f.source.ι,
        Set.range (V.homOfLE (inf_le_right :
            (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤ (terms j.succ).1) ≫
              (terms j.succ).2.2.left) = Set.range f.target.ι ∧
        IsOpenImmersion.lift f.source.ι (V.homOfLE (inf_le_left :
            (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤ (terms j.castSucc).1) ≫
              (terms j.castSucc).2.2.left) (le_of_eq h) ≫ f.iso.hom ≫ f.target.ι =
          V.homOfLE (inf_le_right :
            (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤ (terms j.succ).1) ≫
              (terms j.succ).2.2.left := by
  obtain ⟨s₁, h₁, g₁⟩ := geom j.castSucc
  obtain ⟨s₂, h₂, g₂⟩ := geom j.succ
  exact exists_partialIso_of_geometricQuotients v normal _ _ s₁ s₂ _ _ _ _ g₁ g₂ g x
    (terms j.castSucc).2.1.hom (terms j.succ).2.1.hom
    (Over.w (terms j.castSucc).2.2) (Over.w (terms j.succ).2.2)

/-- Two geometric quotients of equal stable opens, over a separated target, are isomorphic
compatibly with the quotient maps. -/
theorem exists_iso_of_geometric_terms
    {V X : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)] (x : X ⟶ 𝐒) [IsSeparated x] (g : V ⟶ X)
    (T T' : Σ P : V.Opens, Σ W : Over X, (Over.mk (P.ι ≫ g) ⟶ W)) (hP : T.1 = T'.1)
    (geom : letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (y : closedPoints V), y.val ∈ T.1 → (t • y).val ∈ T.1)
        (h : T.2.2.left ≫ T.2.1.hom ≫ x = T.1.ι ≫ v),
        (quotients v normal).2.2.1 T.1 stable (T.2.1.hom ≫ x) (Over.homMk T.2.2.left h))
    (geom' : letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (y : closedPoints V), y.val ∈ T'.1 → (t • y).val ∈ T'.1)
        (h : T'.2.2.left ≫ T'.2.1.hom ≫ x = T'.1.ι ≫ v),
        (quotients v normal).2.2.1 T'.1 stable (T'.2.1.hom ≫ x) (Over.homMk T'.2.2.left h)) :
    ∃ e : T.2.1 ≅ T'.2.1, T.2.2.left ≫ e.hom.left = (V.isoOfEq hP).hom ≫ T'.2.2.left := by
  obtain ⟨P, W, q⟩ := T
  obtain ⟨P', W', q'⟩ := T'
  change P = P' at hP
  subst hP
  obtain ⟨s, h, g₁⟩ := geom
  obtain ⟨s', h', g₂⟩ := geom'
  obtain ⟨e, he, hw⟩ := exists_iso_over_of_geometricQuotients v normal P s
    (W.hom ≫ x) (W'.hom ≫ x) (Over.homMk q.left h) (Over.homMk q'.left h') g₁ g₂ x
    W.hom W'.hom ((Over.w q).trans (Over.w q').symm)
  refine ⟨Over.isoMk e hw, ?_⟩
  change q.left ≫ e.hom = (V.isoOfEq (Eq.refl P)).hom ≫ q'.left
  rw [Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  exact he

end HodgeAtoms
