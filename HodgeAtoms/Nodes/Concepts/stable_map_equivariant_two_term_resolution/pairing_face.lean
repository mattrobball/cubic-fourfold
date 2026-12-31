module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pairing

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.ExactPairing
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace HodgeAtoms

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  {E : Type*} [Category E] [MonoidalCategory E] {X A : C}

set_option backward.isDefEq.respectTransparency false in
/-- A monoidal comparison from a composite of two strong monoidal functors transports pairings to the iterated transport by the two functors. -/
theorem framePairingNested
    {F : C ⥤ D} {P : D ⥤ E} {L : C ⥤ E} [F.Monoidal] [P.Monoidal] [L.Monoidal]
    (θ : F ⋙ P ⟶ L) [NatTrans.IsMonoidal θ] (p : A ⊗ X ⟶ 𝟙_ C) :
    (θ.app A ⊗ₘ θ.app X) ≫ μ L A X ≫ L.map p ≫ η L =
      μ P (F.obj A) (F.obj X) ≫ P.map (μ F A X ≫ F.map p ≫ η F) ≫ η P := by
  rw [framePairingNat θ p]
  simp only [comp_μ, Functor.comp_map, comp_η, P.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with a pairing survives applying a further strong monoidal functor and conjugating by the monoidal comparisons for the two composites. -/
theorem framePairingFace
    {F G : C ⥤ D} {P : D ⥤ E} {L R : C ⥤ E}
    [F.Monoidal] [G.Monoidal] [P.Monoidal] [L.Monoidal] [R.Monoidal]
    (θ : F ⋙ P ≅ L) (σ : G ⋙ P ≅ R)
    [NatTrans.IsMonoidal θ.hom] [NatTrans.IsMonoidal σ.hom] (p : A ⊗ X ⟶ 𝟙_ C)
    {v : F.obj A ⟶ G.obj A} {u : F.obj X ⟶ G.obj X}
    (h : (v ⊗ₘ u) ≫ μ G A X ≫ G.map p ≫ η G = μ F A X ≫ F.map p ≫ η F) :
    ((θ.inv.app A ≫ P.map v ≫ σ.hom.app A) ⊗ₘ (θ.inv.app X ≫ P.map u ≫ σ.hom.app X)) ≫
      μ R A X ≫ R.map p ≫ η R = μ L A X ≫ L.map p ≫ η L := by
  exact framePairingComp
    (framePairingInverse (θ.app A) (θ.app X) (framePairingNested θ.hom p))
    (framePairingComp (framePairingMap P h) (framePairingNested σ.hom p))

end HodgeAtoms
