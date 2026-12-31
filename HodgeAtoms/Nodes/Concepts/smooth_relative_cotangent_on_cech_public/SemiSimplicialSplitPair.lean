module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import Mathlib.Order.SuccPred.Fin

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


/-- The relative atlas equivalence relation over the relative Čech levels, with its
two projections and diagonal. -/
structure SemiSimplicialSplitPair {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) where
  /-- The total object. -/
  W : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}
  /-- The first projection. -/
  p₁ : W ⟶ representedSmoothCech B hB aB
  /-- The second projection. -/
  p₂ : W ⟶ representedSmoothCech B hB aB
  /-- The common section. -/
  d : representedSmoothCech B hB aB ⟶ W
  hd₁ : d ≫ p₁ = 𝟙 (representedSmoothCech B hB aB)
  hd₂ : d ≫ p₂ = 𝟙 (representedSmoothCech B hB aB)
  ht : p₁ ≫ smoothAtlasCechMap h hB hS aS aB k comm =
    p₂ ≫ smoothAtlasCechMap h hB hS aS aB k comm
  /-- At every degree the projections exhibit `W` as the relative atlas
  equivalence relation over `B ×_S Aₙ`, and the section is its diagonal. -/
  relativeAtlasPullback : ∀ n : SemiSimplexCategoryᵒᵖ,
    let I := Fin (n.unop.len + 1)
    let rep := (relativeCechAlgebraicSpaceModels hB
      (𝟙 B.toSchPseudofunctor) (stackIdentity_isRepresentable B) aB n).1.2
    let Uₙ : SchPseudofunctor.{u} := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (AlgSpace.toPresheaf.obj ((representedSmoothCech B hB aB).obj n))
    let Vₙ : SchPseudofunctor.{u} := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj (W.obj n))
    ∃ q : Uₙ ⟶ relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map,
      (∀ X (x : Uₙ.obj X),
        Nonempty ((q.app X).toFunctor.obj x ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} (f := h) (f' := 𝟙 B.toSchPseudofunctor)
            (h := h) (h' := 𝟙 B.toSchPseudofunctor) (t := aS.map) (t' := aB.map)
            (b := HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map k)) (Iso.refl _) comm I X ((rep.inv.app X).toFunctor.obj x))) ∧
      ∃ P : TwoCartesianSquare q q,
        P.apex = Vₙ ∧
        P.fst ≍ HodgeAtoms.Stack.ofPresheafHom
          (p₁.app n).hom ∧
        P.snd ≍ HodgeAtoms.Stack.ofPresheafHom
          (p₂.app n).hom ∧
        ∃ (δ : Uₙ ⟶ P.apex) (l : δ ≫ P.fst ≅ 𝟙 Uₙ) (r : δ ≫ P.snd ≅ 𝟙 Uₙ),
          δ ≍ HodgeAtoms.Stack.ofPresheafHom
            (d.app n).hom ∧
          Bicategory.associator δ P.fst q ≪≫ Bicategory.whiskerLeftIso δ P.comm ≪≫
            (Bicategory.associator δ P.snd q).symm =
              Bicategory.whiskerRightIso l q ≪≫ (Bicategory.whiskerRightIso r q).symm




end HodgeAtoms.Stack
