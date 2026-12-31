module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_order_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_fixed_divisor_word

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cap_of_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stabilizer_power
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

theorem contact_infinite_cap
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (D : X.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hfix : ∃ (Y : Over S) (j : Y ⟶ X.over), IsClosedImmersion j.left ∧ j.left.ker = D ∧
      letI := act
      letI := ModObj.trivialAction (T₀).X Y
      IsModHom (T₀).X j) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let q := stackActionQuotientForget T X₀.stack X₀.action
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let split := (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
    let χ := stackFiniteLocallyFree_pullback q.left (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
    let M := StackOver.ofSlice X₀.stack.val X₀.stack.property.1 X₀.stack.property.2
    ∀ (u : StackInGroupoids.Hom M.X Q)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X),
      IsTwoCartesian u M.toBase q.left t →
      (∀ (U : Scheme.{0}) (x : U ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
              ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) →
      ContactAtlasLift T X₀.stack X₀.action u →
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points Q) := dmFiniteTypeProperStacks.pointsTopology Q
      ∀ F : ℕ → Set (dmFiniteTypeProperStacks.points Q),
        (∀ j, IsClosed (F j)) →
        (∀ j (U : Scheme.{0}) (z : M.X.toSchPseudofunctor.obj ⟨op U⟩) (x : U),
          let v := z.1
          let m := v.fiber.obj.of.obj
          stackPointsMap u (StackPoints.ofObj z x) ∈ F j ↔
            HasContactOrderGe m.curve (Fin.last n) (m.map ≫ pullback.fst X.over.hom v.base.hom)
              D j (eqToHom z.2.symm x)) →
      ∀ (L : StackFiniteLocallyFreeModule Q),
        IsStableMapQuotientMarkedLine X T hT (n+1) β (𝟙 T) (Fin.last n) L →
    ∀ (hL : ∀ x t, (L.pullback x).rank t = 1)
      (hχ : ∀ x t, (χ.pullback x).rank t = 1),
    ∀ C : Set (dmFiniteTypeProperStacks.points Q), IsClosed C → IsIrreducible C → (∀ k : ℕ, 0 < k → C ⊆ F k) →
      ∃ Z : Set (dmFiniteTypeProperStacks.points Q), IsClosed Z ∧ Z ⊂ C ∧
        ((∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g χ) 1
              (stackFiniteLocallyFree_pullback_rank g χ 1 hχ))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g χ)) m x = 0) ∨
         (∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
              (stackFiniteLocallyFree_pullback_rank g L 1 hL))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0)) := by
  intro a₀ lifted hT X₀ q Q split χ M u t sq ht chart F hc spec L hL hp hw C hC hi hall
  have : IsAffineHom (T).X.hom := splitTorus_isAffineHom 1
  have : Flat (T).X.hom := splitTorus_flat 1
  have : LocallyOfFinitePresentation (T).X.hom := splitTorus_locallyOfFinitePresentation 1
  have : Smooth (T).X.hom := splitTorus_smooth 1
  obtain ⟨V,hV⟩ := exists_integralClosedSubstack_of_quotient_irreducible ℂ 1
    X₀.stack X₀.action X₀.isDM u t sq ht C hC hi
  obtain ⟨_,hop,_⟩ := stackActionQuotient_unit_points_continuous_open_surjective
    T X₀.stack X₀.action X₀.isDM.1 u t sq ht
  refine contact_cap_of_stabilizer M (stackActionQuotient T X₀.stack X₀.action)
    u q.left t sq ht X₀.isDM V C hV hop hC L hp hw ?_
  intro K _ x y hx
  exact contact_stabilizer_power X act n β D hD hfix u t sq ht chart F hc spec L hL
    K x (fun j hj => hall j hj hx)

end HodgeAtoms
