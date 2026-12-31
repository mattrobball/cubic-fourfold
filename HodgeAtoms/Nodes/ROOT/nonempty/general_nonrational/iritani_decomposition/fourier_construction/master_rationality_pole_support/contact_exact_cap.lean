module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_order_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_fixed_divisor_word

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_exact_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_trivial_of_reduced_frame
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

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

theorem contact_exact_cap
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (D : X.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act
      hD.toInvertibleSheaf.dual.obj)
    (hlin : ContactCartierLinearization X.over.hom act D hD lin) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let q := stackActionQuotientForget T X₀.stack X₀.action
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let evQ := stackActionQuotientMap T X₀.stack Z.stack X₀.action Z.action
      (stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n))
    let M := StackOver.ofSlice X₀.stack.val X₀.stack.property.1 X₀.stack.property.2
    ∀ B : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X,
      ContactTargetChart contactTorusTransport X.over hD.toInvertibleSheaf.dual lin B →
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
        (∀ j : ℕ, IsClosed (F j)) →
        (∀ (j : ℕ) (U : Scheme.{0}) (z : M.X.toSchPseudofunctor.obj ⟨op U⟩) (x : U),
          let v := z.1
          let m := v.fiber.obj.of.obj
          stackPointsMap u (StackPoints.ofObj z x) ∈ F j ↔
            HasContactOrderGe m.curve (Fin.last n) (m.map ≫ pullback.fst X.over.hom v.base.hom)
              D j (eqToHom z.2.symm x)) →
      ∀ (L : StackFiniteLocallyFreeModule Q),
        IsStableMapQuotientMarkedLine X T hT (n+1) β (𝟙 T) (Fin.last n) L →
      ∀ (hN : ∀ x t, ((stackFiniteLocallyFree_pullback evQ.left B).pullback x).rank t = 1)
        (hL : ∀ x t, (L.pullback x).rank t = 1) (k : ℕ),
          ∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
            (g : StackInGroupoids.Hom X.X Q),
            Set.range (stackPointsMap g) ⊆ (if k = 0 then (F 1)ᶜ else F k \ F (k + 1)) →
            letI := etaleModuleHasRank_one_isInvertible _
              (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_pullback evQ.left B)) 1
                (stackFiniteLocallyFree_pullback_rank g (stackFiniteLocallyFree_pullback evQ.left B) 1 hN))
            letI := etaleModuleHasRank_one_isInvertible _
              (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
                (stackFiniteLocallyFree_pullback_rank g L 1 hL))
            ∀ (m : ℤ) (x : rationalChowGroup X.X m),
              firstChernChowOperation X hX
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_pullback evQ.left B))) m x +
              (k : ℚ) • firstChernChowOperation X hX
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0 := by
  intro _a₀ _lifted hT X₀ q Q Z evQ M B hb u t sq ht chart F _ spec L hL hN hp k Y hY g hg
  have : IsAffineHom (T).X.hom := splitTorus_isAffineHom 1
  have : Flat (T).X.hom := splitTorus_flat 1
  have : LocallyOfFinitePresentation (T).X.hom := splitTorus_locallyOfFinitePresentation 1
  have : Smooth (T).X.hom := splitTorus_smooth 1
  obtain ⟨hts, htu⟩ := trivialTorsorMap_isRepresentableWith T t ht
  have hus := isRepresentableWith_fst_of_isTwoCartesian sq hts
  have huu := isRepresentableWith_fst_of_isTwoCartesian sq htu
  let N := stackFiniteLocallyFree_pullback evQ.left B
  have hr := stackFiniteLocallyFree_tensor_rank_one N (stackLineNatPow L k) 1 hN
    (stackLineNatPow_rank_one L hp k)
  refine contact_cap_zero_of_integral ℂ Q N L hN hp k Y hY g
    (contact_trivial_of_reduced_frame u hus huu _ hr _ ?_ Y g hg)
  intro E _ x h
  refine contact_exact_frame X act n β D hD lin hlin B hb u t sq ht chart L hL k E x ?_
  intro v
  have hv := h v
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl] at hv
    exact ⟨fun h => (Nat.lt_irrefl _ h).elim, fun h => hv ((spec 1 E x v).mpr h)⟩
  rw [ite_eq_right hk] at hv
  exact ⟨fun _ => (spec k E x v).mp hv.1, fun h => hv.2 ((spec (k+1) E x v).mpr h)⟩

end HodgeAtoms
