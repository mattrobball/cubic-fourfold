module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_order_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_fixed_divisor_word

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_overlap_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_stabilizer
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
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

theorem contact_stabilizer_power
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
    ∀ (K : Type) [Field K] (x : M.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map u).obj ⟨Spec (CommRingCat.of K), x⟩
      (∀ j : ℕ, 0 < j → stackPointsMap u (Quot.mk _
        ⟨Spec (CommRingCat.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩) ∈ F j) →
      ∀ (m : ℕ) (b : (stackLineNatPow L m).carrier.val.obj (op y)),
      ∀ (E : Type) [Field E] [IsAlgClosed E]
        (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of E))⟩)
        (f g : (⟨Spec (CommRingCat.of E), z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ y),
        f.base = g.base →
        ∃ (r : E) (k : ℕ), k ≠ 0 ∧ r ^ k = 1 ∧
          (stackLineNatPow L m).carrier.val.map g.op b =
            specSectionScalar (Q := Q) z r • (stackLineNatPow L m).carrier.val.map f.op b := by
  intro a₀ lifted hT X₀ q Q M u t sq ht chart F _hclosed hF L hL K _ x y hx m b E _ _ z f g he
  have rankL := isStableMapQuotientMarkedLine_rank_one X T hT (n+1) β (𝟙 T) (Fin.last n) L hL
  refine contact_overlap_power u L rankL x z f g he ?_ m b
  let x' := (M.X.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj x
  refine contact_chart_stabilizer X act n β D hD hfix u t sq ht chart L hL E x' ?_
  intro j hj c
  apply (hF j _ x' c).mp
  have hp : StackPoints.ofObj x' c = (Quot.mk _
      ⟨Spec (CommRingCat.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩ : StackPoints M.X) := by
    let V := Spec (CommRingCat.of E)
    let a := V.fromSpecResidueField c
    rw [StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (V.residueField c),
      ⟨V.residueField c, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, a ≫ f.base, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (M.X.toSchPseudofunctor.mapId _)).app _ ≪≫
      (Cat.Hom.toNatIso (M.X.toSchPseudofunctor.mapComp f.base.op.toLoc a.op.toLoc)).symm.app x
  rw [hp]
  exact hx j hj

end HodgeAtoms
