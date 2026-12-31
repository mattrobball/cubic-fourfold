module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_infinite_of_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_frame_alternative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stackLine_orbit_scalar_of_stabilizers
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- A torus quotient of a separated DM stack has the generic cap dichotomy
where the stabilizers of the given line act through torsion. -/
theorem contact_cap_of_stabilizer
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (q : StackInGroupoids.Hom Q.X (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (sq : IsTwoCartesian k Y.toBase q t)
    (ht : ∀ (U : Scheme.{0}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    (hY : IsSeparatedDMFiniteType Y)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (hop : @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k))
    (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) C)
    (L : StackFiniteLocallyFreeModule Q.X)
    (hL : ∀ x t, (L.pullback x).rank t = 1) :
    let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
    let χ := stackFiniteLocallyFree_pullback q (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
    ∀ (hχ : ∀ x t, (χ.pullback x).rank t = 1),
    (∀ (K : Type) [Field K] (x : Y.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map k).obj ⟨Spec (CommRingCat.of K), x⟩
      (stackPointsMap k (Quot.mk _
        ⟨Spec (CommRingCat.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩) ∈ C) →
      ∀ (m : ℕ) (b : (stackLineNatPow L m).carrier.val.obj (op y)),
      ∀ (E : Type) [Field E] [IsAlgClosed E]
        (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of E))⟩)
        (f g : (⟨Spec (CommRingCat.of E), z⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ y),
        f.base = g.base →
        ∃ (r : E) (k : ℕ), k ≠ 0 ∧ r ^ k = 1 ∧
          (stackLineNatPow L m).carrier.val.map g.op b =
            specSectionScalar (Q := Q.X) z r • (stackLineNatPow L m).carrier.val.map f.op b) →
    letI := dmFiniteTypeProperStacks.pointsTopology Q.X
      ∃ Z : Set (dmFiniteTypeProperStacks.points Q.X), IsClosed Z ∧ Z ⊂ C ∧
        ((∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q.X),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g χ) 1
              (stackFiniteLocallyFree_pullback_rank g χ 1 hχ))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g χ)) m x = 0) ∨
         (∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q.X),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
              (stackFiniteLocallyFree_pullback_rank g L 1 hL))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0)) := by
  intro split χ hw hstab
  refine contact_infinite_of_field Y Q k q t sq ht V C hV hop hC L hL hw ?_
  intro K _ x y R m _ a ha b v hb hv htrans
  have hx := (hV ⟨Spec (CommRingCat.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x.obj⟩).mp x.property
  exact stackLine_orbit_scalar_of_stabilizers (stackLineNatPow L m) χ y.fiber
    (stackLineNatPow_rank_one L hL m y) (hw y) b hb v hv a ha htrans
    (hstab K x.obj hx m b)
    (contact_frame_alternative Y Q k q t sq ht hY K x.obj hw v hv)

end HodgeAtoms.Stack
