module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_insert
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_degree
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing
/-- Decomposition of a complex pointed map into its maximal connected output subcurve over the fixed variety and the complementary branches. A singleton of degree zero specifies an original marking on the output subcurve. -/
def IsBigJFixedShape (Y F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over)
    {m₀ : ℕ} (G : MarkedMapObject Y.over.hom (𝟙 S) (m₀+1))
    (g : (Σ s : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin s) × (Fin s → effectiveNumericalCurveClasses Y.over.hom))) : Prop :=
  let s := g.1
  let σ := g.2.2.1
  let d := g.2.2.2
  let C := G.of.obj.curve
  let mapY := G.of.obj.map ≫ pullback.fst Y.over.hom (𝟙 S)
  ∃ (A : MarkedMapObject F₀.over.hom (𝟙 S) (s+1)) (a : A.of.obj.curve.total ⟶ C.total),
    A.of.obj.IsStableMap ∧
    (∃ β ∈ representedStableMapHomologyClasses F₀.over g.2.1,
      markedMapDescendedDegreeOpen F₀.structureMap (s+1) (Over.mk (𝟙 S)) A β = ⊤) ∧
    IsClosedImmersion a ∧ a ≫ C.toBase = A.of.obj.curve.toBase ∧
    a ≫ mapY = A.of.obj.map ≫ pullback.fst _ _ ≫ i₀.left ∧
    A.of.obj.curve.marking (Fin.last s) ≫ a = C.marking (Fin.last m₀) ∧
    Set.range a = connectedComponentIn (mapY ⁻¹' Set.range i₀.left)
      ((C.marking (Fin.last m₀)) (closedPoint ℂ)) ∧
    ∃ Z : Fin s → Set C.total,
      (∀ u v, u ≠ v → Disjoint (Z u) (Z v)) ∧ Set.range a ∪ (⋃ u, Z u) = Set.univ ∧
      ∀ u : Fin s,
      let L := Finset.univ.filter fun b => σ b = u
      let f := L.orderEmbOfFin (show L.card = L.card from rfl)
      let sec := A.of.obj.curve.marking u.castSucc ≫ a
      if h : L.card = 1 ∧ d u = 0 then
        Z u = ∅ ∧ sec = C.marking (f ⟨0, by rw [h.1]; decide⟩).castSucc
      else
        ∃ (B : MarkedMapObject Y.over.hom (𝟙 S) (L.card+1)) (b : B.of.obj.curve.total ⟶ C.total),
          B.of.obj.IsStableMap ∧
          (∃ β ∈ representedStableMapHomologyClasses Y.over (d u),
            markedMapDescendedDegreeOpen Y.structureMap (L.card+1) (Over.mk (𝟙 S)) B β = ⊤) ∧
          IsClosedImmersion b ∧ b ≫ C.toBase = B.of.obj.curve.toBase ∧
          b ≫ mapY = B.of.obj.map ≫ pullback.fst _ _ ∧
          Set.range b = Z u ∧ Z u ∩ Set.range a = Set.range sec ∧
          B.of.obj.curve.marking (Fin.last L.card) ≫ b = sec ∧
          ∀ v : Fin L.card, B.of.obj.curve.marking v.castSucc ≫ b = C.marking (f v).castSucc

end HodgeAtoms
