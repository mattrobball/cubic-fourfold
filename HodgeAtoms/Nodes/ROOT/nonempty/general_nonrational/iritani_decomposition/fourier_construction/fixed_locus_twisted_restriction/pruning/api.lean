module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_insert
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_degree
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pruning
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pruning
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
/-- The two marked maps of an incision meet only at the added section and cover the original source with its ordered markings. The output locus is preserved. -/
theorem IsBigJFixedPruning_iff (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    {m l : ℕ} (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (A : MarkedMapObject Y.over.hom (𝟙 S) (l+1+1))
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total) :
    IsBigJFixedPruning Y F i G A a ↔
  let C := G.of.obj.curve
  let H := A.of.obj.curve
  let π := pullback.fst Y.over.hom (𝟙 S)
  let x := closedPoint ℂ
  let core := connectedComponentIn ((G.of.obj.map ≫ π) ⁻¹' Set.range i.left)
    (C.marking (Fin.last m) x)
  let core' := connectedComponentIn ((A.of.obj.map ≫ π) ⁻¹' Set.range i.left)
    (H.marking (Fin.last (l+1)) x)
  let node := H.marking (Fin.last l).castSucc
  IsClosedImmersion a ∧ a ≫ C.toBase = H.toBase ∧ a ≫ G.of.obj.map = A.of.obj.map ∧
  H.marking (Fin.last (l+1)) ≫ a = C.marking (Fin.last m) ∧
  node x ∈ core' ∧ a '' core' = core ∧
  ∃ (k : ℕ) (u : Fin l ↪ Fin m) (v : Fin k ↪ Fin m),
    StrictMono u ∧ StrictMono v ∧ Disjoint (Set.range u) (Set.range v) ∧
    Set.range u ∪ Set.range v = Set.univ ∧
    (∀ j : Fin l, H.marking j.castSucc.castSucc ≫ a = C.marking (u j).castSucc) ∧
    ∃ (B : MarkedMapObject Y.over.hom (𝟙 S) (k+1)) (b : B.of.obj.curve.total ⟶ C.total),
      B.of.obj.IsStableMap ∧ IsClosedImmersion b ∧ b ≫ C.toBase = B.of.obj.curve.toBase ∧
      b ≫ G.of.obj.map = B.of.obj.map ∧
      B.of.obj.curve.marking (Fin.last k) ≫ b = node ≫ a ∧
      (∀ j : Fin k, B.of.obj.curve.marking j.castSucc ≫ b = C.marking (v j).castSucc) ∧
      Set.range b ∩ Set.range a = Set.range (node ≫ a) ∧
      Set.range a ∪ Set.range b = Set.univ := Iff.rfl

end HodgeAtoms
