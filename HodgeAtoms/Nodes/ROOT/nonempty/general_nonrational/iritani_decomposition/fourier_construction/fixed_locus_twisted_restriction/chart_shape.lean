module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pieces_shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_assignment
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- The ordered input assignment on a star chart realizes the shape
with the actual central and branch degrees at any complex point where
the attaching components on the branches are singletons. -/
theorem bigJFixed_chart_shape (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    {U : Over S} {m : ℕ} (G : MarkedMapObject Y.over.hom U.hom (m+1))
    (d : BigJFixedStarFamily i (B := U) G)
    (cover : ∀ z, z ∈ Set.range d.left ∨ ∃ j, z ∈ Set.range (d.right j))
    (dis : ∀ j k, j ≠ k → Disjoint (Set.range (d.right j)) (Set.range (d.right k)))
    (meet : ∀ j, Set.range (d.right j) ∩ Set.range d.left =
      Set.range (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left))
    (e : ({w : Fin d.slots // w ∉ Set.range d.slot} ⊕ (Σ j, Fin (d.count j))) ≃ Fin m)
    (left : ∀ w, d.centre.of.obj.curve.marking w.val.castSucc ≫ d.left =
        G.of.obj.curve.marking (e (.inl w)).castSucc)
    (right : ∀ j a, (d.arm j).of.obj.curve.marking (Fin.castSucc a) ≫ d.right j =
        G.of.obj.curve.marking (e (.inr ⟨j,a⟩)).castSucc) :
    ∃ σ : Fin m → Fin d.slots,
    ∀ v : Over.mk (𝟙 S) ⟶ U,
    let A := (markedMapPull F.over.hom _ v).obj d.centre
    let Q := fun j => (markedMapPull Y.over.hom _ v).obj (d.arm j)
    let M := (markedMapPull Y.over.hom _ v).obj G
    ∀ (d₀ : effectiveNumericalCurveClasses F.over.hom)
      (deg : d.I → effectiveNumericalCurveClasses Y.over.hom),
    (∃ β ∈ representedStableMapHomologyClasses F.over d₀,
      markedMapDescendedDegreeOpen F.structureMap _ (Over.mk (𝟙 S)) A β = ⊤) →
    (∀ j, ∃ β ∈ representedStableMapHomologyClasses Y.over (deg j),
      markedMapDescendedDegreeOpen Y.structureMap _ (Over.mk (𝟙 S)) (Q j) β = ⊤) →
    (∀ j, let z := (Q j).of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
          connectedComponentIn (((Q j).of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}) →
    IsBigJFixedShape Y F i M ⟨d.slots,d₀,σ,Function.extend d.slot deg (fun _ => 0)⟩ := by
  obtain ⟨σ,_,_,h⟩ := bigJFixed_chart_assignment Y F i G d cover dis meet e left right
  exact ⟨σ,h⟩
end HodgeAtoms
