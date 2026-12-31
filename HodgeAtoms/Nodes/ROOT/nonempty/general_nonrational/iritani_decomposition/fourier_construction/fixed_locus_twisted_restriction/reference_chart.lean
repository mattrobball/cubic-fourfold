module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_assignment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_ranges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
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
/-- A shape on one fibre orders the whole star chart and determines the
numerical degrees of its centre and each of its ordered branches. -/
theorem bigJFixed_reference_chart (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] {U : Over S} {m s n : ℕ}
    (G : MarkedMapObject Y.over.hom U.hom (m+1))
    (d : BigJFixedStarFamily i (B := U) G) (v : Over.mk (𝟙 S) ⟶ U)
    (b : effectiveNumericalCurveClasses F.over.hom) (σ : Fin m → Fin s)
    (δ : Fin s → effectiveNumericalCurveClasses Y.over.hom) (u : Fin n ↪ Fin s)
    (free : ∀ w, w ∉ Set.range u ↔ (Finset.univ.filter fun a => σ a = w).card = 1 ∧ δ w = 0)
    (shape : IsBigJFixedShape Y F i ((markedMapPull Y.over.hom _ v).obj G) ⟨s,b,σ,δ⟩) :
    let A := (markedMapPull F.over.hom _ v).obj d.centre
    let Q := fun j => (markedMapPull Y.over.hom _ v).obj (d.arm j)
    let L := fun w => Finset.univ.filter fun a => σ a = w
    let k := fun j => (L (u j)).card
    (∀ j, let z := (Q j).of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
          connectedComponentIn (((Q j).of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}) →
    (∃ β ∈ representedStableMapHomologyClasses F.over b,
      markedMapDescendedDegreeOpen F.structureMap _ (Over.mk (𝟙 S)) A β = ⊤) ∧
    ∃ (ρ : Fin s ≃ Fin d.slots) (π : Fin n ≃ d.I),
    (∀ j, ρ (u j) = d.slot (π j)) ∧
    (∀ j, ∃ β ∈ representedStableMapHomologyClasses Y.over (δ (u j)),
      markedMapDescendedDegreeOpen Y.structureMap _ (Over.mk (𝟙 S)) (Q (π j)) β = ⊤) ∧
    (∀ a : Fin m, σ a ∉ Set.range u →
      d.centre.of.obj.curve.marking (ρ (σ a)).castSucc ≫ d.left =
        G.of.obj.curve.marking a.castSucc) ∧
    ∃ e : ∀ j, Fin (k j) ≃ Fin (d.count (π j)),
    ∀ j (a : Fin (k j)), (d.arm (π j)).of.obj.curve.marking (e j a).castSucc ≫
      d.right (π j) = G.of.obj.curve.marking ((L (u j)).orderEmbOfFin rfl a).castSucc := by
  intro A Q L k thin
  have : Nonempty U.left := ⟨v.left (closedPoint ℂ)⟩
  obtain ⟨cover,dis,meet,_⟩ := bigJFixed_star_ranges d
  obtain ⟨e,left,right⟩ := bigJFixed_star_inputs d
  obtain ⟨τ,single,labels,hτ⟩ := bigJFixed_chart_assignment Y F i G d cover dis meet e left right
  obtain ⟨b',hb⟩ := bigJFixed_point_degree F _ A
    (HilbertGraph.markedMapPull_isStableMap F.over.hom _ v d.centre d.stable)
  have st := fun j => HilbertGraph.markedMapPull_isStableMap Y.over.hom _ v (d.arm j) (d.stableArm j)
  choose deg hd using fun j => bigJFixed_point_degree Y _ (Q j) (st j)
  obtain ⟨ρ,hρ⟩ := (bigJFixed_shape_orbit Y F i _ b σ δ shape _).mp (hτ v b' deg hb hd thin)
  have size : d.slots = s := congrArg Sigma.fst hρ
  subst s
  have eq := eq_of_heq (Sigma.mk.inj hρ).2
  obtain ⟨rfl,eq₁,eq₂⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  have stable (j) (h : deg j = 0) : 3 ≤ d.count j + 1 := by
    obtain ⟨β,hβ,ht⟩ := hd j
    exact bigJFixed_branch_degree Y _ (Q j) (st j) _ β hβ ht h
  obtain ⟨ctr,π,slot,matchDeg,p⟩ := bigJFixed_reference_order σ δ u τ deg d.slot d.count e
    ρ eq₁ eq₂ free single labels stable
  refine ⟨hb,ρ,π,slot,fun j => (matchDeg j) ▸ hd (π j),?_,?_⟩
  · intro a ha
    obtain ⟨w,hw,hw'⟩ := ctr a ha
    rw [← hw,left,hw']
  · choose r hr using p
    refine ⟨r,fun j a => ?_⟩
    rw [right,hr]
end HodgeAtoms
