module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_arm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.embedded_degree
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- An ordered collection of embedded pieces with the actual output
component and represented degrees realizes its labelled shape. -/
theorem bigJFixed_pieces_shape (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    {m s : ℕ} (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (A : MarkedMapObject F.over.hom (𝟙 S) (s+1))
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (st : A.of.obj.IsStableMap) (d₀ : effectiveNumericalCurveClasses F.over.hom)
    (deg : ∃ β ∈ representedStableMapHomologyClasses F.over d₀,
      markedMapDescendedDegreeOpen F.structureMap (s+1) (Over.mk (𝟙 S)) A β = ⊤)
    [IsClosedImmersion a] (base : a ≫ G.of.obj.curve.toBase = A.of.obj.curve.toBase)
    (map : a ≫ G.of.obj.map ≫ pullback.fst _ _ = A.of.obj.map ≫ pullback.fst _ _ ≫ i.left)
    (out : A.of.obj.curve.marking (Fin.last s) ≫ a = G.of.obj.curve.marking (Fin.last m))
    (core : Set.range a = connectedComponentIn ((G.of.obj.map ≫ pullback.fst _ _) ⁻¹'
      Set.range i.left) (G.of.obj.curve.marking (Fin.last m) (closedPoint ℂ)))
    {I : Type} (slot : I ↪ Fin s) (n : I → ℕ)
    (Q : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) (n j+1))
    (b : ∀ j, (Q j).of.obj.curve.total ⟶ G.of.obj.curve.total)
    (stable : ∀ j, (Q j).of.obj.IsStableMap)
    (d : I → effectiveNumericalCurveClasses Y.over.hom)
    (degs : ∀ j, ∃ β ∈ representedStableMapHomologyClasses Y.over (d j),
      markedMapDescendedDegreeOpen Y.structureMap (n j+1) (Over.mk (𝟙 S)) (Q j) β = ⊤)
    [∀ j, IsClosedImmersion (b j)]
    (bb : ∀ j, b j ≫ G.of.obj.curve.toBase = (Q j).of.obj.curve.toBase)
    (bm : ∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ = (Q j).of.obj.map ≫ pullback.fst _ _)
    (cover : ∀ z, z ∈ Set.range a ∨ ∃ j, z ∈ Set.range (b j))
    (dis : ∀ j k, j ≠ k → Disjoint (Set.range (b j)) (Set.range (b k)))
    (σ : Fin m → Fin s) :
    let sec := fun u : Fin s => A.of.obj.curve.marking u.castSucc ≫ a
    let L := fun u => Finset.univ.filter fun z => σ z = u
    (∀ j, Set.range (b j) ∩ Set.range a = Set.range (sec (slot j))) →
    (∀ j, (Q j).of.obj.curve.marking (Fin.last _) ≫ b j = sec (slot j)) →
    (∀ w, w ∉ Set.range slot → ∃ x, L w = {x} ∧ sec w = G.of.obj.curve.marking x.castSucc) →
    (∀ j, ∃ p : Fin (L (slot j)).card ≃ Fin (n j), ∀ v,
      (Q j).of.obj.curve.marking (p v).castSucc ≫ b j =
        G.of.obj.curve.marking ((L (slot j)).orderEmbOfFin rfl v).castSucc) →
    IsBigJFixedShape Y F i G ⟨s,d₀,σ,Function.extend slot d (fun _ => 0)⟩ := by
  intro sec L meet attach free labels
  let Z := Function.extend slot (fun j => Set.range (b j)) (fun _ => ∅)
  have occupied (j) : Z (slot j) = Set.range (b j) := slot.injective.extend_apply _ _ j
  have empty (w) (h : w ∉ Set.range slot) : Z w = ∅ := Function.extend_apply' _ _ _ h
  apply (IsBigJFixedShape_iff Y F i G _).mpr
  refine ⟨A,a,st,deg,inferInstance,base,map,out,core,Z,?_,?_,?_⟩
  · intro u v ne
    by_cases h : u ∈ Set.range slot
    · obtain ⟨j,rfl⟩ := h
      by_cases h : v ∈ Set.range slot
      · obtain ⟨k,rfl⟩ := h
        rw [occupied,occupied]
        exact dis j k (fun e => ne (congrArg slot e))
      rw [empty v h]
      exact disjoint_bot_right
    rw [empty u h]
    exact disjoint_bot_left
  · apply Set.eq_univ_of_forall
    intro x
    rcases cover x with h|⟨j,h⟩
    · exact .inl h
    exact .inr (Set.mem_iUnion.mpr ⟨slot j,by rw [occupied]; exact h⟩)
  intro w
  dsimp only
  by_cases h : w ∈ Set.range slot
  · obtain ⟨j,rfl⟩ := h
    obtain ⟨p,hp⟩ := labels j
    obtain ⟨τ,last,rest,hst⟩ := bigJFixed_order_arm (Q j).of.obj (stable j) p
    let B : MarkedMapObject Y.over.hom (𝟙 S) ((L (slot j)).card+1) :=
      ⟨⟨(Q j).of.obj.reindex τ.toEmbedding,(Q j).of.property⟩⟩
    obtain ⟨e,he⟩ := bigJFixed_point_degree Y _ B hst
    have eq : e = d j := by
      apply bigJFixed_embedded_degree Y (𝟙 Y.scheme) (G.of.obj.map ≫ pullback.fst _ _)
        B (Q j) hst (stable j) he (degs j) (b j) (b j) rfl
      · exact (bm j).trans (congrArg ((Q j).of.obj.map ≫ ·) (Category.comp_id _).symm)
      · exact (bm j).trans (congrArg ((Q j).of.obj.map ≫ ·) (Category.comp_id _).symm)
    subst e
    have nz : ¬ ((L (slot j)).card = 1 ∧ d j = 0) := by
      rintro ⟨h1,h0⟩
      obtain ⟨β,hβ,ht⟩ := he
      have bound := bigJFixed_branch_degree Y _ B hst _ β hβ ht h0
      omega
    have deq : Function.extend slot d (fun _ => 0) (slot j) = d j :=
      slot.injective.extend_apply _ _ _
    have neg : ¬ ((L (slot j)).card = 1 ∧ Function.extend slot d (fun _ => 0) (slot j) = 0) :=
      fun h => nz ⟨h.1,deq.symm.trans h.2⟩
    rw [dite_eq_right neg,deq,occupied]
    refine ⟨B,b j,hst,he,inferInstance,bb j,bm j,rfl,meet j,?_,?_⟩
    · change (Q j).of.obj.curve.marking (τ (Fin.last _)) ≫ b j = _
      rw [last]
      exact attach j
    · intro v
      change (Q j).of.obj.curve.marking (τ v.castSucc) ≫ b j = _
      rw [rest]
      exact hp v
  obtain ⟨x,hx,ex⟩ := free w h
  have card : (L w).card = 1 := by rw [hx]; rfl
  have zero : Function.extend slot d (fun _ => 0) w = 0 := Function.extend_apply' _ _ _ h
  rw [dite_eq_left (And.intro card zero)]
  refine ⟨empty w h,?_⟩
  have only (z : Fin (L w).card) : (L w).orderEmbOfFin rfl z = x := by
    have m := (L w).orderEmbOfFin_mem rfl z
    exact Finset.mem_singleton.mp (hx.le m)
  exact ex.trans (congrArg (fun u : Fin m => G.of.obj.curve.marking u.castSucc)
    (only ⟨0,by omega⟩).symm)
end HodgeAtoms
