module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_infinite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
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
/-- The reference arms in a complex fibre meet the output component exactly at
the indicated slots and form a disjoint family of infinite connected closed sets. -/
theorem bigJFixed_reference_ranges (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    {U : Over S} {m : ℕ} (G : MarkedMapObject Y.over.hom U.hom (m+1))
    (d : BigJFixedStarFamily i (B := U) G)
    (cover : ∀ z, z ∈ Set.range d.left ∨ ∃ j, z ∈ Set.range (d.right j))
    (dis : ∀ j k, j ≠ k → Disjoint (Set.range (d.right j)) (Set.range (d.right k)))
    (meet : ∀ j, Set.range (d.right j) ∩ Set.range d.left =
      Set.range (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left))
    (v : Over.mk (𝟙 S) ⟶ U) :
    let Q := fun j => (markedMapPull Y.over.hom _ v).obj (d.arm j)
    let M := (markedMapPull Y.over.hom _ v).obj G
    (∀ j, let z := (Q j).of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
          connectedComponentIn (((Q j).of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}) →
    let y := closedPoint ℂ
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let A := connectedComponentIn ((M.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left)
      (M.of.obj.curve.marking (Fin.last m) y)
    let C := fun j => q ⁻¹' Set.range (d.right j)
    ∃ w : d.I → M.of.obj.curve.total,
      (∀ j, q (w j) = (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left) (v.left y)) ∧
      (∀ j, IsClosed (C j)) ∧ (∀ j k, j ≠ k → Disjoint (C j) (C k)) ∧
      A ∪ (⋃ j, C j) = Set.univ ∧ (∀ j, C j ∩ A = {w j}) ∧
      (∀ j, _root_.IsPreconnected (C j)) ∧ (∀ j, (C j).Infinite) := by
  intro Q M thin y q A C
  have := d.closed
  have := d.closedArm
  have := d.finite
  have : Nonempty (Over.mk (𝟙 S)).left := ⟨y⟩
  have : Subsingleton (Over.mk (𝟙 S)).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : IsClosedImmersion v.left :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id U.hom v.left (Over.w v)
  have qi : Function.Injective q := q.isClosedEmbedding.injective
  have inside : Set.range (d.left ≫ G.of.obj.map ≫ pullback.fst _ _) ⊆ Set.range i.left := by
    erw [d.map]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  have out : Set.range (G.of.obj.curve.marking (Fin.last m)) ⊆ Set.range d.left := by
    erw [← d.output]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  have core := bigJFixed_star_fibre v y (Set.range i.left) G d.centre.of.obj.curve d.left
    d.base inside (Fin.last _) out d.arm (fun j => Fin.last _) d.right d.baseArm d.mapArm
    cover dis (fun j => by erw [← d.attach]; exact meet j) thin
  obtain ⟨a,ca,pa,ra,ba,ma⟩ := bigJFixed_piece_pull d.centre.of.obj.curve G.of.obj.curve
    d.left d.base v.left
  let w := fun j => ((d.centre.of.obj.curve.pullback v.left).marking (d.slot j).castSucc ≫ a) y
  have hw (j) : q (w j) =
      (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left) (v.left y) :=
    congrArg (fun t : S ⟶ G.of.obj.curve.total => t y)
      ((Category.assoc _ _ q).trans (ma (d.slot j).castSucc))
  have eq : A = q ⁻¹' Set.range d.left := core
  have good (j) : _root_.IsPreconnected (C j) ∧ (C j).Infinite := by
    let X := (d.arm j).of.obj.curve.pullback v.left
    obtain ⟨b,hb,_,rb,_,_⟩ := bigJFixed_piece_pull (d.arm j).of.obj.curve G.of.obj.curve
      (d.right j) (d.baseArm j) v.left
    have : ConnectedSpace X.total := GeometricallyConnected.connectedSpace_of_subsingleton X.toBase
    have : PrestableFamily X.toBase := X.prestableFamily
    have h := bigJFixed_punctured_infinite X.toBase (𝟙 _)
      (by rw [show Set.range (𝟙 X.total) = Set.univ from
        Set.eq_univ_of_forall (fun y => ⟨y,rfl⟩),Set.compl_univ]; exact Set.finite_empty)
      (X.marking (Fin.last _) y)
    have e : C j = Set.range b := rb.symm
    rw [e]
    exact ⟨isPreconnected_range b.continuous,
      (h.image b.isClosedEmbedding.injective.injOn).mono (Set.image_subset_range _ _)⟩
  refine ⟨w,hw,fun j => (d.right j).isClosedEmbedding.isClosed_range.preimage q.continuous,
    fun j k ne => Set.disjoint_left.mpr fun _ h g => Set.disjoint_left.mp (dis j k ne) h g,
    ?_,?_,fun j => (good j).1,fun j => (good j).2⟩
  · rw [eq]
    exact Set.eq_univ_of_forall fun z => (cover (q z)).imp_right Set.mem_iUnion.mpr
  · intro j
    unfold C
    rw [eq,← Set.preimage_inter,meet]
    ext z
    constructor
    · rintro ⟨u,hu⟩
      have h := congrArg G.of.obj.curve.toBase hu
      change ((d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left) ≫ G.of.obj.curve.toBase) u =
        (q ≫ G.of.obj.curve.toBase) z at h
      erw [Category.assoc,d.base,PointedPrestableFamily.marking_comp_toBase,pullback.condition] at h
      have eu : u = v.left y := h.trans (congrArg v.left (Subsingleton.elim _ _))
      rw [eu] at hu
      exact Set.mem_singleton_iff.mpr (qi (hu.symm.trans (hw j).symm))
    · rintro rfl
      exact ⟨v.left y,(hw j).symm⟩
end HodgeAtoms
