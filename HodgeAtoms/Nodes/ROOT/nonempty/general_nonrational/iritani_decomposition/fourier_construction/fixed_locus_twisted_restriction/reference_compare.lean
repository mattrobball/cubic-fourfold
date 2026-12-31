module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_ranges
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_ranges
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
private theorem bigJFixed_reference_centre (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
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
    A = q ⁻¹' Set.range d.left := by
  intro Q M thin y q A
  have := d.closed
  have := d.closedArm
  have := d.finite
  have : Nonempty (Over.mk (𝟙 S)).left := ⟨y⟩
  have : Subsingleton (Over.mk (𝟙 S)).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : IsClosedImmersion v.left :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id U.hom v.left (Over.w v)
  have inside : Set.range (d.left ≫ G.of.obj.map ≫ pullback.fst _ _) ⊆ Set.range i.left := by
    erw [d.map]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  have out : Set.range (G.of.obj.curve.marking (Fin.last m)) ⊆ Set.range d.left := by
    erw [← d.output]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  exact bigJFixed_star_fibre v y (Set.range i.left) G d.centre.of.obj.curve d.left
    d.base inside (Fin.last _) out d.arm (fun j => Fin.last _) d.right d.baseArm d.mapArm
    cover dis (fun j => by erw [← d.attach]; exact meet j) thin

/-- A marked isomorphism of complex fibres identifies the central ranges and
matches the arms together with their attaching points. -/
theorem bigJFixed_reference_compare (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    {U : Over S} {m : ℕ} (G : MarkedMapObject Y.over.hom U.hom (m+1))
    (d : BigJFixedStarFamily i (B := U) G)
    (cover : ∀ z, z ∈ Set.range d.left ∨ ∃ j, z ∈ Set.range (d.right j))
    (dis : ∀ j k, j ≠ k → Disjoint (Set.range (d.right j)) (Set.range (d.right k)))
    (meet : ∀ j, Set.range (d.right j) ∩ Set.range d.left =
      Set.range (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left))
    (v : Over.mk (𝟙 S) ⟶ U)
    (thin : ∀ j, let Q := (markedMapPull Y.over.hom _ v).obj (d.arm j)
                 let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                 connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z})
    {V : Over S} (H : MarkedMapObject Y.over.hom V.hom (m+1))
    (e : BigJFixedStarFamily i (B := V) H)
    (cover₂ : ∀ z, z ∈ Set.range e.left ∨ ∃ j, z ∈ Set.range (e.right j))
    (dis₂ : ∀ j k, j ≠ k → Disjoint (Set.range (e.right j)) (Set.range (e.right k)))
    (meet₂ : ∀ j, Set.range (e.right j) ∩ Set.range e.left =
      Set.range (e.centre.of.obj.curve.marking (e.slot j).castSucc ≫ e.left))
    (w : Over.mk (𝟙 S) ⟶ V)
    (thin₂ : ∀ j, let Q := (markedMapPull Y.over.hom _ w).obj (e.arm j)
                  let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                  connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z})
    (p : (markedMapPull Y.over.hom _ v).obj G ⟶ (markedMapPull Y.over.hom _ w).obj H) :
    let M := (markedMapPull Y.over.hom _ v).obj G
    let f := p.iso.hom.hom.curve.hom
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := closedPoint ℂ
    q ⁻¹' Set.range d.left = (f ≫ r) ⁻¹' Set.range e.left ∧
    ∃ a : d.I → M.of.obj.curve.total,
      (∀ j, q (a j) = (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left) (v.left y)) ∧
      ∃ π : d.I ≃ e.I, ∀ j,
        q ⁻¹' Set.range (d.right j) = (f ≫ r) ⁻¹' Set.range (e.right (π j)) ∧
        (f ≫ r) (a j) = (e.centre.of.obj.curve.marking (e.slot (π j)).castSucc ≫ e.left) (w.left y) := by
  intro M f q r y
  let N := (markedMapPull Y.over.hom _ w).obj H
  have := d.finite
  have := e.finite
  have := d.closed
  have : IsIso f := by
    refine ⟨p.iso.inv.hom.curve.hom,?_,?_⟩
    · exact congrArg (fun t => t.hom.curve.hom) p.iso.hom_inv_id
    · exact congrArg (fun t => t.hom.curve.hom) p.iso.inv_hom_id
  let l := M.of.obj.map ≫ pullback.fst _ _
  let k := N.of.obj.map ≫ pullback.fst _ _
  let x := M.of.obj.curve.marking (Fin.last m) y
  let A := connectedComponentIn (l ⁻¹' Set.range i.left) x
  let D := connectedComponentIn (k ⁻¹' Set.range i.left) (N.of.obj.curve.marking (Fin.last m) y)
  let B := fun j => q ⁻¹' Set.range (d.right j)
  let C := fun j => r ⁻¹' Set.range (e.right j)
  have eq : A = f ⁻¹' D := by
    have map : f ≫ k = l := by
      unfold k
      rw [← Category.assoc,p.iso.hom.hom.hom_comp_map]
    have mark : f x = N.of.obj.curve.marking (Fin.last m) y :=
      congrArg (fun t : S ⟶ N.of.obj.curve.total => t y)
        (p.iso.hom.hom.curve.marking_comp_hom (Fin.last m))
    have h : f '' A = D := by
      unfold A D
      rw [← map,← mark]
      exact f.homeomorph.isInducing.image_connectedComponentIn_preimage
        (F := k ⁻¹' Set.range i.left) (y := x) (fun z _ => f.homeomorph.surjective z)
    rw [← h]
    exact (Set.preimage_image_eq A (show Function.Injective f from f.homeomorph.injective)).symm
  have ha : A = q ⁻¹' Set.range d.left :=
    bigJFixed_reference_centre Y F i G d cover dis meet v thin
  have hd : D = r ⁻¹' Set.range e.left :=
    bigJFixed_reference_centre Y F i H e cover₂ dis₂ meet₂ w thin₂
  refine ⟨ha.symm.trans (eq.trans (congrArg (fun E => f ⁻¹' E) hd)),?_⟩
  obtain ⟨a,pa,cb,db,cov,mb,pb,ib⟩ := bigJFixed_reference_ranges Y F i G d cover dis meet v thin
  obtain ⟨b,pb',cc,dc,cov',mc,pc,ic⟩ := bigJFixed_reference_ranges Y F i H e cover₂ dis₂ meet₂ w thin₂
  have closed : IsClosed A := ha.symm ▸ d.left.isClosedEmbedding.isClosed_range.preimage q.continuous
  have full : A ∪ (⋃ j, f ⁻¹' C j) = Set.univ := by
    rw [eq,← Set.preimage_iUnion,← Set.preimage_union,show D ∪ ⋃ j, C j = Set.univ from cov']
    rfl
  have inter (j) : (f ⁻¹' C j) ∩ A = f ⁻¹' {b j} := by
    rw [eq,← Set.preimage_inter,show C j ∩ D = {b j} from mc j]
  obtain ⟨π,hπ,_⟩ := bigJFixed_match_ranges A closed (fun i : Empty => i.elim)
    B Empty.elim (fun j => f ⁻¹' C j) Empty.elim cb db cov (fun i => i.elim)
    (fun j => ⟨pb j,by rw [show B j ∩ A = {a j} from mb j]; exact Set.subsingleton_singleton,
      Or.inr (ib j)⟩) (fun j => (cc j).preimage f.continuous)
    (fun j k ne => Set.disjoint_left.mpr fun _ h g => Set.disjoint_left.mp (dc j k ne) h g)
    full (fun i => i.elim) (fun j => ⟨f.homeomorph.isPreconnected_preimage.mpr (pc j),
      by rw [inter]; exact Set.subsingleton_singleton.preimage f.homeomorph.injective,
      Or.inr (by
        intro fin
        apply ic j
        change (C j).Finite
        rw [← Set.image_preimage_eq (C j) (show Function.Surjective f from f.homeomorph.surjective)]
        exact fin.image f)⟩)
  refine ⟨a,pa,π,fun j => ⟨hπ j,?_⟩⟩
  have h : a j ∈ B j ∩ A := by rw [show B j ∩ A = {a j} from mb j]; exact rfl
  rw [hπ,inter] at h
  exact (congrArg r (show f (a j) = b (π j) from h)).trans (pb' (π j))
end HodgeAtoms
