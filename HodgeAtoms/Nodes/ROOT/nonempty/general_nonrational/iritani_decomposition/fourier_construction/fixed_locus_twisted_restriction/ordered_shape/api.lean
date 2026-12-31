module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pieces_shape
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_ranges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.thin_iso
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
/-- The ordered projection on a complex matching object realizes the requested
shape, with no change of the labels of coincident arm degrees. -/
theorem bigJFixed_ordered_shape (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] {n s m : ℕ}
    (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (e : effectiveNumericalCurveClasses F.over.hom)
    (d : Fin s → effectiveNumericalCurveClasses Y.over.hom) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    let data := fun (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U)
        (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total) =>
      ∃ (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
      let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
      c (Fin.last m) = ⟨0,Fin.last s⟩ ∧
      (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
      (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
      (∀ j, (P j).of.obj.IsStableMap) ∧
      (∀ j, IsClosedImmersion (b j)) ∧
      (∀ j, b j ≫ G.of.obj.curve.toBase = (P j).of.obj.curve.toBase) ∧
      (∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ =
        (P j).of.obj.map ≫ pullback.fst _ _ ≫ (inc j).left) ∧
      (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 =
        (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ b j.succ) ∧
      (∀ a, (P (part a)).of.obj.curve.marking (lab a) ≫ b (part a) = G.of.obj.curve.marking a) ∧
      (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
        (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
          (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
        ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j) ∧
      ∀ j : Fin n, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}
    (∀ w, w ∉ Set.range u → d w = 0) →
    let pt := Over.mk (𝟙 S)
    ∀ (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
      (P : ∀ j, MarkedMapObject (W j).hom (𝟙 S) (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total),
    data pt G P (𝟙 pt) b →
    (∃ β ∈ representedStableMapHomologyClasses F.over e,
      markedMapDescendedDegreeOpen F.structureMap (s+1) pt (P 0) β = ⊤) →
    (∀ j, ∃ β ∈ representedStableMapHomologyClasses Y.over (d (u j)),
      markedMapDescendedDegreeOpen Y.structureMap (k j+1) pt (P j.succ) β = ⊤) →
    IsBigJFixedShape Y F i G ⟨s,e,σ,d⟩ := by
  intro L k W inc N free data zero pt G P b h he hd
  obtain ⟨part,lab,ho,hc,ha,st,cl,base,map,att,mark,glue,thin⟩ := h
  let D := bigJFixed_projected_star (U := pt) i u σ G P b part lab free ho hc ha st cl base map att mark glue
  obtain ⟨cover,dis,meet,_⟩ := bigJFixed_star_ranges D
  let y := closedPoint ℂ
  let Z := (G.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left
  let x := G.of.obj.curve.marking (Fin.last m) y
  let z := fun j : Fin n => (P j.succ).of.obj.curve.marking (Fin.last (k j)) y
  have hx : x ∈ Set.range (b 0) :=
    ⟨(P 0).of.obj.curve.marking (Fin.last s) y,congrArg (fun f : S ⟶ G.of.obj.curve.total => f y) D.output⟩
  have inside : Set.range (b 0) ⊆ Z := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,congrArg (fun f : (P 0).of.obj.curve.total ⟶ Y.scheme => f a) (map 0).symm⟩
  have all : Set.range (b 0) ∪ (⋃ j : Fin n, Set.range (b j.succ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    rcases cover a with h|⟨j,h⟩
    · exact .inl h
    exact .inr (Set.mem_iUnion.mpr ⟨j,h⟩)
  have hit (j : Fin n) : Set.range (b j.succ) ∩ Set.range (b 0) = {b j.succ (z j)} := by
    have : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    refine (meet j).trans ?_
    change Set.range ((P 0).of.obj.curve.marking (u j).castSucc ≫ b 0) = _
    rw [att]
    ext a
    constructor
    · rintro ⟨w,rfl⟩
      rw [Subsingleton.elim w y]
      rfl
    · intro ha
      exact ⟨y,(Set.mem_singleton_iff.mp ha).symm⟩
  have isolated (j : Fin n) : connectedComponentIn ((b j.succ) ⁻¹' Z) (z j) = {z j} := by
    have hh := (bigJFixed_thin_iso i ((markedMapPullId Y.over.hom (k j+1) pt).hom.app (P j.succ))
      (Fin.last _) (thin j)).1
    have hm : b j.succ ≫ G.of.obj.map ≫ pullback.fst _ _ =
        (P j.succ).of.obj.map ≫ pullback.fst _ _ := D.mapArm j
    change connectedComponentIn ((b j.succ ≫ G.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) _ = _
    rw [hm]
    exact hh
  have core := (bigJFixed_complex_star (J := Unit) (P 0).of.obj.curve
    (fun j : Fin n => (P j.succ).of.obj.curve) (b 0) (fun j : Fin n => b j.succ)
    Z x hx inside all dis z hit isolated).1
  have ext : Function.extend u (fun j => d (u j)) (fun _ => 0) = d := by
    funext w
    by_cases hw : w ∈ Set.range u
    · obtain ⟨j,rfl⟩ := hw
      exact u.injective.extend_apply _ _ _
    rw [Function.extend_apply' _ _ _ hw,zero w hw]
  obtain ⟨_,mid,arm,_⟩ := bigJFixed_projected_marks (U := pt) (F := F.over) (Y := Y.over)
    y u σ G P b part lab ho hc ha mark
  rw [← ext]
  refine @bigJFixed_pieces_shape Y F i m s G (P 0) (b 0) (st 0) e he (cl 0) (base 0)
    (map 0) D.output core (Fin n) u k (fun j => P j.succ) (fun j => b j.succ)
    (fun j => st j.succ) (fun j => d (u j)) hd (fun j => cl j.succ)
    (fun j => base j.succ) D.mapArm cover dis σ meet (fun j => (att j).symm) ?_
    (fun j => ⟨Equiv.refl _,arm j⟩)
  intro w hw
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (free w hw)
  have eq := (Finset.mem_filter.mp (show a ∈ L w by rw [ha]; exact Finset.mem_singleton_self _)).2
  subst w
  exact ⟨a,ha,mid a hw⟩
end HodgeAtoms
