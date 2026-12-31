module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pieces_shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_fibres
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
/-- The assignment records the free and branch labels and realizes the shape
with the actual central and branch degrees at any complex point where
the attaching components on the branches are singletons. -/
theorem bigJFixed_chart_assignment (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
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
    let L := fun w => Finset.univ.filter fun a => σ a = w
    (∀ w : {w // w ∉ Set.range d.slot}, L w.val = {e (.inl w)}) ∧
    (∀ j, ∃ p : Fin (L (d.slot j)).card ≃ Fin (d.count j),
      ∀ a, (L (d.slot j)).orderEmbOfFin rfl a = e (.inr ⟨j,p a⟩)) ∧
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
  obtain ⟨σ,free,labels⟩ := bigJFixed_slot_fibres d.slot d.count e
  refine ⟨σ,free,labels,?_⟩
  intro v A Q M d₀ deg hd₀ hd thin
  have := d.closed
  have := d.closedArm
  have := d.finite
  have : Subsingleton (Over.mk (𝟙 S)).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : IsClosedImmersion v.left :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id U.hom v.left (Over.w v)
  let y := closedPoint ℂ
  let q := pullback.fst G.of.obj.curve.toBase v.left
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
  choose b cb pb rb bb mb using fun j => bigJFixed_piece_pull (d.arm j).of.obj.curve
    G.of.obj.curve (d.right j) (d.baseArm j) v.left
  have gm : M.of.obj.map ≫ pullback.fst _ _ = q ≫ G.of.obj.map ≫ pullback.fst _ _ :=
    HilbertGraph.markedMapPull_map_fst Y.over.hom _ v G
  have mark (u) : M.of.obj.curve.marking u ≫ q = v.left ≫ G.of.obj.curve.marking u :=
    G.of.obj.curve.pullback_marking_fst _ _
  have sta := HilbertGraph.markedMapPull_isStableMap F.over.hom _ v d.centre d.stable
  have stb := fun j => HilbertGraph.markedMapPull_isStableMap Y.over.hom _ v (d.arm j) (d.stableArm j)
  refine @bigJFixed_pieces_shape Y F i m d.slots M A a sta d₀ hd₀ ca ba ?_ ?_ (ra.trans core.symm)
    d.I d.slot d.count Q b stb deg hd cb bb ?_ ?_ ?_ σ ?_ ?_ ?_ ?_
  · have am : A.of.obj.map ≫ pullback.fst _ _ = pullback.fst d.centre.of.obj.curve.toBase v.left ≫
        d.centre.of.obj.map ≫ pullback.fst _ _ :=
      HilbertGraph.markedMapPull_map_fst F.over.hom _ v d.centre
    erw [gm,← Category.assoc,pa.w,Category.assoc,d.map,← Category.assoc A.of.obj.map,am]
    erw [Category.assoc,Category.assoc] <;> rfl
  · apply (cancel_mono q).mp
    erw [Category.assoc,ma,mark,d.output]
  · intro j
    have qm : (Q j).of.obj.map ≫ pullback.fst _ _ =
        pullback.fst (d.arm j).of.obj.curve.toBase v.left ≫ (d.arm j).of.obj.map ≫ pullback.fst _ _ :=
      HilbertGraph.markedMapPull_map_fst Y.over.hom _ v (d.arm j)
    erw [gm,← Category.assoc,(pb j).w,Category.assoc,d.mapArm,qm] <;> rfl
  · intro z
    erw [ra]
    rcases cover (q z) with h|⟨j,h⟩
    · exact .inl h
    exact .inr ⟨j,by erw [rb]; exact h⟩
  · intro j k ne
    erw [rb,rb]
    exact Set.disjoint_left.mpr fun _ h g => Set.disjoint_left.mp (dis j k ne) h g
  · intro j
    erw [rb,ra,← Set.preimage_inter,meet]
    let w := (d.slot j).castSucc
    have eq : (A.of.obj.curve.marking w ≫ a) ≫ q =
        v.left ≫ d.centre.of.obj.curve.marking w ≫ d.left := (Category.assoc ..).trans (ma w)
    ext z
    constructor
    · rintro ⟨u,hu⟩
      refine ⟨y,qi ?_⟩
      change ((A.of.obj.curve.marking w ≫ a) ≫ q) y = q z
      erw [eq,← hu]
      have h := congrArg G.of.obj.curve.toBase hu
      change ((d.centre.of.obj.curve.marking w ≫ d.left) ≫ G.of.obj.curve.toBase) u =
        (q ≫ G.of.obj.curve.toBase) z at h
      erw [Category.assoc,d.base,PointedPrestableFamily.marking_comp_toBase,pullback.condition] at h
      have eu : u = v.left y := h.trans (congrArg v.left (Subsingleton.elim _ _))
      erw [eu]
      rfl
    · rintro ⟨u,rfl⟩
      exact ⟨v.left u,congrArg (fun t : S ⟶ G.of.obj.curve.total => t u) eq.symm⟩
  · intro j
    apply (cancel_mono q).mp
    erw [Category.assoc,mb,Category.assoc,ma,d.attach]
  · intro w hw
    let u := (⟨w,hw⟩ : {w // w ∉ Set.range d.slot})
    refine ⟨e (.inl u),free u,?_⟩
    apply (cancel_mono q).mp
    erw [Category.assoc,ma,mark]
    exact congrArg (v.left ≫ ·) (left u)
  · intro j
    obtain ⟨p,hp⟩ := labels j
    refine ⟨p,?_⟩
    intro r
    apply (cancel_mono q).mp
    erw [Category.assoc,mb,mark,hp,right]
end HodgeAtoms
