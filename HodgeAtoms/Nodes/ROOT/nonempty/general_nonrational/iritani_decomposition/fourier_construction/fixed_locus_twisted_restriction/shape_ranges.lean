module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_infinite

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- Adjoining the attaching section to every branch gives a closed disjoint
family. A free slot is a singleton carrying a label. Every other slot is an
infinite embedded stable map of the indicated numerical class. -/
theorem bigJFixed_shape_ranges (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) {m s : ℕ} (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (e : effectiveNumericalCurveClasses F.over.hom)
    (σ : Fin m → Fin s) (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
    (h : IsBigJFixedShape Y F i G ⟨s,e,σ,d⟩) :
    let C := G.of.obj.curve
    let f := G.of.obj.map ≫ pullback.fst Y.over.hom (𝟙 S)
    let A := connectedComponentIn (f ⁻¹' Set.range i.left)
      ((C.marking (Fin.last m)) (closedPoint ℂ))
    let x := fun l : Fin m => C.marking l.castSucc (closedPoint ℂ)
    ∃ B : Fin s → Set C.total, IsClosed A ∧
      (∀ u, IsClosed (B u)) ∧ (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
      A ∪ (⋃ u, B u) = Set.univ ∧ (∀ l, x l ∈ B (σ l)) ∧
      ∀ u, _root_.IsPreconnected (B u) ∧ (B u ∩ A).Subsingleton ∧
        ((B u).Subsingleton ∧ d u = 0 ∧ (∃ l, σ l = u) ∨
          (B u).Infinite ∧ ∃ (n : ℕ) (P : MarkedMapObject Y.over.hom (𝟙 S) n)
            (b : P.of.obj.curve.total ⟶ C.total),
            P.of.obj.IsStableMap ∧
            (∃ β ∈ representedStableMapHomologyClasses Y.over (d u),
              markedMapDescendedDegreeOpen Y.structureMap n (Over.mk (𝟙 S)) P β = ⊤) ∧
            IsClosedImmersion b ∧ Set.range b = B u ∧ b ≫ f = P.of.obj.map ≫ pullback.fst _ _) := by
  intro C f W x
  obtain ⟨A,a,_,_,ha,_,_,_,hr,Z,hdis,hcov,hZ⟩ := (IsBigJFixedShape_iff Y F i G _).mp h
  change Set.range a = W at hr
  let sec := fun u : Fin s => A.of.obj.curve.marking u.castSucc ≫ a
  let B := fun u => Z u ∪ Set.range (sec u)
  have inter (u) : B u ∩ W = Set.range (sec u) := by
    rw [← hr]
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hy|hy,hya⟩
      · have hz := hZ u
        dsimp only at hz
        split_ifs at hz
        · exact (Set.notMem_empty y (hz.1 ▸ hy)).elim
        obtain ⟨_,_,_,_,_,_,_,_,hi,_⟩ := hz
        exact hi ▸ (show y ∈ Z u ∩ Set.range a from ⟨hy,hya⟩)
      · exact hy
    · rintro _ ⟨t,rfl⟩
      exact ⟨Or.inr ⟨t,rfl⟩,⟨_,rfl⟩⟩
  have sub (u) : (Set.range (sec u)).Subsingleton := by
    rintro _ ⟨t,rfl⟩ _ ⟨t',rfl⟩
    rw [Subsingleton.elim t t']
  refine ⟨B,hr ▸ a.isClosedEmbedding.isClosed_range,?_,?_,?_,?_,?_⟩
  · intro u
    have hc := (sec u).isClosedEmbedding.isClosed_range
    apply IsClosed.union _ hc
    have hz := hZ u
    dsimp only at hz
    split_ifs at hz
    · rw [hz.1]; exact isClosed_empty
    obtain ⟨_,b,_,_,_,_,_,hb,_⟩ := hz
    rw [← hb]
    exact b.isClosedEmbedding.isClosed_range
  · intro u v huv
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    by_cases hya : y ∈ W
    · have hu : y ∈ B u ∩ W := ⟨hy,hya⟩
      have hv : y ∈ B v ∩ W := ⟨hy',hya⟩
      rw [inter] at hu hv
      obtain ⟨t,ht⟩ := hu
      obtain ⟨t',ht'⟩ := hv
      have e' : A.of.obj.curve.marking u.castSucc t = A.of.obj.curve.marking v.castSucc t' :=
        a.isClosedEmbedding.injective (ht.trans ht'.symm)
      exact Set.disjoint_left.mp (A.of.obj.curve.pairwise_disjoint_range
        (Fin.castSucc_injective _ |>.ne huv)) ⟨t,rfl⟩ ⟨t',e'.symm⟩
    have aux (k) (hk : y ∈ B k) : y ∈ Z k := hk.resolve_right (by
      rintro ⟨t,rfl⟩
      exact hya (hr ▸ (show sec k t ∈ Set.range a from ⟨_,rfl⟩)))
    exact Set.disjoint_left.mp (hdis u v huv) (aux u hy) (aux v hy')
  · rw [← hr]
    exact Set.eq_univ_of_univ_subset (hcov ▸ (show Set.range a ∪ (⋃ u, Z u) ⊆
      Set.range a ∪ (⋃ u, B u) from Set.union_subset_union_right _ <|
        Set.iUnion_mono fun _ => Set.subset_union_left))
  · intro l
    let u := σ l
    let L := Finset.univ.filter fun j => σ j = u
    have hl : l ∈ Set.range (L.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    obtain ⟨v,hv⟩ := hl
    have hz := hZ u
    dsimp only at hz
    split_ifs at hz with hfree
    · right
      refine ⟨closedPoint ℂ,?_⟩
      have hv' : (⟨0,by rw [show L.card = 1 from hfree.1]; decide⟩ : Fin L.card) = v :=
        Fin.ext (by have : L.card = 1 := hfree.1; omega)
      change (A.of.obj.curve.marking u.castSucc ≫ a) _ = C.marking l.castSucc _
      rw [hz.2,hv',hv]
    · obtain ⟨P,b,_,_,_,_,_,hb,_,_,marks⟩ := hz
      left
      change x l ∈ Z u
      rw [← hb]
      refine ⟨P.of.obj.curve.marking v.castSucc (closedPoint ℂ),?_⟩
      change (P.of.obj.curve.marking v.castSucc ≫ b) _ = C.marking l.castSucc _
      rw [marks,hv]
  · intro u
    rw [inter]
    refine ⟨?_,sub u,?_⟩ <;> have hz := hZ u <;> dsimp only at hz <;> split_ifs at hz with hh
    · simp only [B,hz.1,Set.empty_union]
      exact (sub u).isPreconnected
    · obtain ⟨P,b,_,_,_,_,_,hb,hi,_⟩ := hz
      have : ConnectedSpace P.of.obj.curve.total :=
        GeometricallyConnected.connectedSpace_of_subsingleton P.of.obj.curve.toBase
      have hsub : Set.range (sec u) ⊆ Z u := hi ▸ Set.inter_subset_left
      rw [show B u = Set.range b from (Set.union_eq_self_of_subset_right hsub).trans hb.symm]
      exact isPreconnected_range b.continuous
    · left
      simp only [B,hz.1,Set.empty_union]
      refine ⟨sub u,hh.2,?_⟩
      obtain ⟨l,hl⟩ := Finset.card_pos.mp (hh.1.symm ▸ Nat.zero_lt_one)
      exact ⟨l,(Finset.mem_filter.mp hl).2⟩
    · right
      obtain ⟨P,b,hs,hd,hb,_,hm,hr',hi,_⟩ := hz
      have hsub : Set.range (sec u) ⊆ Z u := hi ▸ Set.inter_subset_left
      have eq : Set.range b = B u := hr'.trans (Set.union_eq_self_of_subset_right hsub).symm
      refine ⟨?_,_,P,b,hs,hd,hb,eq,hm⟩
      have : PrestableFamily P.of.obj.curve.toBase := P.of.obj.curve.prestableFamily
      have inf := bigJFixed_punctured_infinite P.of.obj.curve.toBase (𝟙 _)
        (by rw [show Set.range (𝟙 P.of.obj.curve.total) = Set.univ from
          Set.eq_univ_of_forall (fun y => ⟨y,rfl⟩), Set.compl_univ]; exact Set.finite_empty) (P.of.obj.curve.marking (Fin.last _) (closedPoint ℂ))
      rw [← eq]
      exact (inf.image b.isClosedEmbedding.injective.injOn).mono (Set.image_subset_range _ _)

end HodgeAtoms
