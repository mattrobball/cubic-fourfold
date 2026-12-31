module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pruning
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pruning.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.stable_contracted_curve_three_markings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_contracts_all_components.fiber_class_zero_contracts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_degree
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing (oneCyclePairing)
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- Replace the free slot of a stationary vertex corresponding to one cut node by its removed branch, leaving the central curve unchanged and restoring the ordered input list. -/
theorem bigJFixed_graft
    (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (m : ℕ) (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (l : ℕ) (A : MarkedMapObject Y.over.hom (𝟙 S) (l+1+1))
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total) (cut : IsBigJFixedPruning Y F i G A a)
    (g) (hg : IsBigJFixedShape Y F i A g) :
    ∃ g', IsBigJFixedShape Y F i G g' := by
  obtain ⟨ha,haπ,ham,hao,hn,he,k,u,v,hu,hv,huv,huv',hau,B,b,hs,hb,hbπ,hbm,hbo,hbv,hba,hcover⟩ :=
    (IsBigJFixedPruning_iff Y F i G A a).mp cut
  let C := G.of.obj.curve
  let H := A.of.obj.curve
  let node := H.marking (Fin.last l).castSucc
  obtain ⟨db,β,hβ,htop⟩ := bigJFixed_point_degree Y (k+1) B hs
  have hdb : k = 1 → db ≠ 0 := by
    intro hk hz
    have bound := bigJFixed_branch_degree Y (k+1) B hs db β hβ htop hz
    omega
  rcases g with ⟨s,e,σ,d⟩
  obtain ⟨X,x,hX,hdeg,hx,hxπ,hxm,hxo,hxr,Z,hZ,hZc,hslots⟩ :=
    (IsBigJFixedShape_iff Y F i A _).mp hg
  rw [← hxr] at hn he
  let o := σ (Fin.last l)
  let L := fun j => Finset.univ.filter fun z => σ z = j
  let sec := fun j : Fin s => X.of.obj.curve.marking j.castSucc ≫ x
  have ho : L o = {Fin.last l} ∧ Z o = ∅ ∧ sec o = node := by
    have hslt := hslots o
    dsimp only at hslt
    have hm : Fin.last l ∈ L o := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    split_ifs at hslt with hfree
    · have hcard : (L o).card = 1 := hfree.1
      have hsingle : L o = {Fin.last l} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hm,fun _ hy => Finset.card_le_one.mp hcard.le _ hy _ hm⟩
      refine ⟨hsingle,hslt.1,hslt.2.trans ?_⟩
      have eq : (L o).orderEmbOfFin rfl ⟨0,by omega⟩ = Fin.last l :=
        Finset.card_le_one.mp hcard.le _ (Finset.orderEmbOfFin_mem _ _ _) _ hm
      exact congrArg (fun z => H.marking z.castSucc) eq
    · obtain ⟨D,c,_,_,hc,_,_,hr,hi,hl,hmk⟩ := hslt
      obtain ⟨j,hj⟩ : Fin.last l ∈ Set.range ((L o).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hm
      have hmark : D.of.obj.curve.marking j.castSucc ≫ c = node :=
        (hmk j).trans (congrArg (fun z => H.marking z.castSucc) hj)
      let p := closedPoint ℂ
      have hp : node p ∈ Z o := by
        rw [← hr,← hmark]
        exact ⟨_,rfl⟩
      have hp' : node p ∈ Set.range (D.of.obj.curve.marking (Fin.last _) ≫ c) := by
        rw [hl,← hi]
        exact ⟨hp,hn⟩
      obtain ⟨q,hq⟩ := hp'
      have heq := c.isClosedEmbedding.injective
        (show c ((D.of.obj.curve.marking (Fin.last _)) q) =
            c ((D.of.obj.curve.marking j.castSucc) p) from
          hq.trans (congrArg (fun f : S ⟶ H.total => f p) hmark.symm))
      exact False.elim (Set.disjoint_left.mp
        (D.of.obj.curve.pairwise_disjoint_range (Fin.castSucc_ne_last j))
        ⟨p,rfl⟩ ⟨q,heq⟩)
  let σ' := fun t : Fin m => if h : t ∈ Set.range u then σ h.choose.castSucc else o
  have su (r) : σ' (u r) = σ r.castSucc := by
    have h : u r ∈ Set.range u := ⟨r,rfl⟩
    unfold σ'
    rw [dite_eq_left h, u.injective h.choose_spec]
  have sv (r) : σ' (v r) = o :=
    dite_eq_right (fun h => Set.disjoint_left.mp huv h ⟨r,rfl⟩)
  have sne (r : Fin l) : σ r.castSucc ≠ o := by
    intro h
    have ht : r.castSucc ∈ L o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [ho.1] at ht
    exact Fin.castSucc_ne_last r (Finset.mem_singleton.mp ht)
  let L' := fun j => Finset.univ.filter fun z => σ' z = j
  let Z' := fun j => if j = o then Set.range b else a '' Z j
  let d' := fun j => if j = o then db else d j
  have hdis (j) (hj : j ≠ o) : Disjoint (a '' Z j) (Set.range b) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ hbt
    have hp : a t ∈ Set.range (node ≫ a) := by rw [← hba]; exact ⟨hbt,t,rfl⟩
    obtain ⟨p,hp⟩ := hp
    have ht' : node p = t := a.isClosedEmbedding.injective hp
    have hslot := hslots j
    dsimp only at hslot
    split_ifs at hslot
    · rw [hslot.1] at ht; exact ht
    obtain ⟨_,_,_,_,_,_,_,_,heq,_⟩ := hslot
    have hnode : node p ∈ Set.range (sec j) := by
      change node p ∈ Set.range (X.of.obj.curve.marking j.castSucc ≫ x)
      rw [← heq]
      refine ⟨ht'.symm ▸ ht,?_⟩
      rw [← ho.2.2]
      exact ⟨_,rfl⟩
    obtain ⟨q,hq⟩ := hnode
    rw [← ho.2.2] at hq
    exact Set.disjoint_left.mp (X.of.obj.curve.pairwise_disjoint_range
      (show j.castSucc ≠ o.castSucc from fun h => hj (Fin.castSucc_injective _ h)))
      ⟨q,rfl⟩ ⟨p,(x.isClosedEmbedding.injective hq).symm⟩
  refine ⟨⟨s,e,σ',d'⟩,(IsBigJFixedShape_iff Y F i G _).mpr ?_⟩
  refine ⟨X,x ≫ a,hX,hdeg,inferInstance,?_,?_,?_,?_,Z',?_,?_,?_⟩
  · rw [Category.assoc,haπ,hxπ]
  · rw [Category.assoc,← Category.assoc a,ham,hxm]
  · rw [← Category.assoc,hxo,hao]
  · exact (Set.range_comp (g := ⇑a) (f := ⇑x)).trans he
  · intro r t hrt
    by_cases hr : r = o
    · subst r
      simpa only [Z',ite_eq_left rfl,ite_eq_right (Ne.symm hrt)] using (hdis t (Ne.symm hrt)).symm
    by_cases ht : t = o
    · subst t
      simpa only [Z',ite_eq_left rfl,ite_eq_right hr] using hdis r hr
    simp only [Z',ite_eq_right hr,ite_eq_right ht]
    exact Set.disjoint_left.mpr (by
      rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,heq⟩
      exact Set.disjoint_left.mp (hZ r t hrt) hp ((a.isClosedEmbedding.injective heq) ▸ hq))
  · apply Set.eq_univ_of_forall
    intro p
    rcases Set.eq_univ_iff_forall.mp hcover p with ⟨t,rfl⟩|hp
    · rcases Set.eq_univ_iff_forall.mp hZc t with ⟨r,rfl⟩|ht
      · exact Or.inl ⟨r,rfl⟩
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
      have hne : j ≠ o := by rintro rfl; rw [ho.2.1] at hj; exact hj
      exact Or.inr (Set.mem_iUnion.mpr ⟨j,by simp only [Z',ite_eq_right hne]; exact ⟨t,hj,rfl⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨o,by simpa only [Z',ite_eq_left rfl]⟩)
  · intro j
    dsimp only
    let Realize := fun (n : ℕ) (f : Fin n → Fin m) =>
      let mark := X.of.obj.curve.marking j.castSucc ≫ x ≫ a
      if h : n = 1 ∧ d' j = 0 then
        Z' j = ∅ ∧ mark = C.marking (f ⟨0,by omega⟩).castSucc
      else
        ∃ (D : MarkedMapObject Y.over.hom (𝟙 S) (n+1)) (c : D.of.obj.curve.total ⟶ C.total),
          D.of.obj.IsStableMap ∧
          (∃ γ ∈ representedStableMapHomologyClasses Y.over (d' j),
            markedMapDescendedDegreeOpen Y.structureMap (n+1) (Over.mk (𝟙 S)) D γ = ⊤) ∧
          IsClosedImmersion c ∧ c ≫ C.toBase = D.of.obj.curve.toBase ∧
          c ≫ G.of.obj.map ≫ pullback.fst _ _ = D.of.obj.map ≫ pullback.fst _ _ ∧
          Set.range c = Z' j ∧ Z' j ∩ Set.range (x ≫ a) = Set.range mark ∧
          D.of.obj.curve.marking (Fin.last n) ≫ c = mark ∧
          ∀ r : Fin n, D.of.obj.curve.marking r.castSucc ≫ c = C.marking (f r).castSucc
    change Realize (L' j).card ((L' j).orderEmbOfFin rfl)
    have present (n : ℕ) (w : Fin n → Fin m) (hw : StrictMono w)
        (hr : Set.range w = ↑(L' j)) (hrw : Realize n w) :
        Realize (L' j).card ((L' j).orderEmbOfFin rfl) := by
      have hset : Finset.univ.image w = L' j := by
        apply Finset.coe_injective
        rw [Finset.coe_image,Finset.coe_univ,Set.image_univ,hr]
      have hcard : (L' j).card = n := by
        rw [← hset,Finset.card_image_of_injective _ hw.injective,Finset.card_univ,Fintype.card_fin]
      subst n
      have eq := Finset.orderEmbOfFin_unique (s := L' j) rfl
        (f := w) (fun r => by rw [← hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)) hw
      exact eq ▸ hrw
    by_cases hj : j = o
    · subst j
      refine present k v hv ?_ ?_
      · ext t
        change t ∈ Set.range v ↔ t ∈ L' o
        unfold L'
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨r,rfl⟩; exact ⟨Finset.mem_univ _,sv r⟩
        · rintro ⟨_,ht⟩
          rcases Set.eq_univ_iff_forall.mp huv' t with ⟨r,rfl⟩|h
          · exact False.elim (sne r ((su r).symm.trans ht))
          · exact h
      · have heqo : X.of.obj.curve.marking o.castSucc ≫ x ≫ a = node ≫ a := by
          rw [← Category.assoc]
          exact congrArg (fun f => f ≫ a) ho.2.2
        dsimp only [Realize,d',Z']
        simp only
        rw [dite_eq_right (fun h => hdb h.1 h.2),heqo]
        refine ⟨B,b,hs,⟨β,hβ,htop⟩,hb,hbπ,?_,rfl,?_,hbo,hbv⟩
        · rw [← Category.assoc,hbm]
        · apply Set.Subset.antisymm
          · intro t ht
            rw [← hba]
            rcases ht with ⟨ht,r,rfl⟩
            exact ⟨ht,_,rfl⟩
          · rintro _ ⟨t,rfl⟩
            have ht : (node ≫ a) t ∈ Set.range b ∩ Set.range a := by
              rw [hba]; exact ⟨t,rfl⟩
            refine ⟨ht.1,_,congrArg (fun f : S ⟶ C.total => f t) heqo⟩
    · let f := (L j).orderEmbOfFin rfl
      have hfj (r) : σ (f r) = j :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (L j) rfl r)).2
      have hflt (r) : (f r).val < l := by
        have hne : f r ≠ Fin.last l := fun e => hj ((hfj r).symm.trans (congrArg σ e))
        exact Fin.val_lt_last hne
      let z : Fin (L j).card → Fin l := fun r => ⟨(f r).val,hflt r⟩
      have hz (r) : (z r).castSucc = f r := rfl
      have hmono : StrictMono z := fun _ _ h => f.strictMono h
      refine present (L j).card (u ∘ z) (hu.comp hmono) ?_ ?_
      · ext t
        change t ∈ Set.range (u ∘ z) ↔ t ∈ Finset.univ.filter (fun t => σ' t = j)
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨r,rfl⟩
          exact ⟨Finset.mem_univ _,(su (z r)).trans (hfj r)⟩
        · rintro ⟨_,ht⟩
          rcases Set.eq_univ_iff_forall.mp huv' t with ⟨r,rfl⟩|⟨r,rfl⟩
          · obtain ⟨p,hp⟩ : r.castSucc ∈ Set.range f := by
              rw [show Set.range f = ↑(L j) from Finset.range_orderEmbOfFin _ _]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(su r).symm.trans ht⟩
            exact ⟨p,congrArg (⇑u) (Fin.castSucc_injective l ((hz p).trans hp))⟩
          · exact False.elim (hj (ht.symm.trans (sv r)))
      · have old := hslots j
        dsimp only [Realize,Z',d']
        simp only [ite_eq_right hj]
        dsimp only at old
        by_cases h : (L j).card = 1 ∧ d j = 0
        · rw [dite_eq_left h] at old ⊢
          refine ⟨by rw [old.1,Set.image_empty],?_⟩
          rw [← Category.assoc,old.2]
          exact hau (z ⟨0,by rw [h.1]; decide⟩)
        · rw [dite_eq_right h] at old ⊢
          obtain ⟨D,c,hD,hγ,hc,hcπ,hcm,hr,hi,hl,hmk⟩ := old
          refine ⟨D,c ≫ a,hD,hγ,inferInstance,?_,?_,?_,?_,?_,?_⟩
          · rw [Category.assoc,haπ,hcπ]
          · rw [Category.assoc,← Category.assoc a,ham,hcm]
          · exact (Set.range_comp (g := ⇑a) (f := ⇑c)).trans (congrArg (Set.image ⇑a) hr)
          · rw [← Category.assoc]
            change a '' Z j ∩ Set.range (⇑a ∘ ⇑x) = Set.range (⇑a ∘ ⇑(sec j))
            rw [Set.range_comp, Set.range_comp,← Set.image_inter a.isClosedEmbedding.injective,hi]
          · rw [← Category.assoc,hl,Category.assoc]
          · intro r
            rw [← Category.assoc,hmk]
            exact hau (z r)

end HodgeAtoms
