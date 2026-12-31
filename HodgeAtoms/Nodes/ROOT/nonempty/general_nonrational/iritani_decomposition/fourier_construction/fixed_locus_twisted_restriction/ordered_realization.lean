module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.degree_reindex
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits IsLocalRing Opposite
local notation "S" => Spec (CommRingCat.of ℂ)
/-- Each admissible reordering gives an actual matching object over the chart
and a comparison sending all its attachment sections to the prescribed ones. -/
theorem bigJFixed_ordered_realization (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over)
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (e : effectiveNumericalCurveClasses F.over.hom)
    (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
    (U : Over S) :
    let D := ↥(effectiveNumericalCurveClasses Y.over.hom)
    let Param := {p : ℕ × D // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    ∀ (A : Param → Type)
      (lift : ∀ l, A l → MarkedMapObject Y.over.hom U.hom (l.val.1+1) → Prop),
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    let C := ↥(representedStableMapNumericalFiber F e)
    ∀ stable : ∀ j, d (u j) ≠ 0 ∨ 3 ≤ k j + 1,
    let pack := fun j => (⟨(k j,d (u j)),stable j⟩ : Param)
    let T := C × (∀ j, A (pack j))
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    let data := fun (G : MarkedMapObject Y.over.hom U.hom (m+1))
      (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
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
      ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j)
    ∀ (z t : T) (π : Equiv.Perm (Fin n)), ok z t π →
    ∀ (G : MarkedMapObject Y.over.hom U.hom (m+1))
      (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total),
    data G P b →
    markedMapDescendedDegreeOpen F.structureMap (s+1) U (P 0) z.1.val.2 = ⊤ →
    (∀ j, lift _ (z.2 j) (P j.succ)) →
    ∀ {X : Type 1} (H : X → MarkedMapObject Y.over.hom U.hom (m+1))
      (R : X → ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (r : ∀ x j, (R x j).of.obj.curve.total ⟶ (H x).of.obj.curve.total),
    (∀ x, data (H x) (R x) (r x)) →
    (∀ (C : MarkedMapObject F.over.hom U.hom (s+1))
      (M : ∀ j, MarkedMapObject Y.over.hom U.hom (k j+1)),
      (degreeStableMapProperty F (s+1) t.1.val.2).prop ⟨op U⟩ C →
      (∀ j, lift _ (t.2 j) (M j)) →
      (∀ j, C.of.obj.curve.marking (u j).castSucc ≫ C.of.obj.map ≫ pullback.fst _ _ ≫ i.left =
        (M j).of.obj.curve.marking (Fin.last (k j)) ≫ (M j).of.obj.map ≫ pullback.fst _ _) →
      ∃ x, Nonempty (R x 0 ≅ C) ∧ ∀ j : Fin n, Nonempty (R x j.succ ≅ M j)) →
    ∃ (x : X) (g : H x ⟶ G), ∀ j,
      ((R x 0).of.obj.curve.marking (u j).castSucc ≫ r x 0) ≫ g.iso.hom.hom.curve.hom =
      (P 0).of.obj.curve.marking (u (π j)).castSucc ≫ b 0 := by
  intro D Param A lift L k W inc N C stable pack T ok data z t π h G P b hp deg hl X H R r hr obj
  obtain ⟨fix,dd,centre,arm⟩ := h
  obtain ⟨part,lab,ho,hc,ha,rest⟩ := hp
  obtain ⟨ρ,Q,b',⟨st,_,base,map,att,mark,glue⟩,ctr,tips,nodes⟩ :=
    bigJFixed_projected_reorder i u σ G part lab ho hc ha P b rest π fix
  have hQ : (degreeStableMapProperty F (s+1) t.1.val.2).prop ⟨op U⟩ (Q 0) := by
    refine degreeStableMapProperty_intro ?_ (stableMapObjectProperty_prop_iff.mpr (st 0))
    rw [ctr,centre]
    exact (oneNode_degree_reindex F U (P 0) ρ.toEmbedding z.1.val.2).trans deg
  have hM (j) : lift _ (t.2 j) (Q j.succ) := by
    have aux {l l' : Param} (e : l = l') (a : A l) (a' : A l')
        (M : MarkedMapObject Y.over.hom U.hom (l.val.1+1))
        (M' : MarkedMapObject Y.over.hom U.hom (l'.val.1+1))
        (ha : HEq a a') (hm : HEq M M') (h : lift l' a' M') : lift l a M := by
      subst l'
      rwa [eq_of_heq ha,eq_of_heq hm]
    exact aux (l := pack j) (l' := pack (π j)) (Subtype.ext (Prod.ext
      (bigJFixed_order_labels σ u π fix j).choose.symm (dd j).symm)) _ _ _ _ (arm j) (tips j) (hl _)
  have hev (j) : (Q 0).of.obj.curve.marking (u j).castSucc ≫ (Q 0).of.obj.map ≫
      pullback.fst _ _ ≫ i.left = (Q j.succ).of.obj.curve.marking (Fin.last (k j)) ≫
        (Q j.succ).of.obj.map ≫ pullback.fst _ _ := by
    have h := congrArg (· ≫ G.of.obj.map ≫ pullback.fst _ _) (att j)
    rw [Category.assoc,Category.assoc,map,map] at h
    have e : (inc j.succ).left = 𝟙 Y.over.left := rfl
    erw [e,Category.comp_id] at h
    exact h
  obtain ⟨x,⟨fc⟩,fa⟩ := obj _ _ hQ hM hev
  obtain ⟨part',lab',ho',hc',ha',_,_,base',map',att',mark',glue'⟩ := hr x
  have marks (a) : (R x (part a)).of.obj.curve.marking (lab a) ≫ r x (part a) =
      (H x).of.obj.curve.marking a := by
    let sec := fun z : Σ j, Fin (N j) => (R x z.1).of.obj.curve.marking z.2 ≫ r x z.1
    refine (congrArg sec (show (⟨part a,lab a⟩ : Σ j, Fin (N j)) = ⟨part' a,lab' a⟩ from ?_)).trans (mark' a)
    induction a using Fin.lastCases with
    | last => exact ho.trans ho'.symm
    | cast a =>
      by_cases h : σ a ∈ Set.range u
      · obtain ⟨j,hj⟩ := h
        obtain ⟨l,rfl⟩ : a ∈ Set.range ((L (u j)).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
        exact (ha j l).trans (ha' j l).symm
      · exact (hc a h).trans (hc' a h).symm
  let slots : Fin n ↪ Fin (N 0) := ⟨fun j => (u j).castSucc,
    fun _ _ h => u.injective (Fin.castSucc_injective _ h)⟩
  obtain ⟨g,hg⟩ := bigJFixed_projected_assembly (m := N) (W := fun j => (W j).left)
    (fun j => (W j).hom) (fun j => (inc j).left) (R x) Q (H x) G slots
    (fun j => Fin.last (k j)) (r x) b' base' base map' map att' att part lab marks mark glue' glue
    (Fin.cases fc.hom (fun j => (fa j).some.hom))
  exact ⟨x,g,fun j => (hg j).trans (nodes j)⟩
end HodgeAtoms
