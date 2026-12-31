module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_arm
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- Order a star chart by prescribed slot and input bijections, keeping the
individual projections as explicit reindexings of the given families. -/
theorem bigJFixed_reference_projection {S : Scheme.{0}} {Y F U : Over S} (i : F ⟶ Y)
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (G : MarkedMapObject Y.hom U.hom (m+1)) (d : BigJFixedStarFamily i (B := U) G)
    (ρ : Fin s ≃ Fin d.slots) (π : Fin n ≃ d.I)
    (slot : ∀ j, ρ (u j) = d.slot (π j)) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F (fun _ => Y)
    let inc := Fin.cons (α := fun j => W j ⟶ Y) i (fun _ => 𝟙 Y)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    (∀ a : Fin m, σ a ∉ Set.range u →
      d.centre.of.obj.curve.marking (ρ (σ a)).castSucc ≫ d.left =
        G.of.obj.curve.marking a.castSucc) →
    ∀ e : ∀ j, Fin (k j) ≃ Fin (d.count (π j)),
    (∀ j (a : Fin (k j)), (d.arm (π j)).of.obj.curve.marking (e j a).castSucc ≫
      d.right (π j) = G.of.obj.curve.marking ((L (u j)).orderEmbOfFin rfl a).castSucc) →
    ∃ (r : Fin (s+1) ≃ Fin (d.slots+1))
      (t : ∀ j, Fin (k j+1) ≃ Fin (d.count (π j)+1)),
      r (Fin.last s) = Fin.last d.slots ∧ (∀ a, r a.castSucc = (ρ a).castSucc) ∧
      (∀ j, t j (Fin.last (k j)) = Fin.last _) ∧
      (∀ j a, t j a.castSucc = (e j a).castSucc) ∧
      let P := Fin.cons (α := fun j => MarkedMapObject (W j).hom U.hom (N j))
        ⟨⟨d.centre.of.obj.reindex r.toEmbedding,d.centre.of.property⟩⟩
        (fun j => ⟨⟨(d.arm (π j)).of.obj.reindex (t j).toEmbedding,(d.arm (π j)).of.property⟩⟩)
      ∃ (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
        (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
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
        ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j) := by
  intro L k W inc N free ctr e tip
  obtain ⟨r,ro,ri,rs⟩ := bigJFixed_order_arm _ d.stable ρ
  choose t to' ti ts using fun j => bigJFixed_order_arm _ (d.stableArm (π j)) (e j)
  refine ⟨r,t,ro,ri,to',ti,?_⟩
  intro P
  let b := Fin.cons (α := fun j => (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
    d.left (fun j => d.right (π j))
  obtain ⟨part,lab,_,_,_,_,ho,hc,ha⟩ := bigJFixed_tower_marks u σ free
  refine ⟨b,part,lab,ho,hc,ha,Fin.cases rs ts,Fin.cases d.closed (fun j => d.closedArm (π j)),
    Fin.cases d.base (fun j => d.baseArm (π j)),?_,?_,?_,?_⟩
  · refine Fin.cases d.map ?_
    intro j
    exact (d.mapArm (π j)).trans (by symm; change (d.arm (π j)).of.obj.map ≫ pullback.fst Y.hom U.hom ≫ 𝟙 Y.left = _; rw [Category.comp_id])
  · intro j
    change d.centre.of.obj.curve.marking (r (u j).castSucc) ≫ d.left =
      (d.arm (π j)).of.obj.curve.marking (t j (Fin.last (k j))) ≫ d.right (π j)
    rw [ri,slot,to',d.attach]
  · let sec := fun z : Σ j, Fin (N j) => (P z.1).of.obj.curve.marking z.2 ≫ b z.1
    let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    intro a
    change sec (c a) = _
    induction a using Fin.lastCases with
    | last =>
      rw [show c _ = _ from ho]
      change d.centre.of.obj.curve.marking (r (Fin.last s)) ≫ d.left = _
      rw [ro,d.output]
    | cast a =>
      by_cases h : σ a ∈ Set.range u
      · obtain ⟨j,hj⟩ := h
        obtain ⟨l,rfl⟩ : a ∈ Set.range ((L (u j)).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
        rw [show c _ = _ from ha j l]
        change (d.arm (π j)).of.obj.curve.marking (t j l.castSucc) ≫ d.right (π j) = _
        rw [ti,tip]
      · rw [show c _ = _ from hc a h]
        change d.centre.of.obj.curve.marking (r (σ a).castSucc) ≫ d.left = _
        rw [ri,ctr a h]
  · intro Z f hf
    let B := fun l => (d.arm l).of.obj.curve.total ⟶ Z
    let g : ∀ j, B (π j) := fun j => f j.succ
    let v := (Equiv.piCongrLeft B π) g
    have hv (j) : v (π j) = g j := Equiv.piCongrLeft_apply_apply B π g j
    obtain ⟨a,⟨a₀,aj⟩,uniq⟩ := d.glue Z (f 0) v (by
      intro l
      obtain ⟨j,rfl⟩ := π.surjective l
      rw [hv]
      have h := hf j
      change d.centre.of.obj.curve.marking (r (u j).castSucc) ≫ f 0 =
        (d.arm (π j)).of.obj.curve.marking (t j (Fin.last (k j))) ≫ g j at h
      rwa [ri,slot,to'] at h)
    refine ⟨a,Fin.cases a₀ (fun j => (aj (π j)).trans (hv j)),fun l hl => uniq l ⟨hl 0,?_⟩⟩
    intro w
    obtain ⟨j,rfl⟩ := π.surjective w
    rw [hv]
    exact hl j.succ
end HodgeAtoms
