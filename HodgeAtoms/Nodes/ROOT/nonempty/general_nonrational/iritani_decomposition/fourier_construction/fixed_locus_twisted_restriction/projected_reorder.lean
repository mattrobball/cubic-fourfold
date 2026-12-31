module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_count
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
import TauCeti.GroupTheory.Perm.Fin
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
/-- Permute the occupied slots without changing the ambient projection,
its input labels, or the identification of each attaching section. -/
theorem bigJFixed_projected_reorder {S : Scheme.{0}} {Y F U : Over S} (i : F ⟶ Y)
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (G : MarkedMapObject Y.hom U.hom (m+1)) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F (fun _ => Y)
    let inc := Fin.cons (α := fun j => W j ⟶ Y) i (fun _ => 𝟙 Y)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    ∀ (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    c (Fin.last m) = ⟨0,Fin.last s⟩ →
    (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) →
    (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) →
    let data := fun (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
        (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total) =>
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
    ∀ (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total), data P b →
    ∀ π : Equiv.Perm (Fin n), (∀ a j, σ a = u j → π j = j) →
    ∃ (ρ : Equiv.Perm (Fin (s+1))) (Q : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (r : ∀ j, (Q j).of.obj.curve.total ⟶ G.of.obj.curve.total),
      data Q r ∧ Q 0 = ⟨⟨(P 0).of.obj.reindex ρ.toEmbedding,(P 0).of.property⟩⟩ ∧
      (∀ j : Fin n, HEq (Q j.succ) (P (π j).succ)) ∧
      ∀ j, (Q 0).of.obj.curve.marking (u j).castSucc ≫ r 0 =
        (P 0).of.obj.curve.marking (u (π j)).castSucc ≫ b 0 := by
  intro L k W inc N part lab c ho hc ha data P b hp π fix
  obtain ⟨st,cl,base,map,att,mark,glue⟩ := hp
  choose h label using bigJFixed_order_labels σ u π fix
  let τ := π.extendDomain (Equiv.ofInjective u u.injective)
  let ρ := Equiv.Perm.snocFin (Fin.last s) τ
  let t := fun j => finCongr (congrArg Nat.succ (h j).symm)
  let Q := Fin.cons (α := fun j => MarkedMapObject (W j).hom U.hom (N j))
    ⟨⟨(P 0).of.obj.reindex ρ.toEmbedding,(P 0).of.property⟩⟩
    (fun j => ⟨⟨(P (π j).succ).of.obj.reindex (t j).toEmbedding,(P (π j).succ).of.property⟩⟩)
  let r := Fin.cons (α := fun j => (Q j).of.obj.curve.total ⟶ G.of.obj.curve.total)
    (b 0) (fun j => b (π j).succ)
  have slot (j) : ρ (u j).castSucc = (u (π j)).castSucc := by
    rw [Equiv.Perm.snocFin_castSucc,Fin.succAbove_last]
    exact congrArg Fin.castSucc (Equiv.Perm.extendDomain_apply_image π (Equiv.ofInjective u u.injective) j)
  have tip (j) : t j (Fin.last (k j)) = Fin.last (k (π j)) := Fin.ext (h j).symm
  have nodes (j) : (Q 0).of.obj.curve.marking (u j).castSucc ≫ r 0 =
      (P 0).of.obj.curve.marking (u (π j)).castSucc ≫ b 0 :=
    congrArg (fun x => (P 0).of.obj.curve.marking x ≫ b 0) (slot j)
  have arm {a b : ℕ} (he : a = b) (M : MarkedMapObject Y.hom U.hom (a+1)) :
      let A : MarkedMapObject Y.hom U.hom (b+1) :=
        ⟨⟨M.of.obj.reindex (finCongr (congrArg Nat.succ he.symm)).toEmbedding,M.of.property⟩⟩
      HEq A M ∧ (M.of.obj.IsStableMap → A.of.obj.IsStableMap) := by
    subst b
    exact ⟨HEq.rfl,fun st => st⟩
  refine ⟨ρ,Q,r,?_,rfl,fun j => (arm (h j) (P (π j).succ)).1,nodes⟩
  refine ⟨Fin.cases (isStableMap_reindex_perm _ ρ (st 0))
    (fun j => (arm (h j) (P (π j).succ)).2 (st _)),Fin.cases (cl 0) (fun j => cl (π j).succ),
    Fin.cases (base 0) (fun j => base (π j).succ),Fin.cases (map 0) (fun j => map (π j).succ),
    ?_,?_,?_⟩
  · intro j
    rw [nodes,att]
    exact congrArg (fun x => (P (π j).succ).of.obj.curve.marking x ≫ b (π j).succ) (tip j).symm
  · let sec := fun z : Σ j, Fin (N j) => (P z.1).of.obj.curve.marking z.2 ≫ b z.1
    let sec' := fun z : Σ j, Fin (N j) => (Q z.1).of.obj.curve.marking z.2 ≫ r z.1
    intro a
    refine Eq.trans (show sec' (c a) = sec (c a) from ?_) (mark a)
    induction a using Fin.lastCases with
    | last =>
      rw [ho]
      exact congrArg (fun x => (P 0).of.obj.curve.marking x ≫ b 0) (Equiv.Perm.snocFin_last _ _)
    | cast a =>
      by_cases ha' : σ a ∈ Set.range u
      · obtain ⟨j,hj⟩ := ha'
        obtain ⟨l,hl⟩ : a ∈ Set.range ((L (u j)).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
        rw [← hl,ha]
        have aux (w : Fin n) (hw : w = j) (e : k w = k j) :
            (P w.succ).of.obj.curve.marking (Fin.cast (congrArg Nat.succ e.symm) l.castSucc) ≫
              b w.succ = (P j.succ).of.obj.curve.marking l.castSucc ≫ b j.succ := by
          subst w
          rfl
        exact aux _ (fix a j hj.symm) (h j)
      · rw [hc a ha']
        have eq : ρ (σ a).castSucc = (σ a).castSucc := by
          rw [Equiv.Perm.snocFin_castSucc,Fin.succAbove_last]
          exact congrArg Fin.castSucc (Equiv.Perm.extendDomain_apply_not_subtype π
            (Equiv.ofInjective u u.injective) ha')
        exact congrArg (fun x => (P 0).of.obj.curve.marking x ≫ b 0) eq
  · intro Z f hf
    let B := fun l : Fin n => (P l.succ).of.obj.curve.total ⟶ Z
    let g : ∀ j, B (π j) := fun j => f j.succ
    let v := (Equiv.piCongrLeft B π) g
    have hv (j) : v (π j) = g j := Equiv.piCongrLeft_apply_apply B π g j
    let F := Fin.cons (α := fun j => (P j).of.obj.curve.total ⟶ Z) (f 0) v
    obtain ⟨a,aj,uniq⟩ := glue Z F (by
      intro l
      obtain ⟨j,rfl⟩ := π.surjective l
      change _ = _ ≫ v (π j)
      rw [hv]
      have h' := hf j
      change (P 0).of.obj.curve.marking (ρ (u j).castSucc) ≫ f 0 =
        (P (π j).succ).of.obj.curve.marking (t j (Fin.last (k j))) ≫ g j at h'
      rw [slot,tip] at h'
      exact h')
    refine ⟨a,Fin.cases (aj 0) (fun j => (aj (π j).succ).trans (hv j)),fun l hl =>
      uniq l (Fin.cases (hl 0) ?_)⟩
    intro w
    obtain ⟨j,rfl⟩ := π.surjective w
    exact (hl j.succ).trans (hv j).symm
end HodgeAtoms
