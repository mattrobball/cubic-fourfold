module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import Mathlib.Data.Finset.Sort
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- Recover the free and branch markings from the ordered projection.
An input occurs on a branch precisely when its label selects that slot. -/
theorem bigJFixed_projected_marks {S : Scheme.{0}} {Y F U : Over S} (x : U.left)
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (G : MarkedMapObject Y.hom U.hom (m+1)) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F (fun _ => Y)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    ∀ (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
      (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    c (Fin.last m) = ⟨0,Fin.last s⟩ →
    (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) →
    (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) →
    (∀ a, (P (part a)).of.obj.curve.marking (lab a) ≫ b (part a) = G.of.obj.curve.marking a) →
    (P 0).of.obj.curve.marking (Fin.last s) ≫ b 0 = G.of.obj.curve.marking (Fin.last m) ∧
    (∀ a : Fin m, σ a ∉ Set.range u →
      (P 0).of.obj.curve.marking (σ a).castSucc ≫ b 0 = G.of.obj.curve.marking a.castSucc) ∧
    (∀ j (a : Fin (k j)), (P j.succ).of.obj.curve.marking a.castSucc ≫ b j.succ =
      G.of.obj.curve.marking ((L (u j)).orderEmbOfFin rfl a).castSucc) ∧
    ∀ j (a : Fin m), σ a = u j ↔ ∃ t : Fin (k j),
      (P j.succ).of.obj.curve.marking t.castSucc ≫ b j.succ = G.of.obj.curve.marking a.castSucc := by
  intro L k W N P b part lab c ho hc ha mark
  let sec := fun z : Σ j, Fin (N j) => (P z.1).of.obj.curve.marking z.2 ≫ b z.1
  have hs (a) : sec (c a) = G.of.obj.curve.marking a := mark a
  have tip (j) (a : Fin (k j)) :
      (P j.succ).of.obj.curve.marking a.castSucc ≫ b j.succ =
        G.of.obj.curve.marking ((L (u j)).orderEmbOfFin rfl a).castSucc :=
    (congrArg sec (ha j a).symm).trans (hs _)
  have ctr (a : Fin m) (h : σ a ∉ Set.range u) :
      (P 0).of.obj.curve.marking (σ a).castSucc ≫ b 0 = G.of.obj.curve.marking a.castSucc :=
    (congrArg sec (hc a h).symm).trans (hs _)
  refine ⟨(congrArg sec ho.symm).trans (hs _),ctr,tip,?_⟩
  intro j a
  constructor
  · intro h
    have mem : a ∈ L (u j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    obtain ⟨l,hl⟩ : a ∈ Set.range ((L (u j)).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact mem
    exact ⟨l,(tip j l).trans (by rw [hl])⟩
  · rintro ⟨l,hl⟩
    let z := (L (u j)).orderEmbOfFin rfl l
    have mem : z ∈ L (u j) := by
      change z ∈ (↑(L (u j)) : Set (Fin m))
      rw [← Finset.range_orderEmbOfFin _ rfl]
      exact ⟨l,rfl⟩
    have eq : z = a := by
      by_contra ne
      have e := (tip j l).symm.trans hl
      exact Set.disjoint_left.mp (G.of.obj.curve.pairwise_disjoint_range
        (fun he => ne (Fin.castSucc_injective _ he))) ⟨x,rfl⟩ ⟨x,by rw [e]⟩
    exact eq ▸ (Finset.mem_filter.mp mem).2
end HodgeAtoms
