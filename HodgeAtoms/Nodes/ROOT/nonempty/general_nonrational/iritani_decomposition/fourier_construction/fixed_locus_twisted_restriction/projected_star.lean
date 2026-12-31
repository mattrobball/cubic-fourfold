module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import Mathlib.Data.Finset.Sort
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- Construct the star from the actual ordered projection, retaining its
given inclusions and its input and output sections. -/
noncomputable def bigJFixed_projected_star {S : Scheme.{0}} {Y F U : Over S} (i : F ⟶ Y)
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (G : MarkedMapObject Y.hom U.hom (m+1)) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F (fun _ => Y)
    let inc := Fin.cons (α := fun j => W j ⟶ Y) i (fun _ => 𝟙 Y)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    ∀ (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
      (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    c (Fin.last m) = ⟨0,Fin.last s⟩ →
    (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) →
    (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) →
    (∀ j, (P j).of.obj.IsStableMap) →
    (∀ j, IsClosedImmersion (b j)) →
    (∀ j, b j ≫ G.of.obj.curve.toBase = (P j).of.obj.curve.toBase) →
    (∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ =
      (P j).of.obj.map ≫ pullback.fst _ _ ≫ (inc j).left) →
    (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 =
      (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ b j.succ) →
    (∀ a, (P (part a)).of.obj.curve.marking (lab a) ≫ b (part a) = G.of.obj.curve.marking a) →
    (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
      (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
        (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
      ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j) →
    BigJFixedStarFamily i (B := U) G := by
  intro L k W inc N P b part lab c free ho hc ha st cl base map att mark glue
  let sec := fun z : Σ j, Fin (N j) => (P z.1).of.obj.curve.marking z.2 ≫ b z.1
  have hs (a) : sec (c a) = G.of.obj.curve.marking a := mark a
  have tip (j) (a : Fin (k j)) :
      (P j.succ).of.obj.curve.marking a.castSucc ≫ b j.succ =
        G.of.obj.curve.marking ((L (u j)).orderEmbOfFin rfl a).castSucc :=
    (congrArg sec (ha j a).symm).trans (hs _)
  have ctr (a : Fin m) (h : σ a ∉ Set.range u) :
      (P 0).of.obj.curve.marking (σ a).castSucc ≫ b 0 = G.of.obj.curve.marking a.castSucc :=
    (congrArg sec (hc a h).symm).trans (hs _)
  refine ⟨s,Fin n,inferInstance,u,P 0,k,fun j => P j.succ,st 0,fun j => st j.succ,
    b 0,fun j => b j.succ,cl 0,fun j => cl j.succ,base 0,fun j => base j.succ,
    map 0,?_,(congrArg sec ho.symm).trans (hs _),att,?_,?_⟩
  · intro j
    exact (map j.succ).trans (by change _ ≫ _ ≫ 𝟙 _ = _; rw [Category.comp_id]; rfl)
  · intro t
    constructor
    · rintro ⟨a,rfl⟩
      by_cases h : σ a ∈ Set.range u
      · obtain ⟨j,hj⟩ := h
        have mem : a ∈ L (u j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
        obtain ⟨l,hl⟩ : a ∈ Set.range ((L (u j)).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact mem
        exact Or.inr ⟨j,l,(tip j l).trans (by rw [hl])⟩
      · exact Or.inl ⟨σ a,h,ctr a h⟩
    · rintro (⟨z,hz,rfl⟩|⟨j,l,rfl⟩)
      · obtain ⟨a,ha⟩ := (Finset.card_pos.mp (show 0 < (L z).card by rw [free z hz]; decide))
        have h := (Finset.mem_filter.mp ha).2
        refine ⟨a,?_⟩
        have e := ctr a (h.symm ▸ hz)
        rw [h] at e
        exact e.symm
      · exact ⟨_,(tip j l).symm⟩
  · intro Z f g h
    let v := Fin.cons (α := fun j => (P j).of.obj.curve.total ⟶ Z) f g
    obtain ⟨l,hl,uniq⟩ := glue Z v h
    exact ⟨l,⟨hl 0,fun j => hl j.succ⟩,fun t ht => uniq t (Fin.cases ht.1 ht.2)⟩
end HodgeAtoms
