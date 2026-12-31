module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_star
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_star
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_labels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_permutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_count
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Limits IsLocalRing Opposite
/-- The arm permutation supplied by a fibre comparison identifies the
actual images of the attaching marks as well as all marked pieces. -/
theorem bigJFixed_projected_nodes (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [Mono i.left]
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s) :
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
    ∀ {U V : Over S} (G : MarkedMapObject Y.over.hom U.hom (m+1))
      (H : MarkedMapObject Y.over.hom V.hom (m+1))
      (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (R : ∀ j, MarkedMapObject (W j).hom V.hom (N j))
      (v : Over.mk (𝟙 S) ⟶ U) (w : Over.mk (𝟙 S) ⟶ V)
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
      (b' : ∀ j, (R j).of.obj.curve.total ⟶ H.of.obj.curve.total),
    data U G P v b → data V H R w b' →
    ∀ p : (markedMapPull Y.over.hom _ v).obj G ⟶ (markedMapPull Y.over.hom _ w).obj H,
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := closedPoint ℂ
    (∃ ρ : Equiv.Perm (Fin (s+1)),
      let B : MarkedMapObject F.over.hom V.hom (s+1) :=
        ⟨⟨(R 0).of.obj.reindex ρ.toEmbedding,(R 0).of.property⟩⟩
      Nonempty ((markedMapPull F.over.hom (s+1) v).obj (P 0) ⟶
        (markedMapPull F.over.hom (s+1) w).obj B)) ∧
    ∃ π : Equiv.Perm (Fin n), (∀ a j, σ a = u j → π j = j) ∧
      (∀ j, ∃ z : ((markedMapPull Y.over.hom _ v).obj G).of.obj.curve.total,
        q z = ((P 0).of.obj.curve.marking (u j).castSucc ≫ b 0) (v.left y) ∧
        (p.iso.hom.hom.curve.hom ≫ r) z =
          ((R 0).of.obj.curve.marking (u (π j)).castSucc ≫ b' 0) (w.left y)) ∧
      ∀ j, ∃ h : k (π j) = k j,
        Nonempty ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ⟶
          (h ▸ (markedMapPull Y.over.hom (k (π j)+1) w).obj (R (π j).succ) :
            MarkedMapObject Y.over.hom (𝟙 S) (k j+1))) := by
  intro L k W inc N free data U V G H P R v w b b' hP hR p q r y
  obtain ⟨t,l,o,c,a,st,cl,base,map,att,mark,g,thin⟩ := hP
  obtain ⟨t',l',o',c',a',st',cl',base',map',att',mark',g',thin'⟩ := hR
  let d := bigJFixed_projected_star i u σ G P b t l free o c a st cl base map att mark g
  let e := bigJFixed_projected_star i u σ H R b' t' l' free o' c' a' st' cl' base' map' att' mark' g'
  obtain ⟨out,ctr,tip,mem⟩ := bigJFixed_projected_marks (F := F.over) (v.left (closedPoint ℂ)) u σ G P b t l o c a mark
  obtain ⟨out',ctr',tip',mem'⟩ := bigJFixed_projected_marks (F := F.over) (w.left (closedPoint ℂ)) u σ H R b' t' l' o' c' a' mark'
  obtain ⟨left,π,fix,right⟩ := bigJFixed_projected_labels Y F i G d v thin H e w thin' u σ
    (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) mem mem' p
  have := cl
  have := cl'
  constructor
  · refine bigJFixed_centre_permutation i G H (P 0) (R 0) (b 0) (b' 0) (base 0) (base' 0)
      (map 0) (map' 0) v w p left u π ?_ (fun j => (right j).2) out out'
    intro z hz
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (L z).card by rw [free z hz]; decide)
    have he := (Finset.mem_filter.mp hx).2
    subst z
    exact ⟨x,ctr x hz,ctr' x hz⟩
  · refine ⟨π,fix,fun j => (right j).2,?_⟩
    intro j
    obtain ⟨h,he⟩ := bigJFixed_order_labels σ u π fix j
    refine ⟨h,HodgeAtoms.bigJFixed_arm_fibre (Y := Y.over) G H (P j.succ) (R (π j).succ)
      (b j.succ) (b' (π j).succ) (base _) (base' _) (d.mapArm j) (e.mapArm (π j))
      v w p (right j).1 h ((L (u j)).orderEmbOfFin rfl) ((L (u (π j))).orderEmbOfFin rfl)
      he (tip j) (tip' (π j)) ?_⟩
    obtain ⟨z,hz,hz'⟩ := (right j).2
    exact ⟨z,hz.trans (congrArg (fun t : U.left ⟶ G.of.obj.curve.total =>
      t (v.left (closedPoint ℂ))) (att j)),hz'.trans (congrArg (fun t : V.left ⟶ H.of.obj.curve.total =>
      t (w.left (closedPoint ℂ))) (att' (π j)))⟩

/-- Two ordered projections of isomorphic pointed fibres agree on the centre
up to reindexing and on all branches up to a permutation fixing labelled arms. -/
theorem bigJFixed_projected_compare (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [Mono i.left]
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    let data := fun (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U) =>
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
        ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j) ∧
      ∀ j : Fin n, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}
    ∀ {U V : Over S} (G : MarkedMapObject Y.over.hom U.hom (m+1))
      (H : MarkedMapObject Y.over.hom V.hom (m+1))
      (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (R : ∀ j, MarkedMapObject (W j).hom V.hom (N j))
      (v : Over.mk (𝟙 S) ⟶ U) (w : Over.mk (𝟙 S) ⟶ V),
    data U G P v → data V H R w →
    ((markedMapPull Y.over.hom _ v).obj G ⟶ (markedMapPull Y.over.hom _ w).obj H) →
    (∃ ρ : Equiv.Perm (Fin (s+1)),
      let B : MarkedMapObject F.over.hom V.hom (s+1) :=
        ⟨⟨(R 0).of.obj.reindex ρ.toEmbedding,(R 0).of.property⟩⟩
      Nonempty ((markedMapPull F.over.hom (s+1) v).obj (P 0) ⟶
        (markedMapPull F.over.hom (s+1) w).obj B)) ∧
    ∃ π : Equiv.Perm (Fin n), (∀ a j, σ a = u j → π j = j) ∧
      ∀ j, ∃ h : k (π j) = k j,
        Nonempty ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ⟶
          (h ▸ (markedMapPull Y.over.hom (k (π j)+1) w).obj (R (π j).succ) :
            MarkedMapObject Y.over.hom (𝟙 S) (k j+1))) := by
  intro L k W inc N free data U V G H P R v w hP hR p
  obtain ⟨b,hb⟩ := hP
  obtain ⟨b',hb'⟩ := hR
  obtain ⟨centre,π,fix,_,arms⟩ := bigJFixed_projected_nodes Y F i u σ free G H P R v w b b' hb hb' p
  exact ⟨centre,π,fix,arms⟩
end HodgeAtoms
