module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_orbit
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits IsLocalRing Opposite
local notation "S" => Spec (CommRingCat.of ℂ)
/-- The orbit comparison with the stable arity-degree indexing
of the inverse components. -/
theorem bigJFixed_stable_orbit (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [Mono i.left]
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (e : effectiveNumericalCurveClasses F.over.hom)
    (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
    (X : FppfSliceStack S)
    [ConnectedSpace (StackPoints (StackOver.ofSlice X.val X.property.1 X.property.2).X)]
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofSlice X.val X.property.1 X.property.2))
    (G : X.val.obj ⟨op (Over.mk (𝟙 S))⟩ ⥤ MarkedMapObject Y.over.hom (𝟙 S) (m+1)) :
    let D := ↥(effectiveNumericalCurveClasses Y.over.hom)
    let M := fun k : ℕ => MarkedMapObject Y.over.hom (𝟙 S) (k+1)
    let Param := {p : ℕ × D // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    ∀ (A : Param → Type) (tag : ∀ l, A l → M l.val.1 → Prop),
    (∀ l a x, tag l a x → ∃ j : ↥(representedStableMapNumericalFiber Y l.val.2),
      (degreeStableMapProperty Y (l.val.1+1) j.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ x) →
    (∀ l a b x y, tag l a x → tag l b y → (x ≅ y) → a = b) →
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
    let C := ↥(representedStableMapNumericalFiber F e)
    ∀ stable : ∀ j, d (u j) ≠ 0 ∨ 3 ≤ k j + 1,
    let pack := fun j => (⟨(k j,d (u j)),stable j⟩ : Param)
    let T := C × (∀ j, A (pack j))
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    let has := fun a (t : T) =>
      ∃ (U : Over S) (H : MarkedMapObject Y.over.hom U.hom (m+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U),
      data U H P v ∧
      markedMapDescendedDegreeOpen F.structureMap (s+1) U (P 0) t.1.val.2 = ⊤ ∧
      (∀ j, ∃ x, tag _ (t.2 j) x ∧ Nonempty
        ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ x)) ∧
      Nonempty (G.obj a ≅ (markedMapPull Y.over.hom (m+1) v).obj H)
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))]
      (base : Spec (.of R) ⟶ S) [LocallyOfFiniteType base]
      (x : X.val.obj ⟨op (Over.mk base)⟩) (r : Over.mk (𝟙 S) ⟶ Over.mk base),
      ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧
        ∃ w : Over.mk (𝟙 S) ⟶ V, w ≫ v = r ∧
          ∃ t, ∀ p : Over.mk (𝟙 S) ⟶ V, has ((X.val.map (p ≫ v).op.toLoc).toFunctor.obj x) t) →
    ∀ {a z}, has a z → ∀ b t, has b t → ∃ π, ok z t π := by
  intro D M Param A tag deg uniq L k W inc N free data C stable pack T ok has chart a z hz b t ht
  let B := fun (r : ℕ) (e : D) => ∀ h : e ≠ 0 ∨ 3 ≤ r + 1, A ⟨(r,e),h⟩
  let mark := fun r e (v : B r e) (x : M r) => ∃ h, tag ⟨(r,e),h⟩ (v h) x
  let T' := C × (∀ j, B (k j) (d (u j)))
  let lift := fun t : T => ((t.1,fun j _ => t.2 j) : T')
  let mem := fun a (t : T') =>
      ∃ (U : Over S) (H : MarkedMapObject Y.over.hom U.hom (m+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U),
      data U H P v ∧
      markedMapDescendedDegreeOpen F.structureMap (s+1) U (P 0) t.1.val.2 = ⊤ ∧
      (∀ j, ∃ x, mark _ _ (t.2 j) x ∧ Nonempty
        ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ x)) ∧
      Nonempty (G.obj a ≅ (markedMapPull Y.over.hom (m+1) v).obj H)
  have ext {a t} (h : has a t) : mem a (lift t) := by
    obtain ⟨U,H,P,v,hp,hc,ha,g⟩ := h
    refine ⟨U,H,P,v,hp,hc,?_,g⟩
    intro j
    obtain ⟨x,hx,i⟩ := ha j
    exact ⟨x,⟨stable j,hx⟩,i⟩
  have hdeg : ∀ r e a x, mark r e a x → ∃ j : ↥(representedStableMapNumericalFiber Y e),
      (degreeStableMapProperty Y (r+1) j.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ x := by
    rintro r e a x ⟨h,hx⟩
    exact deg _ _ _ hx
  have huniq : ∀ r e a b x y, mark r e a x → mark r e b y → (x ≅ y) → a = b := by
    rintro r e a b x y ⟨h,hx⟩ ⟨_,hy⟩ i
    funext h'
    exact uniq ⟨(r,e),h⟩ _ _ _ _ hx hy i
  have all := bigJFixed_projected_orbit Y F i u σ e d X hX G B mark hdeg huniq free
  have charts : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))]
      (base : Spec (.of R) ⟶ S) [LocallyOfFiniteType base]
      (x : X.val.obj ⟨op (Over.mk base)⟩) (r : Over.mk (𝟙 S) ⟶ Over.mk base),
      ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧
        ∃ w : Over.mk (𝟙 S) ⟶ V, w ≫ v = r ∧
          ∃ t, ∀ p : Over.mk (𝟙 S) ⟶ V, mem ((X.val.map (p ≫ v).op.toLoc).toFunctor.obj x) t := by
    intro R _ _ _ base _ x r
    obtain ⟨V,v,sm,w,eq,t',hh⟩ := chart R base x r
    exact ⟨V,v,sm,w,eq,lift t',fun p => ext (hh p)⟩
  obtain ⟨π,fix,dd,ctr,arm⟩ := all charts (ext hz) b (lift t) (ext ht)
  refine ⟨π,fix,dd,ctr,?_⟩
  have eval {r s : ℕ} {d e : D} (hr : s = r) (hd : e = d) (x : B r d) (y : B s e)
      (h : HEq x y) (hx hy) : HEq (x hx) (y hy) := by
    subst s e
    rw [eq_of_heq h]
  intro j
  exact eval (bigJFixed_order_labels σ u π fix j).choose (dd j)
    ((lift t).2 j) ((lift z).2 (π j)) (arm j) (stable j) (stable (π j))
end HodgeAtoms
