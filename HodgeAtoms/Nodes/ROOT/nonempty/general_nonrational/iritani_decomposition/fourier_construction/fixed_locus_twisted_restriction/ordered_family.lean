module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_orbit
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_realization
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits IsLocalRing Opposite
local notation "S" => Spec (CommRingCat.of ℂ)
open Pseudofunctor.CoGrothendieck
/-- Index the attachment sections of a local realization by the global orbit
representative. The same sections both detect and realize the allowed orders. -/
theorem bigJFixed_ordered_family (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [Mono i.left]
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (e : effectiveNumericalCurveClasses F.over.hom)
    (d : Fin s → effectiveNumericalCurveClasses Y.over.hom) :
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
    let thin := fun (U : Over S) (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
        (v : Over.mk (𝟙 S) ⟶ U) =>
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
    let tags := fun (U : Over S) (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (t : T) (v : Over.mk (𝟙 S) ⟶ U) => ∀ j, ∃ a, tag _ (t.2 j) a ∧ Nonempty
        ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ a)
    ∀ (z t q : T) (τ : Equiv.Perm (Fin n)), ok z q τ →
    ∀ (Q : (markedMapSlicePseudofunctor Y.over.hom (m+1)).ObjectProperty)
      [Q.IsClosedUnderMapObj] {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (α : X ⟶ Q.fullsubcategory) (V : Q.fullsubcategory.CoGrothendieck),
    let G := map α
    let U := V.base
    let H := V.fiber.obj
    ∀ (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ H.of.obj.curve.total),
    data U H P b → (∀ v, thin U P v) →
    markedMapDescendedDegreeOpen F.structureMap (s+1) U (P 0) q.1.val.2 = ⊤ →
    (∀ v, tags U P q v) →
    ∀ (R : ∀ x : X.CoGrothendieck, ∀ j, MarkedMapObject (W j).hom x.base.hom (N j))
      (r : ∀ x j, (R x j).of.obj.curve.total ⟶ (G.obj x).fiber.obj.of.obj.curve.total),
    (∀ x : X.CoGrothendieck, data x.base (G.obj x).fiber.obj (R x) (r x)) →
    (∀ (x : X.CoGrothendieck) v, thin x.base (R x) v) →
    (∀ x : X.CoGrothendieck, markedMapDescendedDegreeOpen F.structureMap (s+1) x.base (R x 0) t.1.val.2 = ⊤) →
    (∀ (x : X.CoGrothendieck) v, tags x.base (R x) t v) →
    ∀ lift : ∀ l, A l → MarkedMapObject Y.over.hom U.hom (l.val.1+1) → Prop,
    (∀ j, lift _ (q.2 j) (P j.succ)) →
    let J := (ι X U).obj
    (∀ (C : MarkedMapObject F.over.hom U.hom (s+1))
      (M : ∀ j, MarkedMapObject Y.over.hom U.hom (k j+1)),
      (degreeStableMapProperty F (s+1) t.1.val.2).prop ⟨op U⟩ C →
      (∀ j, lift _ (t.2 j) (M j)) →
      (∀ j, C.of.obj.curve.marking (u j).castSucc ≫ C.of.obj.map ≫ pullback.fst _ _ ≫ i.left =
        (M j).of.obj.curve.marking (Fin.last (k j)) ≫ (M j).of.obj.map ≫ pullback.fst _ _) →
      ∃ x, Nonempty (R (J x) 0 ≅ C) ∧ ∀ j : Fin n, Nonempty (R (J x) j.succ ≅ M j)) →
    let ρ := Function.Embedding.subtype (ok z t)
    let w := fun x j => (R x 0).of.obj.curve.marking (u j).castSucc ≫ r x 0
      let A := V.fiber.obj.of.obj.curve
      ∃ s : Fin n → (V.base.left ⟶ A.total),
      (∀ b, s b ≫ A.toBase = 𝟙 _) ∧ (∀ b, IsClosedImmersion (s b)) ∧
      (∀ z : V.base.left, Function.Injective fun b => s b z) ∧
      (∀ (x : X.CoGrothendieck) (v : Over.mk (𝟙 S) ⟶ x.base) (l : G.obj x ⟶ V),
        ∃ a, ∀ b, (w x b ≫ markedMapTotalCurveMap Q l) (v.left (IsLocalRing.closedPoint ℂ)) =
          (l.base.left ≫ s (ρ a b)) (v.left (IsLocalRing.closedPoint ℂ))) ∧
      (∀ a, ∃ (x : X.obj ⟨op V.base⟩) (l : (α.app ⟨op V.base⟩).toFunctor.obj x ⟶ V.fiber),
        ∀ b, w ((ι X V.base).obj x) b ≫ l.hom.iso.hom.hom.curve.hom = s (ρ a b)) := by
  intro D M Param A tag deg uniq L k W inc N free data thin C stable pack T ok tags z t q τ hτ
    Q _ X α V G U H P b hp tp cp ap R r hr tr cr ar lift lifts J obj ρ w B
  obtain ⟨fix,dd,ctr,arm⟩ := hτ
  let s' := fun j => (P 0).of.obj.curve.marking (u (τ.symm j)).castSucc ≫ b 0
  obtain ⟨part,lab,ho,hc,ha,st,cl,base,rest⟩ := hp
  have hp : data U H P b := ⟨part,lab,ho,hc,ha,st,cl,base,rest⟩
  have : IsClosedImmersion (b 0) := cl 0
  have closed {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
      [IsClosedImmersion f] [IsClosedImmersion g] : IsClosedImmersion (f ≫ g) := by infer_instance
  refine ⟨s',?_,fun j => @closed _ _ _ _ (b 0)
    ((P 0).of.obj.curve.isClosedImmersion_marking (u (τ.symm j)).castSucc) (cl 0),?_,?_,?_⟩
  · intro j
    unfold s'
    erw [Category.assoc,base,PointedPrestableFamily.marking_comp_toBase]
  · intro y j l h
    apply τ.symm.injective
    apply u.injective
    apply Fin.castSucc_injective
    by_contra ne
    exact (P 0).of.obj.curve.marking_apply_ne ne y ((b 0).injective h)
  · intro x v f
    obtain ⟨c,a,o,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hr x
    obtain ⟨map',att,mark,glue⟩ := rest
    obtain ⟨π,⟨fix',dd',ctr',arm'⟩,nodes⟩ := bigJFixed_ordered_test Y F i u σ e d A tag deg uniq
      free stable q t Q f v (R x) P (r x) b
      ⟨c,a,o,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,tr x v⟩
      ⟨part,lab,ho,hc,ha,st,cl,base,map',att,mark,glue,tp _⟩
      (cr x) cp (ar x v) (ap _)
    refine ⟨⟨π.trans τ,fun a j h => (congrArg τ (fix' a j h)).trans (fix a j h),
      fun j => (dd (π j)).trans (dd' j),ctr'.trans ctr,
      fun j => (arm' j).trans (arm (π j))⟩,fun j => ?_⟩
    have h := nodes j
    rw [← Category.assoc] at h
    refine h.trans ?_
    change _ = ((P 0).of.obj.curve.marking (u (τ.symm (τ (π j)))).castSucc ≫ b 0)
      (f.base.left (v.left (closedPoint ℂ)))
    rw [Equiv.symm_apply_apply]
    rfl
  · rintro ⟨π,fix',dd',ctr',arm'⟩
    have h : ok q t (π.trans τ.symm) := by
      refine ⟨fun a j hj => (congrArg τ.symm (fix' a j hj)).trans
        (τ.symm_apply_eq.mpr (fix a j hj).symm),?_,ctr'.trans ctr.symm,?_⟩
      · intro j
        have eq := dd (τ.symm (π j))
        rw [Equiv.apply_symm_apply] at eq
        exact eq.symm.trans (dd' j)
      · intro j
        have eq := arm (τ.symm (π j))
        rw [Equiv.apply_symm_apply] at eq
        exact (arm' j).trans eq.symm
    obtain ⟨x,g,hg⟩ := bigJFixed_ordered_realization Y F i u σ e d U A lift stable
      q t _ h H P b hp cp lifts (X := X.obj ⟨op U⟩) (fun x => (G.obj (J x)).fiber.obj)
      (fun x => R (J x)) (fun x => r (J x)) (fun x => hr (J x)) obj
    exact ⟨x,ObjectProperty.homMk g,hg⟩
end HodgeAtoms
