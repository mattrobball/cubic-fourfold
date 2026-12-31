module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_degree
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits IsLocalRing Opposite
local notation "S" => Spec (CommRingCat.of ℂ)

open scoped MonObj
/-- A star on a connected chart realizing the chosen shape has one
ordered tuple valid throughout the chart, provided power-symmetric
branches with isolated attaching points have a uniform label. -/
theorem bigJFixed_reference_tuple_lift (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (e : effectiveNumericalCurveClasses F.over.hom)
    (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
    (free : ∀ w, w ∉ Set.range u ↔ (Finset.univ.filter fun a => σ a = w).card = 1 ∧ d w = 0)
    {T₀ : Grp (Over S)} (act : TargetPresheafAction Y.over.hom (yonedaGrp.obj T₀))
    (U : Over S) [ConnectedSpace U.left] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    (G : MarkedMapObject Y.over.hom U.hom (m+1))
    (D : BigJFixedStarFamily i (B := U) G) (v : Over.mk (𝟙 S) ⟶ U)
    (shape : IsBigJFixedShape Y F i ((markedMapPull Y.over.hom _ v).obj G) ⟨s,e,σ,d⟩)
    (power : ∀ j, BigJFixedPowerSymmetry act (D.arm j)) :
    let thin := fun {k : ℕ} (B : MarkedMapObject Y.over.hom U.hom (k+1)) (p : Over.mk (𝟙 S) ⟶ U) =>
      let Q := (markedMapPull Y.over.hom (k+1) p).obj B
      let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
      connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}
    (∀ p j, thin (D.arm j) p) →
    ∀ (A : ℕ → ↥(effectiveNumericalCurveClasses Y.over.hom) → Type)
      (tag : ∀ k d, A k d → MarkedMapObject Y.over.hom (𝟙 S) (k+1) → Prop)
      (Lift : ∀ (V : Over S) k d, A k d → MarkedMapObject Y.over.hom V.hom (k+1) → Prop),
    (∀ k d (B : MarkedMapObject Y.over.hom U.hom (k+1)),
      B.of.obj.IsStableMap → BigJFixedPowerSymmetry act B →
      (∀ p, thin B p) →
      (∃ β ∈ representedStableMapHomologyClasses Y.over d,
        markedMapDescendedDegreeOpen Y.structureMap (k+1) U B β = ⊤) →
      ∃ a : A k d, Lift U k d a B ∧ ∀ p : Over.mk (𝟙 S) ⟶ U, ∃ x, tag k d a x ∧
        Nonempty ((markedMapPull Y.over.hom (k+1) p).obj B ≅ x)) →
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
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
    let T := C × (∀ j, A (k j) (d (u j)))
    ∃ (z : T) (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)),
      (∀ p, data U G P p) ∧
      markedMapDescendedDegreeOpen F.structureMap (s+1) U (P 0) z.1.val.2 = ⊤ ∧
      (∀ j, Lift U _ _ (z.2 j) (P j.succ)) ∧
      ∀ p : Over.mk (𝟙 S) ⟶ U, ∀ j, ∃ x, tag _ _ (z.2 j) x ∧ Nonempty
        ((markedMapPull Y.over.hom (k j+1) p).obj (P j.succ) ≅ x) := by
  intro thin ht A tag Lift label L k W inc N data C T
  obtain ⟨⟨β,hβ,hdeg⟩,ρ,π,slot,deg,ctr,o,tip⟩ :=
    bigJFixed_reference_chart Y F i G D v e σ d u free shape (ht v)
  obtain ⟨r,t,_,_,last,_,proj⟩ := bigJFixed_reference_projection i u σ G D ρ π slot
    (fun w hw => ((free w).mp hw).1) ctr o tip
  let P := Fin.cons (α := fun j => MarkedMapObject (W j).hom U.hom (N j))
    ⟨⟨D.centre.of.obj.reindex r.toEmbedding,D.centre.of.property⟩⟩
    (fun j => ⟨⟨(D.arm (π j)).of.obj.reindex (t j).toEmbedding,(D.arm (π j)).of.property⟩⟩)
  obtain ⟨b,part,lab,ho,hc,ha,st,cl,base,map,att,mark,glue⟩ := proj
  have th (p : Over.mk (𝟙 S) ⟶ U) (j : Fin n) : thin (k := k j) (P j.succ) p := by
    let Q := (markedMapPull Y.over.hom _ p).obj (D.arm (π j))
    let f := fun z => connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}
    change f (Q.of.obj.curve.marking (t j (Fin.last (k j))) (closedPoint ℂ))
    rw [last]
    exact ht p (π j)
  have hd (j : Fin n) : ∃ β₂ ∈ representedStableMapHomologyClasses Y.over (d (u j)),
      markedMapDescendedDegreeOpen Y.structureMap (k j+1) U (P j.succ) β₂ = ⊤ := by
    obtain ⟨β₂,hβ₂,he⟩ := deg j
    exact ⟨β₂,hβ₂,bigJFixed_reference_degree Y U (D.arm (π j)) (D.stableArm _) v (t j) β₂ he⟩
  choose a hl ha' using fun j => label (k j) (d (u j)) (P j.succ) (st j.succ)
    (bigJFixed_reference_power act _ (t j).toEmbedding (power (π j))) (fun p => th p j) (hd j)
  let z : C := ⟨(e,β),(mem_representedStableMapNumericalFiber F e _).mpr ⟨hβ,rfl⟩⟩
  exact ⟨(z,a),P,fun p => ⟨b,part,lab,ho,hc,ha,st,cl,base,map,att,mark,glue,th p⟩,
    bigJFixed_reference_degree F U D.centre D.stable v r β hdeg,hl,fun p j => ha' j p⟩
end HodgeAtoms
