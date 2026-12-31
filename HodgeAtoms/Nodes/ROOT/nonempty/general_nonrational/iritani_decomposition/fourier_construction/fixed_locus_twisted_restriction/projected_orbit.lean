module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_star.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_degree
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits IsLocalRing Opposite
local notation "S" => Spec (CommRingCat.of ℂ)
/-- All projected charts on a connected fixed stack give the same
integral centre and the same orbit of labelled fixed arm components. -/
theorem bigJFixed_projected_orbit (Y F : SmoothProjectiveComplexVariety)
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
    ∀ (A : ℕ → D → Type) (tag : ∀ k d, A k d → M k → Prop),
    (∀ k d a x, tag k d a x → ∃ j : ↥(representedStableMapNumericalFiber Y d),
      (degreeStableMapProperty Y (k+1) j.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ x) →
    (∀ k d a b x y, tag k d a x → tag k d b y → (x ≅ y) → a = b) →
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
    let T := C × (∀ j, A (k j) (d (u j)))
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    let has := fun a (t : T) =>
      ∃ (U : Over S) (H : MarkedMapObject Y.over.hom U.hom (m+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U),
      data U H P v ∧
      markedMapDescendedDegreeOpen F.structureMap (s+1) U (P 0) t.1.val.2 = ⊤ ∧
      (∀ j, ∃ x, tag _ _ (t.2 j) x ∧ Nonempty
        ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ x)) ∧
      Nonempty (G.obj a ≅ (markedMapPull Y.over.hom (m+1) v).obj H)
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))]
      (base : Spec (.of R) ⟶ S) [LocallyOfFiniteType base]
      (x : X.val.obj ⟨op (Over.mk base)⟩) (r : Over.mk (𝟙 S) ⟶ Over.mk base),
      ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧
        ∃ w : Over.mk (𝟙 S) ⟶ V, w ≫ v = r ∧
          ∃ t, ∀ p : Over.mk (𝟙 S) ⟶ V, has ((X.val.map (p ≫ v).op.toLoc).toFunctor.obj x) t) →
    ∀ {a z}, has a z → ∀ b t, has b t → ∃ π, ok z t π := by
  intro D M A tag deg uniq L k W inc N free data C T ok has chart a z hz b t ht
  let realize := fun (x : MarkedMapObject Y.over.hom (𝟙 S) (m+1)) (t : T) =>
    ∃ (U : Over S) (H : MarkedMapObject Y.over.hom U.hom (m+1))
      (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U),
    data U H P v ∧
    markedMapDescendedDegreeOpen F.structureMap (s+1) U (P 0) t.1.val.2 = ⊤ ∧
    (∀ j, ∃ y, tag _ _ (t.2 j) y ∧ Nonempty
      ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ y)) ∧
    Nonempty (x ≅ (markedMapPull Y.over.hom (m+1) v).obj H)
  have lift {a t} (h : has a t) : ∃ x, realize x t ∧ Nonempty (G.obj a ≅ x) :=
    ⟨G.obj a,h,⟨Iso.refl _⟩⟩
  refine bigJFixed_tuple_constant X.val X.property.1 X.property.2 hX σ d u C A G realize
    ?_ ?_ (lift hz) b t (lift ht)
  · rintro x y r q ⟨U,H,P,v,hP,hc,ha,⟨l⟩⟩ ⟨V,J,R,w,hR,hc',ha',⟨l'⟩⟩ f
    obtain ⟨⟨ρ,hρ⟩,π,fix,arms⟩ := bigJFixed_projected_compare Y F i u σ free H J P R v w hP hR
      (l.inv ≫ f ≫ l'.hom)
    obtain ⟨hd,he⟩ := bigJFixed_tuple_identification Y A tag deg uniq k (fun j => d (u j)) r.2 q.2
      (fun j => (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ))
      (fun j => (markedMapPull Y.over.hom (k j+1) w).obj (R j.succ)) ha ha' π arms
    refine ⟨π,fix,hd,Subtype.ext (Prod.ext ?_ ?_),he⟩
    · exact ((mem_representedStableMapNumericalFiber F e _).mp r.1.property).2.trans
        ((mem_representedStableMapNumericalFiber F e _).mp q.1.property).2.symm
    · exact bigJFixed_projected_degree F (P 0) (R 0) hc hc' v w ρ hρ
  · intro R _ _ _ base _ x r
    obtain ⟨V,v,sm,w,eq,t',all⟩ := chart R base x r
    exact ⟨V,v,sm,w,eq,t',fun p => lift (all p)⟩
end HodgeAtoms
