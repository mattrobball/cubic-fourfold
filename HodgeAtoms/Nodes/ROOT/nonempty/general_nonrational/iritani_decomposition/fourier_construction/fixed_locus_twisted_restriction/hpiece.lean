module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_orders
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_cover_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_order_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_lift
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "S" => Spec (CommRingCat.of ℂ)

open QRR
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Geometry and evaluation inputs on one component and one supported tuple. -/
def bigJFixed_piece_data {m : ℕ} {I : Type} (ρ : I ↪ Equiv.Perm (Fin m))
    (fixed piece : Laur) : Prop :=
  ∃ (Q R Z : StackOver S) (_ : IsSeparatedDMFiniteType R) (hZ : IsSeparatedDMFiniteType Z)
    (π : StackOver.Hom Q R) (c : ConnectedComponents (StackPoints R.X))
    (ι₀ : StackOver.Hom Z R) (_ : IsStackConnectedComponentInclusion ι₀.left c)
    (D : ClosedSubstack Q.X) (hB : IsSeparatedDMFiniteType (D.toStackOver Q)),
    (∀ (U : Scheme.{0}) (x : Q.X.toSchPseudofunctor.obj ⟨op U⟩),
      D.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.X from stackPointsMap π.left (StackPoints.ofObj x u)) = c) ∧
    representableOpenImmersion Q.X.toSchPseudofunctor
      (D.toStackOver Q).X.toSchPseudofunctor (D.inclusionOver Q).left ∧
    ∃ (Y : Scheme.{0}) (f : Y ⟶ S) (k : ℕ) (P : (markedMapSlicePseudofunctor f k).ObjectProperty)
      (_inst : P.IsClosedUnderMapObj),
    letI := _inst
    ∃ (hP : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
      P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let M : FppfSliceStack S := ⟨P.fullsubcategory, hP⟩
    ∃ (X₀ : FppfSliceStack S) (E : StackOver.Hom Q (OnBase X₀))
      (r : StackOver.Hom R (OnBase M)) (α : X₀.val ⟶ P.fullsubcategory),
    (∀ V, (E.left.app V).toFunctor.IsEquivalence) ∧
    (∀ V, Nonempty (r.left.app V).toFunctor.FullyFaithful) ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (π.left.vcomp r.left)) ∧
    ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
    IsRepresentableWith (HoldsViaSome @Etale) p ∧
    IsRepresentableWith (HoldsViaSome @Surjective) p ∧
    let B := D.toStackOver Q
    let X := X₀.val
    let j : B.X.toSchPseudofunctor ⟶ sliceExtension X := (D.inclusionOver Q).left.vcomp E.left
    let i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory := ι₀.left.vcomp r.left
    let G := map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∃ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) ∧
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) ∧
    (∀ (V : Over S) (x y : X.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      (∀ b (z : V.left), (w ((ι X V).obj x) b ≫ l.hom.iso.hom.hom.curve.hom) z =
        w ((ι X V).obj y) b z) → ∃! h : x ⟶ y, F.map h = l) ∧
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (map (p ≫ i)).obj o
    let A := T.fiber.1.fiber.obj.of.obj.curve
    ∃ s : Fin m → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.fiber.2 = 𝟙 U) ∧
    (∀ b, IsClosedImmersion (s b)) ∧
    (∀ z : U, Function.Injective fun b => s b z) ∧
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T.fiber.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2) (IsLocalRing.closedPoint ℂ))) ∧
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z) ∧

    (piece ≠ 0 → ∃ x : B.X.toSchPseudofunctor.obj ⟨op S⟩, B.str x = 𝟙 S ∧
      Nonempty (G.obj ((J S).obj x).1 ⟶ T.fiber.1)) ∧
    let pt : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let out (L : StackOver S) : StackOver.Hom L pt := StackOver.Hom.mk' L.toBase (fun _ _ => rfl)
    ∃ (hA : SmoothAlgebraicStackOfDimension pt 0) (r₁ r₀ : ℕ)
      (H : RelativePerfectObstructionTheory (out Z).left hZ.1 hA.1)
      (hH : BehrendFantechiConeWitness (E := H) hZ hA (out Z) r₁ r₀)
      (v : rationalChowGroup Z.X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur),
      fixed = v (behrendFantechiVirtualClass hZ hA (out Z) H hH) ∧
      ∀ q : StackOver.Hom B Z,
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (q.left.vcomp ι₀.left) ((D.inclusionOver Q).left.vcomp π.left)) →
      IsTwoCartesian q.left (D.inclusionOver Q).left ι₀.left π.left →
      ∀ (cell : (q.left ≫ (out Z).left : B.X.toSchPseudofunctor ⟶ pt.X.toSchPseudofunctor) ≅
          (out B).left ≫ (𝟙 pt.X : StackInGroupoids.Hom pt.X pt.X))
        (H' : RelativePerfectObstructionTheory (out B).left hB.1 hA.1),
        H.IsBaseChangeCompatible H' q.left (𝟙 pt.X) cell →
        ∀ (hH' : BehrendFantechiConeWitness (E := H') hB hA (out B) r₁ r₀)
          (hp : IsProperMorphismDMStacks hB hZ q),
          piece = v (chowProperPushforward ℂ (0 + (r₀ : ℤ) - r₁) hB hZ q hp
            (behrendFantechiVirtualClass hB hA (out B) H' hH'))

/-- Complex-point exhaustion detects empty order sets. Otherwise the two chart tests give a split cover and a compatible lifted theory. -/
theorem bigJFixed_piece_chart {m : ℕ} {I : Type} [Fintype I]
    (ρ : I ↪ Equiv.Perm (Fin m)) (fixed piece : Laur)
    (h : bigJFixed_piece_data ρ fixed piece) :
    piece = 0 ∧ IsEmpty I ∨
      ∃ (B Z : StackOver S) (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
        (q : StackOver.Hom B Z) (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ R : SpaceRep q.left p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase) ∧
      ∃ (A : StackOver S) (a : ℤ) (r₁ r₀ : ℕ) (hA : SmoothAlgebraicStackOfDimension A a)
        (z : StackOver.Hom Z A) (w : StackOver.Hom B A)
        (c : (q.left ≫ z.left : B.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅
          w.left ≫ (𝟙 A.X : StackInGroupoids.Hom A.X A.X))
        (E : RelativePerfectObstructionTheory z.left hZ.1 hA.1)
        (E' : RelativePerfectObstructionTheory w.left hB.1 hA.1),
        E.IsBaseChangeCompatible E' q.left (𝟙 A.X) c ∧
        ∃ (hE : BehrendFantechiConeWitness (E := E) hZ hA z r₁ r₀)
          (hE' : BehrendFantechiConeWitness (E := E') hB hA w r₁ r₀)
          (v : rationalChowGroup Z.X (a + r₀ - r₁) →ₗ[ℚ] Laur),
          fixed = v (behrendFantechiVirtualClass hZ hA z E hE) ∧
          ∀ hp : IsProperMorphismDMStacks hB hZ q,
          piece = v (chowProperPushforward ℂ (a + r₀ - r₁) hB hZ q hp
            (behrendFantechiVirtualClass hB hA w E' hE')) := by

  obtain ⟨Q,R,Z,hR,hZ,π,c,i,hi,D,hB,hD,ho,Y,f,k,P,inst,hP,X,E,r,α,hE,hr,he,
    U,p,hp,hs,w,hw,hn,lift,s,hs₀,hc,hd,test,con,ne,hA,r₁,r₀,H,hH,v,hfixed,prod⟩ := h
  cases isEmpty_or_nonempty I with
  | inl hI =>
    refine Or.inl ⟨?_, hI⟩
    by_contra nz
    obtain ⟨x,hx,⟨l⟩⟩ := ne nz
    exact hI.false (test x hx l).choose
  | inr hI =>
    let := inst
    let M : FppfSliceStack S := ⟨P.fullsubcategory,hP⟩
    obtain ⟨q,hq,sq,⟨eq⟩,hj,hi'⟩ := bigJFixed_component_square hR π c i hi D hD ho
      (X := X) (M := M) E hE r hr α he
    let j := (D.inclusionOver Q).left.vcomp E.left
    let a := i.left.vcomp r.left
    let : ∀ V, (j.app V).toFunctor.Full := fun V => (hj V).some.full
    let : ∀ V, (j.app V).toFunctor.Faithful := fun V => (hj V).some.faithful
    let : ∀ V, (a.app V).toFunctor.Full := fun V => (hi' V).some.full
    let : ∀ V, (a.app V).toFunctor.Faithful := fun V => (hi' V).some.faithful
    obtain ⟨rep,split⟩ := bigJFixed_slice_order_chart hB hZ q p hp P α j a eq ρ
      w hw hn lift s hs₀ hc hd test con
    obtain ⟨cell,H',bc,hH',_,_,_⟩ := bigJFixed_orderedLift hB hZ q I p hp hs rep split hA H hH v
    exact Or.inr ⟨_,_,hB,hZ,q,U,p,hp,hs,rep,split,_,0,r₁,r₀,hA,_,_,cell,H,H',bc,
      hH,hH',v,hfixed,prod q hq sq cell H' bc hH'⟩

open Finset in
/-- Partition supported tuples by their admissible orderings and recover the stabilizer multiplicity on each selected component. -/
theorem bigJFixed_hpiece (Y F : SmoothProjectiveComplexVariety)
    {m₀ s n : ℕ} (e : effectiveNumericalCurveClasses F.over.hom)
    (d₀ : effectiveNumericalCurveClasses Y.over.hom)
    (σ : Fin m₀ → Fin s) (d : Fin s → ↥(effectiveNumericalCurveClasses Y.over.hom))
    (u : Fin n ↪ Fin s)
    (free : ∀ i, i ∉ Set.range u ↔ #{a | σ a = i} = 1 ∧ d i = 0)
    (A₀ : ℕ → ↥(effectiveNumericalCurveClasses Y.over.hom) → Type)
    [∀ k b, Fintype (A₀ k b)] {M : Type} [AddCommMonoid M]
    (g₀ : ↥(representedStableMapNumericalFiber F e) → M)
    (g : ∀ k b, A₀ k b → M)
    (β : ↥(representedStableMapNumericalFiber Y d₀) → M) :
    let k := fun j => #{a | σ a = u j}
    let A := fun j => A₀ (k j) (d (u j))
    let T := ↥(representedStableMapNumericalFiber F e) × (∀ l, A l)
    let I := ↥(representedStableMapNumericalFiber Y d₀)
    let count := (Finset.univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    ∀ (C : I → Type) [∀ i, Fintype (C i)] (piece : ∀ i, C i → T → Laur)
      (selected : ∀ i, C i → Prop) (fixed : ∀ i, C i → Laur),
    let glue := fun t : T => g₀ t.1 + ∑ j, g _ _ (t.2 j)
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    (∀ i c t, piece i c t ≠ 0 → selected i c ∧ glue t = β i) →
    (∀ i c, selected i c → ∃ z : T, glue z = β i ∧
      ∀ t : T, glue t = β i →
        bigJFixed_piece_data (Function.Embedding.subtype (ok z t)) (fixed i c) (piece i c t)) →
    (∀ i a₀, (¬selected i a₀ ∧ ∀ t, piece i a₀ t = 0) ∨
      (selected i a₀ ∧ ∃ (J : T → Type) (_ : ∀ t, Fintype (J t)),
        Fintype.card (Σ t, J t) = count ∧
        ∀ t, piece i a₀ t = 0 ∧ IsEmpty (J t) ∨
      ∃ (B Z : StackOver S) (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
        (q : StackOver.Hom B Z) (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ R : SpaceRep q.left p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : J t => 𝟙 U)) ≅ Over.mk R.toBase) ∧
      ∃ (A : StackOver S) (a : ℤ) (r₁ r₀ : ℕ) (hA : SmoothAlgebraicStackOfDimension A a)
        (z : StackOver.Hom Z A) (w : StackOver.Hom B A)
        (c : (q.left ≫ z.left : B.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅
          w.left ≫ (𝟙 A.X : StackInGroupoids.Hom A.X A.X))
        (E : RelativePerfectObstructionTheory z.left hZ.1 hA.1)
        (E' : RelativePerfectObstructionTheory w.left hB.1 hA.1),
        E.IsBaseChangeCompatible E' q.left (𝟙 A.X) c ∧
        ∃ (hE : BehrendFantechiConeWitness (E := E) hZ hA z r₁ r₀)
          (hE' : BehrendFantechiConeWitness (E := E') hB hA w r₁ r₀)
          (v : rationalChowGroup Z.X (a + r₀ - r₁) →ₗ[ℚ] Laur),
          fixed i a₀ = v (behrendFantechiVirtualClass hZ hA z E hE) ∧
          ∀ hp : IsProperMorphismDMStacks hB hZ q,
          piece i a₀ t = v (chowProperPushforward ℂ (a + r₀ - r₁) hB hZ q hp
            (behrendFantechiVirtualClass hB hA w E' hE')))) := by
  intro k A T I count C inst piece selected fixed glue ok support charts i c
  by_cases sel : selected i c
  · obtain ⟨z, hz, hchart⟩ := charts i c sel
    have h := bigJFixed_tuple_orders σ d u free ↥(representedStableMapNumericalFiber F e) A₀ z
    let J := fun t => {π // ok z t π}
    refine Or.inr ⟨sel, J, fun t => inferInstanceAs (Fintype {π // ok z t π}), ?_, ?_⟩
    · refine Eq.trans ?_ (Eq.trans h.1 ?_)
      have same {X : Type} (a b : Fintype X) : @Fintype.card X a = @Fintype.card X b := by
        rw [Subsingleton.elim a b]
      exact same _ _
      · apply congrArg Finset.card
        ext τ
        simp only [mem_filter, mem_univ, true_and]
    · intro t
      by_cases ht : glue t = β i
      · exact bigJFixed_piece_chart _ _ _ (hchart t ht)
      · refine Or.inl ⟨Classical.byContradiction fun hn => ht (support i c t hn).2, ⟨fun π => ?_⟩⟩
        exact ht ((h.2 g₀ g t π.val π.property).trans hz)
  · exact Or.inl ⟨sel, fun t => Classical.byContradiction fun hn => sel (support i c t hn).1⟩

end HodgeAtoms
