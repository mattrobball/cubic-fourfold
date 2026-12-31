module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.hpiece
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.hpiece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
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

/-- On a chart split by a finite family, the evaluation on the flat pullback
also computes the pushed evaluation of every compatible theory. -/
theorem bigJFixed_split_evaluation {I : Type} [Fintype I] {B Z : StackOver S}
    (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
    (q : StackOver.Hom B Z) {U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (rep : SpaceRep q.left p)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk rep.toBase))
    (piece : Laur) :
    let pt : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let out (L : StackOver S) : StackOver.Hom L pt := StackOver.Hom.mk' L.toBase (fun _ _ => rfl)
    ∀ (hA : SmoothAlgebraicStackOfDimension pt 0) (r₁ r₀ : ℕ)
      (H : RelativePerfectObstructionTheory (out Z).left hZ.1 hA.1)
      (hH : BehrendFantechiConeWitness (E := H) hZ hA (out Z) r₁ r₀)
      (v : rationalChowGroup Z.X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur),
      (∀ (proper : IsProperMorphismDMStacks hB hZ q) (flat : IsFlatMorphismDMStacks q.left)
        (pure : IsPureRelativeDimensionDMStacks q.left 0),
        let a := 0 + (r₀ : ℤ) - r₁
        piece = v (chowProperPushforward ℂ a hB hZ q proper
          (rationalChowReindex (X := B.X) (show a + ((0 : ℕ) : ℤ) = a by omega)
            (rationalChowFlatPullback hB hZ q flat 0 pure a
              (behrendFantechiVirtualClass hZ hA (out Z) H hH))))) →
      ∀ (cell : (q.left ≫ (out Z).left : B.X.toSchPseudofunctor ⟶ pt.X.toSchPseudofunctor) ≅
          (out B).left ≫ (𝟙 pt.X : StackInGroupoids.Hom pt.X pt.X))
        (H' : RelativePerfectObstructionTheory (out B).left hB.1 hA.1),
        H.IsBaseChangeCompatible H' q.left (𝟙 pt.X) cell →
        ∀ (hH' : BehrendFantechiConeWitness (E := H') hB hA (out B) r₁ r₀)
          (hp : IsProperMorphismDMStacks hB hZ q),
          piece = v (chowProperPushforward ℂ (0 + (r₀ : ℤ) - r₁) hB hZ q hp
            (behrendFantechiVirtualClass hB hA (out B) H' hH')) := by
  intro pt out hA r₁ r₀ H hH v prod cell H' bc hH' proper
  let g := q
  obtain ⟨_,flat,pure,_⟩ := bigJFixed_flags_of_fintype hB hZ g I p hp hs rep split
  have et := (bigJFixed_flags_lift (out Z) (out _) g I p hp hs rep split cell).2
  have virt := behrendFantechiVirtualClass_etaleLift (s := 0) hZ hB hA hA (out Z) (out _) g
    (𝟙 (StackOver.toOver pt)) cell et identity_isRepresentableWith_flat
    flat pure (by omega) H H' bc hH hH'
  exact (prod proper flat pure).trans
    (congrArg (fun y => v (chowProperPushforward ℂ _ hB hZ g proper y)) virt)

/-- Chart tests identify ordered evaluations, including the case of an empty index type. -/
theorem bigJFixed_chart_evaluation {B Z : StackOver S} (hB : IsSeparatedDMFiniteType B)
    (hZ : IsSeparatedDMFiniteType Z) (q : StackOver.Hom B Z)
    {U Y : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p)
    {f : Y ⟶ S} {k m : ℕ}
    (P : (markedMapSlicePseudofunctor f k).ObjectProperty) [P.IsClosedUnderMapObj]
    {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ P.fullsubcategory)
    (j : B.X.toSchPseudofunctor ⟶ sliceExtension X)
    (i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
    [∀ V, (j.app V).toFunctor.Full] [∀ V, (j.app V).toFunctor.Faithful]
    [∀ V, (i.app V).toFunctor.Full] [∀ V, (i.app V).toFunctor.Faithful]
    (e : j ≫ sliceExtensionMap α ≅ q.left ≫ i)
    {I : Type} [Fintype I] (piece : Laur) (ρ : I ↪ Equiv.Perm (Fin m)) :
    let G := map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∀ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) →
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) →
    (∀ (V : Over S) (x y : X.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      (∀ b (z : V.left), (w ((ι X V).obj x) b ≫ l.hom.iso.hom.hom.curve.hom) z =
        w ((ι X V).obj y) b z) → ∃! h : x ⟶ y, F.map h = l) →
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (map (p ≫ i)).obj o
    let A := T.fiber.1.fiber.obj.of.obj.curve
    ∀ s : Fin m → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.fiber.2 = 𝟙 U) →
    (∀ b, IsClosedImmersion (s b)) →
    (∀ z : U, Function.Injective fun b => s b z) →
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T.fiber.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2) (IsLocalRing.closedPoint ℂ))) →
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z) →
    (∃ (k : ℤ) (x : rationalChowGroup B.X k) (L : rationalChowGroup B.X k →+ Laur),
      piece = L x) →
    let pt : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let out (L : StackOver S) : StackOver.Hom L pt := StackOver.Hom.mk' L.toBase (fun _ _ => rfl)
    ∀ (hA : SmoothAlgebraicStackOfDimension pt 0) (r₁ r₀ : ℕ)
      (H : RelativePerfectObstructionTheory (out Z).left hZ.1 hA.1)
      (hH : BehrendFantechiConeWitness (E := H) hZ hA (out Z) r₁ r₀)
      (v : rationalChowGroup Z.X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur),
      (∀ (rep : SpaceRep q.left p),
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk rep.toBase) →
      ∀ (proper : IsProperMorphismDMStacks hB hZ q) (flat : IsFlatMorphismDMStacks q.left)
        (pure : IsPureRelativeDimensionDMStacks q.left 0),
        let a := 0 + (r₀ : ℤ) - r₁
        piece = v (chowProperPushforward ℂ a hB hZ q proper
          (rationalChowReindex (X := B.X) (show a + ((0 : ℕ) : ℤ) = a by omega)
            (rationalChowFlatPullback hB hZ q flat 0 pure a
              (behrendFantechiVirtualClass hZ hA (out Z) H hH))))) →
      ∀ (cell : (q.left ≫ (out Z).left : B.X.toSchPseudofunctor ⟶ pt.X.toSchPseudofunctor) ≅
          (out B).left ≫ (𝟙 pt.X : StackInGroupoids.Hom pt.X pt.X))
        (H' : RelativePerfectObstructionTheory (out B).left hB.1 hA.1),
        H.IsBaseChangeCompatible H' q.left (𝟙 pt.X) cell →
        ∀ (hH' : BehrendFantechiConeWitness (E := H') hB hA (out B) r₁ r₀)
          (hp : IsProperMorphismDMStacks hB hZ q),
          piece = v (chowProperPushforward ℂ (0 + (r₀ : ℤ) - r₁) hB hZ q hp
            (behrendFantechiVirtualClass hB hA (out B) H' hH')) := by
  intro G C w hw hn lift o T A s hs₀ hc hd J test con val pt out hA r₁ r₀ H hH v prod cell H' bc hH' proper
  obtain ⟨l,x,L,hx⟩ := val
  cases isEmpty_or_nonempty I with
  | inl hI =>
    have zero {n : ℤ} (z : rationalChowGroup B.X n) : z = 0 := by
      by_contra nz
      obtain ⟨y,hy,⟨b⟩⟩ := bigJFixed_complex_lift hB q p hp hs P α j i e nz
      exact hI.false (test y hy b).choose
    rw [hx, zero x, map_zero, zero (behrendFantechiVirtualClass _ _ _ _ hH'), map_zero, map_zero]
  | inr hI =>
    obtain ⟨rep,split⟩ := bigJFixed_slice_order_chart hB hZ q p hp P α j i e ρ
      w hw hn lift s hs₀ hc hd test con
    exact bigJFixed_split_evaluation hB hZ q p hp hs rep split piece hA r₁ r₀ H hH v
      (prod rep split) cell H' bc hH' proper

/-- The two chart tests and agreement of the ordered evaluation on the flat
pullback suffice for comparison with every compatible lifted theory.
If no order exists, every Chow group of the source vanishes. -/
theorem bigJFixed_piece_data_of_evaluation {m : ℕ} {I : Type} [Fintype I]
    (ρ : I ↪ Equiv.Perm (Fin m)) (fixed piece : Laur) :
    ∀ (Q R Z : StackOver S) (_ : IsSeparatedDMFiniteType R) (hZ : IsSeparatedDMFiniteType Z)
    (π : StackOver.Hom Q R) (c : ConnectedComponents (StackPoints R.X))
    (ι₀ : StackOver.Hom Z R) (_ : IsStackConnectedComponentInclusion ι₀.left c)
    (D : ClosedSubstack Q.X) (hB : IsSeparatedDMFiniteType (D.toStackOver Q)),
    (∀ (U : Scheme.{0}) (x : Q.X.toSchPseudofunctor.obj ⟨op U⟩),
      D.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.X from stackPointsMap π.left (StackPoints.ofObj x u)) = c) →
    representableOpenImmersion Q.X.toSchPseudofunctor
      (D.toStackOver Q).X.toSchPseudofunctor (D.inclusionOver Q).left →
    ∀ (Y : Scheme.{0}) (f : Y ⟶ S) (k : ℕ) (P : (markedMapSlicePseudofunctor f k).ObjectProperty)
      (_inst : P.IsClosedUnderMapObj),
    letI := _inst
    ∀ (hP : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
      P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let M : FppfSliceStack S := ⟨P.fullsubcategory, hP⟩
    ∀ (X₀ : FppfSliceStack S) (E : StackOver.Hom Q (OnBase X₀))
      (r : StackOver.Hom R (OnBase M)) (α : X₀.val ⟶ P.fullsubcategory),
    (∀ V, (E.left.app V).toFunctor.IsEquivalence) →
    (∀ V, Nonempty (r.left.app V).toFunctor.FullyFaithful) →
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (π.left.vcomp r.left)) →
    ∀ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
    IsRepresentableWith (HoldsViaSome @Etale) p →
    IsRepresentableWith (HoldsViaSome @Surjective) p →
    let B := D.toStackOver Q
    let X := X₀.val
    let j : B.X.toSchPseudofunctor ⟶ sliceExtension X := (D.inclusionOver Q).left.vcomp E.left
    let i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory := ι₀.left.vcomp r.left
    let G := map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∀ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) →
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) →
    (∀ (V : Over S) (x y : X.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      (∀ b (z : V.left), (w ((ι X V).obj x) b ≫ l.hom.iso.hom.hom.curve.hom) z =
        w ((ι X V).obj y) b z) → ∃! h : x ⟶ y, F.map h = l) →
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (map (p ≫ i)).obj o
    let A := T.fiber.1.fiber.obj.of.obj.curve
    ∀ s : Fin m → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.fiber.2 = 𝟙 U) →
    (∀ b, IsClosedImmersion (s b)) →
    (∀ z : U, Function.Injective fun b => s b z) →
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T.fiber.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2) (IsLocalRing.closedPoint ℂ))) →
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z) →
    (∃ (k : ℤ) (x : rationalChowGroup B.X k) (L : rationalChowGroup B.X k →+ Laur),
      piece = L x) →
    let pt : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let out (L : StackOver S) : StackOver.Hom L pt := StackOver.Hom.mk' L.toBase (fun _ _ => rfl)
    ∀ (hA : SmoothAlgebraicStackOfDimension pt 0) (r₁ r₀ : ℕ)
      (H : RelativePerfectObstructionTheory (out Z).left hZ.1 hA.1)
      (hH : BehrendFantechiConeWitness (E := H) hZ hA (out Z) r₁ r₀)
      (v : rationalChowGroup Z.X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur),
      fixed = v (behrendFantechiVirtualClass hZ hA (out Z) H hH) →
      (∀ q : StackOver.Hom B Z,
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (q.left.vcomp ι₀.left) ((D.inclusionOver Q).left.vcomp π.left)) →
      IsTwoCartesian q.left (D.inclusionOver Q).left ι₀.left π.left →
      ∀ (rep : SpaceRep q.left p),
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk rep.toBase) →
      ∀ (proper : IsProperMorphismDMStacks hB hZ q) (flat : IsFlatMorphismDMStacks q.left)
        (pure : IsPureRelativeDimensionDMStacks q.left 0),
        let a := 0 + (r₀ : ℤ) - r₁
        piece = v (chowProperPushforward ℂ a hB hZ q proper
          (rationalChowReindex (X := B.X) (show a + ((0 : ℕ) : ℤ) = a by omega)
            (rationalChowFlatPullback hB hZ q flat 0 pure a
              (behrendFantechiVirtualClass hZ hA (out Z) H hH))))) →
    bigJFixed_piece_data ρ fixed piece := by
  dsimp only
  intro Q R Z hR hZ π c i hi D hB hD ho Y f k P inst hP X E r α hE hr he
    U p hp hs w hw hn lift s hs₀ hc hd test con val hA r₁ r₀ H hH v hfixed prod
  let := inst
  let M : FppfSliceStack S := ⟨P.fullsubcategory,hP⟩
  let j := (D.inclusionOver Q).left.vcomp E.left
  let a := i.left.vcomp r.left
  obtain ⟨l,x,L,hx⟩ := val
  obtain ⟨q,hq,sq,⟨eq⟩,hj,hi'⟩ := bigJFixed_component_square hR π c i hi D hD ho
    (X := X) (M := M) E hE r hr α he
  have point {n : ℤ} {z : rationalChowGroup (D.toStackOver Q).X n} (hz : z ≠ 0) :=
    bigJFixed_complex_lift hB q p hp hs P α j a eq hz
  refine ⟨Q,R,Z,hR,hZ,π,c,i,hi,D,hB,hD,ho,Y,f,k,P,inst,hP,X,E,r,α,hE,hr,he,
    U,p,hp,hs,w,hw,hn,lift,s,hs₀,hc,hd,test,con,?_,hA,r₁,r₀,H,hH,v,hfixed,?_⟩
  · intro nz
    exact point (z := x) (fun h => nz (hx.trans (by rw [h,map_zero])))
  intro g hg cart
  let u := D.inclusionOver Q
  have eg : j ≫ sliceExtensionMap α ≅ g.left ≫ a :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left he.some ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hg.some.symm r.left ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _)
  let : ∀ V, (j.app V).toFunctor.Full := fun V => (hj V).some.full
  let : ∀ V, (j.app V).toFunctor.Faithful := fun V => (hj V).some.faithful
  let : ∀ V, (a.app V).toFunctor.Full := fun V => (hi' V).some.full
  let : ∀ V, (a.app V).toFunctor.Faithful := fun V => (hi' V).some.faithful
  exact bigJFixed_chart_evaluation hB hZ g p hp hs P α j a eg piece ρ
    w hw hn lift s hs₀ hc hd test con ⟨l,x,L,hx⟩ hA r₁ r₀ H hH v (prod g hg cart)

end HodgeAtoms
