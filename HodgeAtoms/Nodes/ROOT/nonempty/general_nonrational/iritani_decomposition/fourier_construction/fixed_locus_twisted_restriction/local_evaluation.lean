module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_chart_cone.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.hpiece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_atlas
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_push_pull
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_lift
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms


set_option cleanup.letToHave false

open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "S" => Spec (CommRingCat.of ℂ)

open QRR
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

private theorem bigJFixed_split_card {I : Type} [Fintype I] {B Z : StackOver S}
    (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
    (q : StackOver.Hom B Z) {U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (rep : SpaceRep q.left p)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk rep.toBase))
    {a : ℤ} (z : rationalChowGroup Z.X a) (v : rationalChowGroup Z.X a →ₗ[ℚ] Laur)
    (piece : Laur)
    (prod : ∀ (proper : IsProperMorphismDMStacks hB hZ q) (flat : IsFlatMorphismDMStacks q.left)
        (pure : IsPureRelativeDimensionDMStacks q.left 0),
        piece = v (chowProperPushforward ℂ a hB hZ q proper
          (rationalChowReindex (X := B.X) (show a + ((0 : ℕ) : ℤ) = a by omega)
            (rationalChowFlatPullback hB hZ q flat 0 pure a z)))) :
    piece = (Fintype.card I : ℚ) • v z := by
    obtain ⟨proper,flat,pure,fin⟩ := bigJFixed_flags_of_fintype hB hZ q I p hp hs rep split
    have hd := chowProperPushforward_flatPullback_of_finiteLocallyFree hB hZ q proper flat pure
      (Fintype.card I) fin _ z
    have transport {l n : ℤ} (hl : l = n) (x : rationalChowGroup B.X l) :
        rationalChowReindex (X := Z.X) hl (chowProperPushforward ℂ l hB hZ q proper x) =
          chowProperPushforward ℂ n hB hZ q proper (rationalChowReindex (X := B.X) hl x) := by
      subst n
      rw [rationalChowReindex_rfl,rationalChowReindex_rfl]
    rw [prod proper flat pure, ← map_smul, ← transport, hd]

open TauCeti.Stack in
private theorem bigJFixed_local_point_lift {B Z : StackOver S}
    (q : StackOver.Hom B Z)
    {U Y : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    {f : Y ⟶ S} {k : ℕ}
    (P : (markedMapSlicePseudofunctor f k).ObjectProperty) [P.IsClosedUnderMapObj]
    {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ P.fullsubcategory)
    (j : B.X.toSchPseudofunctor ⟶ sliceExtension X)
    (i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
    (e : j ≫ sliceExtensionMap α ≅ q.left ≫ i)
    (x : B.X.toSchPseudofunctor.obj ⟨op S⟩) (u : S ⟶ U)
    (l : (p.app ⟨op S⟩).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨u⟩⟩) ≅
      (q.left.app ⟨op S⟩).toFunctor.obj x) :
    let G := map α
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (map (p ≫ i)).obj o
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    Nonempty (G.obj ((J S).obj x).1 ⟶ T.fiber.1) := by
  obtain ⟨d,-⟩ := bigJFixed_chart_square q.left p j i (sliceExtensionMap α) e
  obtain ⟨b,-⟩ := bigJFixed_slice_chart_cone α (twoFiberProduct.snd q.left p)
    (p ≫ i) (twoFiberProduct.fst q.left p ≫ j) d
  exact ⟨b ⟨S,⟨x,⟨⟨u⟩⟩,l.symm⟩⟩⟩

/-- Local order charts at complex points suffice for the multiplicity formula.
The empty case uses a point detected by a nonzero Chow class. -/
theorem bigJFixed_local_evaluation {m : ℕ} {I : Type} [Fintype I]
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
    (∀ z : Z.X.toSchPseudofunctor.obj ⟨op S⟩, Z.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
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
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z)) →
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
      ∀ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
      ∀ (rep : SpaceRep q.left p),
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk rep.toBase) →
      ∀ (proper : IsProperMorphismDMStacks hB hZ q) (flat : IsFlatMorphismDMStacks q.left)
        (pure : IsPureRelativeDimensionDMStacks q.left 0),
        let a := 0 + (r₀ : ℤ) - r₁
        piece = v (chowProperPushforward ℂ a hB hZ q proper
          (rationalChowReindex (X := B.X) (show a + ((0 : ℕ) : ℤ) = a by omega)
            (rationalChowFlatPullback hB hZ q flat 0 pure a
              (behrendFantechiVirtualClass hZ hA (out Z) H hH))))) →
    piece = (Fintype.card I : ℚ) • fixed := by
  dsimp only
  intro Q R Z hR hZ π c i hi D hB hD ho Y f k P inst hP X E r α hE hr he
    w hw hn lift charts val hA r₁ r₀ H hH v hfixed prod
  let := inst
  let M : FppfSliceStack S := ⟨P.fullsubcategory,hP⟩
  let j := (D.inclusionOver Q).left.vcomp E.left
  let a := i.left.vcomp r.left
  obtain ⟨l,x,L,hx⟩ := val
  obtain ⟨q,hq,sq,⟨eq⟩,hj,hi'⟩ := bigJFixed_component_square hR π c i hi D hD ho
    (X := X) (M := M) E hE r hr α he
  cases isEmpty_or_nonempty I with
  | inl hI =>
    rw [Fintype.card_eq_zero,Nat.cast_zero,zero_smul,hx]
    suffices x = 0 by rw [this,map_zero]
    by_contra nz
    obtain ⟨y,hy⟩ := bigJFixed_chow_point hB nz
    obtain ⟨U,p,_,⟨u,⟨l⟩⟩,s,_,_,_,test,_⟩ :=
      charts _ ((StackOver.Hom.str_app q S y).trans hy)
    obtain ⟨b⟩ := bigJFixed_local_point_lift q p P α j a eq y u l
    exact hI.false (test y hy b).choose
  | inr hI =>
    obtain ⟨U,p,hp,hs,rep,split⟩ := bigJFixed_order_atlas hZ q I (by
      intro z hz
      obtain ⟨U,p,hp,hit,s,hs₀,hc,hd,test,con⟩ := charts z hz
      exact ⟨U,p,hp,hit,@bigJFixed_slice_order_chart _ _ hB hZ q U _ p hp _ _ _ P inst _ α j a
        (fun V => (hj V).some.full) (fun V => (hj V).some.faithful)
        (fun V => (hi' V).some.full) (fun V => (hi' V).some.faithful) eq I _ hI ρ
        w hw hn lift s hs₀ hc hd test con⟩)
    rw [hfixed]
    exact bigJFixed_split_card hB hZ q p hp hs rep split _ v piece (prod q hq sq U p hp hs rep split)

/-- A point of the matching stack detects an order on an étale neighbourhood. -/
theorem bigJFixed_ordered_nonempty {m : ℕ} {I : Type} (ρ : I ↪ Equiv.Perm (Fin m)) :
    ∀ (Q R Z : StackOver S) (_ : IsSeparatedDMFiniteType R) (_ : IsSeparatedDMFiniteType Z)
    (π : StackOver.Hom Q R) (c : ConnectedComponents (StackPoints R.X))
    (ι₀ : StackOver.Hom Z R) (_ : IsStackConnectedComponentInclusion ι₀.left c)
    (D : ClosedSubstack Q.X),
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
    let B := D.toStackOver Q
    let X := X₀.val
    let j : B.X.toSchPseudofunctor ⟶ sliceExtension X := (D.inclusionOver Q).left.vcomp E.left
    let i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory := ι₀.left.vcomp r.left
    let G := map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∀ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ z : Z.X.toSchPseudofunctor.obj ⟨op S⟩, Z.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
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
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z)) →
    ∀ x : B.X.toSchPseudofunctor.obj ⟨op S⟩, B.str x = 𝟙 S → Nonempty I := by
  dsimp only
  intro Q R Z hR _ π c i hi D hD ho Y f k P inst hP X E r α hE hr he
    w charts x hx
  let := inst
  let M : FppfSliceStack S := ⟨P.fullsubcategory,hP⟩
  let j := (D.inclusionOver Q).left.vcomp E.left
  let a := i.left.vcomp r.left
  obtain ⟨q,hq,sq,⟨eq⟩,hj,hi'⟩ := bigJFixed_component_square hR π c i hi D hD ho
    (X := X) (M := M) E hE r hr α he
  obtain ⟨U,p,_,⟨u,⟨l⟩⟩,s,_,_,_,detect,_⟩ :=
    charts _ ((StackOver.Hom.str_app q S x).trans hx)
  obtain ⟨b⟩ := bigJFixed_local_point_lift q p P α j a eq x u l
  exact ⟨(detect x hx b).choose⟩

end HodgeAtoms
