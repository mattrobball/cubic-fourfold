module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_pieces
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Existential wrapper around `mixedChartRhoGen` and `mixedChartRhoGen_app` over variable
categories and functors so concrete instantiations unify their arguments only once. -/
private theorem exists_mixedChartRhoGen {C D M₁ M₂ E B T : Type*}
    [Category C] [Category D] [Category M₁] [Category M₂] [Category E] [Category B] [Category T]
    (cF : C ⥤ D) (F₁ : D ⥤ M₁) (F₂ : M₁ ⥤ M₂) (F₃ : M₂ ⥤ T)
    (Q : D ⥤ E) (Sig : E ⥤ T) (bZ : C ⥤ B) (cl : B ⥤ E)
    (e1 : Q ⋙ Sig ≅ F₁ ⋙ F₂ ⋙ F₃)
    (e2 : cF ⋙ Q ≅ bZ ⋙ cl)
    (b : B) (t : T) (toId : bZ ⟶ (Functor.const C).obj b)
    (e : Sig.obj (cl.obj b) ≅ t) :
    ∃ ρ : (cF ⋙ F₁ ⋙ F₂) ⋙ F₃ ⟶ (Functor.const C).obj t,
      ∀ x, ρ.app x =
        e1.inv.app (cF.obj x) ≫
          Sig.map (e2.hom.app x) ≫
          Sig.map (cl.map (toId.app x)) ≫
          e.hom :=
  ⟨mixedChartRhoGen cF F₁ F₂ F₃ Q Sig bZ cl e1 e2 b t toId e,
    fun x => mixedChartRhoGen_app cF F₁ F₂ F₃ Q Sig bZ cl e1 e2 b t toId e x⟩

/-- Invert conjugation by `eqToHom` on both sides of a morphism equality. -/
private theorem eq_of_eqToHom_comp_comp_eqToHom {C : Type*} [Category C]
    {a b c d : C} (ha : a = b) (hd : c = d) {f : b ⟶ c} {g : a ⟶ d}
    (h : g = eqToHom ha ≫ f ≫ eqToHom hd) :
    f = eqToHom ha.symm ≫ g ≫ eqToHom hd.symm := by
  subst ha; subst hd; simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h.symm

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget
set_option cleanup.letToHave false

variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "hB" q => StackOver.ofAlgSpace
  (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map q))

/-- Target object `⟨a.pair.quotient, a.pair.torsorObject⟩` in `H.CoGrothendieck`. -/
private def mixedChartTarget {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck :=
  ⟨a.pair.quotient, a.pair.torsorObject⟩

section RhoCore

attribute [local irreducible] quotientSlice

/-- Parameterized existence of `mixedChartRho` over an abstract target `t` and isomorphism `eClass`,
evaluated with `quotientSlice` irreducible. -/
private theorem exists_mixedChartRho_aux {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (t : (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck)
    (eClass : (sliceExtensionTotalComparison (quotientSlice (GTor(r)).X (Over.mk (𝟙 S)))).obj
      ((map a.classifying.left).obj
        (⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩ :
          (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck)) ≅ t) :
    let G := GTor(r)
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let e₁ := Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
    let Sig := sliceExtensionTotalComparison H
    let cl := map a.classifying.left
    ∃ ρ : R ⟶ (Functor.const ((a.mixed q).X.toSchPseudofunctor.CoGrothendieck)).obj t,
      ∀ x, ρ.app x =
        e₁.inv.app (cF.obj x) ≫
          Sig.map ((mixedChartE₂ a q).hom.app x) ≫
          Sig.map (cl.map ((mixedChartToId a q).app x)) ≫
          eClass.hom := by
  intro G P H q cF W R e₁ Sig cl
  let idB : (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩
  exact exists_mixedChartRhoGen cF (sliceExtensionTotalComparison P.1) P.2.val.functor
    (Pseudofunctor.CoGrothendieck.forget _) (map q.left) Sig
    (map (StackOver.twoFibreProductSnd q a.classifying).left) cl
    e₁ (mixedChartE₂ a q) idB t (mixedChartToId a q) eClass

private def mixedChartRho_aux {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (t : (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck)
    (eClass : (sliceExtensionTotalComparison (quotientSlice (GTor(r)).X (Over.mk (𝟙 S)))).obj
      ((map a.classifying.left).obj
        (⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩ :
          (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck)) ≅ t) :
    let G := GTor(r)
    let P := stackActionQuotientSlicePresentation G F A
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    R ⟶ (Functor.const ((a.mixed q).X.toSchPseudofunctor.CoGrothendieck)).obj t :=
  Classical.choose (exists_mixedChartRho_aux a F A t eClass)

private theorem mixedChartRho_aux_app {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (t : (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck)
    (eClass : (sliceExtensionTotalComparison (quotientSlice (GTor(r)).X (Over.mk (𝟙 S)))).obj
      ((map a.classifying.left).obj
        (⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩ :
          (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck)) ≅ t)
    (x : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let G := GTor(r)
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let e₁ := Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
    let Sig := sliceExtensionTotalComparison H
    let cl := map a.classifying.left
    (mixedChartRho_aux a F A t eClass).app x =
      e₁.inv.app (cF.obj x) ≫
        Sig.map ((mixedChartE₂ a q).hom.app x) ≫
        Sig.map (cl.map ((mixedChartToId a q).app x)) ≫
        eClass.hom :=
  Classical.choose_spec (exists_mixedChartRho_aux a F A t eClass) x

end RhoCore

/-- Canonical natural transformation from the torsor functor `R` of `a.mixed q` to the constant
functor at `⟨a.pair.quotient, a.pair.torsorObject⟩`. -/
def mixedChartRho {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val) :
    let G := GTor(r)
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    R ⟶ (Functor.const ((a.mixed q).X.toSchPseudofunctor.CoGrothendieck)).obj t :=
  mixedChartRho_aux a F A (mixedChartTarget a) (mixedChartEClass a)

section Lift

attribute [local irreducible] quotientSlice

/-- Componentwise formula for `mixedChartRho`. -/
theorem mixedChartRho_app_eq {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (x : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let G := GTor(r)
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let e₁ := Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
    let Sig := sliceExtensionTotalComparison H
    let cl := map a.classifying.left
    let m1 := Sig.map ((mixedChartE₂ a q).hom.app x)
    let m2 := Sig.map (cl.map ((mixedChartToId a q).app x))
    (mixedChartRho a F A).app x =
      e₁.inv.app (cF.obj x) ≫ m1 ≫ m2 ≫ (mixedChartEClass a).hom :=
  mixedChartRho_aux_app a F A (mixedChartTarget a) (mixedChartEClass a) x

private theorem mixedChartRho_h1 {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (x : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let G := GTor(r)
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let e₁ := Classical.choose (stackActionQuotientForgetTorsorMarking G F A)
    (totalProj H).IsHomLift (𝟙 x.base) (e₁.inv.app (cF.obj x)) := by
  intro G H q cF e₁
  let P := stackActionQuotientSlicePresentation G F A
  have he₁ := Classical.choose_spec (stackActionQuotientForgetTorsorMarking G F A)
  let z := cF.obj x
  have hf : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
      (Iso.refl ((sliceExtensionTotalComparison P.1).obj z).base).hom
      (e₁.app z).hom :=
    he₁ z
  have hfInv : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 _) (e₁.inv.app z) :=
    CategoryTheory.IsHomLift.inv_lift_inv (p := Pseudofunctor.CoGrothendieck.forget H)
      (Iso.refl ((sliceExtensionTotalComparison P.1).obj z).base) (e₁.app z)
  exact isHomLift_totalProj_of_forget H (e₁.inv.app z) hfInv
    ((congrArg Over.left (Functor.congr_obj P.2.property
      ((sliceExtensionTotalComparison P.1).obj z))).trans z.fiber.2)

private theorem mixedChartRho_h2 {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (x : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let G := GTor(r)
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    (totalProj H).IsHomLift (𝟙 x.base)
      ((sliceExtensionTotalComparison H).map ((mixedChartE₂ a q).hom.app x)) := by
  intro G H q
  let cF := map (a.toQuotient q).left
  let bZ := StackOver.twoFibreProductSnd q a.classifying
  have hbl := sliceExtensionTotalComparison_map_base_left H ((mixedChartE₂ a q).hom.app x)
  have he₂Base : ((mixedChartE₂ a q).hom.app x).base = 𝟙 x.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base (mixedChartE₂_hom_app a q x)
  apply CategoryTheory.IsHomLift.of_fac (p := totalProj H) (𝟙 x.base)
    ((sliceExtensionTotalComparison H).map ((mixedChartE₂ a q).hom.app x))
    ((map q.left).obj (cF.obj x)).fiber.2
    ((map a.classifying.left).obj ((map bZ.left).obj x)).fiber.2
  exact (hbl.trans he₂Base).symm

private theorem mixedChartRho_h3 {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (x : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let G := GTor(r)
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
      ((sliceExtensionTotalComparison H).map
        ((map a.classifying.left).map ((mixedChartToId a q).app x))) := by
  intro G H q
  let B := a.pair.quotient
  let bZ := StackOver.twoFibreProductSnd q a.classifying
  let idB : (hB B.hom).X.toSchPseudofunctor.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
  have hbl := sliceExtensionTotalComparison_map_base_left H
    ((map a.classifying.left).map ((mixedChartToId a q).app x))
  have htoIdBase : ((map a.classifying.left).map ((mixedChartToId a q).app x)).base =
      (show x.base ⟶ B.left from x.fiber.snd.down.as) :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base (mixedChartToId_app a q x)
  apply CategoryTheory.IsHomLift.of_fac (p := totalProj H)
    (show x.base ⟶ B.left from x.fiber.snd.down.as)
    ((sliceExtensionTotalComparison H).map
      ((map a.classifying.left).map ((mixedChartToId a q).app x)))
    ((map a.classifying.left).obj ((map bZ.left).obj x)).fiber.2
    ((map a.classifying.left).obj idB).fiber.2
  exact (hbl.trans htoIdBase).symm

private theorem mixedChartRho_lift_at {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (x : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let G := GTor(r)
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
      ((mixedChartRho a F A).app x) := by
  intro G H
  exact (congrArg ((totalProj H).IsHomLift
      (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as))
    (mixedChartRho_app_eq a F A x)).mpr
    (isHomLift_comp4 (totalProj H)
      (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
      _ _ _ _ (mixedChartRho_h1 a F A x) (mixedChartRho_h2 a F A x)
      (mixedChartRho_h3 a F A x) (mixedChartEClass_isHomLift a))

private theorem mixedChartRho_base_left_at {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val)
    (x : (a.mixed (stackActionQuotientForget (GTor(r)) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let G := GTor(r)
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let χMixed := Functor.isoWhiskerLeft cF (actionQuotientUnderlyingTestMarking G F A).val
    ((mixedChartRho a F A).app x).base.left = χMixed.hom.app x ≫ x.fiber.snd.down.as := by
  intro G q cF χMixed
  let P := stackActionQuotientSlicePresentation G F A
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let B := a.pair.quotient
  have := mixedChartRho_lift_at a F A x
  have hfac := CategoryTheory.IsHomLift.fac (p := totalProj H)
    (f := (show x.base ⟶ B.left from x.fiber.snd.down.as)) ((mixedChartRho a F A).app x)
  have hχ : χMixed.hom.app x = eqToHom
      ((congrArg Over.left (Functor.congr_obj P.2.property
        ((sliceExtensionTotalComparison P.1).obj (cF.obj x)))).trans (cF.obj x).fiber.2) :=
    (actionQuotientUnderlyingTestMarking G F A).property (cF.obj x)
  have hinv := eq_of_eqToHom_comp_comp_eqToHom _ _ hfac
  have hcomp : (show x.base ⟶ B.left from x.fiber.snd.down.as) ≫ eqToHom (rfl : B.left = B.left) =
      x.fiber.snd.down.as := by
    rw [eqToHom_refl, Category.comp_id]
  rw [hχ]
  exact hinv.trans (congrArg (eqToHom _ ≫ ·) hcomp)

/-- `mixedChartRho` lifts `x.fiber.snd.down.as` through `totalProj H`, and its underlying scheme
morphism equals `χMixed.hom.app x ≫ x.fiber.snd.down.as`. -/
theorem mixedChartRho_isHomLift {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val) :
    let G := GTor(r)
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let χMixed := Functor.isoWhiskerLeft cF (actionQuotientUnderlyingTestMarking G F A).val
    (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
      ((mixedChartRho a F A).app x)) ∧
    (∀ x, ((mixedChartRho a F A).app x).base.left = χMixed.hom.app x ≫ x.fiber.snd.down.as) :=
  ⟨fun x => mixedChartRho_lift_at a F A x, fun x => mixedChartRho_base_left_at a F A x⟩

end Lift

end HodgeAtoms
