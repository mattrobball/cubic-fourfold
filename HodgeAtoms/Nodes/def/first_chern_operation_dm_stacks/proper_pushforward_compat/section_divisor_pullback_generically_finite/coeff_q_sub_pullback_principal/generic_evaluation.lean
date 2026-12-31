module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.generically_finite_principal_divisor_norm_pushforward.field_helpers
import StacksFrontier.AlgebraicGeometry.PullbackSections.Stalk

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open scoped AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory

private theorem ratio_generic_injective {F : Type u} [Field F]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (p : Spec (CommRingCat.of F) ⟶ Spec X.functionField) (x y : X.functionField)
    (h : p.appTop ((Scheme.ΓSpecIso X.functionField).inv x) =
      p.appTop ((Scheme.ΓSpecIso X.functionField).inv y)) : x = y := by
  let ρ : X.functionField →+* F := (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom.comp
    (p.appTop.hom.comp (Scheme.ΓSpecIso X.functionField).inv.hom)
  exact ρ.injective (congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom h)

private theorem ratio_paste_points {C : Type*} [Category C] {S A B D E F G : C}
    {i : S ⟶ A} {j : A ⟶ B} {k : B ⟶ D} {l : D ⟶ E}
    {p : S ⟶ F} {q : F ⟶ D} {r : S ⟶ G} {s : G ⟶ E}
    (h : i ≫ j ≫ k = p ≫ q) (he : i ≫ j ≫ k ≫ l = r ≫ s) :
    p ≫ q ≫ l = r ≫ s := by
  rw [← Category.assoc, ← h, Category.assoc, Category.assoc, he]

/-- Detect the equality of the two original field elements at a common field
point of the normalizations. The three coarse squares are kept separate. -/
theorem ratio_field_of_generic_eval {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} {V : IntegralClosedSubstack Y}
    {factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y)}
    (aW : normalizationDatum X W) (aV : normalizationDatum Y V)
    {ψ : substackFunctionField Y V →+* substackFunctionField X W}
    (hψ : SubstackFunctionFieldPullback Y X V W factor ψ) :
    let AW := selectedCoarseDenseAffineOpen X W
    let AV := selectedCoarseDenseAffineOpen Y V
    let BW := selectedCoarseDenseAffineOpen aW.source aW.sourceWhole
    let BV := selectedCoarseDenseAffineOpen aV.source aV.sourceWhole
    letI : AlgebraicGeometry.IsIntegral BW.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
    letI : AlgebraicGeometry.IsIntegral BV.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
    ∀ {F : Type u} [Field F] (pW : Spec (CommRingCat.of F) ⟶ Spec BW.2.2.1.functionField)
      (pV : Spec (CommRingCat.of F) ⟶ Spec BV.2.2.1.functionField)
      {c : AW.1 ⟶ AV.1} {cW : BW.1.left ⟶ AW.1.left} {cV : BV.1.left ⟶ AV.1.left},
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (AW.2.1.left.vcomp (ofPresheafHom c.left.hom)) (factor.left.vcomp AV.2.1.left)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (BW.2.1.left.vcomp (ofPresheafHom cW.hom))
        (((ClosedSubstack.inclusionOver aW.source aW.sourceWhole.W).left.vcomp aW.nu.left).vcomp
          AW.2.1.left)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (BV.2.1.left.vcomp (ofPresheafHom cV.hom))
        (((ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left.vcomp aV.nu.left).vcomp
          AV.2.1.left)) →
      yoneda.map (pW ≫ BW.2.2.1.fromSpecStalk (genericPoint BW.2.2.1)) ≫
          BW.2.2.2.1 ≫ cW.hom ≫ c.left.hom =
        yoneda.map (pV ≫ BV.2.2.1.fromSpecStalk (genericPoint BV.2.2.1)) ≫
          BV.2.2.2.1 ≫ cV.hom →
      ∀ (x : substackFunctionField X W) (y : substackFunctionField Y V),
        pW.appTop ((Scheme.ΓSpecIso BW.2.2.1.functionField).inv (aW.fieldIso x)) =
          pV.appTop ((Scheme.ΓSpecIso BV.2.2.1.functionField).inv (aV.fieldIso y)) →
        x = ψ y := by
  intro AW AV BW BV F _ pW pV c cW cV hc hcW hcV hpt x y heval
  have : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
  have : AlgebraicGeometry.IsIntegral AV.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y V).2.2
  obtain ⟨fW, hw, hw'⟩ := lift_of_normalizationPullback aW.fieldIso_pullback pW hcW
  obtain ⟨fV, hv, hv'⟩ := lift_of_normalizationPullback aV.fieldIso_pullback pV hcV
  have hx := hw' x
  have hy := hv' y
  have he := eval_of_substackPullback hψ (fZ := fW) (fW := fV) (c := c) hc
    (ratio_paste_points (l := c.left.hom) hw (hpt.trans hv)) y
  exact ratio_generic_injective (X := AW.2.2.1) (F := F) fW x (ψ y)
    (hx.symm.trans (heval.trans (hy.trans he.symm)))

end HodgeAtoms.Stack
