module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.three_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.kappa

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Stability of a marked algebraic-space family is preserved by pullback: a model of a
geometric fiber of the pullback along `h` is a model of the corresponding geometric fiber
of the original family along the composite, via the pullback-composition comparison. -/
private theorem MarkedCurveFamily.isStable_pullback {T T' : Scheme.{u}} {r : ℕ} (h : T' ⟶ T)
    (X : MarkedCurveFamily T r) (hX : X.IsStable) : (X.pullback h).IsStable := by
  have hw : ∀ {U : Scheme.{u}} {F G : MarkedCurveFamily U r} (φ : F ⟶ G),
      φ.1.left.hom ≫ G.space.hom.hom = F.space.hom.hom := by
    intro U F G φ
    exact congrArg InducedCategory.Hom.hom φ.1.w
  have hmark : ∀ {U : Scheme.{u}} {F G : MarkedCurveFamily U r} (φ : F ⟶ G) (i : Fin r),
      (F.marking i).hom ≫ φ.1.left.hom = (G.marking i).hom := by
    intro U F G φ i
    exact congrArg InducedCategory.Hom.hom (φ.2 i)
  rw [MarkedCurveFamily.isStable_def] at hX ⊢
  intro K _ _ s F P e he
  obtain ⟨he_base, he_mark⟩ := he
  let c := (MarkedCurveFamily.pullbackCompIso h s r).app X
  let ψ : ((X.pullback h).pullback s).space.left.obj ≅
      (X.pullback (s ≫ h)).space.left.obj :=
    { hom := c.inv.1.left.hom
      inv := c.hom.1.left.hom
      hom_inv_id := by
        have h1 := congrArg (fun φ : ((X.pullback h).pullback s) ⟶ ((X.pullback h).pullback s) =>
          φ.1.left.hom) c.inv_hom_id
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h1
        exact h1
      inv_hom_id := by
        have h1 := congrArg (fun φ : (X.pullback (s ≫ h)) ⟶ (X.pullback (s ≫ h)) =>
          φ.1.left.hom) c.hom_inv_id
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h1
        exact h1 }
  refine hX K (s ≫ h) P (e ≪≫ ψ) ⟨?_, ?_⟩
  · show (e ≪≫ ψ).hom ≫ (X.pullback (s ≫ h)).space.hom.hom = yoneda.map P.toBase
    rw [Iso.trans_hom, Category.assoc]
    have hψ : ψ.hom ≫ (X.pullback (s ≫ h)).space.hom.hom =
        ((X.pullback h).pullback s).space.hom.hom := hw c.inv
    rw [hψ]
    exact he_base
  · intro i
    show yoneda.map (P.marking i) ≫ (e ≪≫ ψ).hom = ((X.pullback (s ≫ h)).marking i).hom
    rw [Iso.trans_hom, ← Category.assoc, he_mark i]
    exact hmark c.inv i

/-- The stability object property on the prestable curve stack over any base `B` is closed
under restriction: restriction along a morphism of `B`-schemes is, after the `ShrinkHoms`
identification, pullback of marked curve families, and stability is preserved by pullback. -/
private theorem prestableCurveStack_stability_isClosedUnderMapObj (r : ℕ) (B : Scheme.{u}) :
    let A := prestableCurveStack.{u} r B
    let P : A.ObjectProperty := ⟨fun T x =>
      let D := (markedCurveFamilies.{u} r).obj ⟨op T.as.unop.left⟩
      ((ShrinkHoms.inverse D).obj x).obj.of.IsStable⟩
    P.IsClosedUnderMapObj := by
  refine ⟨fun {X Y} {M} hM f => ?_⟩
  exact MarkedCurveFamily.isStable_pullback f.as.unop.left _ hM

/-- The classifying strong transformation of a universal stable marked curve, obtained from
the 2-Yoneda equivalence, is an equivalence on every fibre, and its component at a morphism
`f : T ⟶ M` sends the corresponding object of the represented pseudofunctor to the pullback
of the universal family along `f`, read in the marked-map slice pseudofunctor. -/
private theorem universalFamily_eta_equivalence {B : Scheme.{u}} {M : Over B} {r : ℕ}
    (U : universalStableMarkedCurve M r) :
    ∃ η : Pseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj M))
        (stableMapSlicePseudofunctor (𝟙 B) r),
      (∀ T, (η.app T).toFunctor.IsEquivalence) ∧
      (∀ (T : Over B)
        (a : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj M)).obj (.mk (op T))),
        let f : T ⟶ M := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) (op T) a
        Nonempty (((η.app (.mk (op T))).toFunctor.obj a).obj ≅
          ((markedMapSlicePseudofunctor (𝟙 B) r).map f.op.toLoc).toFunctor.obj
            U.family.obj)) := by
  refine ⟨Pseudofunctor.yonedaPullbackObj.{u + 1} (stableMapSlicePseudofunctor (𝟙 B) r) M
    U.family, ?_, ?_⟩
  · intro T
    have hF : ∀ a : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj M)).obj T,
        ((Pseudofunctor.yonedaPullbackObj.{u + 1} (stableMapSlicePseudofunctor (𝟙 B) r) M
          U.family).app T).toFunctor.obj a =
          ((stableMapSlicePseudofunctor (𝟙 B) r).map
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) T.as a).op.toLoc).toFunctor.obj
            U.family := by
      intro a
      rw [Pseudofunctor.yonedaPullbackObj_app]
      exact Pseudofunctor.yonedaPullbackApp_toFunctor_obj _ _ _ _ _
    haveI : ((Pseudofunctor.yonedaPullbackObj.{u + 1} (stableMapSlicePseudofunctor (𝟙 B) r) M
        U.family).app T).toFunctor.Faithful :=
      ⟨fun {X Y f g} _ => Subsingleton.elim f g⟩
    haveI : ((Pseudofunctor.yonedaPullbackObj.{u + 1} (stableMapSlicePseudofunctor (𝟙 B) r) M
        U.family).app T).toFunctor.EssSurj := by
      refine ⟨fun v => ?_⟩
      obtain ⟨a, ha, -⟩ := U.existsUnique_classifyingMap T.as.unop v
      refine ⟨⟨⟨a⟩⟩, ⟨?_⟩⟩
      exact eqToIso (hF ⟨⟨a⟩⟩) ≪≫ ha.some.symm
    haveI : ((Pseudofunctor.yonedaPullbackObj.{u + 1} (stableMapSlicePseudofunctor (𝟙 B) r) M
        U.family).app T).toFunctor.Full := by
      refine ⟨fun {X Y} φ => ?_⟩
      let φiso : ((Pseudofunctor.yonedaPullbackObj.{u + 1}
            (stableMapSlicePseudofunctor (𝟙 B) r) M U.family).app T).toFunctor.obj X ≅
          ((Pseudofunctor.yonedaPullbackObj.{u + 1}
            (stableMapSlicePseudofunctor (𝟙 B) r) M U.family).app T).toFunctor.obj Y :=
        ObjectProperty.isoMk _ (Core.isoMk φ.hom.iso)
      have heq : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) T.as X =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) T.as Y := by
        apply (U.existsUnique_classifyingMap T.as.unop _).unique
        · exact ⟨eqToIso (hF X)⟩
        · exact ⟨eqToIso (hF X) ≪≫ φiso ≪≫ (eqToIso (hF Y)).symm⟩
      refine ⟨Pseudofunctor.ofPresheaf.homMk heq, ?_⟩
      have hobj : ((Pseudofunctor.yonedaPullbackObj.{u + 1}
            (stableMapSlicePseudofunctor (𝟙 B) r) M U.family).app T).toFunctor.obj X =
          ((Pseudofunctor.yonedaPullbackObj.{u + 1}
            (stableMapSlicePseudofunctor (𝟙 B) r) M U.family).app T).toFunctor.obj Y := by
        rw [hF X, hF Y, heq]
      have hsub := U.subsingleton_pullbackIso T.as.unop
        (((Pseudofunctor.yonedaPullbackObj.{u + 1}
          (stableMapSlicePseudofunctor (𝟙 B) r) M U.family).app T).toFunctor.obj X)
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) T.as Y)
      have h1 : φiso ≪≫ eqToIso (hF Y) =
          eqToIso hobj ≪≫ eqToIso (hF Y) := hsub.elim _ _
      have hφ : φ = eqToHom hobj := by
        have hh := congrArg Iso.hom h1
        rw [Iso.trans_hom, Iso.trans_hom] at hh
        have hh2 := congrArg (· ≫ (eqToIso (hF Y)).inv) hh
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh2
        exact hh2
      have hmap := Pseudofunctor.yonedaPullbackApp_toFunctor_map
        (stableMapSlicePseudofunctor (𝟙 B) r) M U.family T
        (Pseudofunctor.ofPresheaf.homMk heq)
      exact hmap.trans hφ.symm
    exact {}
  · intro T a
    rw [Pseudofunctor.yonedaPullbackObj_app,
      Pseudofunctor.yonedaPullbackApp_toFunctor_obj]
    exact ⟨Iso.refl _⟩

/-- Fine moduli of stable genus-zero marked curves over arbitrary base schemes.
The representing scheme and universal marked curve are obtained by base change
from one model over `Spec ℤ`. The
representable pseudofunctor classifies the scheme families by pullback of the universal
family. The comparison with stable algebraic-space families is the scheme-to-space
comparison: its components preserve the curve, its structure map and markings, and it
is compatible with isomorphisms and pullback. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes"]
theorem stableMarkedCurveSchemes (r : ℕ) (hr : 3 ≤ r) :
    let Z := Spec (CommRingCat.of (ULift.{u} ℤ))
    ∃ (MZ : Over Z) (_ : LocallyOfFinitePresentation MZ.hom)
      (UZ : universalStableMarkedCurve MZ r),
      ∀ B : Scheme.{u},
        let Q := stableMapObjectProperty (𝟙 B) r
        letI := stableMapObjectProperty_isClosed (𝟙 B) r
        let A := prestableCurveStack r B
        let P : A.ObjectProperty := ⟨fun T x =>
          let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
          ((ShrinkHoms.inverse D).obj x).obj.of.IsStable⟩
        ∃ (M : Over B) (_ : LocallyOfFinitePresentation M.hom)
          (U : universalStableMarkedCurve M r)
          (p : M.left ⟶ MZ.left)
          (q : U.family.obj.of.obj.curve.total ⟶ UZ.family.obj.of.obj.curve.total)
          (η : Pseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj M))
            (stableMapSlicePseudofunctor (𝟙 B) r)),
          IsPullback p M.hom MZ.hom (specULiftZIsTerminal.from B) ∧
          IsPullback q U.family.obj.of.obj.curve.toBase UZ.family.obj.of.obj.curve.toBase p ∧
          (∀ i, U.family.obj.of.obj.curve.marking i ≫ q = p ≫ UZ.family.obj.of.obj.curve.marking i) ∧
          (∀ T, (η.app T).toFunctor.IsEquivalence) ∧
          (∀ (T : Over B) (a : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj M)).obj (.mk (op T))),
            let f : T ⟶ M := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) (op T) a
            Nonempty (((η.app (.mk (op T))).toFunctor.obj a).obj ≅
              ((markedMapSlicePseudofunctor (𝟙 B) r).map f.op.toLoc).toFunctor.obj U.family.obj)) ∧
          ∃ hP : P.IsClosedUnderMapObj,
            letI := hP
            ∃ κ : Pseudofunctor.StrongTrans (stableMapSlicePseudofunctor (𝟙 B) r) P.fullsubcategory,
              (∀ T, (κ.app T).toFunctor.IsEquivalence) ∧
              let image := fun (T : LocallyDiscrete (Over B)ᵒᵖ) (x : Q.Obj T) =>
                let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
                ((ShrinkHoms.inverse D).obj ((κ.app T).toFunctor.obj x).obj).obj.of
              ∃ e : ∀ T (x : Q.Obj T),
                  yoneda.obj x.obj.of.obj.curve.total ≅ (image T x).space.left.obj,
                (∀ T (x : Q.Obj T),
                  (e T x).hom ≫ (image T x).space.hom.hom =
                      yoneda.map x.obj.of.obj.curve.toBase ∧
                    ∀ i, yoneda.map (x.obj.of.obj.curve.marking i) ≫ (e T x).hom =
                      ((image T x).marking i).hom ∧
                    ∀ (e' : yoneda.obj x.obj.of.obj.curve.total ≅ (image T x).space.left.obj),
                      e'.hom ≫ (image T x).space.hom.hom =
                          yoneda.map x.obj.of.obj.curve.toBase →
                        (∀ i, yoneda.map (x.obj.of.obj.curve.marking i) ≫ e'.hom =
                          ((image T x).marking i).hom) →
                        e' = e T x) ∧
                (∀ T (x y : Q.Obj T) (f : x ⟶ y),
                  let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
                  let g := (ShrinkHoms.inverse D).map ((κ.app T).toFunctor.map f).hom
                  yoneda.map f.hom.iso.hom.hom.curve.hom ≫ (e T y).hom =
                    (e T x).hom ≫ g.hom.iso.hom.1.left.hom) ∧
                ∀ (T U : LocallyDiscrete (Over B)ᵒᵖ) (a : T ⟶ U) (x : Q.Obj T),
                  let D := (markedCurveFamilies r).obj ⟨op U.as.unop.left⟩
                  let g := (ShrinkHoms.inverse D).map
                    ((κ.naturality a).hom.toNatTrans.app x).hom
                  yoneda.map (pullback.fst x.obj.of.obj.curve.toBase a.as.unop.left) ≫
                      (e T x).hom =
                    (e U ((Q.map a).obj x)).hom ≫ g.hom.iso.hom.1.left.hom ≫
                      pullback.fst (image T x).space.hom.hom
                        (yoneda.map a.as.unop.left) := by
  dsimp only
  obtain ⟨MZ, hMZ, ⟨UZ⟩⟩ := exists_universalStableMarkedCurve_specZ r hr
  refine ⟨MZ, hMZ, UZ, fun B => ?_⟩
  haveI : LocallyOfFinitePresentation MZ.hom := hMZ
  obtain ⟨M, hM, U, p, q, hsq1, hsq2, hmark⟩ :=
    universalStableMarkedCurve_baseChange (specULiftZIsTerminal.from B) MZ UZ
  obtain ⟨η, hηeq, hηnat⟩ := universalFamily_eta_equivalence U
  refine ⟨M, hM, U, p, q, η, hsq1, hsq2, hmark, hηeq, hηnat, ?_⟩
  refine ⟨prestableCurveStack_stability_isClosedUnderMapObj r B, ?_⟩
  exact exists_kappa M U (prestableCurveStack_stability_isClosedUnderMapObj r B)

end HodgeAtoms.Stack
