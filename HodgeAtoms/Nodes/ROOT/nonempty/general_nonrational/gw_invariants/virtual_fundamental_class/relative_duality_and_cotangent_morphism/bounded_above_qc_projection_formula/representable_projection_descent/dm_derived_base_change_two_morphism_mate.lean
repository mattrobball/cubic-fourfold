module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_two_morphism_unit_pasting
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting_mate_pasting
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The equality proposition for the two derived base-change comparisons, transported
along `e` and its projection comparisons. A named proposition, not an asserted lemma:
`dmDerivedBaseChangeTwoMorphismMate` asserts it under the coherence hypothesis on the
2-cells to `S`, and `dmDerivedBaseChange_twoMorphism` concludes it after choosing
`e`, `v`, and `w`. -/
abbrev dmDerivedBaseChangeTwoMorphismTail
    {X S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g k : StackInGroupoids.Hom T S)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := T.toSchPseudofunctor) (G := S.toSchPseudofunctor)) g k)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    let P := twoFibreProductStack f g
    let V := twoFibreProductStack f k
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let pV : StackInGroupoids.Hom V X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k
    let qV : StackInGroupoids.Hom V T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
    (hP : IsDeligneMumford P) → (hV : IsDeligneMumford V) →
    (e : Bicategory.Equivalence P.toSchPseudofunctor V.toSchPseudofunctor) →
    (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := T.toSchPseudofunctor)) (e.hom.vcomp qV) q) →
    (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (e.hom.vcomp pV) p) → Prop :=
  fun hP hV e v w =>
    let P := twoFibreProductStack f g
    let V := twoFibreProductStack f k
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let pV : StackInGroupoids.Hom V X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k
    let qV : StackInGroupoids.Hom V T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let pVE := inducedEtaleRingedToposMorphism pV hX hV
    let qVE := inducedEtaleRingedToposMorphism qV hT hV
    let qE := inducedEtaleRingedToposMorphism q hT hP
    let cg := dmEtaleDerivedTwoMorphism hS hT a
    let cp := dmEtaleDerivedTriangleComparison pV e.hom p w hV hX hP
    let cq := dmEtaleDerivedTriangleComparison qV e.hom q v hV hT hP
    let d := mateEquiv (derivedPullbackDirectImageAdjunction _ _ qVE).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ qE).derivedAdj
      ((Functor.leftUnitor ((ringedToposTotalLeftPullback.{u + 1} _ _ qE))).hom ≫ cq.inv)
    ∀ A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet X)),
      cg.hom.app ((unboundedTotalDirectImage φ).obj A) ≫
        (dmDerivedBaseChangeComparison f k hX hS hT hV).app A ≫
        d.app ((ringedToposTotalLeftPullback.{u + 1} _ _ pVE).obj A) ≫
        (unboundedTotalDirectImage qE).map (cp.hom.app A) =
      (dmDerivedBaseChangeComparison f g hX hS hT hP).app A

/-- The derived base-change comparison is the mate of its pullback square. -/
private theorem dmBaseChangeSquareAsMate : ∀ {X S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g)),
    let p : StackInGroupoids.Hom (twoFibreProductStack f g) X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom (twoFibreProductStack f g) T :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    dmDerivedBaseChangeComparison f g hX hS hT hP =
      mateEquiv
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism q hT hP)).derivedAdj
        ((dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hP) ≪≫
          (dmEtaleDerivedTriangleComparison f p (q.vcomp g)
            (twoFibreProductComm.{u, u + 1} f g) hX hS hP).symm).hom := by
  intro X S T f g hX hS hT hP p q
  -- The two-morphism comparison of an identity cell is the identity.
  have hTRefl : dmEtaleDerivedTwoMorphism hS hP
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f g).toSchPseudofunctor)
        (G := S.toSchPseudofunctor)) (q.vcomp g)) = Iso.refl _ := by
    obtain ⟨-, -, hVert, -, -, -, -⟩ :=
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
    let e := dmEtaleDerivedTwoMorphism hS hP
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f g).toSchPseudofunctor)
        (G := S.toSchPseudofunctor)) (q.vcomp g))
    have hh := hVert hS hP
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f g).toSchPseudofunctor)
        (G := S.toSchPseudofunctor)) (q.vcomp g))
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f g).toSchPseudofunctor)
        (G := S.toSchPseudofunctor)) (q.vcomp g))
    simp only [Iso.trans_refl] at hh
    have h : e = e ≪≫ e := hh
    calc e = Iso.refl _ ≪≫ e := (Iso.refl_trans e).symm
      _ = (e.symm ≪≫ e) ≪≫ e := by rw [e.symm_self_id]
      _ = e.symm ≪≫ (e ≪≫ e) := by rw [Iso.trans_assoc]
      _ = e.symm ≪≫ e := (congrArg (fun x => e.symm ≪≫ x) h).symm
      _ = Iso.refl _ := e.symm_self_id
  have hIso : (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _)
        hT hS hP) ≪≫
      (dmEtaleDerivedTriangleComparison f p (q.vcomp g)
        (twoFibreProductComm.{u, u + 1} f g) hX hS hP).symm =
    (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP g q).symm ≪≫
      (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} f g)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p := by
    rw [dmEtaleDerivedTriangleComparison_eq g q (q.vcomp g) (Iso.refl _) hT hS hP,
      dmEtaleDerivedTriangleComparison_eq f p (q.vcomp g)
        (twoFibreProductComm.{u, u + 1} f g) hX hS hP,
      hTRefl]
    simp only [Iso.trans_symm, Iso.trans_refl]
    rfl
  exact (dmDerivedBaseChangeComparisonOfCell_eq f g p q
    (twoFibreProductComm.{u, u + 1} f g) hX hS hP hT
    (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP g q)
    (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p)).trans
    (congrArg (mateEquiv
      (derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism q hT hP)).derivedAdj)
      (congrArg Iso.hom hIso.symm))

/-- Derived pullback carries identity and inverse cells to identity and inverse comparisons. -/
private theorem dmDerivedTwoMorphismRefl : ∀ {Y Z : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (t : StackInGroupoids.Hom Z Y),
    dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
      (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t) = Iso.refl _ := by
  obtain ⟨-, -, hVert, -, -, -, -⟩ := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  intro Y Z hY hZ t
  let r := @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
    (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t
  let E := dmEtaleDerivedTwoMorphism hY hZ r
  have hh : E = E ≪≫ E := by
    simpa only [r, Iso.trans_refl] using hVert hY hZ r r
  calc E = Iso.refl _ ≪≫ E := (Iso.refl_trans E).symm
    _ = (E.symm ≪≫ E) ≪≫ E := by rw [E.symm_self_id]
    _ = E.symm ≪≫ (E ≪≫ E) := by rw [Iso.trans_assoc]
    _ = E.symm ≪≫ E := (congrArg (fun x => E.symm ≪≫ x) hh).symm
    _ = Iso.refl _ := E.symm_self_id
private theorem dmDerivedTwoMorphismSymm : ∀ {Y Z : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) {t t' : StackInGroupoids.Hom Z Y}
    (b : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t t'),
    dmEtaleDerivedTwoMorphism hY hZ b.symm = (dmEtaleDerivedTwoMorphism hY hZ b).symm := by
  obtain ⟨-, -, hVert, -, -, -, -⟩ := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  intro Y Z hY hZ t t' b
  have hh := hVert hY hZ b b.symm
  rw [Iso.self_symm_id, dmDerivedTwoMorphismRefl] at hh
  calc dmEtaleDerivedTwoMorphism hY hZ b.symm =
      Iso.refl _ ≪≫ dmEtaleDerivedTwoMorphism hY hZ b.symm := (Iso.refl_trans _).symm
    _ = ((dmEtaleDerivedTwoMorphism hY hZ b).symm ≪≫
      dmEtaleDerivedTwoMorphism hY hZ b) ≪≫ dmEtaleDerivedTwoMorphism hY hZ b.symm := by
        rw [Iso.symm_self_id]
    _ = (dmEtaleDerivedTwoMorphism hY hZ b).symm ≪≫
      (dmEtaleDerivedTwoMorphism hY hZ b ≪≫ dmEtaleDerivedTwoMorphism hY hZ b.symm) := by
        rw [Iso.trans_assoc]
    _ = (dmEtaleDerivedTwoMorphism hY hZ b).symm := by rw [← hh, Iso.trans_refl]

/-- The formal derived mate comparison under coherent equivalence of two fibre-product
presentations. -/
@[blueprint "dm_derived_base_change_two_morphism_mate"]
theorem dmDerivedBaseChangeTwoMorphismMate
    {X S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g k : StackInGroupoids.Hom T S)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := T.toSchPseudofunctor) (G := S.toSchPseudofunctor)) g k)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    let P := twoFibreProductStack f g
    let V := twoFibreProductStack f k
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let pV : StackInGroupoids.Hom V X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k
    let qV : StackInGroupoids.Hom V T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
    ∀ (hP : IsDeligneMumford P) (hV : IsDeligneMumford V)
      (e : Bicategory.Equivalence P.toSchPseudofunctor V.toSchPseudofunctor)
      (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := T.toSchPseudofunctor))
        (e.hom.vcomp qV) q)
      (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (e.hom.vcomp pV) p),
      (Bicategory.associator e.hom pV f ≪≫
        Bicategory.whiskerLeftIso e.hom (twoFibreProductComm.{u,u + 1} f k) ≪≫
        (Bicategory.associator e.hom qV k).symm ≪≫
        @Bicategory.whiskerRightIso (SchPseudofunctor.{u}) _
          P.toSchPseudofunctor T.toSchPseudofunctor S.toSchPseudofunctor
          (e.hom.vcomp qV) q v k ≪≫
        (@Bicategory.whiskerLeftIso (SchPseudofunctor.{u}) _
          P.toSchPseudofunctor T.toSchPseudofunctor S.toSchPseudofunctor q k g a.symm)).hom =
      ((@Bicategory.whiskerRightIso (SchPseudofunctor.{u}) _
          P.toSchPseudofunctor X.toSchPseudofunctor S.toSchPseudofunctor
          (e.hom.vcomp pV) p w f) ≪≫ twoFibreProductComm.{u,u + 1} f g).hom →
      dmDerivedBaseChangeTwoMorphismTail f g k a hX hS hT hP hV e v w := by
  classical
  intro P V p q pV qV hP hV e v w hcoh
  let Lg := dmStackDerivedPullback g hS hT
  let Lk := dmStackDerivedPullback k hS hT
  let Lf := dmStackDerivedPullback f hS hX
  let Lq := dmStackDerivedPullback q hT hP
  let LqV := dmStackDerivedPullback qV hT hV
  let Lp := dmStackDerivedPullback p hX hP
  let LpV := dmStackDerivedPullback pV hX hV
  let Le := dmStackDerivedPullback e.hom hV hP
  let adjF := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
  let adjQ := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism q hT hP)).derivedAdj
  let adjQV := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism qV hT hV)).derivedAdj
  let cg := dmEtaleDerivedTwoMorphism hS hT a
  let cp := dmEtaleDerivedTriangleComparison pV e.hom p w hV hX hP
  let cq := dmEtaleDerivedTriangleComparison qV e.hom q v hV hT hP
  let α := ((dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hP) ≪≫
    (dmEtaleDerivedTriangleComparison f p (q.vcomp g)
      (twoFibreProductComm.{u, u + 1} f g) hX hS hP).symm).hom
  let γ := ((dmEtaleDerivedTriangleComparison k qV (qV.vcomp k) (Iso.refl _) hT hS hV) ≪≫
    (dmEtaleDerivedTriangleComparison f pV (qV.vcomp k)
      (twoFibreProductComm.{u, u + 1} f k) hX hS hV).symm).hom
  let ρ := (Functor.leftUnitor Lq).hom ≫ cq.inv
  have hPull : (Functor.whiskerRight cg.hom Lq ≫
      ((Functor.whiskerLeft Lk ρ ≫ Functor.whiskerRight γ Le) ≫
        Functor.whiskerLeft Lf cp.hom) : Lg ⋙ Lq ⟶ Lf ⋙ Lp) = α := by
    let f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor := f
    let g : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor := g
    let k : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor := k
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor := p
    let q : P.toSchPseudofunctor ⟶ T.toSchPseudofunctor := q
    let pV : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor := pV
    let qV : V.toSchPseudofunctor ⟶ T.toSchPseudofunctor := qV
    let iT : T.toSchPseudofunctor ⟶ T.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.id T.toSchPseudofunctor
    let iP : P.toSchPseudofunctor ⟶ P.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.id P.toSchPseudofunctor
    let agh := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g ≪≫ a
    let cqh := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q).symm
    let fp := w ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) p).symm
    have hDirect :
        Pseudofunctor.StrongTrans.associator e.hom pV f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e.hom
            (twoFibreProductComm.{u, u + 1} f k) ≪≫
          ((Pseudofunctor.StrongTrans.associator e.hom qV k).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) v k ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q agh.symm) =
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) fp f ≪≫
          (Pseudofunctor.StrongTrans.associator iP p f ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) iP
              (twoFibreProductComm.{u, u + 1} f g) ≪≫
            (Pseudofunctor.StrongTrans.associator iP q g).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g ≪≫
            Pseudofunctor.StrongTrans.associator q iT g) := by
      let H := Bicategory.associator e.hom pV f ≪≫
        Bicategory.whiskerLeftIso e.hom (twoFibreProductComm.{u, u + 1} f k) ≪≫
        (Bicategory.associator e.hom qV k).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) v k ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q a.symm
      let K := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) w f ≪≫
        twoFibreProductComm.{u, u + 1} f g
      have hHK : H = K := Iso.ext hcoh
      calc
        _ = H ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm := by
          apply Iso.ext
          simp only [H, agh, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
            Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
            Bicategory.whiskerLeft_comp]
          simp only [Category.assoc]
          rfl
        _ = K ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm := by rw [hHK]
        _ = _ := by
          apply Iso.ext
          simp only [K, fp, cqh, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
            Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
            Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
          dsimp only [iP, iT]
          simp only [Category.assoc]
          change _ = _ ≫ (Bicategory.leftUnitor p).inv ▷ f ≫
            (Bicategory.associator (𝟙 P.toSchPseudofunctor) p f).hom ≫
            (𝟙 P.toSchPseudofunctor) ◁ (twoFibreProductComm f g).hom ≫
            (Bicategory.associator (𝟙 P.toSchPseudofunctor) q g).inv ≫
            (Bicategory.leftUnitor q).hom ▷ g ≫ (Bicategory.rightUnitor q).inv ▷ g ≫
            (Bicategory.associator q (𝟙 T.toSchPseudofunctor) g).hom
          simp only [Bicategory.leftUnitor_inv_whiskerRight, Category.assoc,
            Iso.inv_hom_id_assoc, Category.id_comp]
          rw [← Bicategory.leftUnitor_inv_naturality_assoc]
          simp only [Bicategory.leftUnitor_whiskerRight, Iso.inv_hom_id_assoc,
            Category.id_comp, Bicategory.triangle_assoc_comp_right_inv, Category.assoc,
            Iso.inv_hom_id_assoc]
          change (Bicategory.whiskerRight w.hom f ≫ (twoFibreProductComm f g).hom ≫
              Bicategory.whiskerLeft q (Bicategory.leftUnitor g).inv) =
            (Bicategory.whiskerRight w.hom f ≫ (twoFibreProductComm f g).hom ≫
              (Bicategory.leftUnitor (q ≫ g)).inv ≫ (Bicategory.leftUnitor (q ≫ g)).hom ≫
              Bicategory.whiskerLeft q (Bicategory.leftUnitor g).inv)
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hGen := dmPastingPullbackCells f g iT k p q iP q pV qV e.hom
      hX hS hT hT hP hP hV (twoFibreProductComm.{u, u + 1} f g) cqh
      (twoFibreProductComm.{u, u + 1} f k) fp v agh hDirect
    let unitT := dmEtaleDerivedPullbackCoherence.{u}.choose T hT
    let unitP := dmEtaleDerivedPullbackCoherence.{u}.choose P hP
    obtain ⟨-, -, hVert, -, -, hLeft, hRight, -⟩ :=
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
    have hA : dmEtaleDerivedTriangleComparison g iT k agh hT hS hT =
        Functor.isoWhiskerLeft Lg unitT ≪≫ Functor.rightUnitor Lg ≪≫ cg := by
      rw [dmEtaleDerivedTriangleComparison_eq]
      dsimp only [agh]
      rw [hVert hS hT]
      have hLeftG := hLeft hS hT g
      change dmEtaleDerivedTwoMorphism hS hT
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g) = _ at hLeftG
      rw [hLeftG]
      dsimp only [iT]
      simp only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      rfl

    have hB : (dmEtaleDerivedTriangleComparison iT q (q.vcomp iT) (Iso.refl _) hT hT hP) ≪≫
        (dmEtaleDerivedTriangleComparison q iP (q.vcomp iT) cqh hP hT hP).symm =
      Functor.isoWhiskerRight unitT Lq ≪≫ Functor.leftUnitor Lq ≪≫
        (Functor.rightUnitor Lq).symm ≪≫ (Functor.isoWhiskerLeft Lq unitP).symm := by
      rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq, dmDerivedTwoMorphismRefl]
      dsimp only [cqh]
      have hLQ := hLeft hT hP q
      have hRQ := hRight hT hP q
      change dmEtaleDerivedTwoMorphism hT hP
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q) = _ at hLQ
      change dmEtaleDerivedTwoMorphism hT hP
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q) = _ at hRQ
      rw [hVert hT hP, dmDerivedTwoMorphismSymm, hLQ, hRQ]
      dsimp only [iT, iP]
      simp only [Iso.trans_refl, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
        Iso.symm_self_id_assoc, Iso.self_symm_id_assoc]
      rfl
    have hC : (dmEtaleDerivedTriangleComparison pV e.hom (iP.vcomp p) fp hV hX hP) ≪≫
        (dmEtaleDerivedTriangleComparison p iP (iP.vcomp p) (Iso.refl _) hP hX hP).symm =
      cp ≪≫ (Functor.rightUnitor Lp).symm ≪≫ (Functor.isoWhiskerLeft Lp unitP).symm := by
      rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq,
        dmDerivedTwoMorphismRefl]
      dsimp only [fp, cp]
      have hLP := hLeft hX hP p
      change dmEtaleDerivedTwoMorphism hX hP
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) p) = _ at hLP
      rw [dmEtaleDerivedTriangleComparison_eq, hVert hX hP, dmDerivedTwoMorphismSymm, hLP]
      dsimp only [iP]
      simp only [Iso.trans_refl, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
        Iso.symm_self_id_assoc, Iso.self_symm_id_assoc]
      simp only [← Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
      rfl

    have hReduce : (Functor.whiskerRight cg.hom Lq ≫
        ((Functor.whiskerLeft Lk ρ ≫ Functor.whiskerRight γ Le) ≫
          Functor.whiskerLeft Lf cp.hom) : Lg ⋙ Lq ⟶ Lf ⋙ Lp) = α := by
      rw [hA, hB, hC] at hGen
      exact dmUnitPastingCancel Lg Lk Lq LqV Lf Lp LpV Le
        (dmStackDerivedPullback iT hT hT) (dmStackDerivedPullback iP hP hP)
        unitT unitP cg cp α γ ρ hGen
    exact hReduce
  have hMate : ∀ A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet X)),
      cg.hom.app ((unboundedTotalDirectImage
          (inducedEtaleRingedToposMorphism f hS hX)).obj A) ≫
        (mateEquiv adjF adjQV γ).app A ≫
        (mateEquiv adjQV adjQ ρ).app (LpV.obj A) ≫
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hT hP)).map
          (cp.hom.app A) = (mateEquiv adjF adjQ α).app A := by
    intro A
    have hm := Stacks.AlgebraicGeometry.mateEquiv_vpaste adjF adjQV adjQ γ ρ
      cg.hom cp.hom
    have hMateEq := (congrArg (mateEquiv adjF adjQ) hPull).symm.trans hm
    have ha := congr_app hMateEq A
    simpa [Category.assoc] using ha.symm
  intro A
  rw [dmBaseChangeSquareAsMate f k hX hS hT hV, dmBaseChangeSquareAsMate f g hX hS hT hP]
  exact hMate A

end HodgeAtoms.Stack
