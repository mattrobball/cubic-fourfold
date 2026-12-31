module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting_mate_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The canonical lift of a 2-Cartesian square to the two-fibre product is a
bicategorical equivalence, with the projection cells of the lift and the exact
gluing identity for `cartesianSquareCell sq`. -/
private theorem nodalCartesianApexLift_exists
    {X S Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g]) :
    let P := twoFibreProductStack f g
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g
    let r : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g
    ∃ (e : Bicategory.Equivalence Y.toSchPseudofunctor P.toSchPseudofunctor)
      (ep : Cell[Y,X;e.hom ≫ p,k])
      (eq : Cell[Y,T;e.hom ≫ r,q]),
      (Bicategory.whiskerRightIso ep f).hom ≫ (cartesianSquareCell sq).hom =
        (Bicategory.associator e.hom p f).hom ≫
          (Bicategory.whiskerLeftIso e.hom (twoFibreProductComm.{0, 1} f g)).hom ≫
          (Bicategory.associator e.hom r g).inv ≫
          (Bicategory.whiskerRightIso eq g).hom := by
  intro P p r
  have hcomm : (TwoCartesianSquareAt.mk sq.square sq.apex_eq sq.fst_heq sq.snd_heq).comm =
      cartesianSquareCell sq :=
    cartesianSquareCell_eq sq
  haveI : ∀ b, ((twoFibreProductLift f g k q (cartesianSquareCell sq)).app b).toFunctor.IsEquivalence := by
    intro b
    rw [← hcomm]
    exact twoCartesianSquareAt_lift_app_isEquivalence sq.square k q sq.apex_eq
      sq.fst_heq sq.snd_heq b
  let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (twoFibreProductLift f g k q (cartesianSquareCell sq))
  refine ⟨e, ?ep, ?eq, ?glue⟩
  case ep =>
    exact twoFibreProductLift_fstIso f g k q (cartesianSquareCell sq)
  case eq =>
    exact twoFibreProductLift_sndIso f g k q (cartesianSquareCell sq)
  case glue =>
    simp only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
    exact twoFibreProductLift_comm f g k q (cartesianSquareCell sq)

/-- First triangle reassociation for the apex comparison: whiskering the
triangle comparison for the composite through the second projection by the
apex map reassociates to the triangle comparison for the projection to the
base composed with the given projection identification. -/
private theorem apexTriangleReassociateOne
    {S Y T P : StackInGroupoids.{0}}
    {g : StackInGroupoids.Hom T S} {q : StackInGroupoids.Hom Y T}
    {r : StackInGroupoids.Hom P T} {e : StackInGroupoids.Hom Y P}
    (eqv : Cell[Y,T;e.vcomp r,q])
    (hT : IsDeligneMumford T) (hS : IsDeligneMumford S)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y) :
    Functor.isoWhiskerRight
        (dmEtaleDerivedTriangleComparison g r (r.vcomp g) (Iso.refl _) hT hS hP)
        (dmStackDerivedPullback e hP hY) ≪≫
      dmEtaleDerivedTriangleComparison (r.vcomp g) e (q.vcomp g)
        ((Pseudofunctor.StrongTrans.associator e r g).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g) hP hS hY =
    Functor.associator (dmStackDerivedPullback g hS hT)
        (dmStackDerivedPullback r hT hP) (dmStackDerivedPullback e hP hY) ≪≫
      Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
        (dmEtaleDerivedTriangleComparison r e q eqv hP hT hY) ≪≫
      dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY := by
  have hwL : ∀ {P' Q' R' : SchPseudofunctor.{0}} (f' : P' ⟶ Q') (g' : Q' ⟶ R'),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f' (Iso.refl g') =
        Iso.refl (f' ≫ g') := by
    intro P' Q' R' f' g'
    apply Iso.ext
    simp only [Bicategory.whiskerLeftIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id]
  exact dmPastingTriangleReassociate g r e (r.vcomp g) q (q.vcomp g) hT hS hP hY
    (Iso.refl _) eqv
    ((Pseudofunctor.StrongTrans.associator e r g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g) (Iso.refl _)
    (by
      calc Pseudofunctor.StrongTrans.associator e r g ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) e (Iso.refl _) ≪≫
            ((Pseudofunctor.StrongTrans.associator e r g).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g)
          = Pseudofunctor.StrongTrans.associator e r g ≪≫
            ((Pseudofunctor.StrongTrans.associator e r g).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g) := by
            rw [hwL]; simp only [Iso.trans_refl, Iso.refl_trans]
        _ = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g := by
            simp only [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
        _ = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g ≪≫ Iso.refl _ :=
            (Iso.trans_refl _).symm)

/-- Second triangle reassociation for the apex comparison: whiskering the
triangle comparison for the square through the first projection by the apex
map reassociates, by the glue identity of the two squares, to the triangle
comparison for the first projection identification composed with the direct
triangle comparison of the square at the apex. -/
private theorem apexTriangleReassociateTwo
    {X S Y T P : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    {p : StackInGroupoids.Hom P X} {r : StackInGroupoids.Hom P T}
    {e : StackInGroupoids.Hom Y P}
    (ep : Cell[Y,X;e.vcomp p,k]) (eqv : Cell[Y,T;e.vcomp r,q])
    (γP : Cell[P,S;p.vcomp f, r.vcomp g]) (γ : Cell[Y,S;k.vcomp f, q.vcomp g])
    (hglue : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ep f).hom ≫ γ.hom =
      (Pseudofunctor.StrongTrans.associator e p f).hom ≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) e γP).hom ≫
        (Pseudofunctor.StrongTrans.associator e r g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g).hom)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y) :
    Functor.isoWhiskerRight
        (dmEtaleDerivedTriangleComparison f p (r.vcomp g) γP hX hS hP)
        (dmStackDerivedPullback e hP hY) ≪≫
      dmEtaleDerivedTriangleComparison (r.vcomp g) e (k.vcomp f)
        (((Pseudofunctor.StrongTrans.associator e r g).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g) ≪≫ γ.symm) hP hS hY =
    Functor.associator (dmStackDerivedPullback f hS hX)
        (dmStackDerivedPullback p hX hP) (dmStackDerivedPullback e hP hY) ≪≫
      Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
        (dmEtaleDerivedTriangleComparison p e k ep hP hX hY) ≪≫
      dmEtaleDerivedTriangleComparison f k (k.vcomp f) (Iso.refl _) hX hS hY := by
  exact dmPastingTriangleReassociate f p e (r.vcomp g) k (k.vcomp f)
    hX hS hP hY γP ep
    (((Pseudofunctor.StrongTrans.associator e r g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv g) ≪≫ γ.symm) (Iso.refl _)
    (by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.comp_id,
        Category.assoc]
      have hglue2 : (Bicategory.whiskerRight (B := SchPseudofunctor.{0}) ep.hom f) ≫
            γ.hom =
          (Pseudofunctor.StrongTrans.associator e p f).hom ≫
            (Bicategory.whiskerLeft (B := SchPseudofunctor.{0}) e γP.hom) ≫
            (Pseudofunctor.StrongTrans.associator e r g).inv ≫
            (Bicategory.whiskerRight (B := SchPseudofunctor.{0}) eqv.hom g) := by
        simpa only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
          using hglue
      rw [← Category.assoc, ← Category.assoc] at hglue2
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← hglue2]
      rw [Category.assoc, Iso.hom_inv_id] <;> rfl)

/-- For a 2-Cartesian square of Deligne–Mumford stacks with Deligne–Mumford two-fiber
product, `nodalCartesianDerivedComparison` agrees with
`etaleDerivedBaseChangeViaApex` along any equivalence to the two-fiber product whose
projection identifications satisfy the gluing identity for `cartesianSquareCell`. -/
theorem nodalCartesianMate_viaApex_of_glue
    {X S Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g)) :
    let P := twoFibreProductStack f g
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g
    let r : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g
    ∀ (e : Bicategory.Equivalence Y.toSchPseudofunctor P.toSchPseudofunctor)
      (ep : Cell[Y,X;e.hom ≫ p,k])
      (eq : Cell[Y,T;e.hom ≫ r,q]),
      (Bicategory.whiskerRightIso ep f).hom ≫ (cartesianSquareCell sq).hom =
        (Bicategory.associator e.hom p f).hom ≫
          (Bicategory.whiskerLeftIso e.hom (twoFibreProductComm.{0, 1} f g)).hom ≫
          (Bicategory.associator e.hom r g).inv ≫
          (Bicategory.whiskerRightIso eq g).hom →
      ∀ A : Db[X],
        nodalCartesianDerivedComparison sq hX hS hY hT A =
          etaleDerivedBaseChangeViaApex f g q k hX hS hY hT hP e.hom ep eq A := by
  intro P p r e ep eq hglue
  let ep' : Cell[Y,X;e.hom.vcomp p,k] := ep
  let eq' : Cell[Y,T;e.hom.vcomp r,q] := eq
  intro A
  obtain ⟨-, -, hVert, -, -, -, -, hCompEq⟩ :=
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec
  have hTRefl : ∀ {P' Q' : StackInGroupoids.{0}} (hP : IsDeligneMumford P')
      (hQ : IsDeligneMumford Q') (t : StackInGroupoids.Hom Q' P'),
      dmEtaleDerivedTwoMorphism hP hQ
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t) = Iso.refl _ := by
    intro P' Q' hP hQ t
    set e0 := dmEtaleDerivedTwoMorphism hP hQ
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t) with he0
    have hh := hVert hP hQ
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t)
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t)
    simp only [Iso.trans_refl] at hh
    have h : e0 = e0 ≪≫ e0 := hh
    calc e0 = Iso.refl _ ≪≫ e0 := (Iso.refl_trans e0).symm
      _ = (e0.symm ≪≫ e0) ≪≫ e0 := by rw [e0.symm_self_id]
      _ = e0.symm ≪≫ (e0 ≪≫ e0) := by rw [Iso.trans_assoc]
      _ = e0.symm ≪≫ e0 := (congrArg (fun x => e0.symm ≪≫ x) h).symm
      _ = Iso.refl _ := e0.symm_self_id
  have hTsymm : ∀ {P' Q' : StackInGroupoids.{0}} (hP : IsDeligneMumford P')
      (hQ : IsDeligneMumford Q') {u v : StackInGroupoids.Hom Q' P'}
      (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) u v),
      dmEtaleDerivedTwoMorphism hP hQ θ.symm =
        (dmEtaleDerivedTwoMorphism hP hQ θ).symm := by
    intro P' Q' hP hQ u v θ
    have h := hVert hP hQ θ θ.symm
    rw [Iso.self_symm_id, hTRefl] at h
    have h2 : (dmEtaleDerivedTwoMorphism hP hQ θ).hom ≫
        (dmEtaleDerivedTwoMorphism hP hQ θ.symm).hom = 𝟙 _ := by
      have hh := congrArg Iso.hom h.symm
      simpa using hh
    apply Iso.ext
    simp only [Iso.symm_hom]
    have h3 : (dmEtaleDerivedTwoMorphism hP hQ θ).inv =
        (dmEtaleDerivedTwoMorphism hP hQ θ.symm).hom := by
      calc (dmEtaleDerivedTwoMorphism hP hQ θ).inv =
            (dmEtaleDerivedTwoMorphism hP hQ θ).inv ≫
              ((dmEtaleDerivedTwoMorphism hP hQ θ).hom ≫
                (dmEtaleDerivedTwoMorphism hP hQ θ.symm).hom) := by
            rw [h2, Category.comp_id]
        _ = ((dmEtaleDerivedTwoMorphism hP hQ θ).inv ≫
              (dmEtaleDerivedTwoMorphism hP hQ θ).hom) ≫
              (dmEtaleDerivedTwoMorphism hP hQ θ.symm).hom :=
            (Category.assoc _ _ _).symm
        _ = (dmEtaleDerivedTwoMorphism hP hQ θ.symm).hom := by
            rw [Iso.inv_hom_id, Category.id_comp]
    exact h3.symm
  have R1 := apexTriangleReassociateOne (g := g) eq' hT hS hP hY
  have R2 := apexTriangleReassociateTwo ep' eq' (twoFibreProductComm.{0, 1} f g)
    (cartesianSquareCell sq)
    (by exact hglue)
    hX hS hP hY
  have Tc2rel : dmEtaleDerivedTriangleComparison (r.vcomp g) e.hom (k.vcomp f)
        (((Pseudofunctor.StrongTrans.associator e.hom r g).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eq' g) ≪≫
          (cartesianSquareCell sq).symm) hP hS hY =
      dmEtaleDerivedTriangleComparison (r.vcomp g) e.hom (q.vcomp g)
        ((Pseudofunctor.StrongTrans.associator e.hom r g).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eq' g) hP hS hY ≪≫
        (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq)).symm := by
    rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq,
      hVert, hTsymm]
    exact (Iso.trans_assoc _ _ _).symm
  have hTfkrel : dmEtaleDerivedTriangleComparison f k (q.vcomp g)
        (cartesianSquareCell sq) hX hS hY =
      dmEtaleDerivedTriangleComparison f k (k.vcomp f) (Iso.refl _) hX hS hY ≪≫
        dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq) := by
    rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq]
    simp only [hTRefl, Iso.trans_refl]
  have hTfkapp : ∀ B : Db[S],
      (dmEtaleDerivedTriangleComparison f k (q.vcomp g)
        (cartesianSquareCell sq) hX hS hY).inv.app B =
        (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq)).inv.app B ≫
        (dmEtaleDerivedTriangleComparison f k (k.vcomp f) (Iso.refl _)
          hX hS hY).inv.app B := by
    intro B
    rw [hTfkrel]
    simp only [Iso.trans_inv, NatTrans.comp_app]
  set PLiso : dmStackDerivedPullback g hS hT ⋙ dmStackDerivedPullback q hT hY ≅
      dmStackDerivedPullback f hS hX ⋙ dmStackDerivedPullback k hX hY :=
    dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
      (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
        hX hS hY).symm with hPLdef
  set PPiso : dmStackDerivedPullback g hS hT ⋙ dmStackDerivedPullback r hT hP ≅
      dmStackDerivedPullback f hS hX ⋙ dmStackDerivedPullback p hX hP :=
    dmEtaleDerivedTriangleComparison g r (r.vcomp g) (Iso.refl _) hT hS hP ≪≫
      (dmEtaleDerivedTriangleComparison f p (r.vcomp g)
        (twoFibreProductComm.{0, 1} f g) hX hS hP).symm with hPPdef
  set Qiso : dmStackDerivedPullback g hS hT ⋙ dmStackDerivedPullback q hT hY ≅
      dmStackDerivedPullback f hS hX ⋙ dmStackDerivedPullback k hX hY :=
    Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
        ((Functor.leftUnitor (dmStackDerivedPullback q hT hY)) ≪≫
          (dmEtaleDerivedTriangleComparison r e.hom q eq' hP hT hY).symm) ≪≫
      Functor.isoWhiskerRight PPiso (dmStackDerivedPullback e.hom hP hY) ≪≫
      Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
        (dmEtaleDerivedTriangleComparison p e.hom k ep' hP hX hY) with hQdef
  set Niso : dmStackDerivedPullback f hS hX ⋙ dmStackDerivedPullback k hX hY ≅
      dmStackDerivedPullback (k.vcomp f) hS hY :=
    dmEtaleDerivedTriangleComparison f k (k.vcomp f) (Iso.refl _) hX hS hY with hNdef
  have hNormIso : PLiso ≪≫ Niso = Qiso ≪≫ Niso := by
    apply Iso.ext
    ext B
    have R1app := congr_app (congrArg Iso.hom R1) B
    have R2app := congr_app (congrArg Iso.hom R2) B
    have Tc2app := congr_app (congrArg Iso.hom Tc2rel) B
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.leftUnitor_hom_app,
      Category.id_comp, Category.assoc] at R1app R2app
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at Tc2app
    simp only [hPLdef, hQdef, hPPdef, hNdef, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.leftUnitor_hom_app,
      Category.id_comp, Category.assoc, hTfkapp, Iso.inv_hom_id_app] at ⊢
    rw [← R2app, Tc2app, CategoryTheory.Functor.map_comp,
      Category.assoc
        ((dmStackDerivedPullback e.hom hP hY).map
          ((dmEtaleDerivedTriangleComparison g r (r.vcomp g) (Iso.refl _) hT hS hP).hom.app B))
        ((dmStackDerivedPullback e.hom hP hY).map
          ((dmEtaleDerivedTriangleComparison f p (r.vcomp g)
            (twoFibreProductComm.{0, 1} f g) hX hS hP).inv.app B)) _,
      ← Category.assoc
        ((dmStackDerivedPullback e.hom hP hY).map
          ((dmEtaleDerivedTriangleComparison f p (r.vcomp g)
            (twoFibreProductComm.{0, 1} f g) hX hS hP).inv.app B))
        ((dmStackDerivedPullback e.hom hP hY).map
          ((dmEtaleDerivedTriangleComparison f p (r.vcomp g)
            (twoFibreProductComm.{0, 1} f g) hX hS hP).hom.app B)) _,
      ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc
        ((dmStackDerivedPullback e.hom hP hY).map
          ((dmEtaleDerivedTriangleComparison g r (r.vcomp g) (Iso.refl _) hT hS hP).hom.app B)) _ _,
      R1app]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    exact congrArg (fun x => (dmEtaleDerivedTriangleComparison g q (q.vcomp g)
      (Iso.refl _) hT hS hY).hom.app B ≫ x) (Category.comp_id _)
  have hIso : PLiso = Qiso := by
    have e1 : PLiso = (PLiso ≪≫ Niso) ≪≫ Niso.symm := by
      simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    rw [e1, hNormIso]
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hPL : PLiso.hom =
      ((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hY g q).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq)).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hY f k).hom := by
    simp only [hPLdef, dmEtaleDerivedTriangleComparison_eq, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_symm, Iso.symm_inv, hTRefl, Iso.refl_hom, Category.comp_id,
      Category.id_comp, Category.assoc]
  have hPP : PPiso.hom =
      ((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hP g r).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{0, 1} f g)).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hP f p).hom := by
    simp only [hPPdef, dmEtaleDerivedTriangleComparison_eq, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_symm, Iso.symm_inv, hTRefl, Iso.refl_hom, Category.comp_id,
      Category.id_comp, Category.assoc]
    rfl
  have hQ : Qiso.hom = Functor.whiskerLeft (dmStackDerivedPullback g hS hT)
        ((Functor.leftUnitor (dmStackDerivedPullback q hT hY)).hom ≫
          (dmEtaleDerivedTriangleComparison r e.hom q eq' hP hT hY).inv) ≫
      Functor.whiskerRight
        (((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hP g r).symm ≪≫
          (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{0, 1} f g)).symm ≪≫
          dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hP f p).hom)
        (dmStackDerivedPullback e.hom hP hY) ≫
      Functor.whiskerLeft (dmStackDerivedPullback f hS hX)
        (dmEtaleDerivedTriangleComparison p e.hom k ep' hP hX hY).hom := by
    simp only [hQdef, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, hPP]
  have hPull : ((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hY g q).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq)).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hY f k).hom =
      Functor.whiskerLeft (dmStackDerivedPullback g hS hT)
        ((Functor.leftUnitor (dmStackDerivedPullback q hT hY)).hom ≫
          (dmEtaleDerivedTriangleComparison r e.hom q eq' hP hT hY).inv) ≫
      Functor.whiskerRight
        (((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hP g r).symm ≪≫
          (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{0, 1} f g)).symm ≪≫
          dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hP f p).hom)
        (dmStackDerivedPullback e.hom hP hY) ≫
      Functor.whiskerLeft (dmStackDerivedPullback f hS hX)
        (dmEtaleDerivedTriangleComparison p e.hom k ep' hP hX hY).hom := by
    rw [← hPL, ← hQ]
    exact congrArg Iso.hom hIso
  have hBase : dmDerivedBaseChangeComparison f g hX hS hT hP =
      mateEquiv (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism r hT hP)).derivedAdj
        (((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hP g r).symm ≪≫
          (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{0, 1} f g)).symm ≪≫
          dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hP f p).hom) :=
    dmDerivedBaseChangeComparisonOfCell_eq f g p r (twoFibreProductComm.{0, 1} f g)
      hX hS hP hT
      (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hP g r)
      (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hP f p)
  have hMate := Stacks.AlgebraicGeometry.mateEquiv_vpaste
    (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism r hT hP)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism q hT hY)).derivedAdj
    (((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hP g r).symm ≪≫
      (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{0, 1} f g)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hP f p).hom)
    ((Functor.leftUnitor (dmStackDerivedPullback q hT hY)).hom ≫
      (dmEtaleDerivedTriangleComparison r e.hom q eq' hP hT hY).inv)
    (𝟙 (dmStackDerivedPullback g hS hT ⋙ 𝟭 _))
    (dmEtaleDerivedTriangleComparison p e.hom k ep' hP hX hY).hom
  have hbridge : Functor.whiskerLeft (Sheaf.ringedToposTotalLeftPullback _ _
        (inducedEtaleRingedToposMorphism f hS hX))
        (dmEtaleDerivedTriangleComparison p e.hom k ep' hP hX hY).hom =
      Functor.whiskerLeft (dmStackDerivedPullback f hS hX)
        (dmEtaleDerivedTriangleComparison p e.hom k ep' hP hX hY).hom := rfl
  rw [hbridge] at hMate
  have hPaste : Functor.whiskerRight (𝟙 (dmStackDerivedPullback g hS hT ⋙ 𝟭 _))
        (Sheaf.ringedToposTotalLeftPullback _ _
          (inducedEtaleRingedToposMorphism q hT hY)) ≫
      ((Functor.whiskerLeft (dmStackDerivedPullback g hS hT)
          ((Functor.leftUnitor (dmStackDerivedPullback q hT hY)).hom ≫
            (dmEtaleDerivedTriangleComparison r e.hom q eq' hP hT hY).inv) ≫
        Functor.whiskerRight
          (((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hP g r).symm ≪≫
            (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{0, 1} f g)).symm ≪≫
            dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hP f p).hom)
          (dmStackDerivedPullback e.hom hP hY)) ≫
      Functor.whiskerLeft (dmStackDerivedPullback f hS hX)
        (dmEtaleDerivedTriangleComparison p e.hom k ep' hP hX hY).hom) =
      ((dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hT hY g q).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq)).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hS hX hY f k).hom := by
    have hw : Functor.whiskerRight (𝟙 (dmStackDerivedPullback g hS hT ⋙ 𝟭 _))
          (Sheaf.ringedToposTotalLeftPullback _ _
            (inducedEtaleRingedToposMorphism q hT hY)) = 𝟙 _ :=
      Functor.whiskerRight_id _
    rw [hw, Category.id_comp]
    exact (Category.assoc _ _ _).trans hPull.symm
  rw [hPaste] at hMate
  have hApp := congr_app hMate A
  rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq,
    ← hCompEq hS hT hY g q, ← hCompEq hS hX hY f k]
  refine hApp.trans ?_
  rw [etaleDerivedBaseChangeViaApex_eq]
  dsimp only
  rw [etaleBaseChangeMateAt_eq, hBase,
    etaleApexPushforwardComparison_eq, etaleApexPullbackComparisonAt_eq]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_inv_app, NatTrans.id_app, Category.id_comp,
    Category.assoc, dmStackDerivedPullback_eq, CategoryTheory.Functor.id_map] <;>
  exact Category.id_comp _

/-- For any 2-Cartesian square of Deligne–Mumford stacks whose canonical two-fiber product
is Deligne–Mumford, `nodalCartesianDerivedComparison` agrees with
`etaleDerivedBaseChangeViaApex` along a canonical equivalence to the two-fiber product. -/
@[blueprint "nodal_cartesian_mate_via_apex"]
theorem nodalCartesianMate_viaApex
    {X S Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g)) :
    let P := twoFibreProductStack f g
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g
    let r : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g
    ∃ (e : Bicategory.Equivalence Y.toSchPseudofunctor P.toSchPseudofunctor)
      (ep : Cell[Y,X;e.hom.vcomp p,k])
      (eq : Cell[Y,T;e.hom.vcomp r,q]),
      ∀ A : Db[X],
        nodalCartesianDerivedComparison sq hX hS hY hT A =
          etaleDerivedBaseChangeViaApex f g q k hX hS hY hT hP e.hom ep eq A := by
  intro P p r
  obtain ⟨e, ep, eq, hglue⟩ := nodalCartesianApexLift_exists sq
  let ep' : Cell[Y,X;e.hom.vcomp p,k] := ep
  let eq' : Cell[Y,T;e.hom.vcomp r,q] := eq
  exact ⟨e, ep', eq', nodalCartesianMate_viaApex_of_glue sq hX hS hY hT hP e ep' eq' hglue⟩

end HodgeAtoms
