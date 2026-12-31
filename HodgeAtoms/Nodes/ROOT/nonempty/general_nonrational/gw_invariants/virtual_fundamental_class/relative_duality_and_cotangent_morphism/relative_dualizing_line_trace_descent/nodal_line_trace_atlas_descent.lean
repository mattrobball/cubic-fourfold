module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.RightEquiv

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDescentExists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceSquareComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceComparisonIdentity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceComparisonPasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceComparisonTwoCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSheafComparisonPasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSheafTraceBaseChange

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false


/-- The truncation comparison whose projection induces the identity on degree-zero
cohomology. This gives the passage from the descended sheaf trace to a derived trace. -/
theorem traceTruncationComparison
    {A : Type*} [Category A] [Abelian A] (K : DerivedCategory A) [K.IsLE 0] :
    let t := DerivedCategory.TStructure.t (C := A)
    let H := DerivedCategory.homologyFunctor A 0
    let single := DerivedCategory.singleFunctor A 0
    ∃ e : (t.truncGE 0).obj K ≅ single.obj (H.obj K),
      H.map ((t.truncGEπ 0).app K ≫ e.hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).hom.app (H.obj K) =
        𝟙 (H.obj K) := by
  exact truncationComparisonOfHasDerivedCategory K








-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.



open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)






























/-- From a nodal scheme chart atlas with representable étale surjective base,
`f` has affine nodal scheme charts: every scheme test of `S` admits affine
nodal scheme charts étale-locally over `S`. This is the first conjunct of
`nodalLineTraceAtlasDescent`. -/
theorem nodalSchemeChartsOfSchemeAtlas
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_hXqc : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (_hSqc : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (_hXqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_hSqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (_hproper : IsProperStack f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hAtlas : ∃ U : NodalSchemeChart f,
      IsRepresentableWith (HoldsViaSome @Etale) U.toBase ∧
      IsRepresentableWith (HoldsViaSome @Surjective) U.toBase) :
    hasAffineNodalSchemeCharts f := by
  obtain ⟨U, hUet, hUsurj⟩ := hAtlas
  rw [hasAffineNodalSchemeCharts_iff]
  intro T a x
  obtain ⟨W, r, s, hWaff, hrEt, hxmem, hcell⟩ :=
    exists_affine_etale_lift_through_atlas U.toBase hUet hUsurj a x
  obtain ⟨y, hy⟩ := hxmem
  have : IsAffine W := hWaff
  have : TauCeti.AlgebraicGeometry.PrestableFamily U.family := U.prestable
  have hcartU : IsTwoCartesian U.toCurve (schemeStackMap U.family) f U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  have hapex : IsTwoCartesian (schemeStackMap (pullback.fst U.family s))
      (schemeStackMap (pullback.snd U.family s)) (schemeStackMap U.family)
      (schemeStackMap s) :=
    schemePullbackIsTwoCartesian (IsPullback.of_hasPullback U.family s)
  have hPaste : IsTwoCartesian
      ((schemeStackMap (pullback.fst U.family s)).vcomp U.toCurve)
      (schemeStackMap (pullback.snd U.family s)) f
      ((schemeStackMap s).vcomp U.toBase) :=
    isTwoCartesian_paste_left hcartU hapex rfl rfl
  obtain ⟨sq, hsq1, hsq2, hsq3⟩ := hPaste
  have hcartAt : HodgeAtoms.Stack.TwoCartesianSquareAt f
      ((schemeStackMap s).vcomp U.toBase)
      ((schemeStackMap (pullback.fst U.family s)).vcomp U.toCurve)
      (schemeStackMap (pullback.snd U.family s)) :=
    HodgeAtoms.Stack.TwoCartesianSquareAt.mk sq hsq1 hsq2 hsq3
  refine ⟨{ base := W
            baseCompact := AlgebraicGeometry.Scheme.compactSpace_of_isAffine W
            baseQuasiSeparated := AlgebraicGeometry.quasiSeparatedSpace_of_isAffine W
            curve := pullback U.family s
            toBase := (schemeStackMap s).vcomp U.toBase
            toCurve := (schemeStackMap (pullback.fst U.family s)).vcomp U.toCurve
            family := pullback.snd U.family s
            prestable := TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd U.family s
            cartesian := hcartAt }, r, hWaff, hrEt, ⟨y, hy⟩, hcell⟩


/-- Auxiliary paste-cancellation for chart squares, stated over abstract
morphisms: a cartesian chart square `(k, fam; f, toBase)` and a cell identifying
`rMap ≫ (b ≫ a)` with `toBase` give a cartesian square over the fibre-product
projection, with apex map the lift of `k`. -/
private theorem nodalTraceChartBaseChangeAux {X S T C B W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom T S)
    (k : StackInGroupoids.Hom C X) (fam : StackInGroupoids.Hom C B)
    (toBase : StackInGroupoids.Hom B S) (β : k ≫ f ≅ fam ≫ toBase)
    (hβ : ∀ t : Scheme.{u}ᵒᵖ,
      (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
        (k.app ⟨t⟩).toFunctor (fam.app ⟨t⟩).toFunctor (f.app ⟨t⟩).toFunctor
        (toBase.app ⟨t⟩).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨t⟩))).IsEquivalence)
    (rMap : StackInGroupoids.Hom B W) (b : StackInGroupoids.Hom W T)
    (hcell : @Iso (B.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (rMap.vcomp (b.vcomp a)) toBase) :
    ∃ kU : StackInGroupoids.Hom C (twoFibreProductStack f a),
      Nonempty (HodgeAtoms.Stack.TwoCartesianSquareAt
        (TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f a) (rMap.vcomp b) kU fam) := by
  let tb : StackInGroupoids.Hom B T := rMap.vcomp b
  let cell' :=
    β ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) fam hcell.symm ≪≫
      (Pseudofunctor.StrongTrans.associator fam rMap (b ≫ a)).symm ≪≫
      (Pseudofunctor.StrongTrans.associator (fam ≫ rMap) b a).symm
  let kU : StackInGroupoids.Hom C (twoFibreProductStack f a) :=
    TauCeti.Stack.twoFiberProduct.lift f a k ((fam ≫ rMap) ≫ b) cell'
  let commQ : kU ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f a ≅ fam ≫ tb :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd f a k _ cell' ≪≫
      Pseudofunctor.StrongTrans.associator fam rMap b
  refine ⟨kU, ⟨TwoCartesianSquareAt.mk
    { isGroupoidValued_source := (twoFibreProductStack f a).isGroupoid
      isGroupoidValued_target := T.isGroupoid
      isGroupoidValued_base := B.isGroupoid
      apex := C.toSchPseudofunctor
      fst := kU
      snd := fam
      comm := commQ
      isEquivalence := fun t => ?_ } rfl HEq.rfl HEq.rfl⟩⟩
  let A1 := (kU.app ⟨t⟩).toFunctor
  let U1 := (fam.app ⟨t⟩).toFunctor
  let P1 := ((TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f a).app ⟨t⟩).toFunctor
  let B1 := (tb.app ⟨t⟩).toFunctor
  let α := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commQ ⟨t⟩)
  let A2 := ((TauCeti.Stack.twoFiberProduct.fst.{u+1, u} f a).app ⟨t⟩).toFunctor
  let P2 := (f.app ⟨t⟩).toFunctor
  let B2 := (a.app ⟨t⟩).toFunctor
  let β2 := Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm.{u, u + 1} f a) ⟨t⟩)
  let γt : (B1 ⋙ B2) ≅ (toBase.app ⟨t⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (Pseudofunctor.StrongTrans.associator rMap b a) ⟨t⟩) ≪≫
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcell ⟨t⟩)
  have hright : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      A2 P1 P2 B2 β2).IsEquivalence :=
    (stackTwoFibreProductCartesianSquare f a).isEquivalence t
  haveI := hright
  have hβt : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (k.app ⟨t⟩).toFunctor U1 P2 (toBase.app ⟨t⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨t⟩))).IsEquivalence :=
    hβ t
  have hpaste : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (A1 ⋙ A2) U1 P2 (B1 ⋙ B2)
      (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
        A1 U1 P1 B1 α A2 P2 B2 β2)).IsEquivalence := by
    have hα : ∀ x, α.hom.app x = 𝟙 _ := fun x => by
      simp [α, commQ, TauCeti.Stack.twoFiberProduct.liftCompSnd]
      rfl
    have hβ2 : ∀ x, β2.hom.app (A1.obj x) =
        (Pseudofunctor.StrongTrans.isoApp cell' ⟨t⟩).hom.toNatTrans.app x := fun x => by
      simp only [β2, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
        twoFibreProductComm]
      change (A1.obj x).iso.hom = (cell'.hom.as.app ⟨t⟩).toNatTrans.app x
      change (TauCeti.Stack.twoFiberProduct.liftIso f a k ((fam ≫ rMap) ≫ b) cell'
        ⟨t⟩ x).hom = (cell'.hom.as.app ⟨t⟩).toNatTrans.app x
      rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
    have hcancel : ∀ x, (hcell.symm.hom.as.app ⟨t⟩).toNatTrans.app (U1.obj x) ≫
        (hcell.hom.as.app ⟨t⟩).toNatTrans.app (U1.obj x) = 𝟙 _ := fun x => by
      have h := congrArg (fun m => (m.as.app ⟨t⟩).toNatTrans.app (U1.obj x))
        hcell.inv_hom_id
      rw [Iso.symm_hom, ← Cat.Hom₂.comp_app]
      exact h
    have hassoc : ∀ {P Q R S : StackInGroupoids.{u}} (η : StackInGroupoids.Hom P Q)
        (θ : StackInGroupoids.Hom Q R) (ι : StackInGroupoids.Hom R S)
        (x' : P.toSchPseudofunctor.obj ⟨t⟩),
        ((Pseudofunctor.StrongTrans.associator η θ ι).hom.as.app ⟨t⟩).toNatTrans.app x' =
          𝟙 _ := by
      intro P Q R S η θ ι x'
      change (Bicategory.associator (η.app ⟨t⟩) (θ.app ⟨t⟩) (ι.app ⟨t⟩)).hom.toNatTrans.app
        x' = 𝟙 _
      exact Cat.associator_hom_app _ _ _ x'
    have hassocinv : ∀ {P Q R S : StackInGroupoids.{u}} (η : StackInGroupoids.Hom P Q)
        (θ : StackInGroupoids.Hom Q R) (ι : StackInGroupoids.Hom R S)
        (x' : P.toSchPseudofunctor.obj ⟨t⟩),
        ((Pseudofunctor.StrongTrans.associator η θ ι).inv.as.app ⟨t⟩).toNatTrans.app x' =
          𝟙 _ := by
      intro P Q R S η θ ι x'
      change (Bicategory.associator (η.app ⟨t⟩) (θ.app ⟨t⟩) (ι.app ⟨t⟩)).inv.toNatTrans.app
        x' = 𝟙 _
      exact Cat.associator_inv_app _ _ _ x'
    have hobjEq : ∀ x, ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
          (A1 ⋙ A2) U1 P2 (B1 ⋙ B2)
          (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
            A1 U1 P1 B1 α A2 P2 B2 β2) ⋙
        CategoryTheory.Limits.CategoricalPullback.mapRight P2 (𝟭 _) γt).obj x) =
        ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
          (k.app ⟨t⟩).toFunctor U1 P2 (toBase.app ⟨t⟩).toFunctor
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨t⟩))).obj x) := fun x => by
      rw [CategoryTheory.Functor.comp_obj,
        CategoryTheory.Limits.CategoricalPullback.mapRight_obj]
      simp only [Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison,
        CategoryTheory.Functor.id_obj]
      congr 1
      apply Iso.ext
      simp only [Iso.trans_hom, NatIso.ofComponents_hom_app, Iso.app_hom,
        Functor.mapIso_hom,
        Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller_hom_app,
        hα, hβ2, CategoryTheory.Functor.map_id, Category.comp_id]
      show ((Pseudofunctor.StrongTrans.isoApp cell' ⟨t⟩).hom.toNatTrans.app x ≫
          B2.map (𝟙 _)) ≫ γt.hom.app (U1.obj x) =
        (Pseudofunctor.StrongTrans.isoApp β ⟨t⟩).hom.toNatTrans.app x
      rw [CategoryTheory.Functor.map_id]
      erw [CategoryTheory.Category.comp_id]
      symm
      simp only [cell', γt, Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom,
        Iso.symm_hom]
      repeat' erw [Cat.Hom₂.comp_app]
      erw [show ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            fam hcell.symm).hom.as.app ⟨t⟩).toNatTrans.app x =
          (hcell.symm.hom.as.app ⟨t⟩).toNatTrans.app (U1.obj x) from rfl]
      simp only [Pseudofunctor.StrongTrans.isoApp_hom, hassoc, hassocinv]
      repeat' erw [Category.assoc]
      repeat' erw [Category.id_comp]
      erw [hcancel]
      exact (CategoryTheory.Category.comp_id _).symm
    have hiso : Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
          (A1 ⋙ A2) U1 P2 (B1 ⋙ B2)
          (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
            A1 U1 P1 B1 α A2 P2 B2 β2) ⋙
        CategoryTheory.Limits.CategoricalPullback.mapRight P2 (𝟭 _) γt ≅
        Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
          (k.app ⟨t⟩).toFunctor U1 P2 (toBase.app ⟨t⟩).toFunctor
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨t⟩)) :=
      NatIso.ofComponents (fun x => eqToIso (hobjEq x)) (fun {x y} φ => by
        have heqfst : ∀ {x' y' : CategoricalPullback P2 (toBase.app ⟨t⟩).toFunctor}
            (h : x' = y'), (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) :=
          fun h => by subst h; rfl
        have heqsnd : ∀ {x' y' : CategoricalPullback P2 (toBase.app ⟨t⟩).toFunctor}
            (h : x' = y'), (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) :=
          fun h => by subst h; rfl
        have hmapfst : ∀ {x' y' : CategoricalPullback P2 (B1 ⋙ B2)} (ψ : x' ⟶ y'),
            ((CategoryTheory.Limits.CategoricalPullback.mapRight P2 (𝟭 _) γt).map ψ).fst =
              eqToHom (congrArg CategoricalPullback.fst
                (CategoryTheory.Limits.CategoricalPullback.mapRight_obj P2 (𝟭 _) γt x')) ≫
                ψ.fst ≫
              eqToHom (congrArg CategoricalPullback.fst
                (CategoryTheory.Limits.CategoricalPullback.mapRight_obj P2 (𝟭 _) γt y')).symm := by
          intro x' y' ψ
          have h := CategoryTheory.Limits.CategoricalPullback.mapRight_map_fst P2 (𝟭 _) γt (f := ψ)
          simp only [CategoricalPullback.comp_fst, heqfst] at h
          have h2 := congrArg (fun g => eqToHom (congrArg CategoricalPullback.fst
              (CategoryTheory.Limits.CategoricalPullback.mapRight_obj P2 (𝟭 _) γt x')) ≫ g ≫
            eqToHom (congrArg CategoricalPullback.fst
              (CategoryTheory.Limits.CategoricalPullback.mapRight_obj P2 (𝟭 _) γt y')).symm) h
          simpa [CategoryTheory.eqToHom_trans, Category.assoc] using h2
        have hmapsnd : ∀ {x' y' : CategoricalPullback P2 (B1 ⋙ B2)} (ψ : x' ⟶ y'),
            ((CategoryTheory.Limits.CategoricalPullback.mapRight P2 (𝟭 _) γt).map ψ).snd =
              eqToHom (congrArg CategoricalPullback.snd
                (CategoryTheory.Limits.CategoricalPullback.mapRight_obj P2 (𝟭 _) γt x')) ≫
                (𝟭 _).map ψ.snd ≫
              eqToHom (congrArg CategoricalPullback.snd
                (CategoryTheory.Limits.CategoricalPullback.mapRight_obj P2 (𝟭 _) γt y')).symm := by
          intro x' y' ψ
          have h := CategoryTheory.Limits.CategoricalPullback.mapRight_map_snd P2 (𝟭 _) γt (f := ψ)
          simp only [CategoricalPullback.comp_snd, heqsnd, CategoryTheory.Functor.id_obj,
            CategoryTheory.Functor.id_map] at h
          have h2 := congrArg (fun g => eqToHom (congrArg CategoricalPullback.snd
              (CategoryTheory.Limits.CategoricalPullback.mapRight_obj P2 (𝟭 _) γt x')) ≫ g ≫
            eqToHom (congrArg CategoricalPullback.snd
              (CategoryTheory.Limits.CategoricalPullback.mapRight_obj P2 (𝟭 _) γt y')).symm) h
          simpa [CategoryTheory.eqToHom_trans, Category.assoc] using h2
        refine CategoricalPullback.hom_ext ?_ ?_ <;>
          simp [Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison,
            TauCeti.Stack.twoFiberProduct.liftApp_map_fst, A1, A2, kU,
            heqfst, heqsnd, hmapfst, hmapsnd, CategoryTheory.eqToHom_trans] <;> rfl)
    haveI := hβt
    have hcomp : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
          (A1 ⋙ A2) U1 P2 (B1 ⋙ B2)
          (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
            A1 U1 P1 B1 α A2 P2 B2 β2) ⋙
        CategoryTheory.Limits.CategoricalPullback.mapRight P2 (𝟭 _) γt).IsEquivalence :=
      Functor.isEquivalence_of_iso hiso.symm
    haveI := hcomp
    exact Functor.isEquivalence_of_comp_right _ (CategoryTheory.Limits.CategoricalPullback.mapRight P2 (𝟭 _) γt)
  change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
    A1 U1 P1 B1 α).IsEquivalence
  exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
    A1 U1 P1 B1 α A2 P2 B2 β2).mp hpaste

/-- Closure of affine nodal scheme charts under Deligne-Mumford base change:
the fibre product of Deligne-Mumford stacks is Deligne-Mumford, and the second
projection from a morphism with affine nodal scheme charts again has affine
nodal scheme charts (the chart for the original family, lifted to the fibre
product). This is the `closed` field of `NodalTraceDescentSystem`. -/
private theorem nodalTraceSystemClosed {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hT : IsDeligneMumford T) (hf : hasAffineNodalSchemeCharts f) :
    IsDeligneMumford (twoFibreProductStack f a) ∧
      hasAffineNodalSchemeCharts (X := twoFibreProductStack f a) (S := T)
        (TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f a) := by
  refine ⟨dmStackFibreProduct_isDeligneMumford f a hX hS hT, ?_⟩
  rw [hasAffineNodalSchemeCharts_iff]
  intro W b x
  obtain ⟨U, r, hWaff, hrEt, hxmem, ⟨hcell⟩⟩ :=
    (hasAffineNodalSchemeCharts_iff f).mp hf W (b.vcomp a) x
  have hcartU : IsTwoCartesian U.toCurve (schemeStackMap U.family) f U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  obtain ⟨⟨hB, hD, hC, P, kQ, lQ, β, hβ⟩, hP, hk, hl⟩ := hcartU
  change P = (schemeStack U.curve).toSchPseudofunctor at hP
  subst P
  change HEq kQ U.toCurve at hk
  change HEq lQ (schemeStackMap U.family) at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  obtain ⟨kU, ⟨hkU⟩⟩ := nodalTraceChartBaseChangeAux f a U.toCurve
    (schemeStackMap U.family) U.toBase β (fun t => hβ t) (schemeStackMap r) b hcell
  let U' : NodalSchemeChart (TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f a) :=
    { base := U.base
      baseCompact := U.baseCompact
      baseQuasiSeparated := U.baseQuasiSeparated
      curve := U.curve
      toBase := (schemeStackMap r).vcomp b
      toCurve := kU
      family := U.family
      prestable := U.prestable
      cartesian := hkU }
  exact ⟨U', r, hWaff, hrEt, hxmem, ⟨Iso.refl _⟩⟩


local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

/-- Every normalized scheme nodal trace family admits a descent system: for
morphisms having affine nodal scheme charts (closed under arbitrary Deligne-Mumford
base change) the trace and its base-change, identity, pasting and
sheaf-trace coherences descend effectively. This is the third conjunct of
`nodalLineTraceAtlasDescent`. -/
theorem nodalTraceDescentSystemOfNormalized (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) :
    Nonempty (NodalTraceDescentSystem tr) := by
  let descent : ∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S), hasAffineNodalSchemeCharts f →
    NodalTraceDescent f hX hS tr :=
    fun f hX hS hf => Classical.choice (nodalTraceDescentExists tr htr f hX hS hf)
  let lineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}, Square[Y.toSchPseudofunctor; k, p; f, a] →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
      (P(E[k,hX,hY])).obj (descent f hX hS hf).data.line ≅ (descent p hY hT hp).data.line := by
    intro X S Y T f a k p sq hX hS hY hT hf hp
    exact Classical.choose (nodalTraceSquareComparison tr htr sq hX hS hY hT
      (descent f hX hS hf) (descent p hY hT hp) hf hp)
  have traceBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
    let D := (descent f hX hS hf).data
    let D' := (descent p hY hT hp).data
    let traceMap := nodalCartesianTraceBaseChange sq D.line D'.line
      (lineBaseChange sq hX hS hY hT hf hp).hom
    IsIso traceMap ∧ traceMap ≫ D'.trace =
      (L(E[a,hS,hT])).map D.trace ≫ etaleStructureSheafPullback a hS hT := by
    intro X S Y T f a k p sq hX hS hY hT hf hp
    exact (Classical.choose_spec (nodalTraceSquareComparison tr htr sq hX hS hY hT
      (descent f hX hS hf) (descent p hY hT hp) hf hp)).2
  have normalizedLineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]),
    (descent f hX hS hf).lineBaseChangeOnChart (descent p hY hT hp) sq
      (lineBaseChange sq hX hS hY hT hf hp) V outer := by
    intro X S Y T f a k p sq hX hS hY hT hf hp
    exact (Classical.choose_spec (nodalTraceSquareComparison tr htr sq hX hS hY hT
      (descent f hX hS hf) (descent p hY hT hp) hf hp)).1
  have sheafTraceBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
    IsRepresentableWith (HoldsViaSome @Flat) a →
    let D := (descent f hX hS hf).data
    let D' := (descent p hY hT hp).data
    let traceMap := nodalCartesianTraceBaseChange sq D.line D'.line
      (lineBaseChange sq hX hS hY hT hf hp).hom
    let sheafComparison := D.sheafPullbackComparison a hT
    let aE := E[a,hS,hT]
    let F := modulePullback (Oet[S]) (Oet[T]) aE
    letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) aE
    IsIso sheafComparison ∧
      sheafComparison ≫ F.map D.sheafTrace ≫ Functor.OplaxMonoidal.η F =
        (H₀[T]).map traceMap ≫ D'.sheafTrace := by
    intro X S Y T f a k p sq hX hS hY hT hf hp _
    exact nodalSheafTraceBaseChange sq hX hS hY hT (descent f hX hS hf)
      (descent p hY hT hp) (lineBaseChange sq hX hS hY hT hf hp)
      (traceBaseChange sq hX hS hY hT hf hp).2
  have hid := nodalTraceComparisonIdentity tr htr @descent @lineBaseChange @traceBaseChange @normalizedLineBaseChange
  have hpaste := @nodalTraceComparisonPasting tr htr @descent @lineBaseChange @traceBaseChange @normalizedLineBaseChange
  exact ⟨{
    descent := @descent
    closed := fun f a hX hS hT hf => nodalTraceSystemClosed f a hX hS hT hf
    lineBaseChange := @lineBaseChange
    traceBaseChange := @traceBaseChange
    normalizedLineBaseChange := @normalizedLineBaseChange
    sheafTraceBaseChange := @sheafTraceBaseChange
    lineIdentity := hid.1
    traceIdentity := hid.2
    pasting := @hpaste
    twoCell := nodalTraceComparisonTwoCell tr htr @descent @lineBaseChange @traceBaseChange @normalizedLineBaseChange
    sheafTracePasting := nodalSheafComparisonPasting tr htr @descent @lineBaseChange @traceBaseChange @normalizedLineBaseChange
      @sheafTraceBaseChange @hpaste }⟩

end HodgeAtoms
