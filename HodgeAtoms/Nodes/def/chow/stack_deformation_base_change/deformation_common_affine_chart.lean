module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
import HodgeAtoms.Nodes.«def».chow.deformation_space.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.Algebra.Category.Ring.Constructions
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import Mathlib.AlgebraicGeometry.Morphisms.Flat
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Ideal.extendedReesAlgebra Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

private noncomputable def deformationSpaceTopChartIso {X : Scheme.{u}} [IsAffine X]
    (I : X.IdealSheafData) :
    Spec (CommRingCat.of
      (extendedReesAlgebra (I.ideal ⟨⊤, isAffineOpen_top X⟩))) ≅
      (Scheme.IdealSheafData.deformationSpace I).left := by
  classical
  let H := Scheme.IdealSheafData.extReesStructureMap_coequifibered I
  let E := Scheme.AffineZariskiSite.relativeGluingData H
  let W : X.AffineZariskiSite := ⟨⊤, isAffineOpen_top X⟩
  change E.cover.X W ≅ E.glued
  have hrange : (E.cover.f W).opensRange = ⊤ := by
    rw [← Scheme.AffineZariskiSite.relativeGluingData_toBase_preimage H W]
    change E.toBase ⁻¹ᵁ (⊤ : X.Opens) = ⊤
    exact Scheme.Hom.preimage_top E.toBase
  letI : IsOpenImmersion (E.cover.f W) :=
    Scheme.AffineZariskiSite.isOpenImmersion_relativeGluingData_cover_f H W
  letI : IsIso (E.cover.f W) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top (E.cover.f W) hrange
  exact asIso (E.cover.f W)

/-- An affine chart of the deformation in the inverse-exponent convention. -/
private theorem affineDeformationChart {X B : Scheme.{u}} [IsAffine X] (b : X ⟶ B)
    (H : X.IdealSheafData) (I : Ideal Γ(X, ⊤)) (h : H.ideal ⟨⊤, isAffineOpen_top X⟩ = I) :
    let A := ↥I.extendedReesAlgebra
    let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) A))
    let D := Scheme.IdealSheafData.deformationSpace H
    ∃ e : Spec (CommRingCat.of A) ≅ D.left,
      e.hom ≫ D.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X) = f ≫ X.isoSpec.inv ∧
      e.hom ≫ D.hom ≫ AffineSpace.map PUnit.{u + 1} b =
        AffineSpace.homOfVector (f ≫ X.isoSpec.inv ≫ b)
          (fun _ => (Scheme.ΓSpecIso (CommRingCat.of A)).inv (tInv I)) := by
  subst I
  let W : X.AffineZariskiSite := ⟨⊤, isAffineOpen_top X⟩
  let J := H.ideal ⟨⊤, isAffineOpen_top X⟩
  let E := extendedReesAlgebra.invertEquiv J
  let φ := E.toRingEquiv.toCommRingCatIso
  let e := Scheme.Spec.mapIso φ.op ≪≫ deformationSpaceTopChartIso H
  let D := Scheme.IdealSheafData.deformationSpace H
  let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) J.extendedReesAlgebra))
  have hbase : e.hom ≫ D.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X) = f ≫ X.isoSpec.inv := by
    have hx : (deformationSpaceTopChartIso H).hom ≫ D.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X) =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (extendedReesAlgebra J))) ≫
          (isAffineOpen_top X).fromSpec := by
      have h' := Scheme.IdealSheafData.deformationSpace_chart_base H W
      exact h'.trans (Category.assoc _ _ _)
    change (Spec.map φ.hom ≫ (deformationSpaceTopChartIso H).hom) ≫ _ = _
    rw [Category.assoc, hx, IsAffineOpen.fromSpec_top, ← Spec.map_comp_assoc]
    exact congrArg (fun g => Spec.map g ≫ X.isoSpec.inv)
      (CommRingCat.hom_ext (RingHom.ext fun x => E.commutes x))
  refine ⟨e, hbase, ?_⟩
  apply AffineSpace.hom_ext
  · rw [AffineSpace.homOfVector_over, Category.assoc, Category.assoc, AffineSpace.map_over,
      ← Category.assoc D.hom, ← Category.assoc, hbase, Category.assoc]
  · intro i
    rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.coord,
      ← AffineSpace.toSpecMvPolyIntEquiv_comp, Category.assoc, Category.assoc,
      AffineSpace.map_toSpecMvPoly]
    have hp : e.hom ≫ D.hom ≫ AffineSpace.toSpecMvPoly PUnit.{u + 1} X =
        Spec.map (Scheme.IdealSheafData.extReesParam H W ≫ φ.hom) := by
      change (Spec.map φ.hom ≫ (deformationSpaceTopChartIso H).hom) ≫ _ = _
      rw [Category.assoc]
      erw [Spec.map_comp]
      exact congrArg (fun g => Spec.map φ.hom ≫ g)
        (Scheme.IdealSheafData.deformationSpace_chart_parameter H W)
    rw [hp, AffineSpace.toSpecMvPolyIntEquiv_apply, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    refine congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of J.extendedReesAlgebra)).inv z) ?_
    let t : extendedReesAlgebra J := (Scheme.IdealSheafData.extReesParam H W).hom (MvPolynomial.X i)
    change E t = tInv J
    apply Subtype.ext
    have ht : (t : LaurentPolynomial Γ(X, ⊤)) = LaurentPolynomial.T 1 :=
      Scheme.IdealSheafData.extReesParam_X H W i
    simpa only [Subalgebra.val_apply, ht, LaurentPolynomial.invert_T, coe_tInv] using
      extendedReesAlgebra.invertEquiv_apply J t

private theorem onAffineAtlas {X B : Scheme.{u}} [IsAffine X] (b : X ⟶ B)
    {Z Y : StackInGroupoids.{u}} {p : StackInGroupoids.Hom Y Z}
    {v : StackInGroupoids.Hom (schemeStack X) Z}
    (t : StackInGroupoids.Hom Y (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (H : X.IdealSheafData) (I : Ideal Γ(X, ⊤)) (h : H.ideal ⟨⊤, isAffineOpen_top X⟩ = I)
    (a : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace H).left) Y)
    (ha : IsTwoCartesian a (schemeStackMap ((Scheme.IdealSheafData.deformationSpace H).hom ≫
      (𝔸(PUnit.{u + 1}; X) ↘ X))) p v)
    (ht : a.vcomp t = schemeStackMap ((Scheme.IdealSheafData.deformationSpace H).hom ≫
      AffineSpace.map PUnit.{u + 1} b)) :
    let A := ↥I.extendedReesAlgebra
    let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) A))
    ∃ i : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of A))) Y,
      IsTwoCartesian i (schemeStackMap f) p ((schemeStackMap X.isoSpec.inv).vcomp v) ∧
      i.vcomp t = schemeStackMap (AffineSpace.homOfVector (f ≫ X.isoSpec.inv ≫ b)
        (fun _ => (Scheme.ΓSpecIso (CommRingCat.of A)).inv (tInv I))) := by
  obtain ⟨e, he, he'⟩ := affineDeformationChart b H I h
  have hp := IsPullback.of_horiz_isIso ⟨he⟩
  refine ⟨(schemeStackMap e.hom).vcomp a, isTwoCartesian_paste_left ha
    (schemePullbackIsTwoCartesian hp) rfl rfl, ?_⟩
  rw [← he', schemeStackMap_comp_eq, ← ht]
  exact strongTrans_eq_of_pt (P := yoneda.obj _) (fun _ _ => rfl)

private theorem parameterNaturality {R S : CommRingCat.{u}} {B : Scheme.{u}}
    (k : R ⟶ S) (g : Spec R ⟶ B) (x : R) :
    Spec.map k ≫ AffineSpace.homOfVector (n := PUnit.{u + 1}) g
      (fun _ => (Scheme.ΓSpecIso R).inv x) =
      AffineSpace.homOfVector (Spec.map k ≫ g) (fun _ => (Scheme.ΓSpecIso S).inv (k x)) := by
  rw [AffineSpace.comp_homOfVector]
  apply congrArg (AffineSpace.homOfVector _)
  funext i
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality k).symm) x

private theorem scalarExtensionChart {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {B : Scheme.{u}} (s : Spec (CommRingCat.of R) ⟶ B)
    {Z Y : StackInGroupoids.{u}} {p : StackInGroupoids.Hom Y Z}
    {v : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of R))) Z}
    (t : StackInGroupoids.Hom Y (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (I : Ideal R)
    (a : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of I.extendedReesAlgebra))) Y)
    (ha : IsTwoCartesian a (schemeStackMap (Spec.map (CommRingCat.ofHom
      (algebraMap R I.extendedReesAlgebra)))) p v)
    (ht : a.vcomp t = schemeStackMap (AffineSpace.homOfVector
      (Spec.map (CommRingCat.ofHom (algebraMap R I.extendedReesAlgebra)) ≫ s)
      (fun _ => (Scheme.ΓSpecIso (CommRingCat.of I.extendedReesAlgebra)).inv (tInv I)))) :
    let C := S ⊗[R] I.extendedReesAlgebra
    let f := Spec.map (CommRingCat.ofHom (algebraMap S C))
    let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
    ∃ j : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of C))) Y,
      IsTwoCartesian j (schemeStackMap f) p ((schemeStackMap g).vcomp v) ∧
      j.vcomp t = schemeStackMap (AffineSpace.homOfVector (f ≫ g ≫ s)
        (fun _ => (Scheme.ΓSpecIso (CommRingCat.of C)).inv (1 ⊗ₜ[R] tInv I))) := by
  let C := S ⊗[R] I.extendedReesAlgebra
  let k : CommRingCat.of I.extendedReesAlgebra ⟶ CommRingCat.of C :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hp : IsPullback (Spec.map k) (Spec.map (CommRingCat.ofHom (algebraMap S C)))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.extendedReesAlgebra)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    (CommRingCat.isPushout_tensorProduct R S I.extendedReesAlgebra).op.map Scheme.Spec
  refine ⟨(schemeStackMap (Spec.map k)).vcomp a, isTwoCartesian_paste_left ha
    (schemePullbackIsTwoCartesian hp) rfl rfl, ?_⟩
  refine Eq.trans (b := (schemeStackMap (Spec.map k)).vcomp (a.vcomp t))
    (strongTrans_eq_of_pt (P := yoneda.obj _) (fun _ _ => rfl)) ?_
  rw [ht, ← schemeStackMap_comp_eq, parameterNaturality, ← Category.assoc, hp.w,
    Category.assoc]
  rfl

open CategoryTheory.Limits.CategoricalPullback
open Stacks.CategoryTheory.Limits.CategoricalPullback

/-- Cancel the canonical square after lifting the outer rectangle. -/
private theorem liftComparison {A S X Y Z : Type (u + 1)}
    [Category.{u} A] [Category.{u} S] [Category.{u} X] [Category.{u} Y] [Category.{u} Z]
    (U : A ⥤ S) (V : S ⥤ X) (P : X ⥤ Z) (D : Y ⥤ Z) (T : S ⥤ Z)
    (L : A ⥤ Limits.CategoricalPullback P D)
    (η : L ⋙ π₁ P D ≅ U ⋙ V) (δ : V ⋙ P ≅ T)
    (α : (L ⋙ π₂ P D) ⋙ D ≅ U ⋙ T)
    (h : (squareComparison (L ⋙ π₂ P D) U D T α).IsEquivalence)
    (hc : ∀ x, (L.obj x).iso.inv ≫ P.map (η.hom.app x) =
      α.hom.app x ≫ δ.inv.app (U.obj x)) :
    (squareComparison L U (π₁ P D) V η).IsEquivalence := by
  let β : π₂ P D ⋙ D ≅ π₁ P D ⋙ P :=
    NatIso.ofComponents (fun x => x.iso.symm) (fun {_ _} f => f.w')
  have hβ : (squareComparison (π₂ P D) (π₁ P D) D P β).IsEquivalence := by
    have e : swap P D = squareComparison (π₂ P D) (π₁ P D) D P β :=
      Functor.hext (fun x => swap_obj P D x) (fun _ _ f => swap_map_heq P D f)
    rw [← e]
    infer_instance
  apply (isEquivalence_squareComparison_paste_iff L U (π₁ P D) V η (π₂ P D) D P β).mp
  refine (isEquivalence_squareComparison_iff_of_transfer (L ⋙ π₂ P D) U D T α
    U D (V ⋙ P) (pasteFiller L U (π₁ P D) V η (π₂ P D) D P β)
    (𝟭 S) (𝟭 Z) (Iso.refl U) (Iso.refl D) δ ?_).mp h
  intro x
  change (L.obj x).iso.inv ≫ P.map (η.hom.app x) =
    𝟙 _ ≫ α.hom.app x ≫ δ.inv.app (U.obj x) ≫ (V ⋙ P).map (𝟙 _)
  erw [hc, (V ⋙ P).map_id, Category.comp_id, Category.id_comp]

private theorem liftToProduct {A S X Y Z : StackInGroupoids.{u}}
    {U : StackInGroupoids.Hom A S} {V : StackInGroupoids.Hom S X}
    {P : StackInGroupoids.Hom X Z} {D : StackInGroupoids.Hom Y Z}
    {T : StackInGroupoids.Hom S Z} {F : StackInGroupoids.Hom A Y}
    (h : IsTwoCartesian F U D T)
    (δ : @Iso (S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (V.vcomp P) T)
    {B : Scheme.{u}} (t : StackInGroupoids.Hom Y (schemeStack B)) :
    ∃ j : StackInGroupoids.Hom A (twoFibreProductStack P D),
      IsTwoCartesian j U (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} P D) V ∧
      j.vcomp ((TauCeti.Stack.twoFiberProduct.snd.{u+1,u} P D).vcomp t) = F.vcomp t := by
  obtain ⟨α, hα⟩ := h.exists_lift_isEquivalence
  let γ := Pseudofunctor.StrongTrans.associator U V P ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U δ ≪≫ α.symm
  let j := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} P D (U.vcomp V) F γ
  let η := TauCeti.Stack.twoFiberProduct.liftCompFst.{u+1,u} P D (U.vcomp V) F γ
  refine ⟨j, ⟨{
    isGroupoidValued_source := (twoFibreProductStack P D).isGroupoid
    isGroupoidValued_target := X.isGroupoid
    isGroupoidValued_base := S.isGroupoid
    apex := A.toSchPseudofunctor
    fst := j
    snd := U
    comm := η
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
  · let c : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨b⟩
    refine liftComparison (U.app c).toFunctor (V.app c).toFunctor (P.app c).toFunctor
      (D.app c).toFunctor (T.app c).toFunctor (j.app c).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η c))
      (Cat.Hom.toNatIso (Iso.mk (δ.hom.as.app c) (δ.inv.as.app c)
        (congrArg (fun m => m.as.app c) δ.hom_inv_id)
        (congrArg (fun m => m.as.app c) δ.inv_hom_id)))
      (Cat.Hom.toNatIso (Iso.mk (α.hom.as.app c) (α.inv.as.app c)
        (congrArg (fun m => m.as.app c) α.hom_inv_id)
        (congrArg (fun m => m.as.app c) α.inv_hom_id))) (hα b) ?_
    intro x
    have hη : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η c)).hom.app x =
        𝟙 ((V.app c).toFunctor.obj ((U.app c).toFunctor.obj x)) := by
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    erw [hη]
    change (((α.hom.as.app c).toNatTrans.app x ≫
      (δ.inv.as.app c).toNatTrans.app ((U.app c).toFunctor.obj x)) ≫ 𝟙 _) ≫
        (P.app c).toFunctor.map (𝟙 _) = _
    erw [(P.app c).toFunctor.map_id, Category.comp_id, Category.comp_id]
    rfl
  · apply strongTrans_eq_of_pt
    intro L x
    rfl

private theorem schemeMapOfTrans {X Y : Scheme.{u}}
    (f : StackInGroupoids.Hom (schemeStack X) (schemeStack Y)) :
    schemeStackMap (yoneda.preimage (homOfStrongTrans f)) = f := by
  rw [schemeStackMap_def, yoneda.map_preimage]
  obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap f
  rw [hα]
  have h : homOfStrongTrans (Pseudofunctor.ofPresheafMap α) = α := by
    ext c x
    rfl
  rw [h]

/-- On a common affine atlas the two spaces are given separately by the
extended Rees algebra of the extended ideal and the scalar extension of
the original algebra. No comparison of the spaces is assumed. -/
@[blueprint "deformation_common_affine_chart"]
theorem deformation_commonAffineChart {K : Type u} [Field K]
    {W W₁ Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    (sq : IsTwoCartesian q.left w₁.left w.left p.left)
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁) :
    ∃ (R S : Type u) (_ : CommRing R) (_ : CommRing S) (_ : Algebra R S)
      (I : Ideal R) (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of K))
      (v : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of S))) Z₁.X),
      v.vcomp Z₁.toBase = schemeStackMap s ∧
      IsRepresentableWith (HoldsViaSome @Etale) v ∧
      IsRepresentableWith (HoldsViaSome @Surjective) v ∧
      (IsFlatMorphismDMStacks p.left → Module.Flat R S) ∧
      let J := I.map (algebraMap R S)
      let A := ↥J.extendedReesAlgebra
      let C := S ⊗[R] I.extendedReesAlgebra
      let P := StackOver.twoFibreProduct p D.projection
      let tP := (StackOver.twoFibreProductSnd p D.projection).left.vcomp D.parameter
      ∃ (i : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of A))) D₁.total.X)
        (j : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of C))) P.X),
        IsTwoCartesian i (schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap S A))))
          D₁.projection.left v ∧
        IsTwoCartesian j (schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap S C))))
          (StackOver.twoFibreProductFst p D.projection).left v ∧
        i.vcomp D₁.parameter = schemeStackMap (AffineSpace.homOfVector
          (Spec.map (CommRingCat.ofHom (algebraMap S A)) ≫ s)
          (fun _ => (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).inv (tInv J))) ∧
        j.vcomp tP = schemeStackMap (AffineSpace.homOfVector
          (Spec.map (CommRingCat.ofHom (algebraMap S C)) ≫ s)
          (fun _ => (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of C)).inv
            (1 ⊗ₜ[R] tInv I))) := by
  classical
  let B : Scheme.{u} := Spec (CommRingCat.of K)
  obtain ⟨U₀, a₀, hU₀aff, hU₀lft, ha₀Et, ha₀Surj⟩ :=
    exists_affine_etale_atlas Z hZ.1 hZ.2.2
  let Z₀ : StackOver B := ⟨schemeStack U₀.left, schemeStackMap U₀.hom⟩
  have hU₀good : IsSeparatedDMFiniteType Z₀ := by
    dsimp [IsSeparatedDMFiniteType]
    exact schemeStackOver_dm_ft U₀
  have hP₀good : IsSeparatedDMFiniteType (StackOver.twoFibreProduct p a₀) := by
    dsimp [IsSeparatedDMFiniteType]
    exact twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian
      hZ hU₀good hZ₁ a₀ p
  obtain ⟨U₁, a₁, hU₁aff, hU₁lft, ha₁Et, ha₁Surj⟩ :=
    exists_affine_etale_atlas (StackOver.twoFibreProduct p a₀)
      hP₀good.1 hP₀good.2.2
  have hfstEt : IsRepresentableWith (HoldsViaSome @Etale)
      (StackOver.twoFibreProductFst p a₀).left :=
    isRepresentableEtale_twoFiberProduct_fst ha₀Et Z₁.X.isGroupoid p.left
  have hfstSurj : IsRepresentableWith (HoldsViaSome @Surjective)
      (StackOver.twoFibreProductFst p a₀).left :=
    twoFiberProductFst_isRepresentableWith_gen p.left a₀.left Z₁.X.isGroupoid
      (schemeStack U₀.left).isGroupoid ha₀Surj
  let v₀ : StackInGroupoids.Hom (schemeStack U₁.left) Z₁.X :=
    a₁.left.vcomp (StackOver.twoFibreProductFst p a₀).left
  have hv₀Et : IsRepresentableWith (HoldsViaSome @Etale) v₀ :=
    compositionRepresentableEtale a₁.left (StackOver.twoFibreProductFst p a₀).left
      ha₁Et hfstEt
  have hv₀Surj : IsRepresentableWith (HoldsViaSome @Surjective) v₀ :=
    compositionRepresentableSurjective a₁.left (StackOver.twoFibreProductFst p a₀).left
      ha₁Et ha₁Surj hfstSurj
  let R : Type u := Γ(U₀.left, ⊤)
  let S : Type u := Γ(U₁.left, ⊤)
  let ρ : U₁.left ⟶ U₀.left :=
    yoneda.preimage (homOfStrongTrans
      (a₁.left.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left a₀.left)))
  let : Algebra R S := ρ.appTop.hom.toAlgebra
  let s : Spec (CommRingCat.of S) ⟶ B := U₁.left.isoSpec.inv ≫ U₁.hom
  let U₁Stack : StackOver B := ⟨schemeStack U₁.left, schemeStackMap U₁.hom⟩
  let SStack : StackOver B := ⟨schemeStack (Spec (CommRingCat.of S)), schemeStackMap s⟩
  let eOver : StackOver.Hom SStack U₁Stack :=
    CategoryTheory.Over.homMk (schemeStackMap U₁.left.isoSpec.inv) (by
      change (schemeStackMap U₁.left.isoSpec.inv).vcomp (schemeStackMap U₁.hom) =
        schemeStackMap s
      rw [← schemeStackMap_comp_eq])
  let t₁ : StackOver.Hom U₁Stack Z₁ :=
    CategoryTheory.Over.homMk
      (a₁.left.vcomp (StackOver.twoFibreProductFst p a₀).left) (by
        change (a₁.left ≫ (StackOver.twoFibreProductFst p a₀).left) ≫ Z₁.toBase =
          U₁Stack.toBase
        have hfst : (StackOver.twoFibreProductFst p a₀).left ≫ Z₁.toBase =
            (StackOver.twoFibreProduct p a₀).toBase := by
          exact CategoryTheory.Over.w (StackOver.twoFibreProductFst p a₀)
        have ha₁ : a₁.left ≫ (StackOver.twoFibreProduct p a₀).toBase = U₁Stack.toBase := by
          exact CategoryTheory.Over.w a₁
        exact Eq.trans (Category.assoc _ _ _)
          (Eq.trans (congrArg (fun g => a₁.left ≫ g) hfst) ha₁))
  let vOver : StackOver.Hom SStack Z₁ :=
    CategoryTheory.Over.homMk (eOver.left.vcomp t₁.left) (by
      change (eOver.left ≫ t₁.left) ≫ Z₁.toBase = SStack.toBase
      have ht₁ : t₁.left ≫ Z₁.toBase = U₁Stack.toBase := by
        exact CategoryTheory.Over.w t₁
      have heOver : eOver.left ≫ U₁Stack.toBase = SStack.toBase := by
        exact CategoryTheory.Over.w eOver
      exact Eq.trans (Category.assoc _ _ _)
        (Eq.trans (congrArg (fun g => eOver.left ≫ g) ht₁) heOver))
  let v : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of S))) Z₁.X := vOver.left
  have hvbase : v.vcomp Z₁.toBase = schemeStackMap s := CategoryTheory.Over.w vOver
  have hisoEt : IsRepresentableWith (HoldsViaSome @Etale)
      (schemeStackMap U₁.left.isoSpec.inv) :=
    schemeMap_isRepresentableWith _ (by infer_instance)
  have hisoSurj : IsRepresentableWith (HoldsViaSome @Surjective)
      (schemeStackMap U₁.left.isoSpec.inv) :=
    schemeMap_isRepresentableWith _ (by infer_instance)
  have hvEt : IsRepresentableWith (HoldsViaSome @Etale) v :=
    compositionRepresentableEtale (schemeStackMap U₁.left.isoSpec.inv) v₀ hisoEt hv₀Et
  have hvSurj : IsRepresentableWith (HoldsViaSome @Surjective) v :=
    compositionRepresentableSurjective (schemeStackMap U₁.left.isoSpec.inv) v₀
      hisoEt hisoSurj hv₀Surj
  have hflatRS : IsFlatMorphismDMStacks p.left → Module.Flat R S := by
    intro hp
    let : IsAffine U₀.left := hU₀aff
    let : IsAffine U₁.left := hU₁aff
    have hρflat : Flat ρ := hp U₀.left a₀.left U₁.left a₁.left ha₁Et ha₁Surj
    exact ρ.flat_appTop
  obtain ⟨U₀W, i₀, j₀, hi₀, hcart₀⟩ :=
    exists_scheme_closed_chart w.left D.centreClosed a₀.left
  let : AlgebraicGeometry.IsClosedImmersion i₀ := hi₀
  obtain ⟨aD, haDcart, haDparam⟩ := D.chart U₀ a₀ ha₀Et U₀W i₀ j₀ hcart₀
  obtain ⟨U₁W, i₁, j₁, hi₁, hcart₁⟩ :=
    exists_scheme_closed_chart w₁.left D₁.centreClosed t₁.left
  let : AlgebraicGeometry.IsClosedImmersion i₁ := hi₁
  obtain ⟨aD₁, haD₁cart, haD₁param⟩ := D₁.chart U₁ t₁ hv₀Et U₁W i₁ j₁ hcart₁
  let I : Ideal R := i₀.ker.ideal ⟨⊤, isAffineOpen_top U₀.left⟩
  let J := I.map (algebraMap R S)
  have hρ : schemeStackMap ρ = a₁.left.vcomp (StackOver.twoFibreProductSnd p a₀).left :=
    schemeMapOfTrans _
  have hb : ρ ≫ U₀.hom = U₁.hom := by
    have h : schemeStackMap (ρ ≫ U₀.hom) = schemeStackMap U₁.hom := by
      rw [schemeStackMap_comp_eq, hρ]
      exact CategoryTheory.Over.w (a₁ ≫ StackOver.twoFibreProductSnd p a₀)
    have h' := congrArg (fun m => ((m.app ⟨op U₁.left⟩).toFunctor.obj
      ⟨⟨𝟙 U₁.left⟩⟩).down.as) h
    change 𝟙 U₁.left ≫ ρ ≫ U₀.hom = 𝟙 U₁.left ≫ U₁.hom at h'
    simpa only [Category.id_comp] using h'
  let δ : @Iso ((schemeStack U₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (t₁.left.vcomp p.left)
        ((schemeStackMap ρ).vcomp a₀.left) := by
    rw [hρ]
    exact Pseudofunctor.StrongTrans.associator a₁.left
        (StackOver.twoFibreProductFst p a₀).left p.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a₁.left
        (TauCeti.Stack.twoFiberProduct.iso.{u+1,u} p.left a₀.left) ≪≫
      (Pseudofunctor.StrongTrans.associator a₁.left
        (StackOver.twoFibreProductSnd p a₀).left a₀.left).symm
  have hJ : i₁.ker.ideal ⟨⊤, isAffineOpen_top U₁.left⟩ = J := by
    rw [centreIdeal sq hcart₀ hcart₁ ρ δ]
    exact Stacks.IdealSheaf.ideal_comap_top_of_isAffine i₀.ker ρ
  obtain ⟨i, hi, hi'⟩ := onAffineAtlas U₁.hom D₁.parameter i₁.ker J hJ aD₁ haD₁cart haD₁param
  obtain ⟨a, ha, ha'⟩ := onAffineAtlas U₀.hom D.parameter i₀.ker I rfl aD haDcart haDparam
  obtain ⟨c, hc, hc'⟩ := scalarExtensionChart (S := S) (U₀.left.isoSpec.inv ≫ U₀.hom)
    D.parameter I a ha ha'
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have hg : g ≫ U₀.left.isoSpec.inv = U₁.left.isoSpec.inv ≫ ρ :=
    Scheme.isoSpec_inv_naturality ρ
  have hs : g ≫ U₀.left.isoSpec.inv ≫ U₀.hom = s := by
    rw [← Category.assoc, hg, Category.assoc, hb]
  let δ' : @Iso ((schemeStack (Spec (CommRingCat.of S))).toSchPseudofunctor ⟶
      Z.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (v.vcomp p.left)
        ((schemeStackMap g).vcomp ((schemeStackMap U₀.left.isoSpec.inv).vcomp a₀.left)) := by
    refine Pseudofunctor.StrongTrans.associator eOver.left t₁.left p.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) eOver.left δ ≪≫
      (Pseudofunctor.StrongTrans.associator eOver.left (schemeStackMap ρ) a₀.left).symm ≪≫
      ?_ ≪≫ Pseudofunctor.StrongTrans.associator (schemeStackMap g)
        (schemeStackMap U₀.left.isoSpec.inv) a₀.left
    refine Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso ?_) a₀.left
    change (schemeStackMap U₁.left.isoSpec.inv).vcomp (schemeStackMap ρ) =
      (schemeStackMap g).vcomp (schemeStackMap U₀.left.isoSpec.inv)
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hg]
  obtain ⟨j, hj, hj'⟩ := liftToProduct (P := p.left) (V := v) hc δ' D.parameter
  refine ⟨R, S, inferInstance, inferInstance, inferInstance, I, s, v, hvbase, hvEt, hvSurj,
    hflatRS, i, j, hi, hj, hi', hj'.trans ?_⟩
  rw [hs] at hc'
  exact hc'

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- The extended Rees chart with the given affine coordinates and inverse parameter. -/
theorem towerReesChart {B : Scheme.{0}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) {R : Type} [CommRing R] (b : Spec (.of R) ⟶ B)
    (v : StackInGroupoids.Hom (schemeStack (Spec (.of R))) Z.X)
    (hv : v.vcomp Z.toBase = schemeStackMap b)
    (het : IsRepresentableWith (HoldsViaSome @Etale) v)
    {U : Scheme.{0}} (d : U ⟶ Spec (.of R)) [AlgebraicGeometry.IsClosedImmersion d]
    (j : StackInGroupoids.Hom (schemeStack U) W.X)
    (sq : IsTwoCartesian j (schemeStackMap d) w.left v)
    (J : Ideal R) (ej : (d.ker.ideal ⟨⊤, isAffineOpen_top _⟩).map
      (Scheme.ΓSpecIso (.of R)).hom.hom = J) :
    let A := ↥J.extendedReesAlgebra
    let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
    ∃ i : StackInGroupoids.Hom (schemeStack (Spec (.of A))) D.total.X,
      IsTwoCartesian i (schemeStackMap f) D.projection.left v ∧
      i.vcomp D.parameter = schemeStackMap (AffineSpace.homOfVector (f ≫ b)
        (fun _ => (Scheme.ΓSpecIso (.of A)).inv (tInv J))) := by
  intro A f
  let T := Spec (.of R)
  let I := d.ker.ideal ⟨⊤, isAffineOpen_top _⟩
  let φ := (Scheme.ΓSpecIso (.of R)).hom
  let t : StackOver.Hom (schemeOverStack (Over.mk b)) Z := Over.homMk v hv
  obtain ⟨a, ha, ht⟩ := D.chart (Over.mk b) t het U d j sq
  obtain ⟨e, he, hp⟩ := affineDeformationChart b d.ker I rfl
  obtain ⟨k, hk, hkt⟩ := exists_extendedRees_isPullback φ
    (Flat.SpecMap_iff.mp (inferInstanceAs (Flat (Spec.map φ)))) I J ej.symm
  have hr : Spec.map φ ≫ T.isoSpec.inv = 𝟙 T := by
    unfold φ
    rw [SpecMap_ΓSpecIso_hom]
    exact T.isoSpec.hom_inv_id
  have hpb := hk.paste_horiz (IsPullback.of_horiz_isIso ⟨he⟩)
  rw [hr] at hpb
  refine ⟨(schemeStackMap (Spec.map k ≫ e.hom)).vcomp a, ?_, ?_⟩
  · have c := isTwoCartesian_paste_left ha (schemePullbackIsTwoCartesian hpb) rfl rfl
    rw [schemeStackMap_id_eq] at c
    exact isTwoCartesian_of_iso_bottom (Pseudofunctor.StrongTrans.leftUnitor v) c
  · refine Eq.trans (b := (schemeStackMap (Spec.map k ≫ e.hom)).vcomp (a.vcomp D.parameter))
      (strongTrans_eq_of_pt (P := yoneda.obj _) (fun _ _ => rfl)) ?_
    rw [ht, ← schemeStackMap_comp_eq, Category.assoc]
    change schemeStackMap (Spec.map k ≫ e.hom ≫ _ ≫ AffineSpace.map PUnit.{1} b) = _
    rw [hp, parameterNaturality, ← Category.assoc, hk.w, Category.assoc,
      ← Category.assoc (Spec.map φ), hr, Category.id_comp, hkt]
end HodgeAtoms.Stack
