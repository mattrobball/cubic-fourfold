module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.fibre_product_inverse_image_rep
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.etale_atlas_common_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.selected_affine_open_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private noncomputable def eqToBicatEquivU {F G : SchPseudofunctor.{u}} (h : F = G) :
    Bicategory.Equivalence F G :=
  h ▸ Bicategory.Equivalence.mkOfAdjointifyCounit (λ_ (𝟙 F)).symm (λ_ (𝟙 F))

private lemma eqToBicatEquivU_apply {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (h : P = Q)
    (S : Scheme.{u}) (u : P.obj (op S)) :
    ((eqToBicatEquivU (congrArg CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} h)).hom.app
      ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩ = ⟨⟨(eqToHom h).app (op S) u⟩⟩ := by
  subst h
  rfl

private lemma totalSpaceScheme_irreducibleSpace_of_field {F : Type u} [Field F]
    (M : FiniteLocallyFreeSheaf.{u} (Spec (CommRingCat.of F))) :
    IrreducibleSpace ((MorphismProperty.Over.forget _ _ (Spec (CommRingCat.of F))).obj
      ((totalSpaceScheme (Spec (CommRingCat.of F))).obj M)).left := by
  let S := Spec (CommRingCat.of F)
  obtain ⟨𝒰, h⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover M.obj).mp M.property
  let i := 𝒰.idx (default : S)
  let f : 𝒰.X i ⟶ S := 𝒰.f i
  obtain ⟨I, hI, ⟨e⟩⟩ := h i
  have hf_iso : IsIso f := isIso_of_isOpenImmersion_of_opensRange_eq_top f (by
    ext s
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨y, hy⟩ := 𝒰.covers (default : S)
      exact ⟨y, hy.trans (Subsingleton.elim _ s)⟩)
  let e' : (FiniteLocallyFreeSheaf.pullback f).obj M ≅ FiniteLocallyFreeSheaf.free (𝒰.X i) I :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f M) ≪≫ e ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj (𝒰.X i) I).symm)
  let isoBase : (baseChangeAffineSchemeOver f).obj ((totalSpaceScheme S).obj M) ≅
      affineSpaceOver (𝒰.X i) I :=
    ((totalSpaceSchemeBaseChangeIso f).app M).symm ≪≫
      (totalSpaceScheme (𝒰.X i)).mapIso e' ≪≫
      totalSpaceFreeIso (𝒰.X i) I
  have hpb_iso : IsIso (pullback.fst ((totalSpaceScheme S).obj M).hom f) :=
    (IsPullback.of_hasPullback ((totalSpaceScheme S).obj M).hom f).isIso_fst_of_isIso
  let e1 : ((MorphismProperty.Over.forget _ _ S).obj ((totalSpaceScheme S).obj M)).left ≅
      ((MorphismProperty.Over.forget _ _ (𝒰.X i)).obj
        ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme S).obj M))).left :=
    (asIso (pullback.fst ((totalSpaceScheme S).obj M).hom f)).symm
  let e2 : ((MorphismProperty.Over.forget _ _ (𝒰.X i)).obj
        ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme S).obj M))).left ≅
      𝔸(I; 𝒰.X i) :=
    (MorphismProperty.Over.forget _ _ (𝒰.X i) ⋙ Over.forget (𝒰.X i)).mapIso isoBase
  let e3 : 𝔸(I; 𝒰.X i) ≅ 𝔸(I; S) :=
    Iso.mk (AffineSpace.map I f) (AffineSpace.map I (inv f))
      (by rw [← AffineSpace.map_comp, IsIso.hom_inv_id, AffineSpace.map_id])
      (by rw [← AffineSpace.map_comp, IsIso.inv_hom_id, AffineSpace.map_id])
  let e4 : 𝔸(I; S) ≅ Spec (CommRingCat.of (MvPolynomial I F)) :=
    AffineSpace.SpecIso I (CommRingCat.of F)
  let eAll := e1 ≪≫ e2 ≪≫ e3 ≪≫ e4
  have hIrrPoly : IrreducibleSpace (Spec (CommRingCat.of (MvPolynomial I F))) := inferInstance
  exact (Scheme.Hom.homeomorph eAll.symm.hom).irreducibleSpace_iff.mp hIrrPoly

/-- The scheme-theoretic inverse image of an integral closed substack under a
vector-bundle projection over a field is an integral closed substack of the expected dimension. -/
@[blueprint "bundle_geometry_inverse_image_integral"]
theorem bundleGeometry_inverseImageIntegral (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (bundleTotalSpace hX.1 bundle).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (bundleTotalSpace hX.1 bundle) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (bundleTotalSpace hX.1 bundle))
    (hf : IsFlatMorphismDMStacks (bundleProj hX.1 bundle).left)
    (hr : IsPureRelativeDimensionDMStacks (bundleProj hX.1 bundle).left r) :
    let V : StackOver (Spec (CommRingCat.of K)) := bundleTotalSpace hX.1 bundle
    let π : StackOver.Hom V X := bundleProj hX.1 bundle
    ∀ W : IntegralClosedSubstack X,
      ∃ Z : IntegralClosedSubstack V,
        Z.W = W.W.inverseImage π.left ∧
        IsInverseImageComponent π W Z ∧
        Z.dimension = W.dimension + WithBot.some (r : ℕ∞) := by
  classical
  intro V π W
  let _ : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  let _ : W.W.objects.IsClosedUnderIsomorphisms := W.W.isClosedUnderIsomorphisms
  let Z_inv : ClosedSubstack V.X := W.W.inverseImage π.left
  let _ : Z_inv.objects.IsClosedUnderMapObj := Z_inv.isClosedUnderMapObj
  let _ : Z_inv.objects.IsClosedUnderIsomorphisms := Z_inv.isClosedUnderIsomorphisms
  have hZ_prop : Z_inv.objects.prop = (inverseImage bundle.proj W.W.objects).prop := by
    funext T x
    exact propext (W.W.mem_inverseImage_iff π.left T x)
  have hproj_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : Z_inv.toStack.toSchPseudofunctor.obj T),
      W.W.objects.prop T (((Z_inv.objects.ι.vcomp bundle.proj).app T).toFunctor.obj w) := fun T w =>
    (W.W.mem_inverseImage_iff π.left T w.obj).mp w.property
  let proj_W : StackInGroupoids.Hom Z_inv.toStack W.W.toStack :=
    W.W.lift (Z_inv.objects.ι.vcomp bundle.proj) hproj_mem
  have hzero_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : W.W.toStack.toSchPseudofunctor.obj T),
      Z_inv.objects.prop T (((W.W.objects.ι.vcomp bundle.zero).app T).toFunctor.obj w) := by
    intro T w
    exact (W.W.mem_inverseImage_iff π.left T _).mpr (by
      change W.W.objects.prop T (((bundle.zero.vcomp bundle.proj).app T).toFunctor.obj w.obj)
      rw [bundle.proj_zero]
      exact w.property)
  let zero_W : StackInGroupoids.Hom W.W.toStack Z_inv.toStack :=
    Z_inv.lift (W.W.objects.ι.vcomp bundle.zero) hzero_mem
  -- Helper: pull back `Z_inv.toStack → W.W.toStack` along any scheme morphism `q : schemeStack T ⟶ W.W.toStack`
  -- using `bundle_spaceRep`.
  have hpull_scheme : ∀ (T : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack T) W.W.toStack),
      let qX : StackInGroupoids.Hom (schemeStack T) X.X := q.vcomp W.W.objects.ι
      let x_T : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
        ⟨T, (qX.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
      let YObj := (MorphismProperty.Over.forget _ _ T).obj
        ((totalSpaceScheme T).obj (E.pullback x_T))
      ∃ (R : SpaceRep bundle.proj qX) (hSpace : R.space = yoneda.obj YObj.left)
        (hBase : eqToHom hSpace.symm ≫ R.toBase = yoneda.map YObj.hom)
        (p_Y : StackInGroupoids.Hom (schemeStack YObj.left) Z_inv.toStack),
        (IsRepresentableWith (HoldsViaSome @Etale) q →
          IsRepresentableWith (HoldsViaSome @Surjective) q →
          IsRepresentableWith (HoldsViaSome @Etale) p_Y ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p_Y) ∧
        (∀ y : YObj.left,
          StackPoints.ofScheme (p_Y.vcomp proj_W) y =
            StackPoints.ofScheme q (YObj.hom y)) ∧
        (∀ (L : Scheme.{u}) (hL : IsSpecOfField L)
          (z : Z_inv.toStack.toSchPseudofunctor.obj ⟨op L⟩)
          (i : L ⟶ T)
          (e : (bundle.proj.app ⟨op L⟩).toFunctor.obj z.obj ≅
            (qX.app ⟨op L⟩).toFunctor.obj ⟨⟨i⟩⟩),
          ∃ (s : L ⟶ YObj.left), s ≫ YObj.hom = i ∧
            Nonempty ((p_Y.app ⟨op L⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ z)) := by
    intro T q qX x_T YObj
    obtain ⟨R, hSpace, hBase⟩ := bundle_spaceRep bundle.toBundleTotalGeography T qX
    have h₁ : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (twoFibreProductStack bundle.proj qX).toSchPseudofunctor.obj S),
        Z_inv.objects.prop S
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} bundle.proj qX).app S).toFunctor.obj w) := by
      intro S w
      exact (W.W.mem_inverseImage_iff π.left S w.fst).mpr (by
        have _ := W.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms S
        exact (W.W.objects.prop S).prop_of_iso w.iso.symm ((q.app S).toFunctor.obj w.snd).property)
    let π_inv : (TauCeti.Stack.twoFiberProduct.{u + 1, u} bundle.proj qX).StrongTrans
        Z_inv.toStack.toSchPseudofunctor :=
      Z_inv.lift (show StackInGroupoids.Hom (twoFibreProductStack bundle.proj qX) V.X from
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} bundle.proj qX) h₁
    let eSpace : Bicategory.Equivalence (schemeStack YObj.left).toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      eqToBicatEquivU (congrArg CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} hSpace.symm)
    let p_Y : StackInGroupoids.Hom (schemeStack YObj.left) Z_inv.toStack :=
      eSpace.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp π_inv)
    refine ⟨R, hSpace, hBase, p_Y, ?_, ?_, ?_⟩
    · intro hqE hqS
      obtain ⟨_, hπE, hπS⟩ :=
        (twoFibreProduct_inverseImage_isRepresentableWith bundle.proj W.W).1 T q hqE hqS
      exact ⟨IsRepresentableWith.comp_equivalence eSpace
          (IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hπE),
        IsRepresentableWith.comp_equivalence eSpace
          (IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hπS)⟩
    · intro y
      let L := Spec (YObj.left.residueField y)
      let fy : L ⟶ YObj.left := YObj.left.fromSpecResidueField y
      let u0 : R.space.obj (op L) := (eqToHom hSpace.symm).app (op L) fy
      let z := (R.equiv (op L)).obj ⟨⟨u0⟩⟩
      have heS : (eSpace.hom.app ⟨op L⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ YObj.left)) from ⟨⟨fy⟩⟩) = ⟨⟨u0⟩⟩ :=
        eqToBicatEquivU_apply hSpace.symm L fy
      have hz_snd : z.snd.down.as = fy ≫ YObj.hom := by
        have h := congrArg (fun τ => τ.app (op L) fy) hBase
        exact h
      have hfst_obj : (((p_Y.vcomp proj_W).app ⟨op L⟩).toFunctor.obj ⟨⟨fy⟩⟩).obj =
          (bundle.proj.app ⟨op L⟩).toFunctor.obj z.fst := by
        change (bundle.proj.app ⟨op L⟩).toFunctor.obj
          ((R.equiv (op L)).obj ((eSpace.hom.app ⟨op L⟩).toFunctor.obj ⟨⟨fy⟩⟩)).fst = _
        rw [heS]
      let hy_res : L ⟶ Spec (T.residueField (YObj.hom y)) :=
        Spec.map (YObj.hom.residueFieldMap y)
      have hres_comm : hy_res ≫ T.fromSpecResidueField (YObj.hom y) = fy ≫ YObj.hom := by
        simp [hy_res, fy]
      have hschemeNat : ∀ {Z₀ : StackInGroupoids.{u}} {S₁ S₂ : Scheme.{u}}
          (φ : StackInGroupoids.Hom (schemeStack S₂) Z₀) (v : S₁ ⟶ S₂),
          (Z₀.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            ((φ.app ⟨op S₂⟩).toFunctor.obj ⟨⟨𝟙 S₂⟩⟩) ≅
          (φ.app ⟨op S₁⟩).toFunctor.obj ⟨⟨v⟩⟩ := fun {Z₀ S₁ S₂} φ v =>
        (Cat.Hom.toNatIso (φ.naturality v.op.toLoc)).symm.app ⟨⟨𝟙 S₂⟩⟩ ≪≫
          (φ.app ⟨op S₁⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun m : S₁ ⟶ S₂ => (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (S₁ ⟶ S₂))))
              (Category.comp_id v)))
      refine Quot.sound ⟨L, ⟨YObj.left.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 L, hy_res, ⟨?_⟩⟩
      let h1 := (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op L⟩)).app
        ((W.W.toStack.toSchPseudofunctor.map fy.op.toLoc).toFunctor.obj
          (((p_Y.vcomp proj_W).app ⟨op YObj.left⟩).toFunctor.obj ⟨⟨𝟙 YObj.left⟩⟩))
      let h2 := hschemeNat (p_Y.vcomp proj_W) fy
      let hmid : ((p_Y.vcomp proj_W).app ⟨op L⟩).toFunctor.obj ⟨⟨fy⟩⟩ ≅
          (q.app ⟨op L⟩).toFunctor.obj ⟨⟨hy_res ≫ T.fromSpecResidueField (YObj.hom y)⟩⟩ :=
        ObjectProperty.isoMk (W.W.objects.prop ⟨op L⟩)
          (eqToIso hfst_obj ≪≫ z.iso ≪≫
            (qX.app ⟨op L⟩).toFunctor.mapIso
              (eqToIso (by apply ULift.ext; apply Discrete.ext; exact hz_snd.trans hres_comm.symm)))
      let h5 := (hschemeNat q (hy_res ≫ T.fromSpecResidueField (YObj.hom y))).symm
      let h6 := (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
        (T.fromSpecResidueField (YObj.hom y)).op.toLoc hy_res.op.toLoc)).app
        ((q.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
      exact h1 ≪≫ h2 ≪≫ hmid ≪≫ h5 ≪≫ h6
    · intro L _hL z i e
      have _ : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
      let eR := (R.equiv (op L)).asEquivalence
      let c : CategoricalPullback (bundle.proj.app ⟨op L⟩).toFunctor (qX.app ⟨op L⟩).toFunctor :=
        ⟨z.obj, ⟨⟨i⟩⟩, e⟩
      let u0 : R.space.obj (op L) := (eR.inverse.obj c).down.as
      let s : L ⟶ YObj.left := (eqToHom hSpace).app (op L) u0
      have hu_eq : (eqToHom hSpace.symm).app (op L) s = u0 := by
        change (eqToHom hSpace ≫ eqToHom hSpace.symm).app (op L) u0 = u0
        rw [eqToHom_trans, eqToHom_refl]; rfl
      have heS : (eSpace.hom.app ⟨op L⟩).toFunctor.obj ⟨⟨s⟩⟩ = ⟨⟨u0⟩⟩ :=
        (eqToBicatEquivU_apply hSpace.symm L s).trans
          (congrArg (fun v : R.space.obj (op L) =>
            (⟨⟨v⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj (op L))))) hu_eq)
      let rc := eR.counitIso.app c
      have hs_hom : s ≫ YObj.hom = i := by
        have h1 : (yoneda.map YObj.hom).app (op L) s = R.toBase.app (op L) u0 :=
          (congrArg (fun τ => τ.app (op L) s) hBase).symm.trans (congrArg (R.toBase.app (op L)) hu_eq)
        have h2 : R.toBase.app (op L) u0 = i := hom_eq (yoneda.obj T) rc.hom.snd
        exact h1.trans h2
      refine ⟨s, hs_hom, ⟨?_⟩⟩
      have hobj : (p_Y.app ⟨op L⟩).toFunctor.obj ⟨⟨s⟩⟩ =
          ⟨((R.equiv (op L)).obj ⟨⟨u0⟩⟩).fst, h₁ ⟨op L⟩ ((R.equiv (op L)).obj ⟨⟨u0⟩⟩)⟩ := by
        apply ObjectProperty.FullSubcategory.ext
        change ((R.equiv (op L)).obj ((eSpace.hom.app ⟨op L⟩).toFunctor.obj ⟨⟨s⟩⟩)).fst = _
        rw [heS]
      exact eqToIso hobj ≪≫ ObjectProperty.isoMk (Z_inv.objects.prop ⟨op L⟩)
        (Iso.mk rc.hom.fst rc.inv.fst (congrArg CategoricalPullback.Hom.fst rc.hom_inv_id)
          (congrArg CategoricalPullback.Hom.fst rc.inv_hom_id))
  -- Step 1: Build an étale surjective reduced atlas `(YObj.left, p_Y)` of `Z_inv.toStack`!
  obtain ⟨U, p_U, hpUE, hpUS⟩ := W.etaleAtlas_exists
  obtain ⟨R_U, hSpace_U, hBase_U, p_Y, hpY_rep, hpY_pts, _⟩ := hpull_scheme U p_U
  obtain ⟨hpYE, hpYS⟩ := hpY_rep hpUE hpUS
  let p_UX : StackInGroupoids.Hom (schemeStack U) X.X := p_U.vcomp W.W.objects.ι
  let x_U : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
    ⟨U, (p_UX.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩
  let YObj := (MorphismProperty.Over.forget _ _ U).obj
    ((totalSpaceScheme U).obj (E.pullback x_U))
  have _ : IsReduced U := W.etaleAtlases_reduced U p_U hpUE hpUS
  have _ : SmoothOfRelativeDimension r YObj.hom :=
    totalSpaceScheme_smoothOfRelativeDimension (E.pullback x_U) (bundle.rank_eq x_U)
  have _ : Smooth YObj.hom := SmoothOfRelativeDimension.smooth r YObj.hom
  have hRedY : IsReduced YObj.left := YObj.hom.isReduced_of_smooth
  -- Step 2: Reducedness & constant Krull dimension for all étale surjective atlases of `Z_inv.toStack`.
  have etale_surj_isReduced_iff : ∀ {U₁ U₂ : Scheme.{u}} (g : U₁ ⟶ U₂) [Etale g] [Surjective g],
      IsReduced U₁ ↔ IsReduced U₂ := by
    intro U₁ U₂ g _ hgS
    constructor
    · intro _
      have : ∀ y : U₂, _root_.IsReduced (U₂.presheaf.stalk y) := fun y => by
        obtain ⟨x, rfl⟩ := hgS.surj y
        have := isReduced_stalk_of_isReduced U₁ x
        exact g.isReduced_stalk_of_flat x
      exact isReduced_of_isReduced_stalk U₂
    · intro _
      exact g.isReduced_of_smooth
  have hAtlasesRed : ∀ (A : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack A) Z_inv.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Surjective) q → IsReduced A := by
    intro A q hqE hqS
    obtain ⟨C, f₁, f₂, hf₁E, hf₁S, hf₂E, hf₂S⟩ := etaleAtlas_common_cover p_Y q hpYE hpYS hqE hqS
    exact (etale_surj_isReduced_iff f₂).mp ((etale_surj_isReduced_iff f₁).mpr hRedY)
  have hAtlasesDim : ∀ (A : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack A) Z_inv.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Surjective) q →
      topologicalKrullDim A = topologicalKrullDim YObj.left := by
    intro A q hqE hqS
    obtain ⟨C, f₁, f₂, hf₁E, hf₁S, hf₂E, hf₂S⟩ := etaleAtlas_common_cover p_Y q hpYE hpYS hqE hqS
    exact f₂.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite.symm.trans
      f₁.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
  -- Step 3: Irreducibility of `|Z_inv.toStack|` via open map + irreducible fibres over irreducible `|W.W.toStack|`.
  have hZ_irr :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z_inv.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology Z_inv.toStack
      IrreducibleSpace (dmFiniteTypeProperStacks.points Z_inv.toStack) := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z_inv.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z_inv.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
    let f_pt := Classical.choose (points_map_continuous proj_W)
    have hf_comp : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z_inv.toStack) (s : T),
        f_pt (StackPoints.ofScheme t s) = StackPoints.ofScheme (t.vcomp proj_W) s :=
      (Classical.choose_spec (points_map_continuous proj_W)).2
    have hW_ne : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) := inferInstance
    let z_pt := Classical.choose (points_map_continuous zero_W)
    have hZ_ne : Nonempty (dmFiniteTypeProperStacks.points Z_inv.toStack) :=
      ⟨z_pt (Classical.choice hW_ne)⟩
    have hpY_cont : Continuous (StackPoints.ofScheme p_Y) :=
      continuous_iSup_rng (i := YObj.left) (continuous_iSup_rng (i := p_Y) continuous_coinduced_rng)
    have hpY_sm : IsRepresentableWith (HoldsViaSome @Smooth) p_Y :=
      ⟨hpYE.1, hpYE.2.1, fun T a => (hpYE.2.2 T a).imp fun R hR => hR.imp fun π' hπ' => by
        have : Etale (yoneda.preimage (π'.a ≫ R.toBase)) := hπ'
        infer_instance⟩
    have hpY_surj : Function.Surjective (StackPoints.ofScheme p_Y) :=
      smoothAtlas_pointOfScheme_surjective Z_inv.toStack ⟨YObj.left, p_Y, hpY_sm, hpYS⟩
    have hpU_open : IsOpenMap (StackPoints.ofScheme p_U) := by
      refine etaleAtlas_isOpenMap p_U
        ⟨hpUE.1, hpUE.2.1, fun T a => (hpUE.2.2 T a).imp fun R hR => hR.imp fun π' hπ' => ?_⟩
      have : Etale (yoneda.preimage (π'.a ≫ R.toBase)) := hπ'
      exact ⟨inferInstance, inferInstance⟩
    have hY_open : IsOpenMap YObj.hom := by
      have : UniversallyOpen YObj.hom := UniversallyOpen.of_flat YObj.hom
      exact YObj.hom.isOpenMap
    have hf_open : IsOpenMap f_pt := by
      intro O hO
      have himg : f_pt '' O = StackPoints.ofScheme p_U '' (YObj.hom '' (StackPoints.ofScheme p_Y ⁻¹' O)) := by
        ext w
        constructor
        · rintro ⟨z, hzO, rfl⟩
          obtain ⟨y, rfl⟩ := hpY_surj z
          exact ⟨YObj.hom y, ⟨y, hzO, rfl⟩, ((hf_comp YObj.left p_Y y).trans (hpY_pts y)).symm⟩
        · rintro ⟨u, ⟨y, hyO, rfl⟩, rfl⟩
          exact ⟨StackPoints.ofScheme p_Y y, hyO, (hf_comp YObj.left p_Y y).trans (hpY_pts y)⟩
      rw [himg]
      exact hpU_open _ (hY_open _ (hO.preimage hpY_cont))
    have hpointTrans_ofScheme : ∀ {Z₀ : StackInGroupoids.{u}} (S : Scheme.{u}) (hS : IsSpecOfField S)
        (x₀ : Z₀.toSchPseudofunctor.obj ⟨op S⟩) (s : S),
        StackPoints.ofScheme (pointTrans Z₀.toSchPseudofunctor S x₀) s =
          Quot.mk _ ⟨S, hS, x₀⟩ := by
      intro Z₀ S hS x₀ s
      refine Quot.sound ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, S.fromSpecResidueField s, ⟨?_⟩⟩
      let h1 := (Cat.Hom.toNatIso (Z₀.toSchPseudofunctor.mapId ⟨op (Spec (S.residueField s))⟩)).app
        ((Z₀.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
          (((pointTrans Z₀.toSchPseudofunctor S x₀).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩))
      exact h1 ≪≫ (Z₀.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Z₀.toSchPseudofunctor.mapId ⟨op S⟩)).app x₀)
    have hf_fib_irr : ∀ x : dmFiniteTypeProperStacks.points W.W.toStack,
        IsIrreducible (f_pt ⁻¹' {x}) := by
      intro x
      refine Quot.inductionOn x fun a => ?_
      obtain ⟨F, hF, ⟨eSF⟩⟩ := a.isSpecOfField
      let _ : Field F := hF.toField
      let SF := Spec (CommRingCat.of F)
      let x_F : W.W.toStack.toSchPseudofunctor.obj ⟨op SF⟩ :=
        (W.W.toStack.toSchPseudofunctor.map eSF.inv.op.toLoc).toFunctor.obj a.x
      let q_F : StackInGroupoids.Hom (schemeStack SF) W.W.toStack :=
        pointTrans W.W.toStack.toSchPseudofunctor SF x_F
      have hqF_pt : ∀ s : SF, StackPoints.ofScheme q_F s = Quot.mk _ a := by
        intro s
        have h1 := hpointTrans_ofScheme SF ⟨F, hF, ⟨Iso.refl _⟩⟩ x_F s
        refine h1.trans (Quot.sound ⟨SF, ⟨F, hF, ⟨Iso.refl _⟩⟩, 𝟙 SF, eSF.inv, ⟨?_⟩⟩)
        exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op SF⟩)).app x_F
      obtain ⟨R_F, hSpace_F, hBase_F, p_YF, _, hpYF_pts, hpYF_lift⟩ := hpull_scheme SF q_F
      let q_FX : StackInGroupoids.Hom (schemeStack SF) X.X := q_F.vcomp W.W.objects.ι
      let x_FX : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
        ⟨SF, (q_FX.app ⟨op SF⟩).toFunctor.obj ⟨⟨𝟙 SF⟩⟩⟩
      let Y_F := (MorphismProperty.Over.forget _ _ SF).obj
        ((totalSpaceScheme SF).obj (E.pullback x_FX))
      have hIrrYF : IrreducibleSpace Y_F.left :=
        totalSpaceScheme_irreducibleSpace_of_field (E.pullback x_FX)
      have hpYF_cont : Continuous (StackPoints.ofScheme p_YF) :=
        continuous_iSup_rng (i := Y_F.left) (continuous_iSup_rng (i := p_YF) continuous_coinduced_rng)
      have hfib_eq : f_pt ⁻¹' {Quot.mk _ a} = Set.range (StackPoints.ofScheme p_YF) := by
        ext z
        constructor
        · intro hz
          refine Quot.inductionOn z (fun b hb => ?_) hz
          obtain ⟨K_b, hKb, ⟨eKb⟩⟩ := b.isSpecOfField
          let _ : Field K_b := hKb.toField
          let sb : b.S := eKb.inv (IsLocalRing.closedPoint K_b)
          let t_b : StackInGroupoids.Hom (schemeStack b.S) Z_inv.toStack :=
            pointTrans Z_inv.toStack.toSchPseudofunctor b.S b.x
          have htb : StackPoints.ofScheme t_b sb = Quot.mk _ b :=
            hpointTrans_ofScheme b.S b.isSpecOfField b.x sb
          have hEqW : StackPoints.ofScheme (t_b.vcomp proj_W) sb =
              StackPoints.ofScheme q_F default := by
            rw [← hf_comp b.S t_b sb, htb, hqF_pt default]
            exact hb
          obtain ⟨L, hL, i_b, i_F, ⟨eW⟩⟩ := stackPoints_exact.mp hEqW
          let fb : L ⟶ b.S := i_b ≫ b.S.fromSpecResidueField sb
          let fF : L ⟶ SF := i_F ≫ SF.fromSpecResidueField default
          have hschemeNat : ∀ {Z₀ : StackInGroupoids.{u}} {S₁ S₂ : Scheme.{u}}
              (φ : StackInGroupoids.Hom (schemeStack S₂) Z₀) (v : S₁ ⟶ S₂),
              (Z₀.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
                ((φ.app ⟨op S₂⟩).toFunctor.obj ⟨⟨𝟙 S₂⟩⟩) ≅
              (φ.app ⟨op S₁⟩).toFunctor.obj ⟨⟨v⟩⟩ := fun {Z₀ S₁ S₂} φ v =>
            (Cat.Hom.toNatIso (φ.naturality v.op.toLoc)).symm.app ⟨⟨𝟙 S₂⟩⟩ ≪≫
              (φ.app ⟨op S₁⟩).toFunctor.mapIso
                (eqToIso (congrArg (fun m : S₁ ⟶ S₂ => (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (S₁ ⟶ S₂))))
                  (Category.comp_id v)))
          let zL : Z_inv.toStack.toSchPseudofunctor.obj ⟨op L⟩ :=
            (t_b.app ⟨op L⟩).toFunctor.obj ⟨⟨fb⟩⟩
          have heX : (bundle.proj.app ⟨op L⟩).toFunctor.obj zL.obj ≅
              (q_FX.app ⟨op L⟩).toFunctor.obj ⟨⟨fF⟩⟩ := by
            let e1 : ((t_b.vcomp proj_W).app ⟨op L⟩).toFunctor.obj ⟨⟨fb⟩⟩ ≅
                (q_F.app ⟨op L⟩).toFunctor.obj ⟨⟨fF⟩⟩ :=
              (hschemeNat (t_b.vcomp proj_W) fb).symm ≪≫
                (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
                  (b.S.fromSpecResidueField sb).op.toLoc i_b.op.toLoc)).app _ ≪≫
                eW ≪≫
                (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
                  (SF.fromSpecResidueField default).op.toLoc i_F.op.toLoc)).symm.app _ ≪≫
                hschemeNat q_F fF
            exact (ObjectProperty.ι (W.W.objects.prop ⟨op L⟩)).mapIso e1
          obtain ⟨s, _, ⟨eZ⟩⟩ := hpYF_lift L hL zL fF heX
          have ⟨K_L, hKL, ⟨eKL⟩⟩ := hL
          let _ : Field K_L := hKL.toField
          let l₀ : L := eKL.inv (IsLocalRing.closedPoint K_L)
          refine ⟨s l₀, ?_⟩
          have hresL : ∃ k : L ⟶ Spec (Y_F.left.residueField (s l₀)),
              k ≫ Y_F.left.fromSpecResidueField (s l₀) = s := by
            have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
              K_L Y_F.left (eKL.inv ≫ s)
            have hs_eq : (eKL.inv ≫ s) (IsLocalRing.closedPoint K_L) = s l₀ :=
              Scheme.Hom.comp_apply eKL.inv s (IsLocalRing.closedPoint K_L)
            have hgen : ∀ (p : Y_F.left),
                (eKL.inv ≫ s) (IsLocalRing.closedPoint K_L) = p →
                ∃ k : L ⟶ Spec (Y_F.left.residueField p),
                  k ≫ Y_F.left.fromSpecResidueField p = s := by
              rintro _ rfl
              exact ⟨eKL.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
            exact hgen (s l₀) hs_eq
          obtain ⟨k, hk⟩ := hresL
          rw [← htb]
          refine Quot.sound ⟨L, hL, k, i_b, ⟨?_⟩⟩
          refine (Cat.Hom.toNatIso (Z_inv.toStack.toSchPseudofunctor.mapComp
              (Y_F.left.fromSpecResidueField (s l₀)).op.toLoc k.op.toLoc)).symm.app _ ≪≫
            eqToIso (congrArg (fun m : L ⟶ Y_F.left =>
              (Z_inv.toStack.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj
                ((p_YF.app ⟨op Y_F.left⟩).toFunctor.obj ⟨⟨𝟙 Y_F.left⟩⟩)) hk) ≪≫
            hschemeNat p_YF s ≪≫
            eZ ≪≫
            (hschemeNat t_b fb).symm ≪≫
            (Cat.Hom.toNatIso (Z_inv.toStack.toSchPseudofunctor.mapComp
              (b.S.fromSpecResidueField sb).op.toLoc i_b.op.toLoc)).app _
        · rintro ⟨y, rfl⟩
          change f_pt (StackPoints.ofScheme p_YF y) = Quot.mk _ a
          rw [hf_comp Y_F.left p_YF y, hpYF_pts y, hqF_pt (Y_F.hom y)]
      erw [hfib_eq, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (X := Y_F.left)).image _ hpYF_cont.continuousOn
    refine @IrreducibleSpace.mk _ _ ⟨fun O₁ O₂ hO₁ hO₂ h1ne h2ne => ?_⟩ hZ_ne
    have h1ne' : O₁.Nonempty := by simpa using h1ne
    have h2ne' : O₂.Nonempty := by simpa using h2ne
    have hW1 : IsOpen (f_pt '' O₁) := hf_open O₁ hO₁
    have hW2 : IsOpen (f_pt '' O₂) := hf_open O₂ hO₂
    obtain ⟨x, _, ⟨y₁, hy₁O, hy₁x⟩, ⟨y₂, hy₂O, hy₂x⟩⟩ :=
      PreirreducibleSpace.isPreirreducible_univ (f_pt '' O₁) (f_pt '' O₂) hW1 hW2
        (by simpa using h1ne'.image f_pt) (by simpa using h2ne'.image f_pt)
    obtain ⟨z, _, hz1, hz2⟩ := (hf_fib_irr x).isPreirreducible O₁ O₂ hO₁ hO₂
      ⟨y₁, hy₁x, hy₁O⟩ ⟨y₂, hy₂x, hy₂O⟩
    exact ⟨z, Set.mem_univ _, hz1, hz2⟩
  -- Step 4: Assemble `Z : IntegralClosedSubstack V` and compute `Z.dimension` via `flat_pullback_dimension_over_field`.
  let Z : IntegralClosedSubstack V :=
    { isSeparated := hV.2.1
      isFiniteType := hV.2.2
      isDeligneMumford := hV.1
      W := Z_inv
      irreducible := hZ_irr
      etaleAtlas_exists := ⟨YObj.left, p_Y, hpYE, hpYS⟩
      etaleAtlases_reduced := hAtlasesRed
      dimension := topologicalKrullDim YObj.left
      dimension_eq_atlas := hAtlasesDim }
  have hcomp : IsInverseImageComponent π W Z := by
    refine ⟨(isContainedInInverseImage_iff _ _ _).mpr (le_of_eq hZ_prop), fun Z' hZ' _ => ?_⟩
    change Z'.W.objects.prop ≤ Z_inv.objects.prop
    rw [hZ_prop]
    exact (isContainedInInverseImage_iff _ _ _).mp hZ'
  have hWfin : ∃ m : ℕ, W.dimension = WithBot.some (m : ℕ∞) := by
    let A := (selectedCoarseDenseAffineOpen X W).2.2.1
    obtain ⟨hAff, hNe, _⟩ := selectedCoarseDenseAffineOpen_properties X W
    obtain ⟨s, hs⟩ := selectedAffineOpenFiniteType X W
    have hDimA : topologicalKrullDim A = W.dimension := coarseDenseAffineDimension X W
    have _ : IsAffine A := hAff
    have _ : Nonempty A := hNe
    have _ : LocallyOfFiniteType s := hs
    have hNeTop : topologicalKrullDim A ≠ ⊤ :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType s
    have hNeBot : topologicalKrullDim A ≠ ⊥ := by
      have hIrrNe : Nonempty (TopologicalSpace.IrreducibleCloseds A) :=
        ⟨⟨closure {Classical.choice hNe}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact Order.krullDim_ne_bot_iff.mpr hIrrNe
    rw [hDimA] at hNeTop hNeBot
    cases hD : W.dimension with
    | bot => exact False.elim (hNeBot hD)
    | coe x =>
      cases x with
      | top => exact False.elim (hNeTop hD)
      | coe m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := hWfin
  have hk0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  have hWk : W.dimension = WithBot.some (Int.toNat (m : ℤ) : ℕ∞) := by
    rw [hm, Int.toNat_natCast]
  have hZeq : Z.dimension = WithBot.some (Int.toNat ((m : ℤ) + (r : ℤ)) : ℕ∞) :=
    flat_pullback_dimension_over_field K hV hX π hf r hr (m : ℤ) W hWk hk0 Z hcomp
  have hZdim : Z.dimension = W.dimension + WithBot.some (r : ℕ∞) := by
    rw [hZeq, hm]
    have hnat : Int.toNat ((m : ℤ) + (r : ℤ)) = m + r := by omega
    rw [hnat]
    simp
  exact ⟨Z, rfl, hcomp, hZdim⟩

end HodgeAtoms.Stack
