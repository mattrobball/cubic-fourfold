module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_smooth_atlas_derived_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_direct_image_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.dm_affine_scheme_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Invertibility of the comparison only depends on the 2-isomorphism class of the
base change. -/
private theorem isIso_comparison_of_cell
    {X S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g k : StackInGroupoids.Hom T S)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := T.toSchPseudofunctor) (G := S.toSchPseudofunctor)) g k)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (Stack.twoFibreProductStack f g))
    (hV : IsDeligneMumford (Stack.twoFibreProductStack f k))
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X))))
    (hk : IsIso ((Stack.dmDerivedBaseChangeComparison f k hX hS hT hV).app A)) :
    IsIso ((Stack.dmDerivedBaseChangeComparison f g hX hS hT hP).app A) := by
  obtain ⟨e, v, w, he⟩ := Stack.dmDerivedBaseChange_twoMorphism f g k c hX hS hT hP hV
  haveI := Stack.dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence e hV hP
  rw [← he A]
  haveI := hk
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
  · infer_instance
  · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
    · exact hk
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · exact mateEquivAppIsIsoOfIsEquivalence _ _ _ _
      · infer_instance

/-- The middle map of a pasted square is invertible when all the other maps are. -/
private theorem isIso_of_pasting {C : Type*} [Category* C] {a b c d e z : C}
    {e1 : a ⟶ b} {o : b ⟶ c} {m : c ⟶ d} {e2 : d ⟶ e} {x : a ⟶ z} {y : z ⟶ e}
    (h : e1 ≫ o ≫ m ≫ e2 = x ≫ y) (h1 : IsIso e1) (hm : IsIso m) (h2 : IsIso e2)
    (hx : IsIso x) (hy : IsIso y) : IsIso o := by
  have hl : IsIso (e1 ≫ o ≫ m ≫ e2) := h ▸ inferInstance
  have h3 : IsIso (o ≫ m ≫ e2) := IsIso.of_isIso_comp_left e1 _
  have h4 : IsIso (m ≫ e2) := inferInstance
  exact IsIso.of_isIso_comp_right o (m ≫ e2)

/-- In a pasted diagram, the two successive comparisons being invertible forces the
composite comparison to be invertible. -/
private theorem isIso_comparison_comp
    {X S T U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S) (h : StackInGroupoids.Hom U T)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford (Stack.twoFibreProductStack f g))
    (hQ : IsDeligneMumford (Stack.twoFibreProductStack
      (X := Stack.twoFibreProductStack f g) (Y := T) (Z := U)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) h))
    (hV : IsDeligneMumford (Stack.twoFibreProductStack f (h.vcomp g)))
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X))))
    (h1 : IsIso ((Stack.dmDerivedBaseChangeComparison f g hX hS hT hP).app A))
    (h2 : IsIso ((Stack.dmDerivedBaseChangeComparison
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (Stack.twoFibreProductStack f g) T) h hP hT hU hQ).app
      ((ringedToposTotalLeftPullback.{u + 1} _ _
        (Stack.inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP)).obj A))) :
    IsIso ((Stack.dmDerivedBaseChangeComparison f (h.vcomp g) hX hS hU hV).app A) := by
  obtain ⟨c, hc⟩ := Stack.dmDerivedBaseChange_pasting f g h hX hS hT hU hP hQ hV
  haveI := Stack.dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV hQ
  refine isIso_of_pasting (hc A) inferInstance (mateEquivAppIsIsoOfIsEquivalence _ _ _ _)
    inferInstance ?_ h2
  haveI := h1
  infer_instance

/-- In a pasted diagram, the composite comparison and the second comparison being
invertible force the pullback of the first comparison to be invertible. -/
private theorem isIso_map_comparison
    {X S T U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S) (h : StackInGroupoids.Hom U T)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford (Stack.twoFibreProductStack f g))
    (hQ : IsDeligneMumford (Stack.twoFibreProductStack
      (X := Stack.twoFibreProductStack f g) (Y := T) (Z := U)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) h))
    (hV : IsDeligneMumford (Stack.twoFibreProductStack f (h.vcomp g)))
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X))))
    (h1 : IsIso ((Stack.dmDerivedBaseChangeComparison f (h.vcomp g) hX hS hU hV).app A))
    (h2 : IsIso ((Stack.dmDerivedBaseChangeComparison
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (Stack.twoFibreProductStack f g) T) h hP hT hU hQ).app
      ((ringedToposTotalLeftPullback.{u + 1} _ _
        (Stack.inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP)).obj A))) :
    IsIso ((ringedToposTotalLeftPullback.{u + 1} _ _
      (Stack.inducedEtaleRingedToposMorphism h hT hU)).map
        ((Stack.dmDerivedBaseChangeComparison f g hX hS hT hP).app A)) := by
  obtain ⟨c, hc⟩ := Stack.dmDerivedBaseChange_pasting f g h hX hS hT hU hP hQ hV
  haveI := Stack.dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV hQ
  have hcA := hc A
  haveI := h1
  haveI := h2
  refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_ hcA.symm
  · exact h2
  · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
    · infer_instance
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · exact h1
      · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
        · exact mateEquivAppIsIsoOfIsEquivalence _ _ _ _
        · infer_instance

/-- Flat base change for a morphism represented by affine schemes, stated for the
comparison of the canonical 2-fibre square. -/
private theorem isIso_affine_comparison
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (Stack.twoFibreProductStack f g))
    (hf : Stack.IsRepresentableWith Stack.affineOverTest.{u} f)
    (hg : IsFlatMorphismDMStacks g)
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X))))
    (hA : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(X))) i).obj A).IsQuasicoherent) :
    IsIso ((Stack.dmDerivedBaseChangeComparison f g hX hS hT hP).app A) := by
  -- étale atlases of `S` and of `T ×_S S₀`
  obtain ⟨S₀, s, hsEt, hsSurj⟩ := hS.exists_etale_atlas
  have hS₀ : IsDeligneMumford (schemeStack S₀) :=
    Stack.algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S₀)
  have hT₀ : IsDeligneMumford (Stack.twoFibreProductStack g s) :=
    Stack.dmStackFibreProduct_isDeligneMumford g s hT hS hS₀
  obtain ⟨Z, p, hpEt, hpSurj⟩ := hT₀.exists_etale_atlas
  have hZ : IsDeligneMumford (schemeStack Z) :=
    Stack.algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)
  let aZ : StackInGroupoids.Hom (schemeStack Z) T :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g s)
  let z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S₀) :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g s)
  have hz : Flat (yoneda.preimage
      (Stack.homOfStrongTrans (X := yoneda.obj Z) (Y := yoneda.obj S₀) z)) :=
    hg.flat_of_test_atlas S₀ s Z p hpEt hpSurj
  have haEt : Stack.IsRepresentableWith (Stack.HoldsViaSome @Etale) aZ :=
    Stack.compositionRepresentableEtale _ _ hpEt
      (Stack.twoFiberProductFst_isRepresentableWith_gen g s T.isGroupoid
        (schemeStack S₀).isGroupoid hsEt)
  have haSurj : Stack.IsRepresentableWith (Stack.HoldsViaSome @Surjective) aZ :=
    Stack.compositionRepresentableSurjective _ _ hpEt hpSurj
      (Stack.twoFiberProductFst_isRepresentableWith_gen g s T.isGroupoid
        (schemeStack S₀).isGroupoid hsSurj)
  have hfTrue : Stack.IsRepresentableWith (fun _ _ _ => True) f :=
    ⟨hf.1, hf.2.1, fun V v => let ⟨R, _⟩ := hf.2.2 V v; ⟨R, trivial⟩⟩
  -- base change along the atlas of `S`
  have hX₀ : IsDeligneMumford (Stack.twoFibreProductStack f s) :=
    Stack.dmStackFibreProduct_isDeligneMumford f s hX hS hS₀
  have hsBC : IsIso ((Stack.dmDerivedBaseChangeComparison f s hX hS hS₀ hX₀).app A) :=
    Stack.dmEtaleBaseChange f s hX hS hS₀ hX₀ hfTrue hsEt A
  have hQ₁ : IsDeligneMumford (Stack.twoFibreProductStack
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s :
        StackInGroupoids.Hom (Stack.twoFibreProductStack f s) (schemeStack S₀)) z) :=
    Stack.dmStackFibreProduct_isDeligneMumford _ z hX₀ hS₀ hZ
  have hzBC := Stack.dmAffineSchemeBaseChange
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s :
        StackInGroupoids.Hom (Stack.twoFibreProductStack f s) (schemeStack S₀)) z hX₀ hS₀ hZ hQ₁
    (Stack.affineRepresentable_snd f s hf) hz
    ((ringedToposTotalLeftPullback.{u + 1} _ _
      (Stack.inducedEtaleRingedToposMorphism
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f s) hX hX₀)).obj A)
    (by
      have h := Stack.stacksTag08F4DerivedPullbackQcoh
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f s) hX hX₀ A hA
      exact h)
  have hV₁ : IsDeligneMumford (Stack.twoFibreProductStack f (z.vcomp s)) :=
    Stack.dmStackFibreProduct_isDeligneMumford f _ hX hS hZ
  have hzs := isIso_comparison_comp f s z hX hS hS₀ hZ hX₀ hQ₁ hV₁ A hsBC hzBC
  have hV₂ : IsDeligneMumford (Stack.twoFibreProductStack f (aZ.vcomp g)) :=
    Stack.dmStackFibreProduct_isDeligneMumford f _ hX hS hZ
  have hag : IsIso ((Stack.dmDerivedBaseChangeComparison f (aZ.vcomp g) hX hS hZ hV₂).app A) :=
    isIso_comparison_of_cell f (aZ.vcomp g) (z.vcomp s)
      (Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p
          (Stack.twoFibreProductComm.{u, u + 1} g s) ≪≫
        (Pseudofunctor.StrongTrans.associator _ _ _).symm)
      hX hS hZ hV₂ hV₁ A hzs
  -- base change along the atlas of `T`
  have hQ₂ : IsDeligneMumford (Stack.twoFibreProductStack
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (Stack.twoFibreProductStack f g) T) aZ) :=
    Stack.dmStackFibreProduct_isDeligneMumford _ aZ hP hT hZ
  have hqTrue : Stack.IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (Stack.twoFibreProductStack f g) T) := by
    have hq := Stack.affineRepresentable_snd f g hf
    exact ⟨hq.1, hq.2.1, fun V v => let ⟨R, _⟩ := hq.2.2 V v; ⟨R, trivial⟩⟩
  have haBC := Stack.dmEtaleBaseChange
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (Stack.twoFibreProductStack f g) T) aZ hP hT hZ hQ₂ hqTrue haEt
    ((ringedToposTotalLeftPullback.{u + 1} _ _
      (Stack.inducedEtaleRingedToposMorphism
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP)).obj A)
  have key := isIso_map_comparison f g aZ hX hS hT hZ hP hQ₂ hV₂ A hag haBC
  -- conservativity of the pullback to the atlas of `T`
  have haSmooth : Stack.IsRepresentableWith (Stack.HoldsViaSome @Smooth) aZ := by
    refine ⟨haEt.1, haEt.2.1, fun V v => ?_⟩
    obtain ⟨R, hR⟩ := haEt.2.2 V v
    refine ⟨R, ?_⟩
    rw [Stack.holdsViaSome_iff_exists] at hR ⊢
    obtain ⟨π, hπ⟩ := hR
    refine ⟨π, ?_⟩
    haveI := hπ
    infer_instance
  let atlasT : Stack.SmoothAtlas T.toSchPseudofunctor :=
    { U := Z, map := aZ, isSmooth := haSmooth, isSurjective := haSurj }
  have hAdditive : ∀ {Y Y' : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y' Y)
      (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y'),
      (moduleDirectImage (Stack.inducedEtaleRingedToposMorphism h hY hY')).Additive := by
    intro Y Y' h hY hY'
    letI : (modulePullback _ _ (Stack.inducedEtaleRingedToposMorphism h hY hY')).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _
        (Stack.inducedEtaleRingedToposMorphism h hY hY')).choose
    exact (modulePullbackDirectImageAdjunction _ _
      (Stack.inducedEtaleRingedToposMorphism h hY hY')).right_adjoint_additive
  haveI := hAdditive f hS hX
  haveI := hAdditive (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
    StackInGroupoids.Hom (Stack.twoFibreProductStack f g) T) hT hP
  have hSrc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(T))) i).obj
      ((ringedToposTotalLeftPullback.{u + 1} _ _ (Stack.inducedEtaleRingedToposMorphism g hS hT)).obj
        ((unboundedTotalDirectImage (Stack.inducedEtaleRingedToposMorphism f hS hX)).obj
          A))).IsQuasicoherent := by
    intro i
    have hR := Stack.dmDirectImage_homology_isQuasicoherent f hX hS
      (Stack.affineRepresentable_qcSeparated f hf) (Stack.affineRepresentable_scheme f hf) A hA
    have h := Stack.stacksTag08F4DerivedPullbackQcoh g hS hT _ hR i
    exact h
  have hTgt : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(T))) i).obj
      ((unboundedTotalDirectImage (Stack.inducedEtaleRingedToposMorphism
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (Stack.twoFibreProductStack f g) T) hT hP)).obj
        ((ringedToposTotalLeftPullback.{u + 1} _ _
          (Stack.inducedEtaleRingedToposMorphism
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP)).obj
          A))).IsQuasicoherent := by
    have hLa : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (O(Stack.twoFibreProductStack f g))) i).obj
        ((ringedToposTotalLeftPullback.{u + 1} _ _
          (Stack.inducedEtaleRingedToposMorphism
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP)).obj
          A)).IsQuasicoherent := by
      intro i
      have h := Stack.stacksTag08F4DerivedPullbackQcoh
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP A hA i
      exact h
    exact Stack.dmDirectImage_homology_isQuasicoherent _ hP hT
      (Stack.affineRepresentable_qcSeparated _ (Stack.affineRepresentable_snd f g hf))
      (Stack.affineRepresentable_scheme _ (Stack.affineRepresentable_snd f g hf)) _ hLa
  exact Stack.dmSmoothAtlasDerivedPullbackConservative hT atlasT hSrc hTgt _
    (by rw [dmStackDerivedPullback_eq]; exact key)

/-- The base-change mate on a quasi-coherent complex for a representable affine morphism and a flat base change. -/
@[blueprint "dm_affine_flat_base_change"]
theorem dmAffineFlatBaseChange {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hf : IsRepresentableWith (fun {F _} v =>
      ∃ (V : Scheme.{u}) (i : yoneda.obj V ≅ F), IsAffineHom (yoneda.preimage (i.hom ≫ v))) f) (hg : IsFlatMorphismDMStacks g)
    (A : DerivedCategory (DifferentialStackModules X)) (hA : IsDmSmallQcoh hX A) :
    let P := twoFibreProductStack f g
    let hP : IsDeligneMumford P := dmStackFibreProduct_isDeligneMumford f g hX hS hT
    let a : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let b : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    IsIso ((dmDerivedBaseChangeComparisonOfCell (Y := P) f g a b (twoFibreProductComm.{u, u + 1} f g)
      hX hS hP hT (dmDerivedPullbackCompIso (Z := P) g b hS hT hP)
      (dmDerivedPullbackCompIso (Z := P) f a hS hX hP)).app A) := by
  intro P hP a b
  have hcanonical : dmDerivedBaseChangeComparisonOfCell (Y := P) f g a b
      (twoFibreProductComm.{u, u + 1} f g) hX hS hP hT
      (dmDerivedPullbackCompIso (Z := P) g b hS hT hP)
      (dmDerivedPullbackCompIso (Z := P) f a hS hX hP) =
      Stack.dmDerivedBaseChangeComparison f g hX hS hT hP := by
    obtain ⟨-, -, -, -, -, -, -, hcomp⟩ :=
      Stack.dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
    rw [Stack.dmDerivedBaseChangeComparison_eq, hcomp, hcomp]
  rw [hcanonical]
  exact isIso_affine_comparison f g hX hS hT hP hf hg A ((isDmSmallQcoh_iff hX A).mp hA)

end HodgeAtoms
