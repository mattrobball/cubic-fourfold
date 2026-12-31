module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_smooth_atlas_derived_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The DM derived base-change comparison for `f` and `k` at a complex `E` is invertible when it
is invertible after an étale atlas `s` of the base and a morphism `z` of schemes lying over an
étale atlas `aZ` of the source of `k`, and both sides have quasi-coherent cohomology. -/
theorem dmDerivedBaseChange_isIso_of_atlas
    {X S : StackInGroupoids.{u}} {W S0 Z : Scheme.{u}}
    (f : StackInGroupoids.Hom X S) (k : StackInGroupoids.Hom (schemeStack W) S)
    (s : StackInGroupoids.Hom (schemeStack S0) S)
    (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S0))
    (aZ : StackInGroupoids.Hom (schemeStack Z) (schemeStack W))
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Z).toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (aZ.vcomp k) (z.vcomp s))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hW : IsDeligneMumford (schemeStack W)) (hS0 : IsDeligneMumford (schemeStack S0))
    (hZ : IsDeligneMumford (schemeStack Z))
    (hV : IsDeligneMumford (twoFibreProductStack f k))
    (hX0 : IsDeligneMumford (twoFibreProductStack f s))
    (hfTrue : IsRepresentableWith (fun _ _ _ => True) f)
    (hsEt : IsRepresentableWith (HoldsViaSome @Etale) s)
    (haEt : IsRepresentableWith (HoldsViaSome @Etale) aZ)
    (haSurj : IsRepresentableWith (HoldsViaSome @Surjective) aZ)
    [(Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive]
    [(Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k :
        StackInGroupoids.Hom (twoFibreProductStack f k) (schemeStack W)) hW hV)).Additive]
    (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (hzBC : IsIso ((dmDerivedBaseChangeComparison
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s :
          StackInGroupoids.Hom (twoFibreProductStack f s) (schemeStack S0)) z
        hX0 hS0 hZ (dmStackFibreProduct_isDeligneMumford _ z hX0 hS0 hZ)).app
        ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f s) hX hX0)).obj E)))
    (hSrc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(schemeStack W))) i).obj
      ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism k hS hW)).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj E))).IsQuasicoherent)
    (hTgt : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(schemeStack W))) i).obj
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k :
            StackInGroupoids.Hom (twoFibreProductStack f k) (schemeStack W)) hW hV)).obj
        ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k) hX hV)).obj E))).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f k hX hS hW hV).app E) := by
  -- A local helper for the pasting step: the middle map of a pasted square is invertible
  -- when all the other maps are.
  have isIso_of_pasting : ∀ {C : Type (u + 2)} [Category.{u + 1, u + 2} C] {a b c d e z : C}
      {e1 : a ⟶ b} {o : b ⟶ c} {m : c ⟶ d} {e2 : d ⟶ e} {x : a ⟶ z} {y : z ⟶ e},
      e1 ≫ o ≫ m ≫ e2 = x ≫ y → IsIso e1 → IsIso m → IsIso e2 →
        IsIso x → IsIso y → IsIso o := by
    intro C _ a b c d e z e1 o m e2 x y h h1 hm h2 hx hy
    have hl : IsIso (e1 ≫ o ≫ m ≫ e2) := h ▸ inferInstance
    have h3 : IsIso (o ≫ m ≫ e2) := IsIso.of_isIso_comp_left e1 _
    have h4 : IsIso (m ≫ e2) := inferInstance
    exact IsIso.of_isIso_comp_right o (m ≫ e2)
  have hsBC : IsIso ((dmDerivedBaseChangeComparison f s hX hS hS0 hX0).app E) :=
    dmEtaleBaseChange f s hX hS hS0 hX0 hfTrue hsEt E
  have hQ1 : IsDeligneMumford (twoFibreProductStack
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s :
        StackInGroupoids.Hom (twoFibreProductStack f s) (schemeStack S0)) z) :=
    dmStackFibreProduct_isDeligneMumford _ z hX0 hS0 hZ
  -- Pasting over the atlas `s` of `S`: comparison for `f` and `z ∘ s`.
  have hV1 : IsDeligneMumford (twoFibreProductStack f (z.vcomp s)) :=
    dmStackFibreProduct_isDeligneMumford f _ hX hS hZ
  have hzs : IsIso ((dmDerivedBaseChangeComparison f (z.vcomp s) hX hS hZ hV1).app E) := by
    obtain ⟨c, hc⟩ := dmDerivedBaseChange_pasting f s z hX hS hS0 hZ hX0 hQ1 hV1
    have := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV1 hQ1
    refine isIso_of_pasting (hc E) inferInstance
      (mateEquivAppIsIsoOfIsEquivalence _ _ _ _) inferInstance ?_ hzBC
    have := hsBC
    infer_instance
  -- Transport along the 2-isomorphism between `aZ ∘ k` and `z ∘ s`.
  have hV2 : IsDeligneMumford (twoFibreProductStack f (aZ.vcomp k)) :=
    dmStackFibreProduct_isDeligneMumford f _ hX hS hZ
  have hag : IsIso ((dmDerivedBaseChangeComparison f (aZ.vcomp k) hX hS hZ hV2).app E) := by
    obtain ⟨e, v, w, he⟩ := dmDerivedBaseChange_twoMorphism f
      (aZ.vcomp k) (z.vcomp s) cell hX hS hZ hV2 hV1
    have := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence e hV1 hV2
    rw [← he E]
    have := hzs
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
    · infer_instance
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · exact hzs
      · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
        · exact mateEquivAppIsIsoOfIsEquivalence _ _ _ _
        · infer_instance
  -- Étale base change along `aZ` for the base change of `f` by `k`.
  let P := twoFibreProductStack f k
  let q : StackInGroupoids.Hom P (schemeStack W) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
  have hqTrue : IsRepresentableWith (fun _ _ _ => True) q := by
    refine ⟨P.isGroupoid, (schemeStack W).isGroupoid, ?_⟩
    intro V v
    obtain ⟨R, _⟩ := hfTrue.2.2 V (v.vcomp k)
    obtain ⟨R', _⟩ := dmPullbackProjectionSpaceRep f k v R
    exact ⟨R', trivial⟩
  have hQ2 : IsDeligneMumford (twoFibreProductStack q aZ) :=
    dmStackFibreProduct_isDeligneMumford q aZ hV hW hZ
  let Ep : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(P))) :=
    (Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k) hX hV)).obj E
  have haBC : IsIso ((dmDerivedBaseChangeComparison q aZ hV hW hZ hQ2).app Ep) :=
    @dmEtaleBaseChange P (schemeStack W) Z q aZ hV hW hZ hQ2 hqTrue haEt Ep
  -- Pasting over `aZ` gives invertibility after pullback along the atlas of `W`.
  have key : IsIso ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism aZ hW hZ)).map
      ((dmDerivedBaseChangeComparison f k hX hS hW hV).app E)) := by
    obtain ⟨c, hc⟩ := dmDerivedBaseChange_pasting f k aZ hX hS hW hZ hV hQ2 hV2
    have := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV2 hQ2
    have hcE := hc E
    have := hag
    have := haBC
    refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_ hcE.symm
    · exact haBC
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · infer_instance
      · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
        · exact hag
        · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
          · exact mateEquivAppIsIsoOfIsEquivalence _ _ _ _
          · infer_instance
  -- Conservativity of derived pullback along the smooth atlas `aZ` of `W`.
  have haSmooth : IsRepresentableWith (HoldsViaSome @Smooth) aZ := by
    refine ⟨haEt.1, haEt.2.1, fun V v => ?_⟩
    obtain ⟨R, hR⟩ := haEt.2.2 V v
    refine ⟨R, ?_⟩
    rw [holdsViaSome_iff_exists] at hR ⊢
    obtain ⟨π, hπ⟩ := hR
    refine ⟨π, ?_⟩
    have := hπ
    infer_instance
  let atlasW : SmoothAtlas (schemeStack W).toSchPseudofunctor :=
    { U := Z, map := aZ, isSmooth := haSmooth, isSurjective := haSurj }
  exact dmSmoothAtlasDerivedPullbackConservative hW atlasW hSrc hTgt _
    (by rw [dmStackDerivedPullback_eq]; exact key)

end HodgeAtoms.Stack
