module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import Hironaka.Scheme.BlowUp.ClosedImmersionLift
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Ideals cutting out a closed substack on two charts

The ideals which cut out one closed substack on two schemes over the ambient stack correspond
under every morphism of these schemes over the stack.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `D` be a closed substack of `E`, and `π₁ : C₁ ⟶ E`, `π₂ : C₂ ⟶ E` morphisms from
schemes, with a morphism of schemes `fm : C₁ ⟶ C₂` over `E`. If ideals `J₁` and `J₂` cut out
the pullbacks of `D`, then `J₁` is the inverse image ideal of `J₂` under `fm`. -/
theorem ClosedSubstack.ideal_eq_comap {E : StackInGroupoids.{u}} (D : ClosedSubstack E)
    {C₁ C₂ : Scheme.{u}} (π₁ : (schemeStack C₁).toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (π₂ : (schemeStack C₂).toSchPseudofunctor ⟶ E.toSchPseudofunctor) (fm : C₁ ⟶ C₂)
    (eBot : HodgeAtoms.schemeStackMap fm ≫ π₂ ≅ π₁)
    (J₁ : C₁.IdealSheafData) (J₂ : C₂.IdealSheafData)
    (h₁ : letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
      ∃ toSubcone : StackInGroupoids.Hom (schemeStack J₁.subscheme) D.toStack,
        IsTwoCartesian toSubcone (HodgeAtoms.schemeStackMap J₁.subschemeι) D.objects.ι π₁)
    (h₂ : letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
      ∃ toSubcone : StackInGroupoids.Hom (schemeStack J₂.subscheme) D.toStack,
        IsTwoCartesian toSubcone (HodgeAtoms.schemeStackMap J₂.subschemeι) D.objects.ι π₂) :
    J₁ = J₂.comap fm := by
  letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
  obtain ⟨to₁, hc₁⟩ := h₁
  obtain ⟨to₂, hc₂⟩ := h₂
  -- Paste the comap pullback square onto the `J₂` square.
  have hpb := schemePullbackIsTwoCartesian
    (AlgebraicGeometry.isPullback_subschemeι_comap J₂ fm)
  have hpaste := isTwoCartesian_paste_left hc₂ (isTwoCartesian_swap hpb)
    (top' := (schemeStackMap
      ((J₂.comap fm).subschemeMap J₂ fm (J₂.le_map_comap fm))).vcomp to₂)
    (bottom' := (schemeStackMap fm).vcomp π₂) rfl rfl
  -- Transport the pasted square along the bottom isomorphism `eBot`.
  have htrans : IsTwoCartesian
      ((schemeStackMap
        ((J₂.comap fm).subschemeMap J₂ fm (J₂.le_map_comap fm))).vcomp to₂)
      (schemeStackMap (J₂.comap fm).subschemeι) D.objects.ι π₁ :=
    Stack.isTwoCartesian_of_iso_bottom eBot hpaste
  -- Both representing subschemes are apexes over the same fibre product.
  obtain ⟨cell₁, hcell₁⟩ := hc₁.exists_lift_isEquivalence
  obtain ⟨cell₂, hcell₂⟩ := htrans.exists_lift_isEquivalence
  let lift₁ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} D.objects.ι π₁ to₁
    (schemeStackMap J₁.subschemeι) cell₁
  let lift₂ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} D.objects.ι π₁
    ((schemeStackMap
      ((J₂.comap fm).subschemeMap J₂ fm (J₂.le_map_comap fm))).vcomp to₂)
    (schemeStackMap (J₂.comap fm).subschemeι) cell₂
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (lift₁.app b).toFunctor.IsEquivalence := fun b => hcell₁ b.as
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (lift₂.app b).toFunctor.IsEquivalence := fun b => hcell₂ b.as
  let E₁ := lift₁.equivalenceOfIsEquivalence
  let E₂ := lift₂.equivalenceOfIsEquivalence
  let E := E₁.trans E₂.symm
  -- The equivalence of scheme stacks comes from scheme maps.
  have hpt : ∀ {Z₁ Z₂ : Scheme.{u}} (φ : Z₁ ⟶ Z₂) (T : Scheme.{u})
      (ψ : T ⟶ Z₁),
      pt (yoneda.obj Z₂)
        (((schemeStackMap φ).app ⟨op T⟩).toFunctor.obj ⟨⟨ψ⟩⟩) = ψ ≫ φ := by
    intro Z₁ Z₂ φ T ψ
    rfl
  have hswap : ∀ {Z₁ Z₂ : Scheme.{u}}
      (η : (schemeStack Z₁).toSchPseudofunctor ⟶
        (schemeStack Z₂).toSchPseudofunctor) (g : Z₁ ⟶ Z₂),
      pt (yoneda.obj Z₂) ((η.app ⟨op Z₁⟩).toFunctor.obj ⟨⟨𝟙 Z₁⟩⟩) = g →
      η = schemeStackMap g := by
    intro Z₁ Z₂ η g hg
    apply strongTrans_eq_of_pt (P := yoneda.obj Z₂)
    intro T x
    obtain ⟨⟨ψ⟩⟩ := x
    have hnat := η.naturalityObjIso (ψ.op.toLoc) ⟨⟨𝟙 Z₁⟩⟩
    have hobj : (η.app ⟨op T⟩).toFunctor.obj ⟨⟨ψ⟩⟩ = ⟨⟨ψ ≫ g⟩⟩ := by
      have h1 : (((schemeStack Z₁).toSchPseudofunctor.map ψ.op.toLoc).toFunctor.obj
          ⟨⟨𝟙 Z₁⟩⟩) = ⟨⟨ψ⟩⟩ :=
        ULift.ext (Discrete.ext (Category.id_comp ψ))
      have h2 : (((schemeStack Z₂).toSchPseudofunctor.map ψ.op.toLoc).toFunctor.obj
          ((η.app ⟨op Z₁⟩).toFunctor.obj ⟨⟨𝟙 Z₁⟩⟩)) = ⟨⟨ψ ≫ g⟩⟩ := by
        have h3 : (η.app ⟨op Z₁⟩).toFunctor.obj ⟨⟨𝟙 Z₁⟩⟩ = ⟨⟨g⟩⟩ :=
          ULift.ext (Discrete.ext hg)
        rw [h3]
        exact ULift.ext (Discrete.ext rfl)
      rw [h1] at hnat
      rw [h2] at hnat
      exact ULift.ext (Discrete.ext (Discrete.eq_of_hom hnat.hom))
    rw [hobj, hpt]
    rfl
  let g₀ : J₁.subscheme ⟶ (J₂.comap fm).subscheme :=
    pt (yoneda.obj (J₂.comap fm).subscheme)
      ((E.hom.app ⟨op J₁.subscheme⟩).toFunctor.obj ⟨⟨𝟙 J₁.subscheme⟩⟩)
  let g₀' : (J₂.comap fm).subscheme ⟶ J₁.subscheme :=
    pt (yoneda.obj J₁.subscheme)
      ((E.inv.app ⟨op (J₂.comap fm).subscheme⟩).toFunctor.obj
        ⟨⟨𝟙 (J₂.comap fm).subscheme⟩⟩)
  have hEhom : E.hom = schemeStackMap g₀ := hswap E.hom g₀ rfl
  have hEinv : E.inv = schemeStackMap g₀' := hswap E.inv g₀' rfl
  have hgg : g₀ ≫ g₀' = 𝟙 J₁.subscheme := by
    have h1 : schemeStackMap (g₀ ≫ g₀') =
        schemeStackMap (𝟙 J₁.subscheme) := by
      rw [schemeStackMap_comp_eq, ← hEhom, ← hEinv]
      apply hom_schemeStack_eq_of_iso
      show (E.hom ≫ E.inv) ≅ schemeStackMap (𝟙 J₁.subscheme)
      rw [schemeStackMap_def, CategoryTheory.yoneda.map_id]
      exact E.unit.symm ≪≫ (Pseudofunctor.ofPresheafMapId _).symm
    have h2 := congrArg (fun η => pt (yoneda.obj J₁.subscheme)
      ((η.app ⟨op J₁.subscheme⟩).toFunctor.obj ⟨⟨𝟙 J₁.subscheme⟩⟩)) h1
    rw [hpt, hpt] at h2
    simpa using h2
  have hgg' : g₀' ≫ g₀ = 𝟙 (J₂.comap fm).subscheme := by
    have h1 : schemeStackMap (g₀' ≫ g₀) =
        schemeStackMap (𝟙 (J₂.comap fm).subscheme) := by
      rw [schemeStackMap_comp_eq, ← hEinv, ← hEhom]
      apply hom_schemeStack_eq_of_iso
      show (E.inv ≫ E.hom) ≅ schemeStackMap (𝟙 (J₂.comap fm).subscheme)
      rw [schemeStackMap_def, CategoryTheory.yoneda.map_id]
      exact E.counit ≪≫ (Pseudofunctor.ofPresheafMapId _).symm
    have h2 := congrArg (fun η => pt (yoneda.obj (J₂.comap fm).subscheme)
      ((η.app ⟨op (J₂.comap fm).subscheme⟩).toFunctor.obj
        ⟨⟨𝟙 (J₂.comap fm).subscheme⟩⟩)) h1
    rw [hpt, hpt] at h2
    simpa using h2
  let eZ : J₁.subscheme ≅ (J₂.comap fm).subscheme :=
    ⟨g₀, g₀', hgg, hgg'⟩
  -- Compatibility over `C₁`.
  have hcompat : g₀ ≫ (J₂.comap fm).subschemeι = J₁.subschemeι := by
    have h1 : schemeStackMap (g₀ ≫ (J₂.comap fm).subschemeι) =
        schemeStackMap J₁.subschemeι := by
      rw [schemeStackMap_comp_eq, ← hEhom]
      apply hom_schemeStack_eq_of_iso
      show (E.hom ≫ schemeStackMap (J₂.comap fm).subschemeι) ≅
        schemeStackMap J₁.subschemeι
      have hhom : E.hom = lift₁ ≫ E₂.inv := rfl
      have hE₁hom : E₁.hom = lift₁ :=
        Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom lift₁
      have hE₂hom : E₂.hom = lift₂ :=
        Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom lift₂
      calc (E.hom ≫ schemeStackMap (J₂.comap fm).subschemeι)
          ≅ lift₁ ≫ (E₂.inv ≫ schemeStackMap (J₂.comap fm).subschemeι) := by
            rw [hhom]
            exact Bicategory.associator _ _ _
        _ ≅ lift₁ ≫ (E₂.inv ≫
            (lift₂ ≫ TauCeti.Stack.twoFiberProduct.snd D.objects.ι π₁)) :=
            Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _
              (TauCeti.Stack.twoFiberProduct.liftCompSnd
                D.objects.ι π₁ _ _ cell₂).symm)
        _ ≅ lift₁ ≫ ((E₂.inv ≫ lift₂) ≫
            TauCeti.Stack.twoFiberProduct.snd D.objects.ι π₁) :=
            Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm
        _ ≅ lift₁ ≫ TauCeti.Stack.twoFiberProduct.snd D.objects.ι π₁ :=
            Bicategory.whiskerLeftIso lift₁
              ((Bicategory.whiskerRightIso
                (show (E₂.inv ≫ lift₂) ≅ 𝟙 _ from by
                  rw [← hE₂hom]; exact E₂.counit) _) ≪≫
                (Bicategory.leftUnitor _))
        _ ≅ schemeStackMap J₁.subschemeι :=
            TauCeti.Stack.twoFiberProduct.liftCompSnd
              D.objects.ι π₁ _ _ cell₁
    have h2 := congrArg (fun η => pt (yoneda.obj C₁)
      ((η.app ⟨op J₁.subscheme⟩).toFunctor.obj ⟨⟨𝟙 J₁.subscheme⟩⟩)) h1
    rw [hpt, hpt] at h2
    simpa using h2
  haveI : IsIso eZ.hom := ⟨eZ.inv, eZ.hom_inv_id, eZ.inv_hom_id⟩
  calc J₁ = J₁.subschemeι.ker := (Scheme.IdealSheafData.ker_subschemeι J₁).symm
    _ = (g₀ ≫ (J₂.comap fm).subschemeι).ker := by rw [hcompat]
    _ = ((J₂.comap fm).subschemeι).ker :=
        Scheme.Hom.ker_comp_of_isIso eZ.hom _
    _ = J₂.comap fm := Scheme.IdealSheafData.ker_subschemeι _

end HodgeAtoms.Stack
