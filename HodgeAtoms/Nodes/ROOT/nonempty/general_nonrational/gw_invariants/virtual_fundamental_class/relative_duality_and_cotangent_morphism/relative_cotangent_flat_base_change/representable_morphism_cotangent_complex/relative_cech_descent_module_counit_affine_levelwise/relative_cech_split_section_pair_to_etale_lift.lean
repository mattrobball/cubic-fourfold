module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_etale_site

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)

local notation "Map" => HodgeAtoms.Stack.ofPresheafHom

/-- Package a split section pair for the degree-`n` source augmentation as a relative Čech étale
lift of the degree-`n` inclusion, retaining the section. -/
@[blueprint "relative_cech_split_section_pair_to_etale_lift"]
theorem relativeCechSplitSectionPairToEtaleLift
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject
      (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor)
    (U0 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let D := CechDiagram X hS f hf a
    let U := (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W
    let g := relativeCechSourceAugmentation hS f hf a n
    let hDn := algebraicSpace_isDeligneMumford (D.obj n)
    ∀ (s : (sectionPairPresheaf g U0 hX hDn).obj (op W))
      (σ : U0.V ⟶ U.obj.left)
      (_hσ : σ ≫ s.1 = 𝟙 U0.V),
      ∃ (p : relativeCechEtaleLift hS f hf a U U0),
        p.liftedMap = s.1 ∧ σ ≫ p.liftedMap = 𝟙 U0.V := by
  intro D U g hDn s σ hσ
  obtain ⟨φ, hφ, e, he⟩ := (algebraicSpace_etaleSite_comparison (D.obj n)).1 W
  have heφ : e.hom.φ = 𝟙 W.V := he
  have heinvφ : e.inv.φ = 𝟙 W.V := by
    have h := congrArg EtaleSiteHom.φ e.inv_hom_id
    change e.inv.φ ≫ e.hom.φ = 𝟙 W.V at h
    simpa [heφ] using h
  -- Same equality as in simplicialSpaceEtaleSite_degreeInclusion: chart map = comparison φ.
  have hφU : φ = U.obj.hom := by
    apply InducedCategory.hom_ext
    ext T x
    have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
      ((e.hom.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))
    rw [heφ] at h
    exact h.symm
  -- Standard chart from the comparison (matches e's target definitionally).
  let Wφ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
    ⟨W.V, Map φ.hom, (isEtaleSpaceHom_iff φ).1 hφ⟩
  let sφ : (sectionPairPresheaf g U0 hX hDn).obj (op Wφ) :=
    (sectionPairPresheaf g U0 hX hDn).map e.inv.op s
  -- sφ.2 : Map (e.inv.φ ≫ s.1).hom ≫ U0.v ≅ Map φ.hom ≫ g
  have hfwd : e.inv.φ ≫ s.1 = s.1 := by simp [heinvφ]
  have haugφ :
      Map φ.hom ≫ g = relativeCechEtaleObjectAugmentation hS f hf a U := by
    -- U.obj.right is definitionally n (degreeInclusion), and φ = U.obj.hom.
    subst hφU
    rfl
  let p : relativeCechEtaleLift hS f hf a U U0 :=
    ⟨s.1,
      eqToIso haugφ.symm ≪≫
        sφ.2.symm ≪≫
        eqToIso (by
          change Map (e.inv.φ ≫ s.1).hom ≫ U0.v = Map s.1.hom ≫ U0.v
          rw [hfwd])⟩
  exact ⟨p, rfl, by simpa [p] using hσ⟩

end HodgeAtoms.Stack
