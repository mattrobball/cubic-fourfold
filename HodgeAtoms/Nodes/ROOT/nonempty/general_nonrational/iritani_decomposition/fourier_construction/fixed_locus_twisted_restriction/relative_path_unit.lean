module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_second
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_unit
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "R" a:arg => SimplicialSpaceEtaleSite.structureSheaf a
attribute [local irreducible] ringedToposCotangentComplex ringedToposTotalLeftPullback unboundedTotalDirectImage

variable {X Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
  (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
  (g : StackInGroupoids.Hom Y X) (k : StackInGroupoids.Hom Z Y)
  {I J K U V W : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
  (ε : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) (R I))
  (ε' : RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor) (R J))
  (ε'' : RingedToposMorphism (structureSheafCommRing Z.toSchPseudofunctor) (R K))
  (p₁ : RingedToposMorphism (R I) (R J)) (p₂ : RingedToposMorphism (R J) (R K))
  (p : RingedToposMorphism (R I) (R K))
  (e₁ : RingedToposMorphism.Iso (ε.comp p₁) ((inducedEtaleRingedToposMorphism g hX hY).comp ε'))
  (e₂ : RingedToposMorphism.Iso (ε'.comp p₂) ((inducedEtaleRingedToposMorphism k hY hZ).comp ε''))
  (e : RingedToposMorphism.Iso (ε.comp p) ((inducedEtaleRingedToposMorphism (k.vcomp g) hX hZ).comp ε''))
  (σP : RingedToposMorphism.Iso p (p₁.comp p₂))
  (a : RingedToposMorphism (R U) (R I)) (b : RingedToposMorphism (R V) (R J))
  (c : RingedToposMorphism (R W) (R K))
  (s : V ⟶ U) (t : W ⟶ V) (m : W ⟶ U) (w : m = t ≫ s)
  (u : RingedToposMorphism.Iso (a.comp p₁) ((Ringed s).comp b))
  (v : RingedToposMorphism.Iso (b.comp p₂) ((Ringed t).comp c))
  (r : RingedToposMorphism.Iso (a.comp p) ((Ringed m).comp c))

/-- The normalized relative path computes the pasted comparison, with the chosen site unitor after identifying the two base diagrams. -/
theorem bigJFixed_relative_path_unit
    (hp : RingedToposChartCellPastes r u v σP (ringedToposMorphism_comp_iso s t m w).choose)
    (hc : ∀ (B : RingedToposMorphism (R U) (R J)) (C : RingedToposMorphism (R U) (R K))
      (q₁ q₂ q : RingedToposMorphism (R U) (R U))
      (σQ : RingedToposMorphism.Iso q (q₁.comp q₂))
      (x : RingedToposMorphism.Iso (a.comp p₁) (q₁.comp B))
      (y : RingedToposMorphism.Iso (B.comp p₂) (q₂.comp C))
      (z : RingedToposMorphism.Iso (a.comp p) (q.comp C)),
      RingedToposChartCellPastes z x y σP σQ →
      let lhs := ringedToposCotangentDescendedMap ε ε'' _ p q a C e z
      let mid := ringedToposCotangentDescendedMap ε ε' _ p₁ q₁ a B e₁ x
      let last := ringedToposCotangentDescendedMap ε' ε'' _ p₂ q₂ B C e₂ y
      let mid' := (dmStackDerivedPullback k hY hZ).map mid
      let cmp := (dmDerivedPullbackCompIso g k hX hY hZ).hom.app
        ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} a))
      lhs = cmp ≫ mid' ≫ last)
    (hw : W = V) (ht : HEq t (𝟙 V))
    (f : RingedToposMorphism (R V) (R K)) (q : RingedToposMorphism (R V) (R V))
    (d : RingedToposMorphism.Iso (b.comp p₂) (q.comp f))
    (hf : HEq c f) (hq : HEq (Ringed t) q) (hd : HEq v d) :
    let lhs := ringedToposCotangentDescendedMap ε ε'' _ p (RingedToposMorphism.id _) a _ e
      (r.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _)))
    let cmp := (dmDerivedPullbackCompIso g k hX hY hZ).hom.app
      ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} a))
    let mid := ringedToposCotangentDescendedMap ε ε' _ p₁ (RingedToposMorphism.id _) a _ e₁
      (u.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _)))
    ∃ iq : RingedToposMorphism.Iso q (RingedToposMorphism.id _),
      HEq iq (bigJFixed_site_unit V).choose ∧
      let σ := ringedToposIsoSymm (d.trans ((ringedToposCompWhiskerFirstIso iq f).trans
        (RingedToposMorphism.leftUnitor f)))
      let δ := (RingedToposMorphism.associator (Ringed s) b p₂).trans
        (ringedToposIsoSymm ((RingedToposMorphism.leftUnitor ((Ringed s).comp f)).trans
          (ringedToposCompWhiskerSecondIso (Ringed s) σ)))
      let last := ringedToposCotangentDescendedMap ε' ε'' _ p₂ (RingedToposMorphism.id _)
        ((Ringed s).comp b) ((Ringed s).comp f) e₂ δ
      HEq lhs (cmp ≫ (dmStackDerivedPullback k hY hZ).map mid ≫ last) := by
  subst W
  have et := eq_of_heq ht
  subst t
  rw [Category.id_comp] at w
  subst m
  have ef := eq_of_heq hf
  have eq := eq_of_heq hq
  subst f q
  have ed := eq_of_heq hd
  subst d
  let iq := (bigJFixed_site_unit V).choose
  refine ⟨iq, HEq.rfl, heq_of_eq ?_⟩
  exact hc _ _ _ _ _ _ _ _ _ (bigJFixed_paste_first iq ((bigJFixed_site_unit V).choose_spec.1 s) hp)

end HodgeAtoms.Stack
