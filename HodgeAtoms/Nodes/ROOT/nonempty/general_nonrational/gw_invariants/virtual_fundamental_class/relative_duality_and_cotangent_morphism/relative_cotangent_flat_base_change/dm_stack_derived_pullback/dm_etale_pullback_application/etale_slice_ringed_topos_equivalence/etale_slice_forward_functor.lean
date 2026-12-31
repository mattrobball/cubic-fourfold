module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_morphism_triangle

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack X and a chart U=(V,v), composition with v defines the functor F : (h_V)_et → X_et/U. Its object action takes the canonical arrow (W,v ∘ q) → U and its morphism action uses the given map of spaces with the compatibility isomorphism whiskered by v. -/
@[blueprint "etale_slice_forward_functor"]
def sliceChartFunctor {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor ⥤ Over U where
  obj Q := Over.mk (sliceChartArrow hX U Q)
  map g := Over.homMk (sliceChartMorphism hX U g) (private_decl% (sliceChartTriangle hX U g))
  map_id := by
    intro Q
    apply Over.OverMorphism.ext
    refine EtaleSiteHom.ext_α rfl (fun T x => heq_of_eq ?_)
    have hα_of : ∀ {Y : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
        {A B : AlgebraicSpaceEtaleObject Y P} (k : EtaleSiteHom A B)
        (T : Scheme.{u}ᵒᵖ) (y : A.V.obj.obj T),
        (k.α T y).hom = (k.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) :=
      fun k T y =>
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk y)))
          (Pseudofunctor.StrongTrans.isoApp_hom k.iso ⟨T⟩)
    let x' : Q.V.obj.obj T := x
    exact (hα_of (sliceChartMorphism hX U (𝟙 Q)) T x').trans <|
      (congrArg ((U.v.app ⟨T⟩).toFunctor.map) (hα_of (𝟙 Q) T x')).trans <|
        (CategoryTheory.Functor.map_id _ _).trans
          (hα_of (𝟙 (sliceChartObj U Q)) T x').symm
  map_comp := by
    intros Q R S f g
    apply Over.OverMorphism.ext
    refine EtaleSiteHom.ext_α rfl (fun T x => heq_of_eq ?_)
    have hα_of : ∀ {Y : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
        {A B : AlgebraicSpaceEtaleObject Y P} (k : EtaleSiteHom A B)
        (T : Scheme.{u}ᵒᵖ) (y : A.V.obj.obj T),
        (k.α T y).hom = (k.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) :=
      fun k T y =>
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk y)))
          (Pseudofunctor.StrongTrans.isoApp_hom k.iso ⟨T⟩)
    let x' : Q.V.obj.obj T := x
    exact (hα_of (sliceChartMorphism hX U (f ≫ g)) T x').trans <|
      (congrArg ((U.v.app ⟨T⟩).toFunctor.map) (hα_of (f ≫ g) T x')).trans <|
        (CategoryTheory.Functor.map_comp _ _ _).trans <|
          (congrArg₂ (· ≫ ·)
            (hα_of (sliceChartMorphism hX U f) T x').symm
            (hα_of (sliceChartMorphism hX U g) T ((EtaleSiteHom.φ f).hom.app T x')).symm).trans
            (hα_of (sliceChartMorphism hX U f ≫ sliceChartMorphism hX U g) T x').symm

end HodgeAtoms.Stack
