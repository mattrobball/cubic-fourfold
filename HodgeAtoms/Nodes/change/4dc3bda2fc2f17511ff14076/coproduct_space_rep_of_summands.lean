module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_is_sheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_exists_etale_atlas
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_representable_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- Representations of the summand fibres glue to a representation of the fibre over the
coproduct. -/
@[blueprint "coproduct_space_rep_of_summands"]
theorem coproductSpaceRep_of_summands (X : StackInGroupoids.{u}) {I : Type v}
    [Small.{u} I] (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i)))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hRi : ∀ i, SpaceRep (q i) t) :
    Nonempty (SpaceRep qσ t) := by
  classical
  set F : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (coproductFibreIsoPresheaf qσ t)).obj ⟨b⟩ ⥤
        CategoricalPullback (qσ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun b => {
      obj := fun x => coproductFibreObjOfIsoClass qσ t x.down.as
      map := fun {x y} φ => by
        have hx := isoClass_coproductFibreObjOfIsoClass qσ t x.down.as
        have hy := isoClass_coproductFibreObjOfIsoClass qσ t y.down.as
        exact (Classical.choice ((isoClass_eq_iff _ _ _).1
          (hx.trans ((Discrete.eq_of_hom φ).trans hy.symm)))).hom
      map_id := fun x => @Subsingleton.elim _
        (coproductFibrePullback_subsingleton_hom _ _) _ _
      map_comp := fun φ ψ => @Subsingleton.elim _
        (coproductFibrePullback_subsingleton_hom _ _) _ _ } with hF
  refine ⟨{
    space := coproductFibreIsoPresheaf qσ t
    isAlgebraicSpace := {
      isSheaf := coproductFibreIsoPresheaf_isSheaf qσ t
      representableDiagonal :=
        coproductFibreIsoPresheaf_representableDiagonal X U q qσ hcompat t hRi
      exists_etaleAtlas :=
        coproductFibreIsoPresheaf_exists_etaleAtlas X U q qσ hcompat t hRi }
    equiv := F
    isEquivalence := fun b => by
      haveI : (F b).EssSurj := by
        constructor
        intro c
        refine ⟨⟨⟨isoClass _ _ _ c⟩⟩, ⟨?_⟩⟩
        have h := isoClass_coproductFibreObjOfIsoClass qσ t (isoClass _ _ _ c)
        exact Classical.choice ((isoClass_eq_iff _ _ _).1 h)
      haveI : (F b).Full := by
        constructor
        intro x y φ
        obtain ⟨⟨qx⟩⟩ := x
        obtain ⟨⟨qy⟩⟩ := y
        have hxy : qx = qy := by
          haveI : CategoryTheory.IsIso φ := coproductFibrePullback_nonemptyIso_of_hom φ
          have hx := isoClass_coproductFibreObjOfIsoClass qσ t qx
          have hy := isoClass_coproductFibreObjOfIsoClass qσ t qy
          have h1 := (isoClass_eq_iff
            (M := fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
            (mId := fun b => twoFibreProductMapId qσ t b)
            (mComp := fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)).2
            (show Nonempty (coproductFibreObjOfIsoClass qσ t qx ≅
              coproductFibreObjOfIsoClass qσ t qy) from ⟨CategoryTheory.asIso φ⟩)
          exact hx.symm.trans (h1.trans hy)
        subst hxy
        exact ⟨𝟙 _, @Subsingleton.elim _
          (coproductFibrePullback_subsingleton_hom _ _) _ _⟩
      haveI : (F b).Faithful := by
        constructor
        intro x y f g _
        haveI : Subsingleton (x ⟶ y) :=
          inferInstanceAs (Subsingleton (x.down ⟶ y.down))
        exact Subsingleton.elim _ _
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    naturality := fun {b b'} u => NatIso.ofComponents (fun x => by
      obtain ⟨⟨q⟩⟩ := x
      have h1 := isoClass_coproductFibreObjOfIsoClass qσ t
        ((coproductFibreIsoPresheaf qσ t).map u q)
      have h2 := isoClass_coproductFibreObjOfIsoClass qσ t q
      have h3 := map_coproductFibreObjOfIsoClass qσ t u q
      rw [h2] at h3
      exact Classical.choice ((isoClass_eq_iff
        (M := fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
        (mId := fun b => twoFibreProductMapId qσ t b)
        (mComp := fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)).1
        (show isoClass _ _ _ (coproductFibreObjOfIsoClass qσ t
              ((coproductFibreIsoPresheaf qσ t).map u q)) =
            isoClass _ _ _ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t u).obj
              (coproductFibreObjOfIsoClass qσ t q)) from h1.trans h3)))
      (fun {x y} φ => @Subsingleton.elim _
        (coproductFibrePullback_subsingleton_hom _ _) _ _) }⟩

end HodgeAtoms.Stack
