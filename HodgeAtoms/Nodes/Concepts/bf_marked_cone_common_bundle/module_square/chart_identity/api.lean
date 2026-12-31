module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- A two-cell over a fixed chart acts at the identity section by
its component followed by the inverse identity constraint. -/
theorem markedChartIdentityIso {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1})
    (U : Scheme.{u}) (V : AlgSpace.{u}) (c : V ≅ AlgSpace.ofScheme.obj U)
    (l l' : (ofAlgSpace V).toSchPseudofunctor ⟶ sliceExtension F)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l)
    (e' : IsRepresentableWith (HoldsViaSome @Etale) l') (α : l' ≅ l) :
    let q := schemeChartToBigFlatPrefunctor (sliceExtension F)
    let A : InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
        (fun W : SchemeChartEtaleObjectData (sliceExtension F) => W.object) :=
      ⟨⟨V,l,e⟩,U,c⟩
    let B : InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
        (fun W : SchemeChartEtaleObjectData (sliceExtension F) => W.object) :=
      ⟨⟨V,l',e'⟩,U,c⟩
    let T : LocallyDiscrete Schemeᵒᵖ := ⟨op U⟩
    let x := c.inv.hom.app (op U) (𝟙 U)
    let X := (l.app T).toFunctor.obj (ULift.up (Discrete.mk x))
    let a := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α T)).app (ULift.up (Discrete.mk x))
    ∃ j : B.object ≅ A.object, j.hom.φ = 𝟙 V ∧
      (∀ (R : Scheme.{u}ᵒᵖ) (y : V.obj.obj R),
        (j.hom.α R y).hom ≍ ((Pseudofunctor.StrongTrans.isoApp α ⟨R⟩).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)))) ∧
      q.map (InducedCategory.homMk j.hom : B ⟶ A) =
        ⟨𝟙 U, a.hom ≫ ((sliceExtension F).mapId T).inv.toNatTrans.app X⟩ := by
  intro q A B T x X a
  let f : EtaleSiteHom B.object A.object := ⟨𝟙 V, α ≪≫ (𝟙 A.object : EtaleSiteHom A.object A.object).iso⟩
  have hAll (R : Scheme.{u}ᵒᵖ) (y : V.obj.obj R) :
      (f.α R y).hom = (Pseudofunctor.StrongTrans.isoApp α ⟨R⟩).hom.toNatTrans.app
        (ULift.up (Discrete.mk y)) := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso ⟨R⟩)).hom.app
      (ULift.up (Discrete.mk y)) = _
    simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, f, Iso.trans_hom]
    change _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
  have hAlpha : (f.α (op U) x).hom = a.hom := hAll (op U) x
  have hf : IsIso f.φ := inferInstanceAs (IsIso (𝟙 V))
  have hi : IsIso (show B.object ⟶ A.object from f) :=
    etaleSiteHom_isIso_of_underlying_isIso (show B.object ⟶ A.object from f)
  refine ⟨asIso (show B.object ⟶ A.object from f), rfl, fun R y => heq_of_eq (hAll R y), ?_⟩
  let k₀ : A.U ⟶ A.U := AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.φ ≫ A.chart.hom)
  have hBase : k₀ = 𝟙 A.U := by
    apply CategoryTheory.Functor.map_injective AlgSpace.ofScheme
    simp only [k₀, CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
    change A.chart.inv ≫ 𝟙 A.object.V ≫ A.chart.hom = 𝟙 _
    cat_disch
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hBase ?_
  let v := A.object.v
  -- Replace the base map while keeping its dependent discrete comparison arrow well typed.
  have hFiber (k : A.U ⟶ A.U) (hk : k = 𝟙 A.U)
      (d : ULift.up (Discrete.mk x) ⟶ ULift.up (Discrete.mk (A.object.V.obj.map k.op x))) :
      (v.app T).toFunctor.map d ≫
          (v.naturality k.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        ((sliceExtension F).mapId T).inv.toNatTrans.app X ≫
          eqToHom (congrArg (fun l : A.U ⟶ A.U =>
            ((sliceExtension F).map l.op.toLoc).toFunctor.obj X) hk.symm) := by
    subst k
    simp only [eqToHom_refl, Category.comp_id]
    change (v.app T).toFunctor.map d ≫
      (v.naturality (𝟙 T)).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        ((sliceExtension F).mapId T).inv.toNatTrans.app X
    rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, ← Functor.map_comp_assoc]
    have hd : d ≫ ((ofAlgSpace A.object.V).toSchPseudofunctor.mapId T).hom.toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 (ULift.up.{u + 1, u} (Discrete.mk x)) := Discrete.hom_eq
    rw [hd]
    erw [(v.app T).toFunctor.map_id (ULift.up (Discrete.mk x)), Category.id_comp]
  simp only [q, schemeChartToBigFlatPrefunctor]
  change (f.α (op U) x).hom ≫ (v.app T).toFunctor.map _ ≫
    (v.naturality k₀.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
      (a.hom ≫ ((sliceExtension F).mapId T).inv.toNatTrans.app X) ≫ _
  rw [hAlpha, Category.assoc]
  exact congrArg (a.hom ≫ ·) (hFiber k₀ hBase _)

end HodgeAtoms.Stack
