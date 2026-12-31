module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor.shrink_homs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.torsor_package
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.quotient_groupoid
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# Atlas and translation comparison for the big flat quotient equivalence

For a morphism `d : M₀ ⟶ M₁` of finite locally free sheaves on a scheme `V`, the equivalence
between the total category of the abelian quotient stack `[M₁ / M₀]` on the big fppf site of `V`
and the total category of the geometric quotient `[V(M₁) / V(M₀)]` carries the trivial-torsor atlas
objects at sections `s` of `M₁` to the trivial-torsor objects at `totalSpaceSectionPoint M₁ T s`,
naturally in `T` and `s`, and carries translations by sections `e` of `M₀` to translations by
`totalSpaceSectionPoint M₀ T e`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe w w₀ v u u₀

section CoGrothendieckHelpers

/-- First pullback projection compatibility for `QuotientStack.pullbackHom`. -/
theorem pullbackHom_u_fst {S : Scheme.{u}} {G P T T' : Over S} [GrpObj G] [ModObj G P]
    (t : T' ⟶ T) {x y : QuotientStackObj G P T} (f : x ⟶ y) :
    (QuotientStack.pullbackHom t f).u ≫ pullback.fst y.π t = pullback.fst x.π t ≫ f.u :=
  pullback.lift_fst _ _ _

/-- Object formula for the composite of `shrinkHomsTotalComparisonInv`, `CoGrothendieck.map β`,
and `coGrothendieckPrecomp (Functor.id C) R`. -/
theorem shrinkHomsTotalComp_obj
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    {R : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀}}
    (β : Pseudofunctor.shrinkHoms.{w₀} Q ⟶ (Functor.id C).op.toPseudofunctor.comp R)
    (x : Q.CoGrothendieck) :
    (shrinkHomsTotalComparisonInv (Q := Q) ⋙ Pseudofunctor.CoGrothendieck.map β ⋙
      coGrothendieckPrecomp (Functor.id C) R).obj x =
      ⟨x.base, (β.app ⟨op x.base⟩).toFunctor.obj
        ((ShrinkHoms.functor (Q.obj ⟨op x.base⟩)).obj x.fiber)⟩ := by
  change (coGrothendieckPrecomp (Functor.id C) R).obj
      ((Pseudofunctor.CoGrothendieck.map β).obj
        ((shrinkHomsTotalComparisonInv (Q := Q)).obj x)) = _
  rw [shrinkHomsTotalComparisonInv_obj, coGrothendieckPrecomp_obj]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The composite `shrinkHomsTotalComparisonInv ⋙ CoGrothendieck.map β ⋙ coGrothendieckPrecomp`
commutes strictly with the forgetful functors to `C`. -/
theorem shrinkHomsTotalComp_forget
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    {R : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀}}
    (β : Pseudofunctor.shrinkHoms.{w₀} Q ⟶ (Functor.id C).op.toPseudofunctor.comp R) :
    (shrinkHomsTotalComparisonInv (Q := Q) ⋙ Pseudofunctor.CoGrothendieck.map β ⋙
      coGrothendieckPrecomp (Functor.id C) R) ⋙ Pseudofunctor.CoGrothendieck.forget R =
      Pseudofunctor.CoGrothendieck.forget Q := by
  have hpre : coGrothendieckPrecomp (Functor.id C) R ⋙ Pseudofunctor.CoGrothendieck.forget R =
      Pseudofunctor.CoGrothendieck.forget ((Functor.id C).op.toPseudofunctor.comp R) := by
    refine CategoryTheory.Functor.ext (fun x => by
      change ((coGrothendieckPrecomp (Functor.id C) R).obj x).base = x.base
      rw [coGrothendieckPrecomp_obj]
      rfl) (fun x y f => ?_)
    change ((coGrothendieckPrecomp (Functor.id C) R).map f).base =
      eqToHom _ ≫ f.base ≫ eqToHom _
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, coGrothendieckPrecomp_map]
    rfl
  calc (shrinkHomsTotalComparisonInv (Q := Q) ⋙ Pseudofunctor.CoGrothendieck.map β ⋙
          coGrothendieckPrecomp (Functor.id C) R) ⋙ Pseudofunctor.CoGrothendieck.forget R
      = shrinkHomsTotalComparisonInv (Q := Q) ⋙
          Pseudofunctor.CoGrothendieck.map β ⋙
          (coGrothendieckPrecomp (Functor.id C) R ⋙ Pseudofunctor.CoGrothendieck.forget R) := rfl
    _ = shrinkHomsTotalComparisonInv (Q := Q) ⋙
          Pseudofunctor.CoGrothendieck.forget _ := by rw [hpre]; rfl
    _ = Pseudofunctor.CoGrothendieck.forget Q := shrinkHomsTotalComparisonInv_forget

set_option backward.isDefEq.respectTransparency false in
/-- The forgetful image of a fibre isomorphism transported along `shrinkHomsTotalComp_obj` agrees
with the forgetful natural isomorphism `eqToIso (shrinkHomsTotalComp_forget β)`. -/
theorem shrinkHomsTotalComp_forget_map_iso
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    {R : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀}}
    (β : Pseudofunctor.shrinkHoms.{w₀} Q ⟶ (Functor.id C).op.toPseudofunctor.comp R)
    (T : C) (a : Q.obj ⟨op T⟩) (r : R.obj ⟨op T⟩)
    (α₀ : (β.app ⟨op T⟩).toFunctor.obj ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj a) ≅ r) :
    (Pseudofunctor.CoGrothendieck.forget R).map
      ((eqToIso (shrinkHomsTotalComp_obj β ⟨T, a⟩) ≪≫
        (Pseudofunctor.CoGrothendieck.ι R T).mapIso α₀).hom) =
      (eqToIso (shrinkHomsTotalComp_forget β)).hom.app ⟨T, a⟩ := by
  rw [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Functor.map_comp, eqToHom_map]
  change eqToHom _ ≫ ((Pseudofunctor.CoGrothendieck.ι R T).map α₀.hom).base = _
  rw [Pseudofunctor.CoGrothendieck.ι_map_base]
  exact (Category.comp_id _).trans (eqToHom_app (shrinkHomsTotalComp_forget β) ⟨T, a⟩).symm

set_option backward.isDefEq.respectTransparency false in
/-- A commutative fibre pullback square over `g : T' ⟶ T` induces the corresponding commutative
square in the total category under `shrinkHomsTotalComparisonInv ⋙ CoGrothendieck.map β ⋙
coGrothendieckPrecomp`. -/
theorem shrinkHomsTotalComp_pullback_square
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    {R : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀}}
    (β : Pseudofunctor.shrinkHoms.{w₀} Q ⟶ (Functor.id C).op.toPseudofunctor.comp R)
    {T' T : C} (g : T' ⟶ T)
    {a' : Q.obj ⟨op T'⟩} {a : Q.obj ⟨op T⟩}
    (fA : a' ⟶ (Q.map g.op.toLoc).toFunctor.obj a)
    {r' : R.obj ⟨op T'⟩} {r : R.obj ⟨op T⟩}
    (fR : r' ⟶ (R.map g.op.toLoc).toFunctor.obj r)
    (α₀' : (β.app ⟨op T'⟩).toFunctor.obj ((ShrinkHoms.functor (Q.obj ⟨op T'⟩)).obj a') ≅ r')
    (α₀ : (β.app ⟨op T⟩).toFunctor.obj ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj a) ≅ r)
    (hfib :
      ((β.app ⟨op T'⟩).toFunctor.map ((ShrinkHoms.functor (Q.obj ⟨op T'⟩)).map fA) ≫
        (β.naturality g.op.toLoc).hom.toNatTrans.app
          ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj a)) ≫
        (R.map g.op.toLoc).toFunctor.map α₀.hom =
      α₀'.hom ≫ fR) :
    (shrinkHomsTotalComparisonInv (Q := Q) ⋙ Pseudofunctor.CoGrothendieck.map β ⋙
      coGrothendieckPrecomp (Functor.id C) R).map
        (⟨g, fA⟩ : (⟨T', a'⟩ : Q.CoGrothendieck) ⟶ ⟨T, a⟩) ≫
      (eqToIso (shrinkHomsTotalComp_obj β ⟨T, a⟩) ≪≫
        (Pseudofunctor.CoGrothendieck.ι R T).mapIso α₀).hom =
    (eqToIso (shrinkHomsTotalComp_obj β ⟨T', a'⟩) ≪≫
      (Pseudofunctor.CoGrothendieck.ι R T').mapIso α₀').hom ≫
      (⟨g, fR⟩ : (⟨T', r'⟩ : R.CoGrothendieck) ⟶ ⟨T, r⟩) := by
  let M := Pseudofunctor.CoGrothendieck.map β ⋙ coGrothendieckPrecomp (Functor.id C) R
  change M.map ((shrinkHomsTotalComparisonInv (Q := Q)).map
      (⟨g, fA⟩ : (⟨T', a'⟩ : Q.CoGrothendieck) ⟶ ⟨T, a⟩)) ≫ _ = _
  rw [shrinkHomsTotalComparisonInv_map, Iso.trans_hom, Iso.trans_hom,
    eqToIso.hom, eqToIso.hom, Functor.mapIso_hom, Functor.mapIso_hom,
    Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  have hM : M.map (⟨g, (ShrinkHoms.functor (Q.obj ⟨op T'⟩)).map fA⟩ :
      (⟨T', (ShrinkHoms.functor (Q.obj ⟨op T'⟩)).obj a'⟩ :
        (Pseudofunctor.shrinkHoms.{w₀} Q).CoGrothendieck) ⟶
      ⟨T, (ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj a⟩) =
      (⟨g, (β.app ⟨op T'⟩).toFunctor.map ((ShrinkHoms.functor (Q.obj ⟨op T'⟩)).map fA) ≫
        (β.naturality g.op.toLoc).hom.toNatTrans.app
          ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj a)⟩ :
        (⟨T', (β.app ⟨op T'⟩).toFunctor.obj ((ShrinkHoms.functor (Q.obj ⟨op T'⟩)).obj a')⟩ :
          R.CoGrothendieck) ⟶
        ⟨T, (β.app ⟨op T⟩).toFunctor.obj ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj a)⟩) := by
    change (coGrothendieckPrecomp (Functor.id C) R).map
      ((Pseudofunctor.CoGrothendieck.map β).map _) = _
    rw [coGrothendieckPrecomp_map]
    rfl
  rw [hM, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [Category.comp_id, eqToHom_refl]
  exact hfib

set_option backward.isDefEq.respectTransparency false in
/-- A commutative fibre square over `T` induces the corresponding commutative square in the total
category under `shrinkHomsTotalComparisonInv ⋙ CoGrothendieck.map β ⋙ coGrothendieckPrecomp`. -/
theorem shrinkHomsTotalComp_fiber_square
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    {R : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀}}
    (β : Pseudofunctor.shrinkHoms.{w₀} Q ⟶ (Functor.id C).op.toPseudofunctor.comp R)
    (T : C) {a b : Q.obj ⟨op T⟩} (φ : a ⟶ b)
    {r₁ r₂ : R.obj ⟨op T⟩} (ψ : r₁ ⟶ r₂)
    (α₀₁ : (β.app ⟨op T⟩).toFunctor.obj ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj a) ≅ r₁)
    (α₀₂ : (β.app ⟨op T⟩).toFunctor.obj ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj b) ≅ r₂)
    (hfib :
      (β.app ⟨op T⟩).toFunctor.map ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).map φ) ≫ α₀₂.hom =
        α₀₁.hom ≫ ψ) :
    (shrinkHomsTotalComparisonInv (Q := Q) ⋙ Pseudofunctor.CoGrothendieck.map β ⋙
      coGrothendieckPrecomp (Functor.id C) R).map
        ((Pseudofunctor.CoGrothendieck.ι Q T).map φ) ≫
      (eqToIso (shrinkHomsTotalComp_obj β ⟨T, b⟩) ≪≫
        (Pseudofunctor.CoGrothendieck.ι R T).mapIso α₀₂).hom =
    (eqToIso (shrinkHomsTotalComp_obj β ⟨T, a⟩) ≪≫
      (Pseudofunctor.CoGrothendieck.ι R T).mapIso α₀₁).hom ≫
      (Pseudofunctor.CoGrothendieck.ι R T).map ψ := by
  let M := Pseudofunctor.CoGrothendieck.map β ⋙ coGrothendieckPrecomp (Functor.id C) R
  change M.map ((shrinkHomsTotalComparisonInv (Q := Q)).map
      ((Pseudofunctor.CoGrothendieck.ι Q T).map φ)) ≫ _ = _
  rw [shrinkHomsTotalComparisonInv_map_ι, Iso.trans_hom, Iso.trans_hom,
    eqToIso.hom, eqToIso.hom, Functor.mapIso_hom, Functor.mapIso_hom,
    Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  have hM : M.map ((Pseudofunctor.CoGrothendieck.ι
        (show LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀} from Pseudofunctor.shrinkHoms Q) T).map
        ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).map φ)) =
      (Pseudofunctor.CoGrothendieck.ι R T).map
        ((β.app ⟨op T⟩).toFunctor.map ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).map φ)) := by
    change (coGrothendieckPrecomp (Functor.id C) R).map
      ((Pseudofunctor.CoGrothendieck.map β).map _) = _
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [coGrothendieckPrecomp_map_fiber]
    simp only [Pseudofunctor.CoGrothendieck.ι_map_fiber, Category.comp_id, eqToHom_refl]
    congr 1
    let x : R.obj ⟨op T⟩ :=
      (β.app ⟨op T⟩).toFunctor.obj ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).obj b)
    have hid :
        (⟨𝟙 T, (((Functor.id C).op.toPseudofunctor.comp R).mapId ⟨op T⟩).inv.toNatTrans.app x⟩ :
          (⟨T, x⟩ : R.CoGrothendieck) ⟶ ⟨T, x⟩) =
        ⟨𝟙 T, (R.mapId ⟨op T⟩).inv.toNatTrans.app x⟩ :=
      (coGrothendieckPrecomp_map (Functor.id C) R
        (𝟙 (⟨T, x⟩ : ((Functor.id C).op.toPseudofunctor.comp R).CoGrothendieck))).symm.trans
        ((coGrothendieckPrecomp (Functor.id C) R).map_id
          (⟨T, x⟩ : ((Functor.id C).op.toPseudofunctor.comp R).CoGrothendieck))
    injection hid with _ hfib'
  rw [hM, ← Functor.map_comp, ← Functor.map_comp, hfib]

end CoGrothendieckHelpers

section FibreSquares

set_option backward.isDefEq.respectTransparency false in
/-- Fibre pullback square over `T'` for the atlas comparison between an abelian quotient stack
`[B / A]` and a geometric quotient stack `[P / Gp]` on `Over S`. -/
theorem atlas_pullback_fibre_square
    {S : Scheme.{0}} {J : GrothendieckTopology (Over S)}
    {A B : Sheaf J AddCommGrpCat.{0}} (dA : A ⟶ B)
    [∀ U, LocallySmall.{0} ((abelianQuotientStack J A B dA).obj U)]
    {Gp P : Over S} [GrpObj Gp] [ModObj Gp P] [Smooth Gp.hom]
    (β : Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA) ⟶
      (Functor.id (Over S)).op.toPseudofunctor.comp (quotientSlice Gp P))
    (ρ : ∀ (U : Over S) (z : (Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)).obj ⟨op U⟩),
      (Over.post (Functor.id (Over S))).op ⋙
          yoneda.obj (Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π) ≅
        ((ShrinkHoms.inverse ((abelianQuotientStack J A B dA).obj ⟨op U⟩)).obj z).torsor.sheaf.obj)
    (h2 : ∀ (U : Over S)
      {z z' : (Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)).obj ⟨op U⟩}
      (f : z ⟶ z') (W : Over U)
      (s : (Over.post (Functor.id (Over S))).obj W ⟶ Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π),
      let fP := (ShrinkHoms.inverse ((abelianQuotientStack J A B dA).obj ⟨op U⟩)).map f
      let fG := (β.app ⟨op U⟩).toFunctor.map f
      ((ρ U z').inv.app (op W)
        (fP.toIso.hom.hom.hom.app (op W) ((ρ U z).hom.app (op W) s))).left = s.left ≫ fG.u)
    (h3 : ∀ {U U' : Over S} (h : U' ⟶ U)
      (z : (Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)).obj ⟨op U⟩) (W : Over U'),
      let z' := ((Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)).map h.op.toLoc).toFunctor.obj z
      let q := (β.app ⟨op U⟩).toFunctor.obj z
      let comp : (β.app ⟨op U'⟩).toFunctor.obj z' ⟶ QuotientStack.pullbackObj h q :=
        (β.naturality h.op.toLoc).hom.toNatTrans.app z
      ∀ s : (Over.post (Functor.id (Over S))).obj W ⟶ Over.mk ((β.app ⟨op U'⟩).toFunctor.obj z').π,
        ∃ v : (Over.post (Functor.id (Over S))).obj ((Over.map h).obj W) ⟶ Over.mk q.π,
          v.left = s.left ≫ comp.u ≫ pullback.fst q.π h ∧
          (ρ U' z').hom.app (op W) s = (ρ U z).hom.app (op ((Over.map h).obj W)) v)
    {T' T : Over S} (g : T' ⟶ T)
    (s : (B.over T).obj.obj (op (Over.mk (𝟙 T))))
    (p : T ⟶ P) (p' : T' ⟶ P) (hp : p' = g ≫ p)
    (α₀T : (β.app ⟨op T⟩).toFunctor.obj
        ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
          (trivialQuotientObject J A B dA T s)) ≅
      trivialQuotientStackObjAt Gp P T p)
    (α₀T' : (β.app ⟨op T'⟩).toFunctor.obj
        ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T'⟩)).obj
          (trivialQuotientObject J A B dA T' (B.obj.map g.op s))) ≅
      trivialQuotientStackObjAt Gp P T' p')
    (hα₀T :
      ((ρ T ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
          (trivialQuotientObject J A B dA T s))).inv.app
        (op (Over.mk (𝟙 T)))
        (abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd 0))).left ≫
      α₀T.hom.u = TauCeti.freeModι Gp T)
    (hα₀T' :
      ((ρ T' ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T'⟩)).obj
          (trivialQuotientObject J A B dA T' (B.obj.map g.op s)))).inv.app
        (op (Over.mk (𝟙 T')))
        (abelianSheafToGrpSheafObjEquiv (A.over T') (op (Over.mk (𝟙 T'))) (Multiplicative.ofAdd 0))).left ≫
      α₀T'.hom.u = TauCeti.freeModι Gp T') :
    ((β.app ⟨op T'⟩).toFunctor.map
        ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T'⟩)).map
          (trivialQuotientObjectPullbackIso J A B dA g s (B.obj.map g.op s) rfl).hom) ≫
      (β.naturality g.op.toLoc).hom.toNatTrans.app
        ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
          (trivialQuotientObject J A B dA T s))) ≫
      ((quotientSlice Gp P).map g.op.toLoc).toFunctor.map α₀T.hom =
    α₀T'.hom ≫ (trivialQuotientStackObjAtPullbackIso Gp P g p p' hp).hom := by
  let P₀ := Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)
  let s' : (B.over T').obj.obj (op (Over.mk (𝟙 T'))) := B.obj.map g.op s
  let zT : P₀.obj ⟨op T⟩ :=
    (ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
      (trivialQuotientObject J A B dA T s)
  let zT' : P₀.obj ⟨op T'⟩ :=
    (ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T'⟩)).obj
      (trivialQuotientObject J A B dA T' s')
  let qT : QuotientStackObj Gp P T := (β.app ⟨op T⟩).toFunctor.obj zT
  let qT' : QuotientStackObj Gp P T' := (β.app ⟨op T'⟩).toFunctor.obj zT'
  let unitSecT : (trivialQuotientObject J A B dA T s).torsor.sheaf.obj.obj (op (Over.mk (𝟙 T))) :=
    abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd 0)
  let unitSecT' : (trivialQuotientObject J A B dA T' s').torsor.sheaf.obj.obj (op (Over.mk (𝟙 T'))) :=
    abelianSheafToGrpSheafObjEquiv (A.over T') (op (Over.mk (𝟙 T'))) (Multiplicative.ofAdd 0)
  let σT : (Over.post (Functor.id (Over S))).obj (Over.mk (𝟙 T)) ⟶ Over.mk qT.π :=
    (ρ T zT).inv.app (op (Over.mk (𝟙 T))) unitSecT
  let σT' : (Over.post (Functor.id (Over S))).obj (Over.mk (𝟙 T')) ⟶ Over.mk qT'.π :=
    (ρ T' zT').inv.app (op (Over.mk (𝟙 T'))) unitSecT'
  let fA_fib : trivialQuotientObject J A B dA T' s' ⟶
      (QuotientObject.pullbackFunctor J A B dA g).obj (trivialQuotientObject J A B dA T s) :=
    (trivialQuotientObjectPullbackIso J A B dA g s s' rfl).hom
  let fG_fib : trivialQuotientStackObjAt Gp P T' p' ⟶
      QuotientStack.pullbackObj g (trivialQuotientStackObjAt Gp P T p) :=
    (trivialQuotientStackObjAtPullbackIso Gp P g p p' hp).hom
  let z_pb : P₀.obj ⟨op T'⟩ := (P₀.map g.op.toLoc).toFunctor.obj zT
  let fG_step : qT' ⟶ (β.app ⟨op T'⟩).toFunctor.obj z_pb :=
    (β.app ⟨op T'⟩).toFunctor.map
      ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T'⟩)).map fA_fib)
  let comp : (β.app ⟨op T'⟩).toFunctor.obj z_pb ⟶ QuotientStack.pullbackObj g qT :=
    (β.naturality g.op.toLoc).hom.toNatTrans.app zT
  change (fG_step ≫ comp) ≫ QuotientStack.pullbackHom g α₀T.hom = α₀T'.hom ≫ fG_fib
  refine quotientStackHom_ext_of_section σT'.left (Over.w σT') ?_
  let qAt := trivialQuotientStackObjAt Gp P T p
  refine pullback.hom_ext ?_ ?_
  · have hRHS : σT'.left ≫ (α₀T'.hom ≫ fG_fib).u ≫ pullback.fst qAt.π g =
        g ≫ TauCeti.freeModι Gp T := by
      change (σT'.left ≫ α₀T'.hom.u) ≫ (fG_fib.u ≫ pullback.fst qAt.π g) = _
      rw [hα₀T']
      exact trivialQuotientStackObjAtPullbackIso_hom_u_fst Gp P g p p' hp
    have hLHS : σT'.left ≫
        ((fG_step ≫ comp) ≫ QuotientStack.pullbackHom g α₀T.hom).u ≫ pullback.fst qAt.π g =
        g ≫ TauCeti.freeModι Gp T := by
      change ((σT'.left ≫ fG_step.u) ≫ comp.u) ≫
          ((QuotientStack.pullbackHom g α₀T.hom).u ≫ pullback.fst qAt.π g) = _
      rw [pullbackHom_u_fst, ← Category.assoc]
      have hh2 := h2 T'
        ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T'⟩)).map fA_fib)
        (Over.mk (𝟙 T')) σT'
      have hρ_id' : (ρ T' zT').hom.app (op (Over.mk (𝟙 T'))) σT' = unitSecT' :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (ρ T' zT').inv_hom_id (op (Over.mk (𝟙 T')))) unitSecT'
      have hstep_u : σT'.left ≫ fG_step.u =
          ((ρ T' z_pb).inv.app (op (Over.mk (𝟙 T')))
            (fA_fib.toIso.hom.hom.hom.app (op (Over.mk (𝟙 T'))) unitSecT')).left := by
        rw [← hh2]
        dsimp only
        rw [HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map, hρ_id']
        rfl
      let σ_pb : (Over.post (Functor.id (Over S))).obj (Over.mk (𝟙 T')) ⟶
          Over.mk ((β.app ⟨op T'⟩).toFunctor.obj z_pb).π :=
        (ρ T' z_pb).inv.app (op (Over.mk (𝟙 T')))
          (fA_fib.toIso.hom.hom.hom.app (op (Over.mk (𝟙 T'))) unitSecT')
      obtain ⟨v, hv_left, hv_ρ⟩ := h3 g zT (Over.mk (𝟙 T')) σ_pb
      have hρ_pb : (ρ T' z_pb).hom.app (op (Over.mk (𝟙 T'))) σ_pb =
          fA_fib.toIso.hom.hom.hom.app (op (Over.mk (𝟙 T'))) unitSecT' :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (ρ T' z_pb).inv_hom_id (op (Over.mk (𝟙 T')))) _
      let gOver : (Over.map g).obj (Over.mk (𝟙 T')) ⟶ Over.mk (𝟙 T) :=
        Over.homMk g (by simp)
      let v₀ : (Over.post (Functor.id (Over S))).obj ((Over.map g).obj (Over.mk (𝟙 T'))) ⟶
          Over.mk qT.π :=
        gOver ≫ σT
      have hv₀_ρ : (ρ T zT).hom.app (op ((Over.map g).obj (Over.mk (𝟙 T')))) v₀ =
          (ρ T zT).hom.app (op ((Over.map g).obj (Over.mk (𝟙 T')))) v := by
        rw [← hv_ρ, hρ_pb]
        have hnat := ConcreteCategory.congr_hom ((ρ T zT).hom.naturality gOver.op) σT
        have hρ_id : (ρ T zT).hom.app (op (Over.mk (𝟙 T))) σT = unitSecT :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (ρ T zT).inv_hom_id (op (Over.mk (𝟙 T)))) unitSecT
        change (ρ T zT).hom.app (op ((Over.map g).obj (Over.mk (𝟙 T'))))
          (((Over.post (Functor.id (Over S))).op ⋙
            yoneda.obj (Over.mk qT.π)).map gOver.op σT) = _
        refine hnat.trans ?_
        change ((ShrinkHoms.inverse ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj zT).torsor.sheaf.obj.map
            gOver.op ((ρ T zT).hom.app (op (Over.mk (𝟙 T))) σT) = _
        rw [hρ_id]
        change ((abelianSheafToGrpSheaf (J.over T)).obj (A.over T)).obj.map gOver.op
            (abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T)))
              (Multiplicative.ofAdd 0)) =
          fA_fib.toIso.hom.hom.hom.app (op (Over.mk (𝟙 T'))) unitSecT'
        rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
        simp only [toAdd_ofAdd, map_zero]
        exact (trivialQuotientObjectPullbackIso_hom_app J A B dA g s s' rfl
          (Over.mk (𝟙 T')) 0).symm
      have hv_eq : v = v₀ := by
        have hinj : Function.Injective
            ((ρ T zT).hom.app (op ((Over.map g).obj (Over.mk (𝟙 T'))))) :=
          ((ρ T zT).app (op ((Over.map g).obj (Over.mk (𝟙 T'))))).toEquiv.injective
        exact hinj hv₀_ρ.symm
      rw [hstep_u]
      change (σ_pb.left ≫ comp.u ≫ pullback.fst qT.π g) ≫ α₀T.hom.u = _
      rw [← hv_left, hv_eq]
      change (g ≫ σT.left) ≫ α₀T.hom.u = _
      rw [Category.assoc, hα₀T]
    exact (Category.assoc _ _ _).trans (hLHS.trans (hRHS.symm.trans (Category.assoc _ _ _).symm))
  · have hL : σT'.left ≫
        ((fG_step ≫ comp) ≫ QuotientStack.pullbackHom g α₀T.hom).u ≫ pullback.snd qAt.π g =
        𝟙 T' :=
      (congrArg (σT'.left ≫ ·)
        ((fG_step ≫ comp) ≫ QuotientStack.pullbackHom g α₀T.hom).overT).trans (Over.w σT')
    have hR : σT'.left ≫ (α₀T'.hom ≫ fG_fib).u ≫ pullback.snd qAt.π g = 𝟙 T' :=
      (congrArg (σT'.left ≫ ·) (α₀T'.hom ≫ fG_fib).overT).trans (Over.w σT')
    change σT'.left ≫ ((fG_step ≫ comp) ≫ QuotientStack.pullbackHom g α₀T.hom).u ≫
        pullback.snd qAt.π g =
      σT'.left ≫ (α₀T'.hom ≫ fG_fib).u ≫ pullback.snd qAt.π g
    rw [hL, hR]

set_option backward.isDefEq.respectTransparency false in
/-- Fibre translation square over `T` for the atlas comparison between an abelian quotient stack
`[B / A]` and a geometric quotient stack `[P / Gp]` on `Over S`. -/
theorem atlas_translation_fibre_square
    {S : Scheme.{0}} {J : GrothendieckTopology (Over S)}
    {A B : Sheaf J AddCommGrpCat.{0}} (dA : A ⟶ B)
    [∀ U, LocallySmall.{0} ((abelianQuotientStack J A B dA).obj U)]
    {Gp P : Over S} [GrpObj Gp] [ModObj Gp P] [Smooth Gp.hom]
    (β : Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA) ⟶
      (Functor.id (Over S)).op.toPseudofunctor.comp (quotientSlice Gp P))
    (ρ : ∀ (U : Over S) (z : (Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)).obj ⟨op U⟩),
      (Over.post (Functor.id (Over S))).op ⋙
          yoneda.obj (Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π) ≅
        ((ShrinkHoms.inverse ((abelianQuotientStack J A B dA).obj ⟨op U⟩)).obj z).torsor.sheaf.obj)
    (h2 : ∀ (U : Over S)
      {z z' : (Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)).obj ⟨op U⟩}
      (f : z ⟶ z') (W : Over U)
      (s : (Over.post (Functor.id (Over S))).obj W ⟶ Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π),
      let fP := (ShrinkHoms.inverse ((abelianQuotientStack J A B dA).obj ⟨op U⟩)).map f
      let fG := (β.app ⟨op U⟩).toFunctor.map f
      ((ρ U z').inv.app (op W)
        (fP.toIso.hom.hom.hom.app (op W) ((ρ U z).hom.app (op W) s))).left = s.left ≫ fG.u)
    (T : Over S) (e : A.obj.obj (op T))
    (s' : (B.over T).obj.obj (op (Over.mk (𝟙 T))))
    (ePt : T ⟶ Gp) (p p' : T ⟶ P) (hp : p = lift ePt p' ≫ γ[Gp, P])
    (hact :
      let zT' := (ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
        (trivialQuotientObject J A B dA T s')
      let qT' := (β.app ⟨op T⟩).toFunctor.obj zT'
      let σT' : (Over.post (Functor.id (Over S))).obj (Over.mk (𝟙 T)) ⟶ Over.mk qT'.π :=
        (ρ T zT').inv.app (op (Over.mk (𝟙 T)))
          (abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd 0))
      ((ρ T zT').inv.app (op (Over.mk (𝟙 T)))
        (abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd e) •
          (ρ T zT').hom.app (op (Over.mk (𝟙 T))) σT')).left =
        lift ePt σT'.left ≫ qT'.act.smul)
    (α₀T : (β.app ⟨op T⟩).toFunctor.obj
        ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
          (trivialQuotientObject J A B dA T
            (dA.hom.app (op T) e + (show B.obj.obj (op T) from s')))) ≅
      trivialQuotientStackObjAt Gp P T p)
    (α₀T' : (β.app ⟨op T⟩).toFunctor.obj
        ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
          (trivialQuotientObject J A B dA T s')) ≅
      trivialQuotientStackObjAt Gp P T p')
    (hα₀T :
      ((ρ T ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
          (trivialQuotientObject J A B dA T
            (dA.hom.app (op T) e + (show B.obj.obj (op T) from s'))))).inv.app
        (op (Over.mk (𝟙 T)))
        (abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd 0))).left ≫
      α₀T.hom.u = TauCeti.freeModι Gp T)
    (hα₀T' :
      ((ρ T ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
          (trivialQuotientObject J A B dA T s'))).inv.app
        (op (Over.mk (𝟙 T)))
        (abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd 0))).left ≫
      α₀T'.hom.u = TauCeti.freeModι Gp T) :
    (β.app ⟨op T⟩).toFunctor.map
      ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).map
        (trivialQuotientObjectTranslationIso J A B dA T e
          (dA.hom.app (op T) e + (show B.obj.obj (op T) from s')) s' rfl).hom) ≫ α₀T'.hom =
    α₀T.hom ≫ (trivialQuotientStackObjAtTranslationIso Gp P T ePt p p' hp).hom := by
  let P₀ := Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)
  let s : (B.over T).obj.obj (op (Over.mk (𝟙 T))) :=
    dA.hom.app (op T) e + (show B.obj.obj (op T) from s')
  let zT : P₀.obj ⟨op T⟩ :=
    (ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
      (trivialQuotientObject J A B dA T s)
  let zT' : P₀.obj ⟨op T⟩ :=
    (ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
      (trivialQuotientObject J A B dA T s')
  let qT : QuotientStackObj Gp P T := (β.app ⟨op T⟩).toFunctor.obj zT
  let qT' : QuotientStackObj Gp P T := (β.app ⟨op T⟩).toFunctor.obj zT'
  let unitSecT : (trivialQuotientObject J A B dA T s).torsor.sheaf.obj.obj (op (Over.mk (𝟙 T))) :=
    abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd 0)
  let unitSecT' : (trivialQuotientObject J A B dA T s').torsor.sheaf.obj.obj (op (Over.mk (𝟙 T))) :=
    abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd 0)
  let σT : (Over.post (Functor.id (Over S))).obj (Over.mk (𝟙 T)) ⟶ Over.mk qT.π :=
    (ρ T zT).inv.app (op (Over.mk (𝟙 T))) unitSecT
  let σT' : (Over.post (Functor.id (Over S))).obj (Over.mk (𝟙 T)) ⟶ Over.mk qT'.π :=
    (ρ T zT').inv.app (op (Over.mk (𝟙 T))) unitSecT'
  let tA_fib : trivialQuotientObject J A B dA T s ⟶ trivialQuotientObject J A B dA T s' :=
    (trivialQuotientObjectTranslationIso J A B dA T e s s' rfl).hom
  let tG_fib : trivialQuotientStackObjAt Gp P T p ⟶ trivialQuotientStackObjAt Gp P T p' :=
    (trivialQuotientStackObjAtTranslationIso Gp P T ePt p p' hp).hom
  let fG_trans : qT ⟶ qT' :=
    (β.app ⟨op T⟩).toFunctor.map
      ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).map tA_fib)
  refine quotientStackHom_ext_of_section σT.left (Over.w σT) ?_
  change (σT.left ≫ fG_trans.u) ≫ α₀T'.hom.u = (σT.left ≫ α₀T.hom.u) ≫ tG_fib.u
  have hRHS : (σT.left ≫ α₀T.hom.u) ≫ tG_fib.u =
      lift ePt (TauCeti.freeModι Gp T) ≫ (TauCeti.freeModObj Gp T).smul := by
    rw [hα₀T]
    exact trivialQuotientStackObjAtTranslationIso_hom_u_section Gp P T ePt p p' hp
  have hh2 := h2 T
    ((ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).map tA_fib)
    (Over.mk (𝟙 T)) σT
  have hρ_id_s : (ρ T zT).hom.app (op (Over.mk (𝟙 T))) σT = unitSecT :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (ρ T zT).inv_hom_id (op (Over.mk (𝟙 T)))) unitSecT
  have hρ_id_s' : (ρ T zT').hom.app (op (Over.mk (𝟙 T))) σT' = unitSecT' :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (ρ T zT').inv_hom_id (op (Over.mk (𝟙 T)))) unitSecT'
  have htA_app : tA_fib.toIso.hom.hom.hom.app (op (Over.mk (𝟙 T))) unitSecT =
      abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd e) •
        unitSecT' := by
    rw [trivialQuotientObjectTranslationIso_hom_app]
    let E := abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T)))
    change E (Multiplicative.ofAdd 0) * E (Multiplicative.ofAdd (A.obj.map (𝟙 T).op e)) =
      E (Multiplicative.ofAdd e) * E (Multiplicative.ofAdd 0)
    rw [← E.map_mul, ← E.map_mul]
    congr 1
    have hid : A.obj.map (𝟙 T).op e = e := by simp
    rw [hid]
    exact (zero_add e).trans (add_zero e).symm
  have htrans_u : σT.left ≫ fG_trans.u = lift ePt σT'.left ≫ qT'.act.smul := by
    rw [← hh2]
    dsimp only
    rw [HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map, hρ_id_s]
    exact (congrArg (fun v => ((ρ T zT').inv.app (op (Over.mk (𝟙 T))) v).left)
      (htA_app.trans (congrArg _ hρ_id_s'.symm))).trans hact
  rw [htrans_u, hRHS, Category.assoc]
  have hsmul : qT'.act.smul ≫ α₀T'.hom.u = (Gp ◁ α₀T'.hom.u) ≫ (TauCeti.freeModObj Gp T).smul :=
    IsModHom.smul_hom (A := Gp) (f := α₀T'.hom.u)
  rw [hsmul, lift_whiskerLeft_assoc, hα₀T']

end FibreSquares

section AtlasEquivalence

/-- The big presheaf of sections of a finite locally free sheaf on `V` is a sheaf for the big fppf
topology over `V`. -/
theorem isSheaf_bigPresheaf_fppf {V : Scheme.{0}} (M : FiniteLocallyFreeSheaf V) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over V) M.obj.bigPresheaf.presheaf := by
  have : M.obj.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree M.obj M.property
  exact Scheme.Modules.isSheaf_bigPresheaf_of_le (F := M.obj)
    Scheme.fppfTopology_le_fpqcTopology

/-- The identity functor on `Over V` induces the big fppf topology on `Over V` from itself. -/
theorem bigFlat_id_inducedTopology (V : Scheme.{0}) :
    (Functor.id (Over V)).inducedTopology
      (GrothendieckTopology.over Scheme.fppfTopology V) =
        Scheme.fppfTopology.over V := by
  have htop : (Scheme.fppfTopology.over V).toPrecoverage.toGrothendieck =
      Scheme.fppfTopology.over V := by
    apply le_antisymm
    · exact GrothendieckTopology.toGrothendieck_toPrecoverage_le _
    · intro X S hS
      simpa using Precoverage.generate_mem_toGrothendieck
        (((Scheme.fppfTopology.over V).arrows_mem_toPrecoverage_iff S).2 hS)
  have hrestrict : (Functor.id (Over V)).restrictedTopology
      (Scheme.fppfTopology.over V) = Scheme.fppfTopology.over V := by
    rw [Functor.restrictedTopology, Precoverage.comap_id]
    exact htop
  apply le_antisymm
  · calc
      (Functor.id (Over V)).inducedTopology (Scheme.fppfTopology.over V) ≤
          (Functor.id (Over V)).restrictedTopology (Scheme.fppfTopology.over V) :=
        Functor.inducedTopology_le_restrictedTopology
      _ = Scheme.fppfTopology.over V := hrestrict
  · rw [Functor.le_inducedTopology_iff]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Under `exists_bigPresheaf_iso_pullbackSectionsPresheaf`, addition of sections corresponds to
addition of morphisms `𝒪_T ⟶ q^* M`. -/
theorem bigFlat_bigPresheaf_add
    {V : Scheme.{0}} (M : FiniteLocallyFreeSheaf V)
    (e : M.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (pullbackSectionsPresheaf V).obj M)
    (he : ∀ (T : (Over V)ᵒᵖ) (s : Γ((Scheme.Modules.pullback T.unop.hom).obj M.obj, ⊤)),
      e.hom.app T s =
        ((Scheme.Modules.pullback T.unop.hom).obj M.obj).unitHomEquivTop.symm s) :
    let J := Scheme.fppfTopology.over V
    let A : Sheaf J AddCommGrpCat.{0} := ⟨M.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M⟩
    ∀ (U : Over V) (x y : A.obj.obj (op U)),
      let s (a : A.obj.obj (op U)) :
          𝟙_ ((Functor.id (Over V)).obj U).left.Modules ⟶
            (Scheme.Modules.pullback ((Functor.id (Over V)).obj U).hom).obj M.obj :=
        e.hom.app (op U) a
      s (x + y) = s x + s y := by
  intro J A U x y
  dsimp only
  rw [he (op U) (x + y), he (op U) x, he (op U) y]
  exact unitHomEquivTop_symm_add _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Under `exists_bigPresheaf_iso_pullbackSectionsPresheaf`, the big presheaf map induced by
`d : M₀ ⟶ M₁` intertwines with `(pullbackSectionsPresheaf V).map d`. -/
theorem bigFlat_bigPresheaf_hd
    {V : Scheme.{0}} (M₀ M₁ : FiniteLocallyFreeSheaf V) (d : M₀ ⟶ M₁)
    (e₀ : M₀.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (Functor.id (Over V)).op ⋙ (pullbackSectionsPresheaf V).obj M₀)
    (he₀ : ∀ (T : (Over V)ᵒᵖ) (s : Γ((Scheme.Modules.pullback T.unop.hom).obj M₀.obj, ⊤)),
      e₀.hom.app T s =
        ((Scheme.Modules.pullback T.unop.hom).obj M₀.obj).unitHomEquivTop.symm s)
    (e₁ : M₁.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (Functor.id (Over V)).op ⋙ (pullbackSectionsPresheaf V).obj M₁)
    (he₁ : ∀ (T : (Over V)ᵒᵖ) (s : Γ((Scheme.Modules.pullback T.unop.hom).obj M₁.obj, ⊤)),
      e₁.hom.app T s =
        ((Scheme.Modules.pullback T.unop.hom).obj M₁.obj).unitHomEquivTop.symm s) :
    let J := Scheme.fppfTopology.over V
    let A : Sheaf J AddCommGrpCat.{0} := ⟨M₀.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₀⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨M₁.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₁⟩
    let dA : A ⟶ B :=
      ObjectProperty.homMk
        ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).map
          ((Scheme.bigPresheafFunctor V).map d.hom))
    Functor.whiskerRight dA.hom (CategoryTheory.forget AddCommGrpCat) ≫ e₁.hom =
      e₀.hom ≫ Functor.whiskerLeft (Functor.id (Over V)).op
        ((pullbackSectionsPresheaf V).map d) := by
  intro J A B dA
  refine NatTrans.ext (funext fun T => ConcreteCategory.hom_ext _ _ fun s => ?_)
  rcases T with ⟨T⟩
  have hL : ((Functor.whiskerRight dA.hom (CategoryTheory.forget AddCommGrpCat) ≫ e₁.hom).app (op T)) s =
      e₁.hom.app (op T) (((Scheme.Modules.pullback T.hom).map d.hom).app ⊤ s) := by
    change e₁.hom.app (op T) (((Scheme.bigPresheafFunctor V).map d.hom).app (op T) s) = _
    exact congrArg (e₁.hom.app (op T)) (Scheme.bigPresheafFunctor_map_app_apply d.hom T s)
  have hR : ((e₀.hom ≫ Functor.whiskerLeft (Functor.id (Over V)).op
      ((pullbackSectionsPresheaf V).map d)).app (op T)) s =
      e₀.hom.app (op T) s ≫ (Scheme.Modules.pullback T.hom).map d.hom :=
    pullbackSectionsPresheaf_map_app_apply d (op T) (e₀.hom.app (op T) s)
  rw [hL, hR, he₁ (op T) (((Scheme.Modules.pullback T.hom).map d.hom).app ⊤ s), he₀ (op T) s]
  let L := (Scheme.Modules.pullback T.hom).obj M₀.obj
  let R := (Scheme.Modules.pullback T.hom).obj M₁.obj
  have hEq : (show 𝟙_ T.left.Modules ⟶ L from L.unitHomEquivTop.symm s) ≫
      (Scheme.Modules.pullback T.hom).map d.hom =
      R.unitHomEquivTop.symm (((Scheme.Modules.pullback T.hom).map d.hom).app ⊤ s) := by
    apply R.unitHomEquivTop.injective
    rw [Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hEq.symm

set_option backward.isDefEq.respectTransparency false in
/-- Specialization of `exists_vectorQuotient_torsorPackage` to the big fppf site of `V`. -/
theorem bigFlat_exists_torsorPackage
    {V : Scheme.{0}} (M₀ M₁ : FiniteLocallyFreeSheaf V) (d : M₀ ⟶ M₁)
    (e₀ : M₀.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (Functor.id (Over V)).op ⋙ (pullbackSectionsPresheaf V).obj M₀)
    (he₀ : ∀ (T : (Over V)ᵒᵖ) (s : Γ((Scheme.Modules.pullback T.unop.hom).obj M₀.obj, ⊤)),
      e₀.hom.app T s =
        ((Scheme.Modules.pullback T.unop.hom).obj M₀.obj).unitHomEquivTop.symm s)
    (e₁ : M₁.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (Functor.id (Over V)).op ⋙ (pullbackSectionsPresheaf V).obj M₁)
    (he₁ : ∀ (T : (Over V)ᵒᵖ) (s : Γ((Scheme.Modules.pullback T.unop.hom).obj M₁.obj, ⊤)),
      e₁.hom.app T s =
        ((Scheme.Modules.pullback T.unop.hom).obj M₁.obj).unitHomEquivTop.symm s) :
    let J := Scheme.fppfTopology.over V
    let A : Sheaf J AddCommGrpCat.{0} := ⟨M₀.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₀⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨M₁.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₁⟩
    let dA : A ⟶ B :=
      ObjectProperty.homMk
        ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).map
          ((Scheme.bigPresheafFunctor V).map d.hom))
    let Gp := (vectorBundleTranslationAction d).1.X
    let P := (vectorBundleTranslationAction d).2.X
    letI : GrpObj Gp := (vectorBundleTranslationAction d).1.grp
    letI : ModObj Gp P := (vectorBundleTranslationAction d).2.mod
    haveI : ∀ U, LocallySmall.{0} ((abelianQuotientStack J A B dA).obj U) :=
      fun U => abelianQuotientStack_locallySmall J A B dA U.as
    let P₀ := Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)
    let sheafFibre (U : Over V) : P₀.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B dA U :=
      ShrinkHoms.inverse ((abelianQuotientStack J A B dA).obj ⟨op U⟩)
    ∃ (β : P₀ ⟶ (Functor.id (Over V)).op.toPseudofunctor.comp (quotientSlice Gp P)),
      (∀ U : Over V, (β.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
      ∃ (ρ : ∀ (U : Over V) (z : P₀.obj ⟨op U⟩),
        (Over.post (Functor.id (Over V))).op ⋙
            yoneda.obj (Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π) ≅
          ((sheafFibre U).obj z).torsor.sheaf.obj),
      (∀ (U : Over V) (z : P₀.obj ⟨op U⟩) (W : Over U) (a₀ : (A.over U).obj.obj (op W))
          (s : (Over.post (Functor.id (Over V))).obj W ⟶
            Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π),
        ((ρ U z).inv.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
            (Multiplicative.ofAdd a₀) • (ρ U z).hom.app (op W) s)).left =
          lift ((totalSpaceHomEquiv M₀ ((Functor.id (Over V)).obj W.left)).symm
              (e₀.hom.app (op W.left) a₀))
            (show (Functor.id (Over V)).obj W.left ⟶
              ((β.app ⟨op U⟩).toFunctor.obj z).E from s.left) ≫
              ((β.app ⟨op U⟩).toFunctor.obj z).act.smul ∧
        e₁.hom.app (op W.left) (((sheafFibre U).obj z).toB W ((ρ U z).hom.app (op W) s)) =
          totalSpaceHomEquiv M₁ ((Functor.id (Over V)).obj W.left)
            (s.left ≫ ((β.app ⟨op U⟩).toFunctor.obj z).eps)) ∧
      (∀ (U : Over V) {z z' : P₀.obj ⟨op U⟩} (f : z ⟶ z') (W : Over U)
          (s : (Over.post (Functor.id (Over V))).obj W ⟶
            Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π),
        let fP := (sheafFibre U).map f
        let fG := (β.app ⟨op U⟩).toFunctor.map f
        ((ρ U z').inv.app (op W)
          (fP.toIso.hom.hom.hom.app (op W) ((ρ U z).hom.app (op W) s))).left = s.left ≫ fG.u) ∧
      (∀ {U U' : Over V} (h : U' ⟶ U) (z : P₀.obj ⟨op U⟩) (W : Over U'),
        let z' := (P₀.map h.op.toLoc).toFunctor.obj z
        let q := (β.app ⟨op U⟩).toFunctor.obj z
        let comp : (β.app ⟨op U'⟩).toFunctor.obj z' ⟶
            QuotientStack.pullbackObj ((Functor.id (Over V)).map h) q :=
          (β.naturality h.op.toLoc).hom.toNatTrans.app z
        ∀ s : (Over.post (Functor.id (Over V))).obj W ⟶
            Over.mk ((β.app ⟨op U'⟩).toFunctor.obj z').π,
          ∃ v : (Over.post (Functor.id (Over V))).obj ((Over.map h).obj W) ⟶ Over.mk q.π,
            v.left = s.left ≫ comp.u ≫ pullback.fst q.π ((Functor.id (Over V)).map h) ∧
            (ρ U' z').hom.app (op W) s = (ρ U z).hom.app (op ((Over.map h).obj W)) v) := by
  intro J A B dA Gp P P₀ sheafFibre
  let : GrpObj Gp := (vectorBundleTranslationAction d).1.grp
  let : ModObj Gp P := (vectorBundleTranslationAction d).2.mod
  have hsmall : ∀ U, LocallySmall.{0} ((abelianQuotientStack J A B dA).obj U) :=
    fun U => abelianQuotientStack_locallySmall J A B dA U.as
  exact (exists_vectorQuotient_torsorPackage dA d
    (Functor.id (Over V)) (bigFlat_id_inducedTopology V) e₀ e₁
    (bigFlat_bigPresheaf_hd M₀ M₁ d e₀ he₀ e₁ he₁)
    (bigFlat_bigPresheaf_add M₀ e₀ he₀)
    (bigFlat_bigPresheaf_add M₁ e₁ he₁)
    (abelianQuotientStack_shrinkHoms_isStack dA).toIsPrestack).elim fun β hβρ =>
      ⟨β, hβρ.1, hβρ.2.elim fun ρ h1234 =>
        ⟨ρ, h1234.1, h1234.2.1, h1234.2.2.1⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Assembly of `exists_bigFlat_quotient_total_equivalence_atlas` from a torsor comparison
package `(β, ρ)` over `Over V`. -/
theorem exists_atlas_of_torsorPackage
    {V : Scheme.{0}} (M₀ M₁ : FiniteLocallyFreeSheaf V) (d : M₀ ⟶ M₁)
    (e₀ : M₀.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (Functor.id (Over V)).op ⋙ (pullbackSectionsPresheaf V).obj M₀)
    (he₀ : ∀ (T : (Over V)ᵒᵖ) (s : Γ((Scheme.Modules.pullback T.unop.hom).obj M₀.obj, ⊤)),
      e₀.hom.app T s =
        ((Scheme.Modules.pullback T.unop.hom).obj M₀.obj).unitHomEquivTop.symm s)
    (e₁ : M₁.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (Functor.id (Over V)).op ⋙ (pullbackSectionsPresheaf V).obj M₁)
    (he₁ : ∀ (T : (Over V)ᵒᵖ) (s : Γ((Scheme.Modules.pullback T.unop.hom).obj M₁.obj, ⊤)),
      e₁.hom.app T s =
        ((Scheme.Modules.pullback T.unop.hom).obj M₁.obj).unitHomEquivTop.symm s) :
    let J := Scheme.fppfTopology.over V
    let A : Sheaf J AddCommGrpCat.{0} := ⟨M₀.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₀⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨M₁.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₁⟩
    let dA : A ⟶ B :=
      ObjectProperty.homMk
        ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).map
          ((Scheme.bigPresheafFunctor V).map d.hom))
    let Gp := (vectorBundleTranslationAction d).1.X
    let P := (vectorBundleTranslationAction d).2.X
    letI : GrpObj Gp := (vectorBundleTranslationAction d).1.grp
    letI : ModObj Gp P := (vectorBundleTranslationAction d).2.mod
    haveI : Smooth Gp.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme M₀
    haveI : ∀ U, LocallySmall.{0} ((abelianQuotientStack J A B dA).obj U) :=
      fun U => abelianQuotientStack_locallySmall J A B dA U.as
    let P₀ := Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B dA)
    let sheafFibre (U : Over V) : P₀.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B dA U :=
      ShrinkHoms.inverse ((abelianQuotientStack J A B dA).obj ⟨op U⟩)
    ∀ (β : P₀ ⟶ (Functor.id (Over V)).op.toPseudofunctor.comp (quotientSlice Gp P))
      (_ : ∀ U : Over V, (β.app ⟨op U⟩).toFunctor.IsEquivalence)
      (ρ : ∀ (U : Over V) (z : P₀.obj ⟨op U⟩),
        (Over.post (Functor.id (Over V))).op ⋙
            yoneda.obj (Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π) ≅
          ((sheafFibre U).obj z).torsor.sheaf.obj),
      (∀ (U : Over V) (z : P₀.obj ⟨op U⟩) (W : Over U) (a₀ : (A.over U).obj.obj (op W))
          (s : (Over.post (Functor.id (Over V))).obj W ⟶
            Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π),
        ((ρ U z).inv.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
            (Multiplicative.ofAdd a₀) • (ρ U z).hom.app (op W) s)).left =
          lift ((totalSpaceHomEquiv M₀ ((Functor.id (Over V)).obj W.left)).symm
              (e₀.hom.app (op W.left) a₀))
            (show (Functor.id (Over V)).obj W.left ⟶
              ((β.app ⟨op U⟩).toFunctor.obj z).E from s.left) ≫
              ((β.app ⟨op U⟩).toFunctor.obj z).act.smul ∧
        e₁.hom.app (op W.left) (((sheafFibre U).obj z).toB W ((ρ U z).hom.app (op W) s)) =
          totalSpaceHomEquiv M₁ ((Functor.id (Over V)).obj W.left)
            (s.left ≫ ((β.app ⟨op U⟩).toFunctor.obj z).eps)) →
      (∀ (U : Over V) {z z' : P₀.obj ⟨op U⟩} (f : z ⟶ z') (W : Over U)
          (s : (Over.post (Functor.id (Over V))).obj W ⟶
            Over.mk ((β.app ⟨op U⟩).toFunctor.obj z).π),
        let fP := (sheafFibre U).map f
        let fG := (β.app ⟨op U⟩).toFunctor.map f
        ((ρ U z').inv.app (op W)
          (fP.toIso.hom.hom.hom.app (op W) ((ρ U z).hom.app (op W) s))).left = s.left ≫ fG.u) →
      (∀ {U U' : Over V} (h : U' ⟶ U) (z : P₀.obj ⟨op U⟩) (W : Over U'),
        let z' := (P₀.map h.op.toLoc).toFunctor.obj z
        let q := (β.app ⟨op U⟩).toFunctor.obj z
        let comp : (β.app ⟨op U'⟩).toFunctor.obj z' ⟶
            QuotientStack.pullbackObj ((Functor.id (Over V)).map h) q :=
          (β.naturality h.op.toLoc).hom.toNatTrans.app z
        ∀ s : (Over.post (Functor.id (Over V))).obj W ⟶
            Over.mk ((β.app ⟨op U'⟩).toFunctor.obj z').π,
          ∃ v : (Over.post (Functor.id (Over V))).obj ((Over.map h).obj W) ⟶ Over.mk q.π,
            v.left = s.left ≫ comp.u ≫ pullback.fst q.π ((Functor.id (Over V)).map h) ∧
            (ρ U' z').hom.app (op W) s = (ρ U z).hom.app (op ((Over.map h).obj W)) v) →
      ∃ (G : (abelianQuotientStack J A B dA).CoGrothendieck ⥤
          (quotientSlice Gp P).CoGrothendieck)
        (_ : G.IsEquivalence)
        (hforget : G ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice Gp P) ≅
          Pseudofunctor.CoGrothendieck.forget (abelianQuotientStack J A B dA))
        (α : ∀ (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
          G.obj ⟨T, trivialQuotientObject J A B dA T s⟩ ≅
            ⟨T, trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s)⟩),
        (∀ (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
          (Pseudofunctor.CoGrothendieck.forget (quotientSlice Gp P)).map (α T s).hom =
            hforget.hom.app ⟨T, trivialQuotientObject J A B dA T s⟩) ∧
        (∀ {T' T : Over V} (g : T' ⟶ T) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
          G.map (⟨g, (trivialQuotientObjectPullbackIso J A B dA g s (B.obj.map g.op s) rfl).hom⟩ :
            (⟨T', trivialQuotientObject J A B dA T' (B.obj.map g.op s)⟩ :
              (abelianQuotientStack J A B dA).CoGrothendieck) ⟶
            (⟨T, trivialQuotientObject J A B dA T s⟩ :
              (abelianQuotientStack J A B dA).CoGrothendieck)) ≫ (α T s).hom =
          (α T' (B.obj.map g.op s)).hom ≫
            (⟨g, (trivialQuotientStackObjAtPullbackIso Gp P g
              (totalSpaceSectionPoint M₁ T s)
              (totalSpaceSectionPoint M₁ T' (B.obj.map g.op s))
              (totalSpaceSectionPoint_restrict M₁ g s)).hom⟩ :
              (⟨T', trivialQuotientStackObjAt Gp P T'
                (totalSpaceSectionPoint M₁ T' (B.obj.map g.op s))⟩ :
                (quotientSlice Gp P).CoGrothendieck) ⟶
              (⟨T, trivialQuotientStackObjAt Gp P T
                (totalSpaceSectionPoint M₁ T s)⟩ :
                (quotientSlice Gp P).CoGrothendieck))) ∧
        (∀ (T : Over V) (e : A.obj.obj (op T))
            (s' : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
          let s : (B.over T).obj.obj (op (Over.mk (𝟙 T))) :=
            dA.hom.app (op T) e + (show B.obj.obj (op T) from s')
          G.map ((Pseudofunctor.CoGrothendieck.ι _ T).map
            (trivialQuotientObjectTranslationIso J A B dA T e s s' rfl).hom) ≫
            (α T s').hom =
          (α T s).hom ≫
            (Pseudofunctor.CoGrothendieck.ι _ T).map
              ((trivialQuotientStackObjAtTranslationIso Gp P T
                (totalSpaceSectionPoint M₀ T e) (totalSpaceSectionPoint M₁ T s)
                (totalSpaceSectionPoint M₁ T s')
                (totalSpaceSectionPoint_translation d T e s')).hom)) := by
  intro J A B dA Gp P P₀ sheafFibre β hβ ρ h1 h2 h3
  let : GrpObj Gp := (vectorBundleTranslationAction d).1.grp
  let : ModObj Gp P := (vectorBundleTranslationAction d).2.mod
  have : Smooth Gp.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme M₀
  have hsmall : ∀ U, LocallySmall.{0} ((abelianQuotientStack J A B dA).obj U) :=
    fun U => abelianQuotientStack_locallySmall J A B dA U.as
  let cInv := shrinkHomsTotalComparisonInv (Q := abelianQuotientStack J A B dA)
  have _ : (Pseudofunctor.CoGrothendieck.map β).IsEquivalence :=
    coGrothendieckMap_isEquivalence β (fun U => hβ U.as.unop)
  have _ : (coGrothendieckPrecomp (Functor.id (Over V)) (quotientSlice Gp P)).IsEquivalence :=
    coGrothendieckPrecomp_isEquivalence (Functor.id (Over V)) (quotientSlice Gp P)
  let G := cInv ⋙ Pseudofunctor.CoGrothendieck.map β ⋙
    coGrothendieckPrecomp (Functor.id (Over V)) (quotientSlice Gp P)
  have hG : G.IsEquivalence := Functor.isEquivalence_trans _ _
  let zObj (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))) : P₀.obj ⟨op T⟩ :=
    (ShrinkHoms.functor ((abelianQuotientStack J A B dA).obj ⟨op T⟩)).obj
      (trivialQuotientObject J A B dA T s)
  let qObj (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))) :
      QuotientStackObj Gp P T :=
    (β.app ⟨op T⟩).toFunctor.obj (zObj T s)
  let unitSec (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))) :
      (trivialQuotientObject J A B dA T s).torsor.sheaf.obj.obj (op (Over.mk (𝟙 T))) :=
    abelianSheafToGrpSheafObjEquiv (A.over T) (op (Over.mk (𝟙 T))) (Multiplicative.ofAdd 0)
  let σOver (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))) :
      (Over.post (Functor.id (Over V))).obj (Over.mk (𝟙 T)) ⟶ Over.mk (qObj T s).π :=
    (ρ T (zObj T s)).inv.app (op (Over.mk (𝟙 T))) (unitSec T s)
  have hσ_eps : ∀ (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
      (σOver T s).left ≫ (qObj T s).eps = totalSpaceSectionPoint M₁ T s := by
    intro T s
    have h12 := (h1 T (zObj T s) (Over.mk (𝟙 T)) 0 (σOver T s)).2
    have hρid : (ρ T (zObj T s)).hom.app (op (Over.mk (𝟙 T))) (σOver T s) = unitSec T s :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (ρ T (zObj T s)).inv_hom_id (op (Over.mk (𝟙 T)))) (unitSec T s)
    rw [hρid] at h12
    have htoB : (trivialQuotientObject J A B dA T s).toB (Over.mk (𝟙 T)) (unitSec T s) = s := by
      rw [trivialQuotientObject_toB]
      simp only [map_zero, zero_add]
      rw [Sheaf.over_obj_map_apply]
      change B.obj.map (𝟙 T).op s = s
      simp
    change e₁.hom.app (op T) ((trivialQuotientObject J A B dA T s).toB (Over.mk (𝟙 T))
      (unitSec T s)) = totalSpaceHomEquiv M₁ T ((σOver T s).left ≫ (qObj T s).eps) at h12
    rw [htoB, he₁ (op T) s] at h12
    simp only [unop_op] at h12
    rw [totalSpaceSectionPoint_def]
    have h := congrArg (totalSpaceHomEquiv M₁ T).symm h12
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  let α₀ (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))) :
      qObj T s ≅ trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s) :=
    quotientStackObjIsoOfSections (qObj T s)
      (trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s))
      (σOver T s).left (Over.w (σOver T s))
      (TauCeti.freeModι Gp T) (freeModι_trivialQuotientStackObjAt Gp P T _).1
      ((hσ_eps T s).trans (freeModι_trivialQuotientStackObjAt Gp P T _).2.symm)
  have hα₀ : ∀ (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
      (σOver T s).left ≫ (α₀ T s).hom.u = TauCeti.freeModι Gp T :=
    fun T s => quotientStackObjIsoOfSections_hom_u_section _ _ _ _ _ _ _
  let α (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))) :
      G.obj ⟨T, trivialQuotientObject J A B dA T s⟩ ≅
        ⟨T, trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s)⟩ :=
    eqToIso (shrinkHomsTotalComp_obj β ⟨T, trivialQuotientObject J A B dA T s⟩) ≪≫
      (Pseudofunctor.CoGrothendieck.ι (quotientSlice Gp P) T).mapIso (α₀ T s)
  refine ⟨G, hG, eqToIso (shrinkHomsTotalComp_forget β), α, ?_, ?_, ?_⟩
  · intro T s
    exact shrinkHomsTotalComp_forget_map_iso β T _ _ (α₀ T s)
  · intro T' T g s
    have hfib := atlas_pullback_fibre_square dA β ρ h2 h3 g s
      (totalSpaceSectionPoint M₁ T s)
      (totalSpaceSectionPoint M₁ T' (B.obj.map g.op s))
      (totalSpaceSectionPoint_restrict M₁ g s)
      (α₀ T s) (α₀ T' (B.obj.map g.op s))
      (hα₀ T s) (hα₀ T' (B.obj.map g.op s))
    have hsq := @shrinkHomsTotalComp_pullback_square (Over V) _
      (abelianQuotientStack J A B dA) hsmall (quotientSlice Gp P) β T' T g
      (trivialQuotientObject J A B dA T' (B.obj.map g.op s))
      (trivialQuotientObject J A B dA T s)
      (trivialQuotientObjectPullbackIso J A B dA g s (B.obj.map g.op s) rfl).hom
      (trivialQuotientStackObjAt Gp P T' (totalSpaceSectionPoint M₁ T' (B.obj.map g.op s)))
      (trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s))
      (trivialQuotientStackObjAtPullbackIso Gp P g
        (totalSpaceSectionPoint M₁ T s)
        (totalSpaceSectionPoint M₁ T' (B.obj.map g.op s))
        (totalSpaceSectionPoint_restrict M₁ g s)).hom
      (α₀ T' (B.obj.map g.op s)) (α₀ T s) hfib
    exact hsq
  · intro T e s' s
    have hfib := atlas_translation_fibre_square dA β ρ h2 T e s'
      (totalSpaceSectionPoint M₀ T e) (totalSpaceSectionPoint M₁ T s)
      (totalSpaceSectionPoint M₁ T s') (totalSpaceSectionPoint_translation d T e s')
      ((h1 T (zObj T s') (Over.mk (𝟙 T)) e (σOver T s')).1.trans
        (congrArg (fun x => lift x (σOver T s').left ≫ (qObj T s').act.smul)
          ((congrArg (totalSpaceHomEquiv M₀ T).symm (he₀ (op T) e)).trans
            (totalSpaceSectionPoint_def M₀ T e).symm)))
      (α₀ T s) (α₀ T s')
      (hα₀ T s) (hα₀ T s')
    have hsq := @shrinkHomsTotalComp_fiber_square (Over V) _
      (abelianQuotientStack J A B dA) hsmall (quotientSlice Gp P) β T
      (trivialQuotientObject J A B dA T s)
      (trivialQuotientObject J A B dA T s')
      (trivialQuotientObjectTranslationIso J A B dA T e s s' rfl).hom
      (trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s))
      (trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s'))
      (trivialQuotientStackObjAtTranslationIso Gp P T
        (totalSpaceSectionPoint M₀ T e) (totalSpaceSectionPoint M₁ T s)
        (totalSpaceSectionPoint M₁ T s')
        (totalSpaceSectionPoint_translation d T e s')).hom
      (α₀ T s) (α₀ T s') hfib
    exact hsq

set_option backward.isDefEq.respectTransparency false in
/-- For a morphism `d : M₀ ⟶ M₁` of finite locally free sheaves on a scheme `V`, the equivalence
between the total category of the abelian quotient stack `[M₁ / M₀]` on the big fppf site of `V`
and the total category of the geometric quotient `[V(M₁) / V(M₀)]` commutes with the forgetful
functors to `Over V`, carries the trivial-torsor atlas objects at sections `s` of `M₁` to the
trivial-torsor objects at `totalSpaceSectionPoint M₁ T s` naturally in `T` and `s`, and carries
translations by sections `e` of `M₀` to translations by `totalSpaceSectionPoint M₀ T e`. -/
theorem exists_bigFlat_quotient_total_equivalence_atlas
    {V : Scheme.{0}} (M₀ M₁ : FiniteLocallyFreeSheaf V) (d : M₀ ⟶ M₁) :
    let J := Scheme.fppfTopology.over V
    let A : Sheaf J AddCommGrpCat.{0} := ⟨M₀.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₀⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨M₁.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₁⟩
    let dA : A ⟶ B :=
      ObjectProperty.homMk
        ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).map
          ((Scheme.bigPresheafFunctor V).map d.hom))
    let Gp := (vectorBundleTranslationAction d).1.X
    let P := (vectorBundleTranslationAction d).2.X
    letI : GrpObj Gp := (vectorBundleTranslationAction d).1.grp
    letI : ModObj Gp P := (vectorBundleTranslationAction d).2.mod
    haveI : Smooth Gp.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme M₀
    ∃ (G : (abelianQuotientStack J A B dA).CoGrothendieck ⥤
        (quotientSlice Gp P).CoGrothendieck)
      (_ : G.IsEquivalence)
      (hforget : G ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice Gp P) ≅
        Pseudofunctor.CoGrothendieck.forget (abelianQuotientStack J A B dA))
      (α : ∀ (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
        G.obj ⟨T, trivialQuotientObject J A B dA T s⟩ ≅
          ⟨T, trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s)⟩),
      (∀ (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
        (Pseudofunctor.CoGrothendieck.forget (quotientSlice Gp P)).map (α T s).hom =
          hforget.hom.app ⟨T, trivialQuotientObject J A B dA T s⟩) ∧
      (∀ {T' T : Over V} (g : T' ⟶ T) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
        G.map (⟨g, (trivialQuotientObjectPullbackIso J A B dA g s (B.obj.map g.op s) rfl).hom⟩ :
          (⟨T', trivialQuotientObject J A B dA T' (B.obj.map g.op s)⟩ :
            (abelianQuotientStack J A B dA).CoGrothendieck) ⟶
          (⟨T, trivialQuotientObject J A B dA T s⟩ :
            (abelianQuotientStack J A B dA).CoGrothendieck)) ≫ (α T s).hom =
        (α T' (B.obj.map g.op s)).hom ≫
          (⟨g, (trivialQuotientStackObjAtPullbackIso Gp P g
            (totalSpaceSectionPoint M₁ T s)
            (totalSpaceSectionPoint M₁ T' (B.obj.map g.op s))
            (totalSpaceSectionPoint_restrict M₁ g s)).hom⟩ :
            (⟨T', trivialQuotientStackObjAt Gp P T'
              (totalSpaceSectionPoint M₁ T' (B.obj.map g.op s))⟩ :
              (quotientSlice Gp P).CoGrothendieck) ⟶
            (⟨T, trivialQuotientStackObjAt Gp P T
              (totalSpaceSectionPoint M₁ T s)⟩ :
              (quotientSlice Gp P).CoGrothendieck))) ∧
      (∀ (T : Over V) (e : A.obj.obj (op T))
          (s' : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
        let s : (B.over T).obj.obj (op (Over.mk (𝟙 T))) :=
          dA.hom.app (op T) e + (show B.obj.obj (op T) from s')
        G.map ((Pseudofunctor.CoGrothendieck.ι _ T).map
          (trivialQuotientObjectTranslationIso J A B dA T e s s' rfl).hom) ≫
          (α T s').hom =
        (α T s).hom ≫
          (Pseudofunctor.CoGrothendieck.ι _ T).map
            ((trivialQuotientStackObjAtTranslationIso Gp P T
              (totalSpaceSectionPoint M₀ T e) (totalSpaceSectionPoint M₁ T s)
              (totalSpaceSectionPoint M₁ T s')
              (totalSpaceSectionPoint_translation d T e s')).hom)) :=
  (exists_bigPresheaf_iso_pullbackSectionsPresheaf M₀).elim fun e₀ he₀ =>
    (exists_bigPresheaf_iso_pullbackSectionsPresheaf M₁).elim fun e₁ he₁ =>
      (bigFlat_exists_torsorPackage M₀ M₁ d
        (e₀ ≪≫ (Functor.leftUnitor _).symm) he₀
        (e₁ ≪≫ (Functor.leftUnitor _).symm) he₁).elim fun β hβρ =>
          hβρ.2.elim fun ρ h123 =>
            exists_atlas_of_torsorPackage M₀ M₁ d
              (e₀ ≪≫ (Functor.leftUnitor _).symm) he₀
              (e₁ ≪≫ (Functor.leftUnitor _).symm) he₁
              β hβρ.1 ρ h123.1 h123.2.1 h123.2.2

end AtlasEquivalence

end HodgeAtoms.Stack

end
