module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.section_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor.shrink_homs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.shrink_homs_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.torsor_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.quotient_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# Atlas and translation comparison for the big flat quotient equivalence

For a morphism `d : M₀ ⟶ M₁` of finite locally free sheaves on a scheme `V`, the equivalence
between the total category of the abelian quotient stack `[M₁ / M₀]` on the big fppf site of `V`
and the total category of the geometric quotient `[V(M₁) / V(M₀)]` carries the trivial-torsor atlas
objects at sections `s` of `M₁` to the trivial-torsor objects at the corresponding points of
`V(M₁)`, naturally under base change and compatibly with translations by sections of `M₀`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack


universe w w₀ v u u₀

section ShrinkHoms

variable {C : Type u} [Category.{v} C]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the composition constraint of `shrinkHoms` is the image of the original. -/
theorem shrinkHoms_mapComp_inv_app {B : Type u} [Category.{v} B]
    {Q : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    {a b c : LocallyDiscrete Bᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (x : Q.obj a) :
    ((Pseudofunctor.shrinkHoms Q).mapComp f g).inv.toNatTrans.app
        ((ShrinkHoms.functor (Q.obj a)).obj x) =
      (ShrinkHoms.functor (Q.obj c)).map ((Q.mapComp f g).inv.toNatTrans.app x) := by
  let F := ShrinkHoms.functor (Q.obj c)
  let a' := ((Pseudofunctor.shrinkHoms Q).mapComp f g).hom.toNatTrans.app
    ((ShrinkHoms.functor (Q.obj a)).obj x)
  let b' := ((Pseudofunctor.shrinkHoms Q).mapComp f g).inv.toNatTrans.app
    ((ShrinkHoms.functor (Q.obj a)).obj x)
  let c' := F.map ((Q.mapComp f g).inv.toNatTrans.app x)
  have ha : a' = F.map ((Q.mapComp f g).hom.toNatTrans.app x) :=
    HodgeAtoms.Stack.shrinkHoms_mapComp_hom_app Q f g x
  have hba : b' ≫ a' = 𝟙 _ :=
    Cat.Hom.inv_hom_id_toNatTrans_app
      ((Pseudofunctor.shrinkHoms Q).mapComp f g) _
  have hac : a' ≫ c' = 𝟙 _ := by
    rw [ha]
    dsimp only [c']
    rw [← Functor.map_comp]
    have h := Cat.Hom.hom_inv_id_toNatTrans_app (Q.mapComp f g) x
    rw [show (Q.mapComp f g).hom.toNatTrans.app x ≫
        (Q.mapComp f g).inv.toNatTrans.app x = 𝟙 _ from h]
    exact F.map_id _
  show b' = c'
  calc b' = b' ≫ 𝟙 _ := (Category.comp_id b').symm
    _ = b' ≫ (a' ≫ c') := by rw [hac]
    _ = (b' ≫ a') ≫ c' := (Category.assoc b' a' c').symm
    _ = c' := by
      rw [hba]
      exact Category.id_comp c'

/-- The forward identity constraint of `shrinkHoms` is the image of the original. -/
theorem shrinkHoms_mapId_hom_app {B : Type u} [Category.{v} B]
    {Q : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    (a : LocallyDiscrete Bᵒᵖ) (x : Q.obj a) :
    ((Pseudofunctor.shrinkHoms Q).mapId a).hom.toNatTrans.app
        ((ShrinkHoms.functor (Q.obj a)).obj x) =
      (ShrinkHoms.functor (Q.obj a)).map ((Q.mapId a).hom.toNatTrans.app x) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the identity constraint of `shrinkHoms` is the image of the original. -/
theorem shrinkHoms_mapId_inv_app {B : Type u} [Category.{v} B]
    {Q : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    (a : LocallyDiscrete Bᵒᵖ) (x : Q.obj a) :
    ((Pseudofunctor.shrinkHoms Q).mapId a).inv.toNatTrans.app
        ((ShrinkHoms.functor (Q.obj a)).obj x) =
      (ShrinkHoms.functor (Q.obj a)).map ((Q.mapId a).inv.toNatTrans.app x) := by
  let F := ShrinkHoms.functor (Q.obj a)
  let a' := ((Pseudofunctor.shrinkHoms Q).mapId a).hom.toNatTrans.app (F.obj x)
  let b' := ((Pseudofunctor.shrinkHoms Q).mapId a).inv.toNatTrans.app (F.obj x)
  let c' := F.map ((Q.mapId a).inv.toNatTrans.app x)
  have ha : a' = F.map ((Q.mapId a).hom.toNatTrans.app x) :=
    shrinkHoms_mapId_hom_app a x
  have hba : b' ≫ a' = 𝟙 _ :=
    Cat.Hom.inv_hom_id_toNatTrans_app ((Pseudofunctor.shrinkHoms Q).mapId a) _
  have hac : a' ≫ c' = 𝟙 _ := by
    rw [ha]
    dsimp only [c']
    rw [← Functor.map_comp]
    have h := Cat.Hom.hom_inv_id_toNatTrans_app (Q.mapId a) x
    rw [show (Q.mapId a).hom.toNatTrans.app x ≫
        (Q.mapId a).inv.toNatTrans.app x = 𝟙 _ from h]
    exact F.map_id _
  show b' = c'
  calc b' = b' ≫ 𝟙 _ := (Category.comp_id b').symm
    _ = b' ≫ (a' ≫ c') := by rw [hac]
    _ = (b' ≫ a') ≫ c' := (Category.assoc b' a' c').symm
    _ = c' := by
      rw [hba]
      exact Category.id_comp c'

/-- Unfolding the map of `shrinkHoms` on a morphism after applying the inverse. -/
theorem shrinkHoms_map_toFunctor_map {B : Type u} [Category.{v} B]
    {Q : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    {a b : LocallyDiscrete Bᵒᵖ} (f : a ⟶ b) {X Y : ShrinkHoms (Q.obj a)} (h : X ⟶ Y) :
    (ShrinkHoms.inverse (Q.obj b)).map
        (((Pseudofunctor.shrinkHoms Q).map f).toFunctor.map h) =
      (Q.map f).toFunctor.map ((ShrinkHoms.inverse (Q.obj a)).map h) := by
  exact HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map _

set_option backward.isDefEq.respectTransparency false in
/-- Explicit base-preserving inverse of `shrinkHomsTotalComparison`. -/
noncomputable def shrinkHomsTotalComparisonInv {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}}
    [∀ T, LocallySmall.{w₀} (Q.obj T)] :
    Pseudofunctor.CoGrothendieck Q ⥤
      Pseudofunctor.CoGrothendieck (show LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀} from
        Pseudofunctor.shrinkHoms Q) where
  obj x := ⟨x.base, (ShrinkHoms.functor (Q.obj ⟨op x.base⟩)).obj x.fiber⟩
  map {x y} f := ⟨f.base, (ShrinkHoms.functor (Q.obj ⟨op x.base⟩)).map f.fiber⟩
  map_id x := by
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
      shrinkHoms_mapId_inv_app]
    rfl
  map_comp {x y z} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
      Category.comp_id, Category.id_comp, CategoryTheory.eqToHom_refl]
    apply (ShrinkHoms.inverse (Q.obj ⟨op x.base⟩)).map_injective
    simp only [shrinkHoms_map_toFunctor_map, shrinkHoms_mapComp_inv_app,
      HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map, Functor.map_comp]

end ShrinkHoms
section TrivialAbelianQuotient

/-- The canonical trivial-torsor object of `[B / A]` over `U` at a section `b`. -/
abbrev trivialQuotientObject
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (U : C) (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) :
    sliceQuotientObjects J A B d U :=
  let G := (abelianSheafToGrpSheaf (J.over U)).obj (A.over U)
  let E := fun W : Over U => abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
  let dU := (J.overPullback AddCommGrpCat U).map d
  let bW : ∀ W : Over U, (B.over U).obj.obj (op W) := fun W =>
    (B.over U).obj.map (Over.homMk W.hom (by simp)).op b
  { torsor := Sheaf.Torsor.trivial G
    toB := fun W p => dU.hom.app (op W) ((E W).symm p).toAdd + bW W
    toB_natural := by
      intro X Y f p
      obtain ⟨a, rfl⟩ := (E Y).surjective p
      change (B.over U).obj.map f.op
          (dU.hom.app (op Y) ((E Y).symm (E Y a)).toAdd + bW Y) =
        dU.hom.app (op X) ((E X).symm (G.obj.map f.op (E Y a))).toAdd + bW X
      rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
      have hbW : ∀ {X Y : Over U} (f : X ⟶ Y),
          (B.over U).obj.map f.op (bW Y) = bW X := by
        intro X Y f
        have hcomp : f ≫ (Over.homMk Y.hom (by simp) : Y ⟶ Over.mk (𝟙 U)) =
            Over.homMk X.hom (by simp) := by
          ext
          simp
        change ((B.over U).obj.map (Over.homMk Y.hom (by simp)).op ≫
          (B.over U).obj.map f.op) b = _
        rw [← Functor.map_comp, ← op_comp, hcomp]
      simp only [E, MulEquiv.symm_apply_apply, toAdd_ofAdd, map_add, hbW]
      rw [← NatTrans.naturality_apply]
    equivariant := by
      intro W a p
      obtain ⟨c, rfl⟩ := (E W).surjective p
      change dU.hom.app (op W)
          ((E W).symm (E W (Multiplicative.ofAdd a) * E W c)).toAdd + bW W =
        dU.hom.app (op W) a + (dU.hom.app (op W) ((E W).symm (E W c)).toAdd + bW W)
      rw [← map_mul]
      simp only [E, MulEquiv.symm_apply_apply, toAdd_mul, toAdd_ofAdd, map_add, add_assoc] }

/-- The trivial torsor pulled back along a map of the site is the trivial torsor. -/
noncomputable def trivialTorsorPullbackIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (A : Sheaf J AddCommGrpCat.{w}) {U V : C} (g : V ⟶ U) :
    Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)) ≅
      Torsor.pullback J A g
        (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))) := by
  refine Sheaf.Torsor.isoMk (Iso.refl _) ?_
  intro W a p
  rfl



end TrivialAbelianQuotient

section TrivialGeometricQuotient

/-- The trivial-torsor object of `[P / G]` over `P`. -/
abbrev trivialQuotientStackObj {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P]
    [Smooth G.hom] : QuotientStackObj G P P :=
  ⟨G ⊗ P, snd G P, TauCeti.freeModObj G P,
    (trivialTorsor_isFppfGTorsor G P).1,
    γ[G, P],
    (trivialTorsor_isFppfGTorsor G P).2.1⟩

/-- The trivial-torsor object of `[P / G]` over `T` at a point `p : T ⟶ P`. -/
abbrev trivialQuotientStackObjAt {S : Scheme.{u}} (G P T : Over S) [GrpObj G] [ModObj G P]
    [Smooth G.hom] (p : T ⟶ P) : QuotientStackObj G P T where
  E := G ⊗ T
  π := snd G T
  act := TauCeti.freeModObj G T
  isTorsor := by
    letI : ModObj G T := ModObj.trivialAction G T
    exact (trivialTorsor_isFppfGTorsor G T).1
  eps := (G ◁ p) ≫ γ[G, P]
  isEquivariant := by
    letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
    letI : ModObj G (G ⊗ P) := TauCeti.freeModObj G P
    haveI : IsModHom G (G ◁ p) := ((TauCeti.freeMod G).map p).isModHom
    haveI : IsModHom G γ[G, P] := (trivialTorsor_isFppfGTorsor G P).2.1
    infer_instance

/-- The module object with underlying object the total space of `q`. -/
noncomputable def quotientStackMod {S : Scheme.{u}} {Gp P T : Over S} [GrpObj Gp]
    [ModObj Gp P] (q : QuotientStackObj Gp P T) :
    CategoryTheory.Mod (Over S) Gp :=
  { X := q.E, mod := q.act }

/-- The equivariant map `G ⊗ T ⟶ q.E` sending the unit section to a given section. -/
noncomputable def sectionActionHom {S : Scheme.{u}} {Gp P T : Over S} [GrpObj Gp]
    [ModObj Gp P] (q : QuotientStackObj Gp P T) (s : T ⟶ q.E) : Gp ⊗ T ⟶ q.E :=
  (TauCeti.freeModDesc Gp (quotientStackMod q) s).hom


end TrivialGeometricQuotient

section TotalSpacePoints

/-- The point `T ⟶ V(M)` over `V` corresponding to a global section of `T^* M`. -/
def totalSpaceSectionPoint {V : Scheme.{u}} (M : FiniteLocallyFreeSheaf V) (T : Over V)
    (s : Γ((Scheme.Modules.pullback T.hom).obj M.obj, ⊤)) :
    T ⟶ (MorphismProperty.Over.forget _ _ V).obj ((totalSpaceScheme V).obj M) :=
  (totalSpaceHomEquiv M T).symm
    (((Scheme.Modules.pullback T.hom).obj M.obj).unitHomEquivTop.symm s)

end TotalSpacePoints

end HodgeAtoms.Stack

end
