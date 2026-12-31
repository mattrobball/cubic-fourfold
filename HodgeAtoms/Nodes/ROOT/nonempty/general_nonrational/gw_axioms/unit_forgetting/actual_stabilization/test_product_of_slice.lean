module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_of_point_classification
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.ext_of_cart
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.mcInv_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_cartesian_lift
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁

section TransportHelpers

open HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension

variable {C : Type u₁} [Category.{v₁} C] {S : C} {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : G.obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))


set_option backward.isDefEq.respectTransparency false in
/-- On a chosen object `(gT, ξ)`, the composition comparison of the slice extension along
`u ≫ b` is the fibre inclusion of the composition comparison of `G` along the slice arrows. -/
private lemma sliceExtension_mapComp_inv_mk
    {T R R' : C} (gT : T ⟶ S) (ξ : G.obj ⟨op (Over.mk gT)⟩) (b : R ⟶ T) (u : R' ⟶ R) :
    (inclFibre (F := G) R' (u ≫ b ≫ gT)).map ((G.mapComp'
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (by congr 2)).inv.toNatTrans.app ξ) ≫
      eqToHom (pullObj_mk (F := G)
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT) ξ) =
    (pull u).map (eqToHom (pullObj_mk (F := G)
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT) ξ)) ≫
      ((sliceExtension G).mapComp' b.op.toLoc u.op.toLoc (u ≫ b).op.toLoc rfl).inv.toNatTrans.app
        (SliceExtension.mk gT ξ) := by
  refine @ext_of_cart _ _ _ _ _ _ _ _ _ (u ≫ b) _
    (cart_isStronglyCartesian (u ≫ b) (SliceExtension.mk gT ξ)) _ _ ?_
  have h1 := mcInv_fac (F := G) b u (u ≫ b) rfl (SliceExtension.mk gT ξ)
  have h2 := pullMap_fac (F := G) u (eqToHom (pullObj_mk (F := G)
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT) ξ))
  have h3 := isoP_hom_fac (F := G) (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT) ξ
  have h4 := isoP_hom_fac (F := G)
    (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT) ξ
  have h5 := isoP_hom_fac (F := G) (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT))
    ((G.map (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ)
  rw [isoP_homMk_hom_fst] at h5
  rw [isoP_hom] at h3 h4
  have h6 := cartesianLift_comp_cartesianLift (G := G) (z := ξ)
    (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT))
    (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT)
    (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT)
    (Over.OverMorphism.ext rfl)
  have h7 := ι_map_comp_cartesianLift (G := G)
    (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT)
    ((G.mapComp'
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (by congr 2)).inv.toNatTrans.app ξ)
  have h3' : (eqToHom (pullObj_mk (F := G)
      (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT) ξ)).1 ≫
      cartesianLift[b, SliceExtension.mk gT ξ] = Pseudofunctor.CoGrothendieck.cartesianLift ξ
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT) := h3
  have h4' : (eqToHom (pullObj_mk (F := G)
      (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT) ξ)).1 ≫
      cartesianLift[u ≫ b, SliceExtension.mk gT ξ] = Pseudofunctor.CoGrothendieck.cartesianLift ξ
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT) := h4
  have h5' : cartesianLift[u, SliceExtension.mk (Over.mk (b ≫ gT)).hom
      ((G.map (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ)] =
      Pseudofunctor.CoGrothendieck.cartesianLift
        ((G.map (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ)
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)) :=
    (Category.id_comp _).symm.trans h5
  rw [comp_val, comp_val]
  refine (Category.assoc (obj := Pseudofunctor.CoGrothendieck G) _ _ _).trans ((congrArg (_ ≫ ·) h4').trans ?_)
  refine Eq.trans ?_ (Category.assoc (obj := Pseudofunctor.CoGrothendieck G) _ _ _).symm
  have h2' : ((pull u).map (eqToHom (pullObj_mk (F := G)
      (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT) ξ))).1 ≫
      cartesianLift[u, (pull b).obj (SliceExtension.mk gT ξ)] =
      cartesianLift[u, SliceExtension.mk (Over.mk (b ≫ gT)).hom
        ((G.map (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ)] ≫
      (eqToHom (pullObj_mk (F := G)
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT) ξ)).1 := h2
  rw [h1, reassoc_of% h2', h3', h5', h6]
  exact h7

set_option backward.isDefEq.respectTransparency false in
/-- The chosen comparison `K` between the fibre object over `b` and the classifier at `b` is
compatible with restriction along `u`: up to the composition comparison of `G`, the comparison
at `u ≫ b` is the restriction of the comparison at `b`. -/
private lemma classifier_comparison_restrict
    {S : Scheme.{0}} {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {T : Scheme.{0}}
    (gT : T ⟶ S) (ξ : G.obj ⟨op (Over.mk gT)⟩)
    (classifyξ : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension G))
    (classifyAt : ((classifyξ.app ⟨op T⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T⟩⟩)) ≅ SliceExtension.mk gT ξ)
    (K : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g),
      (inclFibre (F := G) R g).obj
          ((G.map (Over.homMk b hb : Over.mk g ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ) ⟶
        (classifyξ.app ⟨op R⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩))
    (hK : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g),
      K g b hb = eqToHom (pullObj_mk (F := G) (Over.homMk b hb : Over.mk g ⟶ Over.mk gT) ξ) ≫
        ((sliceExtension G).map b.op.toLoc).toFunctor.map classifyAt.inv ≫
        (classifyξ.naturality b.op.toLoc).inv.toNatTrans.app
          (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T⟩⟩) ≫
        (classifyξ.app ⟨op R⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T) (by
            change b ≫ 𝟙 T = b
            exact Category.comp_id _)).hom)
    {R R' : Scheme.{0}} (b : R ⟶ T) (u : R' ⟶ R) :
    (inclFibre (F := G) R' (u ≫ b ≫ gT)).map ((G.mapComp'
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (by congr 2)).inv.toNatTrans.app ξ) ≫
      K (u ≫ b ≫ gT) (u ≫ b) (Category.assoc _ _ _) =
    ((sliceExtension G).map u.op.toLoc).toFunctor.map (K (b ≫ gT) b rfl) ≫
      (classifyξ.naturality u.op.toLoc).inv.toNatTrans.app (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩) := by
  let X : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T⟩⟩
  let M := SliceExtension.mk gT ξ
  let mc := (sliceExtension G).mapComp b.op.toLoc u.op.toLoc
  have hnc : (classifyξ.naturality (u ≫ b).op.toLoc).inv.toNatTrans.app X = _ :=
    classifyξ.naturality_comp_inv_app b.op.toLoc u.op.toLoc X
  have hmc : ((sliceExtension G).map (u ≫ b).op.toLoc).toFunctor.map classifyAt.inv ≫
      mc.hom.toNatTrans.app ((classifyξ.app ⟨op T⟩).toFunctor.obj X) =
      mc.hom.toNatTrans.app M ≫ ((sliceExtension G).map u.op.toLoc).toFunctor.map
        (((sliceExtension G).map b.op.toLoc).toFunctor.map classifyAt.inv) :=
    mc.hom.toNatTrans.naturality classifyAt.inv
  have hmc' : (sliceExtension G).mapComp' b.op.toLoc u.op.toLoc (u ≫ b).op.toLoc rfl = mc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  have hih : mc.inv.toNatTrans.app M ≫ mc.hom.toNatTrans.app M = 𝟙 _ :=
    Iso.inv_hom_id_app (Cat.Hom.toNatIso mc) M
  have hSC := sliceExtension_mapComp_inv_mk (G := G) gT ξ b u
  rw [hmc'] at hSC
  have hSC2 : (inclFibre (F := G) R' (u ≫ b ≫ gT)).map ((G.mapComp'
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (by congr 2)).inv.toNatTrans.app ξ) ≫
      eqToHom (pullObj_mk (F := G)
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT) ξ) ≫
      mc.hom.toNatTrans.app M =
      (pull u).map (eqToHom (pullObj_mk (F := G)
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT) ξ)) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hSC]
    refine (Category.assoc _ _ _).trans ?_
    rw [hih]
    exact Category.comp_id _
  let isoB := Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T)
    (M := ((schemeStack T).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj X)
    (N := ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩) (by
      change b ≫ 𝟙 T = b
      exact Category.comp_id _)
  have hnv : ((sliceExtension G).map u.op.toLoc).toFunctor.map
        ((classifyξ.app ⟨op R⟩).toFunctor.map isoB.hom) ≫
      (classifyξ.naturality u.op.toLoc).inv.toNatTrans.app (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩) =
      (classifyξ.naturality u.op.toLoc).inv.toNatTrans.app _ ≫
        (classifyξ.app ⟨op R'⟩).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.map u.op.toLoc).toFunctor.map isoB.hom) :=
    (classifyξ.naturality u.op.toLoc).inv.toNatTrans.naturality isoB.hom
  rw [hK, hK, hnc]
  simp only [Category.assoc]
  rw [reassoc_of% hmc, reassoc_of% hSC2]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [hnv, ← CategoryTheory.Functor.map_comp]
  congr 5

end TransportHelpers

section RestrictionHelpers

open HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension

variable {S : Scheme.{0}} {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along `u : R' ⟶ R` of the relative comparison attached to an absolute object
`(g, x)` over `b : R ⟶ T` with comparison `ψC`: the comparison of the restricted absolute object
is the restriction of `ψC`, transported by the naturality of `qSlice` and the composition
comparison of `G`. -/
private lemma restrict_relative_comparison
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (qSlice : F ⟶ G) (qLeft : sliceExtension F ⟶ sliceExtension G)
    (κ : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (qLeft.app ⟨op R⟩).toFunctor ≅
        (qSlice.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hκ : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((κ R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
          ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map
          (((qSlice.naturality
            (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).inv.toNatTrans).app x) =
      ((qLeft.naturality f.op.toLoc).inv.toNatTrans).app ((inclFibre (F := F) R g).obj x) ≫
        (qLeft.app ⟨op R'⟩).toFunctor.map
          (eqToIso (pullObj_mk (F := F)
            (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) x).symm).hom ≫
        (κ R' (f ≫ g)).hom.app
          ((F.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
    {T : Scheme.{0}} (gT : T ⟶ S) (ξ : G.obj ⟨op (Over.mk gT)⟩)
    (classifyξ : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension G))
    (classifyAt : ((classifyξ.app ⟨op T⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T⟩⟩)) ≅ SliceExtension.mk gT ξ)
    (K : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g),
      (inclFibre (F := G) R g).obj
          ((G.map (Over.homMk b hb : Over.mk g ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ) ≅
        (classifyξ.app ⟨op R⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩))
    (hK : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g),
      (K g b hb).hom =
        eqToHom (pullObj_mk (F := G) (Over.homMk b hb : Over.mk g ⟶ Over.mk gT) ξ) ≫
        ((sliceExtension G).map b.op.toLoc).toFunctor.map classifyAt.inv ≫
        (classifyξ.naturality b.op.toLoc).inv.toNatTrans.app
          (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T⟩⟩) ≫
        (classifyξ.app ⟨op R⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T) (by
            change b ≫ 𝟙 T = b
            exact Category.comp_id _)).hom)
    {R R' : Scheme.{0}} (u : R' ⟶ R) (b : R ⟶ T) (x : F.obj ⟨op (Over.mk (b ≫ gT))⟩)
    (ψC : (qSlice.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.obj x ≅
      (G.map (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ) :
    ((inclFibre (F := G) R' (u ≫ b ≫ gT)).preimageIso
      (((κ R' (u ≫ b ≫ gT)).app ((F.map (Over.homMk u rfl :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj x)).symm ≪≫
        ((TauCeti.Stack.twoFiberProduct.map.{1, 0} qLeft classifyξ u.op).obj
          ⟨(inclFibre (F := F) R (b ≫ gT)).obj x, ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩,
            (κ R (b ≫ gT)).app x ≪≫ (inclFibre (F := G) R (b ≫ gT)).mapIso ψC ≪≫
              K (b ≫ gT) b rfl⟩).iso ≪≫
        (K (u ≫ b ≫ gT) (u ≫ b) (Category.assoc _ _ _)).symm)).hom =
    (qSlice.naturality (Over.homMk u rfl :
        Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).hom.toNatTrans.app x ≫
      (G.map (Over.homMk u rfl :
        Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.map ψC.hom ≫
      (G.mapComp'
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (by congr 2)).inv.toNatTrans.app ξ := by
  -- The classifier comparison `K` restricts along `u`.
  have hKn : (inclFibre (F := G) R' (u ≫ b ≫ gT)).map ((G.mapComp'
        (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc
        (Over.homMk (u ≫ b) (Category.assoc _ _ _) : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc
        (by congr 2)).inv.toNatTrans.app ξ) ≫
      (K (u ≫ b ≫ gT) (u ≫ b) (Category.assoc _ _ _)).hom =
    ((sliceExtension G).map u.op.toLoc).toFunctor.map (K (b ≫ gT) b rfl).hom ≫
      (classifyξ.naturality u.op.toLoc).inv.toNatTrans.app (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩) :=
    classifier_comparison_restrict gT ξ classifyξ classifyAt (fun g b hb => (K g b hb).hom)
      (fun g b hb => hK g b hb) b u
  -- Restriction of the fibre inclusion along `u`.
  have hpull : ((sliceExtension G).map u.op.toLoc).toFunctor.map
      ((inclFibre (F := G) R (b ≫ gT)).map ψC.hom) =
      (inclFibre (F := G) R' (u ≫ b ≫ gT)).map
        ((G.map (Over.homMk u rfl :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.map ψC.hom) := by
    have h := isoP_hom_inducedPull_inclMap (F := G)
      (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)) ψC.hom
    rw [isoP_homMk_hom, isoP_homMk_hom] at h
    change 𝟙 _ ≫ ((sliceExtension G).map u.op.toLoc).toFunctor.map
        ((inclFibre (F := G) R (b ≫ gT)).map ψC.hom) =
      (inclFibre (F := G) R' (u ≫ b ≫ gT)).map
        ((G.map (Over.homMk u rfl :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.map ψC.hom) ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id] using h
  -- The coherence of `κ` with restriction along `u`, without the identity transports.
  have hk : ((sliceExtension G).map u.op.toLoc).toFunctor.map ((κ R (b ≫ gT)).hom.app x) ≫
      (inclFibre (F := G) R' (u ≫ b ≫ gT)).map
        ((qSlice.naturality (Over.homMk u rfl :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).inv.toNatTrans.app x) =
      (qLeft.naturality u.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R (b ≫ gT)).obj x) ≫
      (κ R' (u ≫ b ≫ gT)).hom.app ((F.map (Over.homMk u rfl :
        Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj x) := by
    have h := hκ R R' u (b ≫ gT) x
    have hpF : (eqToIso (pullObj_mk (F := F)
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)) x).symm).hom = 𝟙 _ := rfl
    have hpG : (eqToIso (pullObj_mk (F := G)
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT))
        ((qSlice.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.obj x)).symm).hom = 𝟙 _ := rfl
    refine Eq.trans ?_ (h.trans ?_)
    · rw [hpG]
      exact congrArg (_ ≫ ·) (Category.id_comp _).symm
    · have hpF' : (eqToIso (pullObj_mk (F := F)
          (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)) x).symm).hom =
          𝟙 ((inclFibre (F := F) R' (u ≫ b ≫ gT)).obj ((F.map (Over.homMk u rfl :
            Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj x) :
              ↑((sliceExtension F).obj ⟨op R'⟩)) := rfl
      have hid : (qLeft.app ⟨op R'⟩).toFunctor.map
          (𝟙 ((inclFibre (F := F) R' (u ≫ b ≫ gT)).obj ((F.map (Over.homMk u rfl :
            Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj x) :
              ↑((sliceExtension F).obj ⟨op R'⟩))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      rw [hpF', hid]
      exact congrArg (_ ≫ ·) (Category.id_comp _)
  have hk' : (qLeft.naturality u.op.toLoc).hom.toNatTrans.app
        ((inclFibre (F := F) R (b ≫ gT)).obj x) ≫
      ((sliceExtension G).map u.op.toLoc).toFunctor.map ((κ R (b ≫ gT)).hom.app x) =
      (κ R' (u ≫ b ≫ gT)).hom.app ((F.map (Over.homMk u rfl :
        Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj x) ≫
      (inclFibre (F := G) R' (u ≫ b ≫ gT)).map
        ((qSlice.naturality (Over.homMk u rfl :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).hom.toNatTrans.app x) := by
    let eQ := (inclFibre (F := G) R' (u ≫ b ≫ gT)).mapIso
      ((Cat.Hom.toNatIso (qSlice.naturality (Over.homMk u rfl :
        Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc)).app x)
    let eN := (Cat.Hom.toNatIso (qLeft.naturality u.op.toLoc)).app
      ((inclFibre (F := F) R (b ≫ gT)).obj x)
    have hk2 : ((sliceExtension G).map u.op.toLoc).toFunctor.map ((κ R (b ≫ gT)).hom.app x) ≫
        eQ.inv = eN.inv ≫ (κ R' (u ≫ b ≫ gT)).hom.app ((F.map (Over.homMk u rfl :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj x) := hk
    exact (Iso.eq_inv_comp eN).mp (((Iso.comp_inv_eq eQ).mp hk2).trans (Category.assoc _ _ _))
  apply (inclFibre (F := G) R' (u ≫ b ≫ gT)).map_injective
  refine Eq.trans (Functor.map_preimage _ _) ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom,
    TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% hk', hpull, ← reassoc_of% hKn]
  simp only [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The restriction square of the relative product: for an object `X0` over `b ≫ gT` whose
first component is the slice arrow of `b`, the restriction of `X0` along `u` receives a morphism
from the object built on the restricted comparison `ψ0'`, provided `ψ0'` is the restriction
of the comparison of `X0`. -/
private lemma restrict_square
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (qSlice : F ⟶ G)
    {T : Scheme.{0}} (gT : T ⟶ S) (ξ : G.obj ⟨op (Over.mk gT)⟩)
    (clξ : ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).comp
      catULift.{1}).StrongTrans (G.comp catULift.{1}))
    (atIdξ : ((clξ.app ⟨op (Over.mk gT)⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 (Over.mk gT)⟩⟩)) ≅ ULiftHom.objUp.{1, 0} ξ)
    (J : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g),
      (clξ.app ⟨op (Over.mk g)⟩).toFunctor.obj
          (ULiftHom.objUp.{1, 0} ⟨⟨(Over.homMk b hb : Over.mk g ⟶ Over.mk gT)⟩⟩) ≅
        ULiftHom.objUp.{1, 0}
          ((G.map (Over.homMk b hb : Over.mk g ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ))
    (hJ : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g),
      (J g b hb).hom = (clξ.app ⟨op (Over.mk g)⟩).toFunctor.map ((ULiftHom.up
        (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).obj
          ⟨op (Over.mk g)⟩))).map
        (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (Over.mk gT))
          (M := ⟨⟨(Over.homMk b hb : Over.mk g ⟶ Over.mk gT)⟩⟩)
          (N := (((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).map
            (Over.homMk b hb : Over.mk g ⟶ Over.mk gT).op.toLoc).toFunctor.obj
              ⟨⟨𝟙 (Over.mk gT)⟩⟩)) (by
              change (Over.homMk b hb : Over.mk g ⟶ Over.mk gT) =
                (Over.homMk b hb : Over.mk g ⟶ Over.mk gT) ≫ 𝟙 _
              exact (Category.comp_id _).symm)).hom) ≫
        (clξ.naturality (Over.homMk b hb : Over.mk g ⟶ Over.mk gT).op.toLoc).hom.toNatTrans.app
          (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 (Over.mk gT)⟩⟩) ≫
        ((G.comp catULift.{1}).map
          (Over.homMk b hb : Over.mk g ⟶ Over.mk gT).op.toLoc).toFunctor.map atIdξ.hom)
    {R R' : Scheme.{0}} (u : R' ⟶ R) (b : R ⟶ T)
    (X0 : (TauCeti.Stack.twoFiberProduct.{0, 1} clξ (liftStrongTrans.{1} qSlice)).obj
      ⟨op (Over.mk (b ≫ gT))⟩)
    (hX0 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Over.mk gT)) _
        (ULiftHom.objDown.{1, 0} X0.fst) = (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT))
    (ψ0' : (qSlice.app ⟨op (Over.mk (u ≫ b ≫ gT))⟩).toFunctor.obj
        ((F.map (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj
          (ULiftHom.objDown.{1, 0} X0.snd)) ≅
      (G.map (Over.homMk (u ≫ b) (Category.assoc _ _ _) :
        Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ)
    (hψ0' : ψ0'.hom = (qSlice.naturality (Over.homMk u rfl :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 0} X0.snd) ≫
        (G.map (Over.homMk u rfl :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.map
          ((ULiftHom.down.mapIso (X0.iso.symm ≪≫
            (clξ.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.mapIso ((ULiftHom.up
              (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).obj
                ⟨op (Over.mk (b ≫ gT))⟩))).mapIso
              (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (Over.mk gT))
                (N := ⟨⟨(Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT)⟩⟩) hX0)) ≪≫
            J (b ≫ gT) b rfl) : (qSlice.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.obj
              (ULiftHom.objDown.{1, 0} X0.snd) ≅
            (G.map (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ)).hom ≫
        (G.mapComp'
          (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc
          (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc
          (Over.homMk (u ≫ b) (Category.assoc _ _ _) :
            Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc
          (by congr 2)).inv.toNatTrans.app ξ)
    (fm : @Quiver.Hom (↑(((CategoryTheory.Pseudofunctor.ofPresheaf.{1}
        (yoneda.obj (Over.mk gT))).comp catULift.{1}).obj ⟨op (Over.mk (u ≫ b ≫ gT))⟩)) _
      (ULiftHom.objUp.{1, 0} ⟨⟨(Over.homMk (u ≫ b) (Category.assoc _ _ _) :
        Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT)⟩⟩)
      (((TauCeti.Stack.twoFiberProduct.{0, 1} clξ (liftStrongTrans.{1} qSlice)).map
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj
          X0).fst) :
    (clξ.app ⟨op (Over.mk (u ≫ b ≫ gT))⟩).toFunctor.map fm ≫
      (((TauCeti.Stack.twoFiberProduct.{0, 1} clξ (liftStrongTrans.{1} qSlice)).map
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj
          X0).iso.hom =
    (J (u ≫ b ≫ gT) (u ≫ b) (Category.assoc _ _ _) ≪≫
      (ULiftHom.up (C := G.obj ⟨op (Over.mk (u ≫ b ≫ gT))⟩)).mapIso ψ0'.symm).hom := by
  let f₁ := (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc
  let f₂ := (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc
  let X : ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).comp
      catULift.{1}).obj ⟨op (Over.mk gT)⟩ := ULiftHom.objUp.{1, 0} ⟨⟨𝟙 (Over.mk gT)⟩⟩
  let ic := (ULiftHom.up (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).obj
      ⟨op (Over.mk (b ≫ gT))⟩))).mapIso
    (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (Over.mk gT))
      (N := ⟨⟨(Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT)⟩⟩) hX0)
  let ψCb : (qSlice.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.obj (ULiftHom.objDown.{1, 0} X0.snd) ≅
      (G.map (Over.homMk b rfl : Over.mk (b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.obj ξ :=
    ULiftHom.down.mapIso (X0.iso.symm ≪≫
      (clξ.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.mapIso ic ≪≫ J (b ≫ gT) b rfl)
  -- Naturality of `clξ` along `u`.
  have hnatU : ∀ {P Q : ((CategoryTheory.Pseudofunctor.ofPresheaf.{1}
      (yoneda.obj (Over.mk gT))).comp catULift.{1}).obj ⟨op (Over.mk (b ≫ gT))⟩} (φ : P ⟶ Q),
      (clξ.app ⟨op (Over.mk (u ≫ b ≫ gT))⟩).toFunctor.map
          ((((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).comp
            catULift.{1}).map f₂).toFunctor.map φ) ≫
        (clξ.naturality f₂).hom.toNatTrans.app Q =
      (clξ.naturality f₂).hom.toNatTrans.app P ≫
        ((G.comp catULift.{1}).map f₂).toFunctor.map
          ((clξ.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.map φ) :=
    fun φ => (clξ.naturality f₂).hom.toNatTrans.naturality φ
  -- Naturality of `clξ` along the composite slice arrow.
  have hnc2 : (clξ.naturality (Over.homMk (u ≫ b) (Category.assoc _ _ _) :
      Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc).hom.toNatTrans.app X = _ :=
    clξ.naturality_comp_hom_app f₁ f₂ X
  have hmc2 : ((G.comp catULift.{1}).mapComp f₁ f₂).inv.toNatTrans.app
        ((clξ.app ⟨op (Over.mk gT)⟩).toFunctor.obj X) ≫
      ((G.comp catULift.{1}).map (Over.homMk (u ≫ b) (Category.assoc _ _ _) :
        Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc).toFunctor.map atIdξ.hom =
      ((G.comp catULift.{1}).map f₂).toFunctor.map
          (((G.comp catULift.{1}).map f₁).toFunctor.map atIdξ.hom) ≫
        ((G.comp catULift.{1}).mapComp f₁ f₂).inv.toNatTrans.app (ULiftHom.objUp.{1, 0} ξ) :=
    (((G.comp catULift.{1}).mapComp f₁ f₂).inv.toNatTrans.naturality atIdξ.hom).symm
  have hGc0 : G.mapComp' f₁ f₂ (Over.homMk (u ≫ b) (Category.assoc _ _ _) :
      Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc (by congr 2) = G.mapComp f₁ f₂ :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  have hGc : ((G.comp catULift.{1}).mapComp f₁ f₂).inv.toNatTrans.app
      (ULiftHom.objUp.{1, 0} ξ) =
      (ULiftHom.up (C := G.obj ⟨op (Over.mk (u ≫ b ≫ gT))⟩)).map
        ((G.mapComp' f₁ f₂ (Over.homMk (u ≫ b) (Category.assoc _ _ _) :
          Over.mk (u ≫ b ≫ gT) ⟶ Over.mk gT).op.toLoc (by congr 2)).inv.toNatTrans.app ξ) := by
    rw [hGc0]
    apply ULift.ext
    change 𝟙 _ ≫ (G.mapComp f₁ f₂).inv.toNatTrans.app ξ = (G.mapComp f₁ f₂).inv.toNatTrans.app ξ
    exact Category.id_comp _
  -- The lifted naturality of `qSlice` cancels against its unlifted inverse.
  have hq : ((liftStrongTrans.{1} qSlice).naturality f₂).inv.toNatTrans.app X0.snd ≫
      (ULiftHom.up (C := G.obj ⟨op (Over.mk (u ≫ b ≫ gT))⟩)).map
        ((qSlice.naturality f₂).hom.toNatTrans.app (ULiftHom.objDown.{1, 0} X0.snd)) = 𝟙 _ := by
    apply ULift.ext
    change ((𝟙 _ ≫ (qSlice.naturality f₂).inv.toNatTrans.app (ULiftHom.objDown.{1, 0} X0.snd)) ≫
      𝟙 _) ≫ (qSlice.naturality f₂).hom.toNatTrans.app (ULiftHom.objDown.{1, 0} X0.snd) = 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact Iso.inv_hom_id_app (Cat.Hom.toNatIso _) _
  -- The comparison of `X0` composed with the structure isomorphism.
  have hX0' : X0.iso.hom ≫ (ULiftHom.up (C := G.obj ⟨op (Over.mk (b ≫ gT))⟩)).map ψCb.hom =
      (clξ.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.map ic.hom ≫ (J (b ≫ gT) b rfl).hom := by
    change X0.iso.hom ≫ (X0.iso.inv ≫ (clξ.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.map ic.hom ≫
      (J (b ≫ gT) b rfl).hom) = _
    exact Iso.hom_inv_id_assoc _ _
  have hX : ((G.comp catULift.{1}).map f₂).toFunctor.map X0.iso.hom ≫
      (ULiftHom.up (C := G.obj ⟨op (Over.mk (u ≫ b ≫ gT))⟩)).map
        ((G.map f₂).toFunctor.map ψCb.hom) =
      ((G.comp catULift.{1}).map f₂).toFunctor.map
          ((clξ.app ⟨op (Over.mk (b ≫ gT))⟩).toFunctor.map ic.hom) ≫
        ((G.comp catULift.{1}).map f₂).toFunctor.map (J (b ≫ gT) b rfl).hom := by
    refine (CategoryTheory.Functor.map_comp ((G.comp catULift.{1}).map f₂).toFunctor X0.iso.hom
      ((ULiftHom.up (C := G.obj ⟨op (Over.mk (b ≫ gT))⟩)).map ψCb.hom)).symm.trans ?_
    rw [hX0', CategoryTheory.Functor.map_comp]
  refine (Iso.eq_comp_inv ((ULiftHom.up (C := G.obj ⟨op (Over.mk (u ≫ b ≫ gT))⟩)).mapIso
    ψ0')).mpr ?_
  refine Eq.trans ?_ (hJ (u ≫ b ≫ gT) (u ≫ b) (Category.assoc _ _ _)).symm
  have hiso : (((TauCeti.Stack.twoFiberProduct.{0, 1} clξ (liftStrongTrans.{1} qSlice)).map
      (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op.toLoc).toFunctor.obj X0).iso =
      TauCeti.Stack.twoFiberProduct.mapIso.{0, 1} clξ (liftStrongTrans.{1} qSlice)
        (Over.homMk u rfl : Over.mk (u ≫ b ≫ gT) ⟶ Over.mk (b ≫ gT)).op X0 := rfl
  rw [hiso, TauCeti.Stack.twoFiberProduct.mapIso_hom, Functor.mapIso_hom, hψ0']
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% hq, reassoc_of% hX, ← reassoc_of% (hnatU _), hJ (b ≫ gT) b rfl]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← reassoc_of% (hnatU _), hnc2]
  simp only [Category.assoc]
  rw [hmc2, hGc]
  simp only [← CategoryTheory.Functor.map_comp_assoc]
  congr 1

end RestrictionHelpers

set_option backward.isDefEq.respectTransparency false in
/-- The test product of a morphism of slice extensions against a represented relative
curve is represented by the curve scheme, over an arbitrary base. -/
@[blueprint "test_product_of_slice"]
theorem testProductOfSlice
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (qSlice : F ⟶ G) (pU : U ⟶ G.comp catULift.{1})
    (qLeft : sliceExtension F ⟶ sliceExtension G)
    (qCoh : IsCoherentSliceComparison rfl rfl qSlice qLeft)
    (curveMap : F.comp catULift.{1} ⟶ U)
    (θCurve : curveMap ≫ pU ≅ liftStrongTrans.{1} qSlice)
    (hfibre : ∀ S' : Over S, (curveMap.app ⟨op S'⟩).toFunctor.IsEquivalence)
    (T : Scheme.{0}) (gT : T ⟶ S) (ξ : G.obj ⟨op (Over.mk gT)⟩)
    (clξ : ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).comp
      catULift.{1}).StrongTrans (G.comp catULift.{1}))
    (atIdξ : ((clξ.app ⟨op (Over.mk gT)⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 (Over.mk gT)⟩⟩)) ≅ ULiftHom.objUp.{1, 0} ξ)
    (classifyξ : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension G))
    (classifyAt : ((classifyξ.app ⟨op T⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T⟩⟩)) ≅ SliceExtension.mk gT ξ)
    (Cξ : Scheme.{0}) (πξ : Cξ ⟶ T)
    (equivξ : (TauCeti.Stack.twoFiberProduct.{0, 1} clξ pU).StrongTrans
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{1}
        (yoneda.obj (Over.mk (πξ ≫ gT)))).comp catULift.{1}))
    (hEquivξ : ∀ R : Over S, ((equivξ.app ⟨op R⟩).toFunctor.IsEquivalence))
    (hPointξ : ∀ (R : Over S)
      (x : (TauCeti.Stack.twoFiberProduct.{0, 1} clξ pU).obj ⟨op R⟩),
      (pt (yoneda.obj (Over.mk (πξ ≫ gT))) (T := R)
          (ULiftHom.objDown.{1, 0} (((equivξ.app ⟨op R⟩).toFunctor.obj x)))).left ≫ πξ =
        (pt (yoneda.obj (Over.mk gT)) (T := R) (ULiftHom.objDown.{1, 0} x.fst)).left) :
    ∃ Rrep : SpaceRep qLeft classifyξ, ∃ e : Rrep.space ≅ yoneda.obj Cξ,
      Rrep.toBase = e.hom ≫ yoneda.map πξ := by
  obtain ⟨κ, hκ⟩ := qCoh
  -- The relative comparison `clξ ×_{G⁺} qSlice⁺ ⟶ h_(Cξ, πξ ≫ gT)`, fibrewise an equivalence.
  let mR := TauCeti.Stack.twoFiberProduct.mapRight.{0, 1} clξ curveMap θCurve.symm
  let E : ∀ R' : Over S, _ ⥤ _ := fun R' =>
    (mR.app ⟨op R'⟩).toFunctor ⋙ (equivξ.app ⟨op R'⟩).toFunctor
  have hE : ∀ R' : Over S, (E R').IsEquivalence := fun R' => by
    have := hfibre R'
    have := hEquivξ R'
    exact inferInstanceAs ((_ ⋙ _).IsEquivalence)
  -- The point of `Cξ` classified by an object of the relative product.
  let ptE : ∀ {R' : Over S}, _ → (R' ⟶ Over.mk (πξ ≫ gT)) := fun {R'} w =>
    pt (yoneda.obj (Over.mk (πξ ≫ gT))) (T := R') (ULiftHom.objDown.{1, 0} ((E R').obj w))
  have hptE : ∀ {R' : Over S} (w : (TauCeti.Stack.twoFiberProduct.{0, 1} clξ
      (liftStrongTrans.{1} qSlice)).obj ⟨op R'⟩),
      (ptE w).left ≫ πξ = (pt (yoneda.obj (Over.mk gT)) (T := R')
        (ULiftHom.objDown.{1, 0} w.fst)).left := fun {R'} w => by
    have h2 := Pseudofunctor.ofPresheaf.eq_of_hom (((TauCeti.Stack.twoFiberProduct.mapRightCompFst.{0, 1}
      clξ curveMap θCurve.symm).hom.as.app ⟨op R'⟩).toNatTrans.app w).down
    exact (hPointξ R' ((mR.app ⟨op R'⟩).toFunctor.obj w)).trans (congrArg Over.Hom.left h2)
  -- The arrow `(R, g) ⟶ (T, gT)` given by `b` with `b ≫ gT = g`.
  let bO : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T), b ≫ gT = g →
      (Over.mk g ⟶ Over.mk gT) := fun g b hb => Over.homMk b hb
  -- The relative classifier at `bO` is the pullback of `ξ`.
  let J : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g),
      (clξ.app ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} ⟨⟨bO g b hb⟩⟩) ≅
        ULiftHom.objUp.{1, 0} ((G.map (bO g b hb).op.toLoc).toFunctor.obj ξ) :=
    fun {R} g b hb =>
      (clξ.app ⟨op (Over.mk g)⟩).toFunctor.mapIso ((ULiftHom.up
        (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).obj
          ⟨op (Over.mk g)⟩))).mapIso
        (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (Over.mk gT))
          (M := ⟨⟨bO g b hb⟩⟩)
          (N := (((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).map
            (bO g b hb).op.toLoc).toFunctor.obj ⟨⟨𝟙 (Over.mk gT)⟩⟩)) (by
              change bO g b hb = bO g b hb ≫ 𝟙 _
              exact (Category.comp_id _).symm))) ≪≫
        (Cat.Hom.toNatIso (clξ.naturality (bO g b hb).op.toLoc)).app
          (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 (Over.mk gT)⟩⟩) ≪≫
        ((G.comp catULift.{1}).map (bO g b hb).op.toLoc).toFunctor.mapIso atIdξ
  -- The absolute classifier at `b` is the slice object of the pullback of `ξ`.
  let K : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g),
      (inclFibre (F := G) R g).obj ((G.map (bO g b hb).op.toLoc).toFunctor.obj ξ) ≅
        (classifyξ.app ⟨op R⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩) :=
    fun {R} g b hb =>
      eqToIso (pullObj_mk (F := G) (bO g b hb) ξ) ≪≫
        ((sliceExtension G).map b.op.toLoc).toFunctor.mapIso classifyAt.symm ≪≫
        ((Cat.Hom.toNatIso (classifyξ.naturality b.op.toLoc)).app
          (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T⟩⟩)).symm ≪≫
        (classifyξ.app ⟨op R⟩).toFunctor.mapIso
          (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T) (by
            change b ≫ 𝟙 T = b
            exact Category.comp_id _))
  -- The point `c` of `Cξ` over `b`, as an arrow of the slice over `S`.
  let cO : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T), b ≫ gT = g → ∀ c : R ⟶ Cξ,
      c ≫ πξ = b → (Over.mk g ⟶ Over.mk (πξ ≫ gT)) := fun g b hb c hc =>
    Over.homMk c (by
      change c ≫ πξ ≫ gT = g
      rw [← Category.assoc, hc, hb])
  -- The object of the relative product classified by `c`.
  let wC : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g) (c : R ⟶ Cξ),
      c ≫ πξ = b → (TauCeti.Stack.twoFiberProduct.{0, 1} clξ
        (liftStrongTrans.{1} qSlice)).obj ⟨op (Over.mk g)⟩ := fun g b hb c hc =>
    haveI := hE (Over.mk g)
    (E (Over.mk g)).objPreimage (ULiftHom.objUp.{1, 0} ⟨⟨cO g b hb c hc⟩⟩)
  have hptwC : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g) (c : R ⟶ Cξ)
      (hc : c ≫ πξ = b), ptE (wC g b hb c hc) = cO g b hb c hc := fun g b hb c hc => by
    have := hE (Over.mk g)
    exact Pseudofunctor.ofPresheaf.eq_of_hom
      ((E (Over.mk g)).objObjPreimageIso (ULiftHom.objUp.{1, 0} ⟨⟨cO g b hb c hc⟩⟩)).hom.down
  have hwC : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g) (c : R ⟶ Cξ)
      (hc : c ≫ πξ = b), Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Over.mk gT)) _
        (ULiftHom.objDown.{1, 0} (wC g b hb c hc).fst) = bO g b hb := fun g b hb c hc => by
    apply Over.OverMorphism.ext
    refine (hptE (wC g b hb c hc)).symm.trans ?_
    rw [hptwC g b hb c hc]
    exact hc
  -- The fibre component of the absolute object classified by `c`, and its comparison.
  let xC : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g) (c : R ⟶ Cξ),
      c ≫ πξ = b → F.obj ⟨op (Over.mk g)⟩ := fun g b hb c hc =>
    ULiftHom.objDown.{1, 0} (wC g b hb c hc).snd
  let ψC : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g) (c : R ⟶ Cξ)
      (hc : c ≫ πξ = b), (qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj (xC g b hb c hc) ≅
        (G.map (bO g b hb).op.toLoc).toFunctor.obj ξ := fun g b hb c hc =>
    ULiftHom.down.mapIso ((wC g b hb c hc).iso.symm ≪≫
      (clξ.app ⟨op (Over.mk g)⟩).toFunctor.mapIso ((ULiftHom.up
        (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).obj
          ⟨op (Over.mk g)⟩))).mapIso
        (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (Over.mk gT))
          (N := ⟨⟨bO g b hb⟩⟩) (hwC g b hb c hc))) ≪≫ J g b hb)
  -- The object of the absolute product classified by `c`.
  let Φ' : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g) (c : R ⟶ Cξ),
      c ≫ πξ = b → CategoricalPullback (qLeft.app ⟨op R⟩).toFunctor
        (classifyξ.app ⟨op R⟩).toFunctor := fun {R} g b hb c hc =>
    ⟨(inclFibre (F := F) R g).obj (xC g b hb c hc), ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩,
      (κ R g).app (xC g b hb c hc) ≪≫ (inclFibre (F := G) R g).mapIso (ψC g b hb c hc) ≪≫
        K g b hb⟩
  -- Changing the presentation `(g, b, c)` does not change the chosen object.
  have hΦcongr : ∀ {R : Scheme.{0}} (g g' : R ⟶ S) (b b' : R ⟶ T) (hb : b ≫ gT = g)
      (hb' : b' ≫ gT = g') (c c' : R ⟶ Cξ) (hc : c ≫ πξ = b) (hc' : c' ≫ πξ = b'),
      g = g' → b = b' → c = c' → Φ' g b hb c hc = Φ' g' b' hb' c' hc' := by
    intro R g g' b b' hb hb' c c' hc hc' h1 h2 h3
    subst h1 h2 h3
    rfl
  -- A morphism between chosen objects over the same `b` gives one of relative objects.
  have liftHom : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g)
      (c c' : R ⟶ Cξ) (hc : c ≫ πξ = b) (hc' : c' ≫ πξ = b)
      (m : Φ' g b hb c hc ⟶ Φ' g b hb c' hc'),
      ∃ wm : wC g b hb c hc ⟶ wC g b hb c' hc',
        wm.snd.down = (inclFibre (F := F) R g).preimage m.fst := by
    intro R g b hb c c' hc hc' m
    let n := (inclFibre (F := F) R g).preimage m.fst
    have hsnd : m.snd = 𝟙 _ :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj T) ⟨op R⟩).subsingleton _
        _).elim _ _
    have hm : (inclFibre (F := F) R g).map n = m.fst := Functor.map_preimage _ _
    have hw : (qLeft.app ⟨op R⟩).toFunctor.map m.fst ≫ (κ R g).hom.app (xC g b hb c' hc') ≫
        (inclFibre (F := G) R g).map (ψC g b hb c' hc').hom ≫ (K g b hb).hom =
        ((κ R g).hom.app (xC g b hb c hc) ≫ (inclFibre (F := G) R g).map (ψC g b hb c hc).hom ≫
          (K g b hb).hom) ≫ (classifyξ.app ⟨op R⟩).toFunctor.map m.snd := m.w
    have hcl : (classifyξ.app ⟨op R⟩).toFunctor.map m.snd = 𝟙 _ := by
      rw [hsnd]
      exact (classifyξ.app ⟨op R⟩).toFunctor.map_id _
    rw [hcl, Category.comp_id] at hw
    have hnat : (qLeft.app ⟨op R⟩).toFunctor.map m.fst ≫ (κ R g).hom.app (xC g b hb c' hc') =
        (κ R g).hom.app (xC g b hb c hc) ≫
          (inclFibre (F := G) R g).map ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map n) := by
      rw [← hm]
      exact (κ R g).hom.naturality n
    have h1 : (qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map n ≫ (ψC g b hb c' hc').hom =
        (ψC g b hb c hc).hom := by
      apply (inclFibre (F := G) R g).map_injective
      refine (Iso.cancel_iso_hom_left ((κ R g).app (xC g b hb c hc)) _ _).mp ?_
      refine (Iso.cancel_iso_hom_right _ _ (K g b hb)).mp ?_
      rw [CategoryTheory.Functor.map_comp]
      simp only [Iso.app_hom, Category.assoc]
      rw [← reassoc_of% hnat]
      simpa only [Category.assoc] using hw
    have hfst : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Over.mk gT)) _
        (ULiftHom.objDown.{1, 0} (wC g b hb c hc).fst) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Over.mk gT)) _
        (ULiftHom.objDown.{1, 0} (wC g b hb c' hc').fst) :=
      (hwC g b hb c hc).trans (hwC g b hb c' hc').symm
    let fm : (wC g b hb c hc).fst ⟶ (wC g b hb c' hc').fst :=
      ULift.up (Pseudofunctor.ofPresheaf.homMk hfst)
    let ic := (ULiftHom.up (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).obj
        ⟨op (Over.mk g)⟩))).mapIso (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (Over.mk gT))
          (N := ⟨⟨bO g b hb⟩⟩) (hwC g b hb c hc))
    let ic' := (ULiftHom.up (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).obj
        ⟨op (Over.mk g)⟩))).mapIso (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (Over.mk gT))
          (N := ⟨⟨bO g b hb⟩⟩) (hwC g b hb c' hc'))
    have hi : fm ≫ ic'.hom = ic.hom := ULift.ext
      (((Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj (Over.mk gT))
        ⟨op (Over.mk g)⟩).subsingleton _ _).elim _ _)
    refine ⟨⟨fm, ULift.up n, ?_⟩, rfl⟩
    have h1' : ((liftStrongTrans.{1} qSlice).app ⟨op (Over.mk g)⟩).toFunctor.map (ULift.up n) ≫
        (wC g b hb c' hc').iso.inv ≫ (clξ.app ⟨op (Over.mk g)⟩).toFunctor.map ic'.hom ≫
          (J g b hb).hom =
        (wC g b hb c hc).iso.inv ≫ (clξ.app ⟨op (Over.mk g)⟩).toFunctor.map ic.hom ≫
          (J g b hb).hom := ULift.ext h1
    rw [← hi, CategoryTheory.Functor.map_comp] at h1'
    have h2 : ((liftStrongTrans.{1} qSlice).app ⟨op (Over.mk g)⟩).toFunctor.map (ULift.up n) ≫
        (wC g b hb c' hc').iso.inv =
        (wC g b hb c hc).iso.inv ≫ (clξ.app ⟨op (Over.mk g)⟩).toFunctor.map fm := by
      refine (Iso.cancel_iso_hom_right _ _
        ((clξ.app ⟨op (Over.mk g)⟩).toFunctor.mapIso ic' ≪≫ J g b hb)).mp ?_
      simpa only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using h1'
    have h3 := congrArg (fun t => (wC g b hb c hc).iso.hom ≫ t ≫ (wC g b hb c' hc').iso.hom) h2
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
      using h3.symm
  -- The relative object built from an absolute object presented as `(g, x)` over `b`.
  let ψ0 : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g)
      (x : F.obj ⟨op (Over.mk g)⟩),
      ((qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj x) ≅
        (classifyξ.app ⟨op R⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)) →
      ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x ≅
        (G.map (bO g b hb).op.toLoc).toFunctor.obj ξ) := fun {R} g b hb x φ =>
    (inclFibre (F := G) R g).preimageIso (((κ R g).app x).symm ≪≫ φ ≪≫ (K g b hb).symm)
  let w0 : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g)
      (x : F.obj ⟨op (Over.mk g)⟩),
      ((qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj x) ≅
        (classifyξ.app ⟨op R⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)) →
      (TauCeti.Stack.twoFiberProduct.{0, 1} clξ
        (liftStrongTrans.{1} qSlice)).obj ⟨op (Over.mk g)⟩ := fun {R} g b hb x φ =>
    ⟨ULiftHom.objUp.{1, 0} ⟨⟨bO g b hb⟩⟩, ULiftHom.objUp.{1, 0} x,
      J g b hb ≪≫ (ULiftHom.up (C := G.obj ⟨op (Over.mk g)⟩)).mapIso (ψ0 g b hb x φ).symm⟩
  -- An absolute object is isomorphic to the chosen object at the point of its relative object.
  have core : ∀ {R : Scheme.{0}} (g : R ⟶ S) (b : R ⟶ T) (hb : b ≫ gT = g)
      (x : F.obj ⟨op (Over.mk g)⟩)
      (φ : (qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj x) ≅
        (classifyξ.app ⟨op R⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩))
      (c : R ⟶ Cξ) (hc : c ≫ πξ = b), ptE (w0 g b hb x φ) = cO g b hb c hc →
      Nonempty (Φ' g b hb c hc ≅ ⟨(inclFibre (F := F) R g).obj x,
        ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩, φ⟩) := by
    intro R g b hb x φ c hc hp
    have := hE (Over.mk g)
    let ω : wC g b hb c hc ≅ w0 g b hb x φ := (E (Over.mk g)).preimageIso
      ((ULiftHom.up (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj
        (Over.mk (πξ ≫ gT)))).obj ⟨op (Over.mk g)⟩))).mapIso
        (Pseudofunctor.ofPresheaf.isoMk ((hptwC g b hb c hc).trans hp.symm)))
    let n : xC g b hb c hc ⟶ x := ω.hom.snd.down
    let ic := (ULiftHom.up (C := ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk gT))).obj
        ⟨op (Over.mk g)⟩))).mapIso (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (Over.mk gT))
          (N := ⟨⟨bO g b hb⟩⟩) (hwC g b hb c hc))
    have hf : ω.hom.fst = ic.hom := ULift.ext
      (((Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj (Over.mk gT))
        ⟨op (Over.mk g)⟩).subsingleton _ _).elim _ _)
    have hw := ω.hom.w
    rw [hf] at hw
    have key : ((liftStrongTrans.{1} qSlice).app ⟨op (Over.mk g)⟩).toFunctor.map ω.hom.snd ≫
        ((ULiftHom.up (C := G.obj ⟨op (Over.mk g)⟩)).mapIso (ψ0 g b hb x φ).symm).inv =
        (wC g b hb c hc).iso.inv ≫ (clξ.app ⟨op (Over.mk g)⟩).toFunctor.map ic.hom ≫
          (J g b hb).hom := by
      rw [(Iso.eq_inv_comp _).mpr hw.symm]
      change ((wC g b hb c hc).iso.inv ≫ (clξ.app ⟨op (Over.mk g)⟩).toFunctor.map ic.hom ≫
          ((J g b hb).hom ≫ ((ULiftHom.up (C := G.obj ⟨op (Over.mk g)⟩)).mapIso
            (ψ0 g b hb x φ).symm).hom)) ≫ _ = _
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hsq : (qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map n ≫ (ψ0 g b hb x φ).hom =
        (ψC g b hb c hc).hom := congrArg ULift.down key
    have hnat : (qLeft.app ⟨op R⟩).toFunctor.map ((inclFibre (F := F) R g).map n) ≫
        (κ R g).hom.app x = (κ R g).hom.app (xC g b hb c hc) ≫
          (inclFibre (F := G) R g).map ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map n) :=
      (κ R g).hom.naturality n
    have hψ0 : (inclFibre (F := G) R g).map (ψ0 g b hb x φ).hom =
        (κ R g).inv.app x ≫ φ.hom ≫ (K g b hb).inv := Functor.map_preimage _ _
    let nI : xC g b hb c hc ≅ x :=
      ULiftHom.down.mapIso ((CategoricalPullback.π₂ _ _).mapIso ω)
    refine ⟨CategoricalPullback.mkIso ((inclFibre (F := F) R g).mapIso nI) (Iso.refl _) ?_⟩
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
    change (qLeft.app ⟨op R⟩).toFunctor.map ((inclFibre (F := F) R g).map n) ≫ φ.hom =
      (κ R g).hom.app (xC g b hb c hc) ≫ (inclFibre (F := G) R g).map (ψC g b hb c hc).hom ≫
        (K g b hb).hom
    rw [← hsq, CategoryTheory.Functor.map_comp, hψ0]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← reassoc_of% hnat]
    simp only [Iso.hom_inv_id_app_assoc]
  refine spaceRep_of_pointClassification qLeft classifyξ (yoneda.obj Cξ)
    (Spaces.IsAlgebraicSpace.yoneda_obj Cξ) (yoneda.map πξ)
    (fun b c => Φ' ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · -- Every absolute object is isomorphic to a chosen one.
    intro B P
    obtain ⟨a, β, φ⟩ := P
    obtain ⟨⟨b⟩⟩ := β
    obtain ⟨g, x, rfl⟩ : ∃ (g : unop B ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
        (inclFibre (F := F) (unop B) g).obj x = a := ⟨_, _, SliceExtension.mk_eta a⟩
    have hb : b ≫ gT = g := (SliceExtension.g_eq_of_hom ((((κ (unop B) g).app x).symm ≪≫ φ ≪≫
      (K (b ≫ gT) b rfl).symm).hom)).symm
    let c := (ptE (w0 g b hb x φ)).left
    have hc : c ≫ πξ = b := hptE (w0 g b hb x φ)
    obtain ⟨e⟩ := core g b hb x φ c hc (Over.OverMorphism.ext rfl)
    exact ⟨c, ⟨eqToIso (hΦcongr _ _ _ _ rfl hb c c rfl hc (by rw [hc, hb]) hc rfl) ≪≫ e⟩⟩
  · -- A morphism between chosen objects forces equal points.
    rintro B c c' ⟨m⟩
    have hb : c ≫ πξ = c' ≫ πξ := Pseudofunctor.ofPresheaf.eq_of_hom m.snd
    have he := hΦcongr ((c' ≫ πξ) ≫ gT) ((c ≫ πξ) ≫ gT) (c' ≫ πξ) (c ≫ πξ) rfl rfl c' c' rfl
      hb.symm (by rw [hb]) hb.symm rfl
    obtain ⟨wm, -⟩ := liftHom ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c c' rfl hb.symm (m ≫ eqToHom he)
    have hp : ptE (wC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl) =
        ptE (wC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c' hb.symm) :=
      Pseudofunctor.ofPresheaf.eq_of_hom ((E _).map wm).down
    rw [hptwC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl,
      hptwC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c' hb.symm] at hp
    exact congrArg (fun f => f.left) hp
  · -- Chosen objects have no non-identity endomorphisms.
    intro B c
    refine ⟨fun m m' => ?_⟩
    obtain ⟨wm, hwm⟩ := liftHom _ _ rfl c c rfl rfl m
    obtain ⟨wm', hwm'⟩ := liftHom _ _ rfl c c rfl rfl m'
    have := hE (Over.mk ((c ≫ πξ) ≫ gT))
    have h : wm = wm' := (E _).map_injective (ULift.ext
      (((Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj (Over.mk (πξ ≫ gT)))
        _).subsingleton _ _).elim _ _))
    apply CategoricalPullback.hom_ext
    · rw [← Functor.map_preimage (inclFibre (F := F) _ _) m.fst,
        ← Functor.map_preimage (inclFibre (F := F) _ _) m'.fst, ← hwm, ← hwm', h]
    · exact ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj T) _).subsingleton _
        _).elim _ _
  · -- Restriction law: the pullback of the object chosen for `c` is classified by `u ≫ c`.
    intro B B' v c
    let u : unop B' ⟶ unop B := v.unop
    let Pc := Φ' ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl
    let uO : Over.mk (u ≫ (c ≫ πξ) ≫ gT) ⟶ Over.mk ((c ≫ πξ) ≫ gT) := Over.homMk u rfl
    let x' : F.obj ⟨op (Over.mk (u ≫ (c ≫ πξ) ≫ gT))⟩ :=
      (F.map uO.op.toLoc).toFunctor.obj (xC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl)
    have hb' : (u ≫ c ≫ πξ) ≫ gT = u ≫ (c ≫ πξ) ≫ gT := Category.assoc _ _ _
    have hc' : (u ≫ c) ≫ πξ = u ≫ c ≫ πξ := Category.assoc _ _ _
    let φ' : (qLeft.app ⟨op (unop B')⟩).toFunctor.obj
        ((inclFibre (F := F) (unop B') (u ≫ (c ≫ πξ) ≫ gT)).obj x') ≅
        (classifyξ.app ⟨op (unop B')⟩).toFunctor.obj
          (ULiftHom.objUp.{1, 0} ⟨⟨u ≫ c ≫ πξ⟩⟩) :=
      ((TauCeti.Stack.twoFiberProduct.map.{1, 0} qLeft classifyξ v).obj Pc).iso
    have KEY : ptE (w0 (u ≫ (c ≫ πξ) ≫ gT) (u ≫ c ≫ πξ) hb' x' φ') =
        cO (u ≫ (c ≫ πξ) ≫ gT) (u ≫ c ≫ πξ) hb' (u ≫ c) hc' := by
      let W := TauCeti.Stack.twoFiberProduct.{0, 1} clξ (liftStrongTrans.{1} qSlice)
      -- Naturality of the point classified by the relative comparison.
      have ptE_nat : ∀ {R₁ R₂ : Over S} (f : R₂ ⟶ R₁) (w : W.obj ⟨op R₁⟩),
          ptE ((W.map f.op.toLoc).toFunctor.obj w) = f ≫ ptE w := by
        intro R₁ R₂ f w
        exact Pseudofunctor.ofPresheaf.eq_of_hom ((equivξ.app ⟨op R₂⟩).toFunctor.map
          ((mR.naturality f.op.toLoc).hom.toNatTrans.app w) ≫
          (equivξ.naturality f.op.toLoc).hom.toNatTrans.app
            ((mR.app ⟨op R₁⟩).toFunctor.obj w)).down
      let X0 := wC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl
      let w0' := w0 (u ≫ (c ≫ πξ) ≫ gT) (u ≫ c ≫ πξ) hb' x' φ'
      have hfst : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Over.mk gT)) _
          (ULiftHom.objDown.{1, 0} w0'.fst) =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Over.mk gT)) _
          (ULiftHom.objDown.{1, 0} ((W.map uO.op.toLoc).toFunctor.obj X0).fst) := by
        apply Over.OverMorphism.ext
        exact congrArg (u ≫ ·)
          (congrArg Over.Hom.left (hwC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl)).symm
      let fm : w0'.fst ⟶ ((W.map uO.op.toLoc).toFunctor.obj X0).fst :=
        ULift.up (Pseudofunctor.ofPresheaf.homMk hfst)
      have hsq : (clξ.app _).toFunctor.map fm ≫
          ((W.map uO.op.toLoc).toFunctor.obj X0).iso.hom = w0'.iso.hom :=
        restrict_square qSlice gT ξ clξ atIdξ (fun g b hb => J g b hb) (fun _ _ _ => rfl) u
          (c ≫ πξ) X0 (hwC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl) _
          (restrict_relative_comparison qSlice qLeft κ hκ gT ξ classifyξ classifyAt
            (fun g b hb => K g b hb) (fun _ _ _ => rfl) u (c ≫ πξ) _
            (ψC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl)) fm
      let m : w0' ⟶ (W.map uO.op.toLoc).toFunctor.obj X0 :=
        ⟨fm, 𝟙 _, by rw [CategoryTheory.Functor.map_id, Category.comp_id]; exact hsq⟩
      have h1 : ptE w0' = ptE ((W.map uO.op.toLoc).toFunctor.obj X0) :=
        Pseudofunctor.ofPresheaf.eq_of_hom ((E _).map m).down
      rw [h1, ptE_nat uO X0, hptwC ((c ≫ πξ) ≫ gT) (c ≫ πξ) rfl c rfl]
      exact Over.OverMorphism.ext rfl
    obtain ⟨e⟩ := core (u ≫ (c ≫ πξ) ≫ gT) (u ≫ c ≫ πξ) hb' x' φ' (u ≫ c) hc' KEY
    exact ⟨eqToIso (hΦcongr _ _ _ _ rfl hb' _ _ rfl hc'
      ((congrArg (· ≫ gT) hc').trans hb') hc' rfl) ≪≫ e⟩

end HodgeAtoms.Stack
