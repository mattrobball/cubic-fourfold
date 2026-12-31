module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relative_cech_atlas_point_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators


public section
namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits SimplicialSpaceEtaleSite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SM" => HodgeAtoms.Stack.ofPresheafHom
local notation "Rep" => stackIdentity_isRepresentable
local notation "IdS" X:arg => (𝟙 (StackInGroupoids.toSchPseudofunctor X))
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false in
local notation "cell" g:arg =>
  (Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm)
set_option quotPrecheck false in
local notation "Mdl(" X ", " hX ", " a ", " n ")" =>
  (relativeCechAlgebraicSpaceModels (hX).isAlgebraicStack (IdS X) (Rep X) a n).1
set_option hygiene false in
set_option quotPrecheck false in
local notation "Diag(" X ", " hX ", " a ")" =>
  (strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (IdS X) (a).map)
    (fun n => Mdl(X, hX, a, n).1) (fun n => Mdl(X, hX, a, n).2))
set_option quotPrecheck false in
local notation "Aug(" X ", " hX ", " a ")" =>
  (relativeCechSourceAugmentation (hX).isAlgebraicStack (IdS X) (Rep X) a)
set_option quotPrecheck false in
local notation "Obj(" X ", " hX ", " a ")" =>
  (relativeCechEtaleObjectAugmentation (hX).isAlgebraicStack (IdS X) (Rep X) a)
set_option quotPrecheck false in
local notation "Lift(" X ", " hX ", " a ")" =>
  (relativeCechEtaleLift (hX).isAlgebraicStack (IdS X) (Rep X) a)
set_option quotPrecheck false in
local notation "Proj(" p ", " U ")" =>
  (show (pullbackObj p U).obj.left ⟶ (U).obj.left from
    ObjectProperty.homMk (pullback.snd ((p).app (U).obj.right).hom (U).obj.hom.hom))
set_option quotPrecheck false in
local notation "NatAug(" X ", " hX ", " a ", " r ")" =>
  (relativeCechEtaleAugmentationNaturality (hX).isAlgebraicStack (IdS X) (Rep X) a r)
set_option quotPrecheck false in
local notation "At(" X ", " hX ", " a ", " n ", " T ", " x ")" =>
  ((Mdl(X, hX, a, n).2.inv.app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩)
set_option quotPrecheck false in
local notation "Src(" X ", " Y ", " hX ", " hY ", " a ", " b ", " g ", " k ", " e ")" =>
  (relativeCechSquareSourceMap (hX).isAlgebraicStack (hY).isAlgebraicStack
    (IdS X) (IdS Y) (Rep X) (Rep Y) g g (cell g) a b k e)
set_option quotPrecheck false in
local notation "tw(" Y ", " hY ", " b ", " g ", " r ", " U ")" =>
  (whiskerRightIso NatAug(Y, hY, b, r) g ≪≫
    associator (SM (r).hom.left.hom) (Obj(Y, hY, b) U) g)
set_option quotPrecheck false in
local notation "pull(" X ", " Y ", " hX ", " hY ", " a ", " b ", " g ", " k ", " e ", " v ", " U ", " V ", " K ", " r ")" =>
  (relativeCechEtaleLiftRestrict (hY).isAlgebraicStack (IdS Y) (Rep Y) b r
    tw(Y, hY, b, g, r, (pullbackObj Src(X, Y, hX, hY, a, b, g, k, e) U))
    (relativeCechSquarePullbackLift (hX).isAlgebraicStack (hY).isAlgebraicStack
      (IdS X) (IdS Y) (Rep X) (Rep Y) g g (cell g) a b k e v U V K))

variable {X Y Z : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
  (a : SmoothAtlas X.toSchPseudofunctor) (b : SmoothAtlas Y.toSchPseudofunctor)
  (c : SmoothAtlas Z.toSchPseudofunctor)
  (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (h : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
  {k : b.U ⟶ a.U} {l : c.U ⟶ b.U} {m : c.U ⟶ a.U}
  (e : SM (yoneda.map k) ≫ a.map ≅ b.map ≫ g)
  (f : SM (yoneda.map l) ≫ b.map ≅ c.map ≫ h)
  (d : SM (yoneda.map m) ≫ a.map ≅ c.map ≫ h ≫ g)

set_option backward.isDefEq.respectTransparency false in
private theorem verticalCell
    (U : SimplicialSpaceEtaleSite Diag(X, hX, a))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Diag(X, hX, a).obj U.obj.right)).toSchPseudofunctor)
    (r : (degreeInclusion Diag(X, hX, a) U.obj.right).obj W ⟶ U)
    (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T) :
    let B := (degreeInclusion Diag(X, hX, a) U.obj.right).obj W
    let A := (Aug(X, hX, a) U.obj.right).app ⟨T⟩
    ∃ j : (⟨⟨B.obj.hom.hom.app T x⟩⟩ :
        (ofAlgSpace (Diag(X, hX, a).obj U.obj.right)).toSchPseudofunctor.obj ⟨T⟩) ⟶
        ⟨⟨U.obj.hom.hom.app T (r.hom.left.hom.app T x)⟩⟩,
      (NatAug(X, hX, a, r).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ = A.toFunctor.map j := by
  intro B A
  let n := U.obj.right
  let D := Diag(X, hX, a)
  let iB : B ⟶ B := 𝟙 B
  have unique (n : SemiSimplexCategoryᵒᵖ) (s t : n ⟶ n) : s = t := by
    apply Quiver.Hom.unop_inj
    apply SemiSimplexCategory.homEquiv.injective
    let i := SemiSimplexCategory.homEquiv s.unop
    let j := SemiSimplexCategory.homEquiv t.unop
    let ei : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) :=
      OrderIso.ofSurjective i (Finite.surjective_of_injective i.injective)
    let ej : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) :=
      OrderIso.ofSurjective j (Finite.surjective_of_injective j.injective)
    apply RelEmbedding.ext
    intro x
    exact (OrderIso.ofSurjective_apply i _ x).symm.trans
      ((congrArg (fun f : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) => f x)
        (Subsingleton.elim ei ej)).trans (OrderIso.ofSurjective_apply j _ x))
  have hi : r.hom.right = iB.hom.right := unique n _ _
  let ξ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    NatAug(X, hX, a, (𝟙 B)) ⟨T⟩)).app ⟨⟨x⟩⟩
  let val := fun s : B ⟶ B =>
    (NatAug(X, hX, a, s).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩
  have hid : val (𝟙 B) = 𝟙 _ := by
    have ht := relativeCechEtaleAugmentationNaturality_comp_app hX.isAlgebraicStack
      (IdS X) (Rep X) a (𝟙 B) (𝟙 B) ⟨T⟩ ⟨⟨x⟩⟩
    have hv : ∀ s : B ⟶ B, s = 𝟙 B → HEq (val s) (val (𝟙 B)) := by
      rintro _ rfl
      exact HEq.rfl
    have hh : val (𝟙 B) ≫ val (𝟙 B) = val (𝟙 B) :=
      ht.symm.trans (eq_of_heq (hv _ (Category.id_comp _)))
    have hx : ξ.hom = val (𝟙 B) := by
      simp only [ξ, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    apply (Iso.cancel_iso_hom_left ξ _ _).mp
    rw [hx]
    exact hh.trans (Category.comp_id _).symm
  obtain ⟨k₀, hk₀⟩ := relativeCechEtaleAugmentationNaturality_app
    hX.isAlgebraicStack (IdS X) (Rep X) a iB ⟨T⟩ x
  obtain ⟨k₁, hk₁⟩ := relativeCechEtaleAugmentationNaturality_app
    hX.isAlgebraicStack (IdS X) (Rep X) a r ⟨T⟩ x
  let y := B.obj.hom.hom.app T x
  let z := U.obj.hom.hom.app T (r.hom.left.hom.app T x)
  let M := (ofAlgSpace (D.obj n)).toSchPseudofunctor.obj ⟨T⟩
  let N := fun t : n ⟶ n => relativeCechSourceAugmentationNaturality hX.isAlgebraicStack
    (IdS X) (Rep X) a t
  have h₀ : 𝟙 (A.toFunctor.obj ⟨⟨y⟩⟩) =
      (((N iB.hom.right).inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) ≫ A.toFunctor.map k₀ :=
    hid.symm.trans hk₀
  have step : ∀ (t : n ⟶ n), t = iB.hom.right →
      ∀ (k' : (⟨⟨(D.map t).hom.app T y⟩⟩ : M) ⟶ ⟨⟨z⟩⟩),
      ∃ j : (⟨⟨y⟩⟩ : M) ⟶ ⟨⟨z⟩⟩,
        (((N t).inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) ≫ A.toFunctor.map k' =
          A.toFunctor.map j := by
    rintro _ rfl k'
    have hy := Discrete.eq_of_hom k₀
    let j : (⟨⟨y⟩⟩ : M) ⟶ ⟨⟨z⟩⟩ := eqToHom
      (congrArg (fun w => (⟨⟨w⟩⟩ : M)) hy.symm) ≫ k'
    have hj : k₀ ≫ j = k' := Subsingleton.elim _ _
    refine ⟨j, ?_⟩
    erw [← hj, A.toFunctor.map_comp, ← Category.assoc, ← h₀, Category.id_comp]
  obtain ⟨j, hj⟩ := step _ hi k₁
  exact ⟨j, hk₁.trans hj⟩
set_option quotPrecheck false in
local notation "points(" X ", " Y ", " hX ", " hY ", " a ", " b ", " g ", " k ", " e ")" =>
  (relativeCechSquareHasPoints (hX).isAlgebraicStack (hY).isAlgebraicStack
    (IdS X) (IdS Y) (Rep X) (Rep Y) g g (cell g) a b k e
    Src(X, Y, hX, hY, a, b, g, k, e))

set_option backward.isDefEq.respectTransparency false in
private theorem discreteCell
    {q : _} (v : points(X, Y, hX, hY, a, b, g, k, e) q)
    (n : SemiSimplexCategoryᵒᵖ) (T : Scheme.{u}ᵒᵖ) (y₀ : (Diag(Y, hY, b).obj n).obj.obj T) :
    let p := Src(X, Y, hX, hY, a, b, g, k, e)
    let z := At(Y, hY, b, n, T, y₀)
    let θ := relativeCechSquareSourceAugmentationCell hX.isAlgebraicStack hY.isAlgebraicStack
      (IdS X) (IdS Y) (Rep X) (Rep Y) g g (cell g) a b k e
    let G := (g.app ⟨T⟩).toFunctor
    let A := (Aug(X, hX, a) n).app ⟨T⟩
    let D := (Aug(Y, hY, b) n).app ⟨T⟩
    let Y₀ := (ofAlgSpace (Diag(Y, hY, b).obj n)).toSchPseudofunctor.obj ⟨T⟩
    let X₀ := (ofAlgSpace (Diag(X, hX, a).obj n)).toSchPseudofunctor.obj ⟨T⟩
    let P₀ := ((SM (p.app n).hom).app ⟨T⟩).toFunctor
    ∀ {y₁ : Y₀} {x₁ : X₀} (j' : (⟨⟨y₀⟩⟩ : Y₀) ⟶ y₁) (i' : P₀.obj y₁ ⟶ x₁),
      Nonempty ((Mdl(X, hX, a, n).2.inv.app ⟨T⟩).toFunctor.obj x₁ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} (cell g) e (Fin (n.unop.len + 1)) ⟨T⟩ z) ∧
      ∀ δ' : (Mdl(X, hX, a, n).2.inv.app ⟨T⟩).toFunctor.obj x₁ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} (cell g) e (Fin (n.unop.len + 1)) ⟨T⟩ z,
        G.map (D.toFunctor.map j') ≫ ((θ n).inv.as.app ⟨T⟩).toNatTrans.app y₁ ≫
          A.toFunctor.map i' = δ'.inv.fst := by
  intro p z θ G A D Y₀ X₀ P₀
  obtain ⟨δ⟩ := (relativeCechSquareSourceHasPointsAtForStacks_iff.mp
    ((relativeCechSquareHasPoints_iff.mp v n T).1)) y₀
  have hθ (δ : At(X, hX, a, n, T, ((p.app n).hom.app T y₀)) ≅
      relativeCechSquarePoint.{u + 1, u, u, u + 1} (cell g) e (Fin (n.unop.len + 1)) ⟨T⟩ z) : ((θ n).inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y₀⟩⟩ = δ.inv.fst := by
    let η := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (θ n) ⟨T⟩)).app ⟨⟨y₀⟩⟩
    have hη : η.hom = δ.hom.fst := by
      simp only [η, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact relativeCechSquareSourceAugmentationCell_app
        (hS := hX.isAlgebraicStack) (hS' := hY.isAlgebraicStack)
        (f := IdS X) (f' := IdS Y) (hf := Rep X) (hf' := Rep Y)
        (h := g) (h' := g) (comm := cell g) (a := a) (a' := b) (b := k) (e := e)
        (n := n) (W := T) y₀ δ
    have hη' : η.inv = ((θ n).inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y₀⟩⟩ := by
      simp only [η, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    refine hη'.symm.trans ((Iso.cancel_iso_hom_left η η.inv δ.inv.fst).mp ?_)
    rw [η.hom_inv_id, hη]
    exact (congrArg CategoricalPullback.Hom.fst δ.hom_inv_id).symm
  intro y₁ x₁ j' i'
  have ey : (⟨⟨y₀⟩⟩ : Y₀) = y₁ := ULift.ext (IsDiscrete.eq_of_hom
    (show (Discrete.mk y₀) ⟶ y₁.down from j'))
  subst y₁
  have ex : P₀.obj ⟨⟨y₀⟩⟩ = x₁ := ULift.ext (IsDiscrete.eq_of_hom
    (show (P₀.obj ⟨⟨y₀⟩⟩).down ⟶ x₁.down from i'))
  subst x₁
  refine ⟨⟨δ⟩, fun δ' => ?_⟩
  erw [show j' = 𝟙 _ from Subsingleton.elim _ _, show i' = 𝟙 _ from Subsingleton.elim _ _,
    D.toFunctor.map_id, G.map_id, A.toFunctor.map_id, Category.id_comp, Category.comp_id]
  exact hθ δ'

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedCell
    {q : _} (v : points(X, Y, hX, hY, a, b, g, k, e) q)
    (U : SimplicialSpaceEtaleSite Diag(X, hX, a))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Diag(Y, hY, b).obj U.obj.right)).toSchPseudofunctor)
    (r : (degreeInclusion Diag(Y, hY, b) U.obj.right).obj W ⟶
      pullbackObj Src(X, Y, hX, hY, a, b, g, k, e) U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (K : Lift(X, hX, a) U V) (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T) :
    let p := Src(X, Y, hX, hY, a, b, g, k, e)
    let B := (degreeInclusion Diag(Y, hY, b) U.obj.right).obj W
    let y := Proj(p, U).hom.app T (r.hom.left.hom.app T x)
    let z := At(Y, hY, b, U.obj.right, T, (B.obj.hom.hom.app T x))
    let u := At(X, hX, a, U.obj.right, T, (U.obj.hom.hom.app T y))
    let R := pull(X, Y, hX, hY, a, b, g, k, e, v, U, V, K, r)
    Nonempty (u ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (cell g) e (Fin (U.obj.right.unop.len + 1)) ⟨T⟩ z) ∧
    ∀ δ : u ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (cell g) e (Fin (U.obj.right.unop.len + 1)) ⟨T⟩ z,
      (R.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
        δ.inv.fst ≫ (K.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ := by
  intro p B y z u R
  let n := U.obj.right
  let π := Proj(p, U)
  let θ := relativeCechSquareSourceAugmentationCell hX.isAlgebraicStack hY.isAlgebraicStack
    (IdS X) (IdS Y) (Rep X) (Rep Y) g g (cell g) a b k e
  let E := relativeCechObjectAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
    (IdS X) (IdS Y) (Rep X) (Rep Y) g a b p θ U
  let t := tw(Y, hY, b, g, r, (pullbackObj p U))
  let x' := r.hom.left.hom.app T x
  let G := (g.app ⟨T⟩).toFunctor
  let A := (Aug(X, hX, a) n).app ⟨T⟩
  let D := (Aug(Y, hY, b) n).app ⟨T⟩
  obtain ⟨j, hj⟩ := verticalCell hY b (pullbackObj p U) W r T x
  obtain ⟨i, hi⟩ := relativeCechObjectAugmentationIso_app hX.isAlgebraicStack
    hY.isAlgebraicStack (IdS X) (IdS Y) (Rep X) (Rep Y) g a b p θ U ⟨T⟩ ⟨⟨x'⟩⟩
  have ht : (t.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ = G.map (D.toFunctor.map j) := by
    change G.map ((NatAug(Y, hY, b, r).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫ 𝟙 _ = _
    rw [hj, Category.comp_id]
    rfl
  have hR : (R.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      (t.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
        (E.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x'⟩⟩ ≫
          (K.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ := by
    let P := relativeCechSquarePullbackLift hX.isAlgebraicStack hY.isAlgebraicStack
      (IdS X) (IdS Y) (Rep X) (Rep Y) g g (cell g) a b k e v U V K
    exact (pasteLiftComparison_app r.hom.left P.1 t P.2 ⟨T⟩ ⟨⟨x⟩⟩).trans
      (congrArg ((t.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫ ·)
        (pasteLiftComparison_app π K.liftedMap E K.comparison ⟨T⟩ ⟨⟨x'⟩⟩))
  let y₀ := B.obj.hom.hom.app T x
  obtain ⟨ne, hδ'⟩ := discreteCell hX hY a b g e v n T y₀ j i
  refine ⟨ne, fun δ' => ?_⟩
  erw [hR, ht, hi, ← hδ' δ']
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Point formula for the restriction of a pullback lift along a chart of the
same degree. -/
theorem restrictedCell_point
    {q : _} (v : points(X, Y, hX, hY, a, b, g, k, e) q)
    (U : SimplicialSpaceEtaleSite Diag(X, hX, a))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Diag(Y, hY, b).obj U.obj.right)).toSchPseudofunctor)
    (r : (degreeInclusion Diag(Y, hY, b) U.obj.right).obj W ⟶
      pullbackObj Src(X, Y, hX, hY, a, b, g, k, e) U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (K : Lift(X, hX, a) U V) (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T) :
    let p := Src(X, Y, hX, hY, a, b, g, k, e)
    let B := (degreeInclusion Diag(Y, hY, b) U.obj.right).obj W
    let y := Proj(p, U).hom.app T (r.hom.left.hom.app T x)
    let z := At(Y, hY, b, U.obj.right, T, (B.obj.hom.hom.app T x))
    let u := At(X, hX, a, U.obj.right, T, (U.obj.hom.hom.app T y))
    let R := pull(X, Y, hX, hY, a, b, g, k, e, v, U, V, K, r)
    Nonempty (u ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (cell g) e (Fin (U.obj.right.unop.len + 1)) ⟨T⟩ z) ∧
    ∀ δ : u ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (cell g) e (Fin (U.obj.right.unop.len + 1)) ⟨T⟩ z,
      R.1.hom.app T x = K.liftedMap.hom.app T y ∧
      HEq ((R.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
        (δ.inv.fst ≫ (K.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) := by
  intro p B y z u R
  obtain ⟨ne, hc⟩ := restrictedCell hX hY a b g e v U W r V K T x
  exact ⟨ne, fun δ => ⟨rfl, heq_of_eq (hc δ)⟩⟩

set_option quotPrecheck false in
local notation "ev(" t ", " T ", " x ")" =>
  (((t).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
set_option quotPrecheck false in
local notation "Val(" V ", " T ", " x ")" =>
  (Σ w : (V).V.obj.obj T, x ⟶ ((V).v.app ⟨T⟩).toFunctor.obj ⟨⟨w⟩⟩)

set_option backward.isDefEq.respectTransparency false in
theorem lift_eq_iff_points (W : AlgSpace.{u})
    (A : (ofAlgSpace W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (R S : Σ φ : W ⟶ V.V, A ≅ SM φ.hom ≫ V.v) :
    R = S ↔ ∀ (T : Scheme.{u}ᵒᵖ) (x : W.obj.obj T),
      (⟨R.1.hom.app T x, ev(R.2, T, x)⟩ :
        Val(V, T, ((A.app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩))) =
        ⟨S.1.hom.app T x, ev(S.2, T, x)⟩ := by
  constructor
  · rintro rfl T x
    rfl
  intro he
  apply relativeCechAugmentationSigma_ext (B₀ := fun φ : W ⟶ V.V => SM φ.hom ≫ V.v) R.2 S.2
  · apply ObjectProperty.hom_ext
    ext T x
    exact congrArg Sigma.fst (he T x)
  · rintro ⟨T⟩ ⟨⟨x⟩⟩
    exact (Sigma.mk.inj (he T x)).2

set_option backward.isDefEq.respectTransparency false in
/-- Projection to the original chart after pasting two base changes. -/
theorem relativeCechPasteProjection {D E F : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (p : E ⟶ D) (q : F ⟶ E) (t : F ⟶ D) (ht : t = q ≫ p)
    {U : SimplicialSpaceEtaleSite D} {B : SimplicialSpaceEtaleSite E}
    {C : SimplicialSpaceEtaleSite F}
    (r : B ⟶ pullbackObj p U) (s : C ⟶ pullbackObj q B) :
    let i := pullbackFunctorCompIso p q ≪≫ eqToIso (congrArg pullbackFunctor ht.symm)
    let j := s ≫ (pullbackFunctor q).map r ≫ i.hom.app U
    j.hom.left ≫ Proj(t, U) =
      (s.hom.left ≫ Proj(q, B)) ≫ r.hom.left ≫ Proj(p, U) := by
  subst t
  simp only [eqToIso_refl, Iso.trans_refl]
  apply ObjectProperty.hom_ext
  change (s.hom.left.hom ≫ ((pullbackFunctor q).map r).hom.left.hom ≫
      ((pullbackFunctorCompIso p q).hom.app U).hom.left.hom) ≫
      pullback.snd ((q ≫ p).app U.obj.right).hom U.obj.hom.hom =
    (s.hom.left.hom ≫ pullback.snd (q.app B.obj.right).hom B.obj.hom.hom) ≫
      r.hom.left.hom ≫ pullback.snd (p.app U.obj.right).hom U.obj.hom.hom
  rw [Category.assoc, Category.assoc, pullbackFunctorCompIso_hom_app_left]
  erw [pullbackRightPullbackFstIso_hom_snd, ← Category.assoc
    ((pullbackFunctor q).map r).hom.left.hom, pullbackFunctor_map_left_snd]
  simp only [Category.assoc]

set_option quotPrecheck false in
local notation "deg(" Y ", " hY ", " b ", " U ", " W ")" =>
  ((degreeInclusion Diag(Y, hY, b) (U).obj.right).obj W)
set_option quotPrecheck false in
local notation "compLift(" _X ", " Y ", " hX ", " hY ", " b ", " g ", " B ", " V ", " V₁ ", " K₁ ", " s ")" =>
  (relativeCechSquareComposeLift hX hY (hY).isAlgebraicStack (IdS Y) (Rep Y) g b B V V₁ K₁ s)

set_option hygiene false in
set_option quotPrecheck false in
local notation "Factors(" X ", " Y ", " hX ", " hY ", " a ", " b ", " g ", " e ", " U ", " W ", " V ", " K ", " K₁ ", " s ", " π ")" =>
  (∀ (T : Scheme.{u}ᵒᵖ) (x : (W).V.obj.obj T),
    let n := (U).obj.right
    let y := (π).hom.app T x
    let z := At(Y, hY, b, n, T, (deg(Y, hY, b, U, W).obj.hom.hom.app T x))
    let G := ((g).app ⟨T⟩).toFunctor
    let w := (K₁).liftedMap.hom.app T x
    ∃ δ : At(X, hX, a, n, T, ((U).obj.hom.hom.app T y)) ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} (cell g) e (Fin (n.unop.len + 1)) ⟨T⟩ z,
      (⟨(K).liftedMap.hom.app T y, δ.inv.fst ≫ ev((K).comparison, T, y)⟩ :
        Val(V, T, (G.obj z.fst))) =
      ⟨(s).1.hom.app T w, G.map ev((K₁).comparison, T, x) ≫ ev((s).2.symm, T, w)⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem factorAt_iff
    {q : _} (v : points(X, Y, hX, hY, a, b, g, k, e) q)
    (U : SimplicialSpaceEtaleSite Diag(X, hX, a))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Diag(Y, hY, b).obj U.obj.right)).toSchPseudofunctor)
    (r : deg(Y, hY, b, U, W) ⟶ pullbackObj Src(X, Y, hX, hY, a, b, g, k, e) U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (K : Lift(X, hX, a) U V) (K₁ : Lift(Y, hY, b) deg(Y, hY, b, U, W) V₁)
    (s : ((sectionPairFunctor g hX hY).obj V).obj.obj (op V₁))
    (π : deg(Y, hY, b, U, W).obj.left ⟶ U.obj.left)
    (hπ : r.hom.left ≫ Proj(Src(X, Y, hX, hY, a, b, g, k, e), U) = π) :
    pull(X, Y, hX, hY, a, b, g, k, e, v, U, V, K, r) =
      compLift(X, Y, hX, hY, b, g, deg(Y, hY, b, U, W), V, V₁, K₁, s) ↔
    Factors(X, Y, hX, hY, a, b, g, e, U, W, V, K, K₁, s, π) := by
  subst π
  let B := deg(Y, hY, b, U, W)
  let R := pull(X, Y, hX, hY, a, b, g, k, e, v, U, V, K, r)
  let S := compLift(X, Y, hX, hY, b, g, B, V, V₁, K₁, s)
  let A := Obj(Y, hY, b) B ≫ g
  rw [lift_eq_iff_points B.obj.left A V R S]
  refine forall_congr' fun T => forall_congr' fun x => ?_
  let n := U.obj.right
  let y := Proj(Src(X, Y, hX, hY, a, b, g, k, e), U).hom.app T (r.hom.left.hom.app T x)
  let z := At(Y, hY, b, n, T, (B.obj.hom.hom.app T x))
  let G := (g.app ⟨T⟩).toFunctor
  let w := K₁.liftedMap.hom.app T x
  let mk := @Sigma.mk _ (fun w : V.V.obj.obj T =>
    G.obj z.fst ⟶ (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨w⟩⟩)
  have hS : (⟨S.1.hom.app T x, ev(S.2, T, x)⟩ : Val(V, T, (G.obj z.fst))) =
      ⟨s.1.hom.app T w, G.map ev(K₁.comparison, T, x) ≫ ev(s.2.symm, T, w)⟩ := by
    dsimp only [S]
    rw [relativeCechSquareComposeLift_def, ← Iso.trans_assoc (whiskerRightIso K₁.comparison g)]
    apply congrArg (mk (s.1.hom.app T w))
    let t := whiskerRightIso K₁.comparison g ≪≫
      associator (SM K₁.liftedMap.hom) V₁.v g
    refine (pasteLiftComparison_app K₁.liftedMap s.1 t s.2.symm ⟨T⟩ ⟨⟨x⟩⟩).trans ?_
    change (G.map ev(K₁.comparison, T, x) ≫ 𝟙 _) ≫ _ = _
    exact congrArg (· ≫ ev(s.2.symm, T, w)) (Category.comp_id _)
  obtain ⟨⟨δ⟩, hR⟩ := restrictedCell hX hY a b g e v U W r V K T x
  constructor
  · intro h
    refine ⟨δ, ?_⟩
    exact (congrArg (mk (K.liftedMap.hom.app T y))
      (hR δ).symm).trans (h.trans hS)
  · rintro ⟨δ', h⟩
    exact (congrArg (mk (K.liftedMap.hom.app T y))
      (hR δ')).trans (h.trans hS.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem pasteFactorAt
    (s : SM (yoneda.map m) ≅ SM (yoneda.map l) ≫ SM (yoneda.map k))
    (hs : d = ((((whiskerRightIso s a.map ≪≫ (α_ _ _ _)) ≪≫
        whiskerLeftIso (SM (yoneda.map l)) e) ≪≫ (α_ _ _ _).symm) ≪≫
          whiskerRightIso f g) ≪≫ (α_ _ _ _))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (V₂ : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s₁ : ((sectionPairFunctor g hX hY).obj V).obj.obj (op V₁))
    (s₂ : ((sectionPairFunctor h hY hZ).obj V₁).obj.obj (op V₂))
    (I : Type) (T : Scheme.{u}ᵒᵖ)
    (z₀ : (relativeCechLevel.{u + 1, u, u, u + 1} I (IdS X) a.map).obj ⟨T⟩)
    (z₁ : (relativeCechLevel.{u + 1, u, u, u + 1} I (IdS Y) b.map).obj ⟨T⟩)
    (z : (relativeCechLevel.{u + 1, u, u, u + 1} I (IdS Z) c.map).obj ⟨T⟩)
    (v : V.V.obj.obj T) (u₁ : V₁.V.obj.obj T) (w : V₂.V.obj.obj T)
    (κ : z₀.fst ⟶ (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨v⟩⟩)
    (κ₁ : z₁.fst ⟶ (V₁.v.app ⟨T⟩).toFunctor.obj ⟨⟨u₁⟩⟩)
    (κ₂ : z.fst ⟶ (V₂.v.app ⟨T⟩).toFunctor.obj ⟨⟨w⟩⟩)
    (h₁ : ∃ δ : z₀ ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1} (cell g) e I ⟨T⟩ z₁,
      (⟨v, δ.inv.fst ≫ κ⟩ : Val(V, T, ((g.app ⟨T⟩).toFunctor.obj z₁.fst))) =
        ⟨s₁.1.hom.app T u₁, (g.app ⟨T⟩).toFunctor.map κ₁ ≫ ev(s₁.2.symm, T, u₁)⟩)
    (h₂ : ∃ δ : z₁ ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1} (cell h) f I ⟨T⟩ z,
      (⟨u₁, δ.inv.fst ≫ κ₁⟩ : Val(V₁, T, ((h.app ⟨T⟩).toFunctor.obj z.fst))) =
        ⟨s₂.1.hom.app T w, (h.app ⟨T⟩).toFunctor.map κ₂ ≫ ev(s₂.2.symm, T, w)⟩) :
    let pair := etaleCompositeSectionPair g h hX hY hZ V V₁ V₂ s₁ s₂
    ∃ δ : z₀ ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1} (cell (h ≫ g)) d I ⟨T⟩ z,
      (⟨v, δ.inv.fst ≫ κ⟩ : Val(V, T, (((h ≫ g).app ⟨T⟩).toFunctor.obj z.fst))) =
        ⟨pair.1.hom.app T w, ((h ≫ g).app ⟨T⟩).toFunctor.map κ₂ ≫ ev(pair.2.symm, T, w)⟩ := by
  intro pair
  obtain ⟨δ₂, e₂⟩ := h₂
  obtain ⟨δ₁, e₁⟩ := h₁
  obtain ⟨ε, hε⟩ := relativeCechAtlasPoint_paste_fst.{u + 1, u, u, u + 1} e f d s hs
    I ⟨T⟩ z z₁ δ₂
  refine ⟨δ₁ ≪≫ ε, ?_⟩
  let G := (g.app ⟨T⟩).toFunctor
  let H := (h.app ⟨T⟩).toFunctor
  have he : ε.inv.fst = G.map δ₂.inv.fst := eq_of_heq hε
  let mk := @Sigma.mk _ (fun v : V.V.obj.obj T =>
    G.obj (H.obj z.fst) ⟶ (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨v⟩⟩)
  have L := congrArg (fun a : Val(V, T, (G.obj z₁.fst)) =>
    mk a.1 (G.map δ₂.inv.fst ≫ a.2)) e₁
  have R := congrArg (fun a : Val(V₁, T, (H.obj z.fst)) =>
    mk (s₁.1.hom.app T a.1) (G.map a.2 ≫ ev(s₁.2.symm, T, a.1))) e₂
  have hh : ev(pair.2.symm, T, w) =
      G.map ev(s₂.2.symm, T, w) ≫ ev(s₁.2.symm, T, (s₂.1.hom.app T w)) :=
    flippedComposite hX g h hY hZ V V₁ V₂ s₁ s₂ ⟨T⟩ ⟨⟨w⟩⟩
  change mk v
      ((ε.inv.fst ≫ δ₁.inv.fst) ≫ κ) =
    mk (s₁.1.hom.app T (s₂.1.hom.app T w))
      (G.map (H.map κ₂) ≫ ev(pair.2.symm, T, w))
  rw [he, hh]
  simp only [Functor.map_comp, Category.assoc] at L R ⊢
  exact L.trans R

set_option backward.isDefEq.respectTransparency false in
private theorem factors_comp
    (s : SM (yoneda.map m) ≅ SM (yoneda.map l) ≫ SM (yoneda.map k))
    (hs : d = ((((whiskerRightIso s a.map ≪≫ (α_ _ _ _)) ≪≫
        whiskerLeftIso (SM (yoneda.map l)) e) ≪≫ (α_ _ _ _).symm) ≪≫
          whiskerRightIso f g) ≪≫ (α_ _ _ _))
    (U : SimplicialSpaceEtaleSite Diag(X, hX, a))
    (W₁ : AlgebraicSpaceEtaleObject (ofAlgSpace (Diag(Y, hY, b).obj U.obj.right)).toSchPseudofunctor)
    (W₂ : AlgebraicSpaceEtaleObject (ofAlgSpace (Diag(Z, hZ, c).obj U.obj.right)).toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (V₂ : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (K : Lift(X, hX, a) U V)
    (K₁ : Lift(Y, hY, b) deg(Y, hY, b, U, W₁) V₁)
    (K₂ : Lift(Z, hZ, c) deg(Z, hZ, c, U, W₂) V₂)
    (s₁ : ((sectionPairFunctor g hX hY).obj V).obj.obj (op V₁))
    (s₂ : ((sectionPairFunctor h hY hZ).obj V₁).obj.obj (op V₂))
    (π₁ : deg(Y, hY, b, U, W₁).obj.left ⟶ U.obj.left)
    (π₂ : deg(Z, hZ, c, U, W₂).obj.left ⟶ deg(Y, hY, b, U, W₁).obj.left)
    (he₁ : Factors(X, Y, hX, hY, a, b, g, e, U, W₁, V, K, K₁, s₁, π₁))
    (he₂ : Factors(Y, Z, hY, hZ, b, c, h, f, deg(Y, hY, b, U, W₁), W₂, V₁, K₁, K₂, s₂, π₂)) :
    let pair := etaleCompositeSectionPair g h hX hY hZ V V₁ V₂ s₁ s₂
    let π : deg(Z, hZ, c, U, W₂).obj.left ⟶ U.obj.left := π₂ ≫ π₁
    Factors(X, Z, hX, hZ, a, c, (h ≫ g), d, U, W₂, V, K, K₂, pair, π) := by
  intro pair π
  let B := deg(Y, hY, b, U, W₁)
  let C := deg(Z, hZ, c, U, W₂)
  intro T x
  let y := π₂.hom.app T x
  let n := U.obj.right
  let x₀ := π₁.hom.app T y
  exact pasteFactorAt hX hY hZ a b c g h e f d s hs V V₁ V₂ s₁ s₂ (Fin (n.unop.len + 1)) T
    At(X, hX, a, n, T, (U.obj.hom.hom.app T x₀))
    At(Y, hY, b, n, T, (B.obj.hom.hom.app T y))
    At(Z, hZ, c, n, T, (C.obj.hom.hom.app T x))
    (K.liftedMap.hom.app T x₀) (K₁.liftedMap.hom.app T y) (K₂.liftedMap.hom.app T x)
    ev(K.comparison, T, x₀) ev(K₁.comparison, T, y) ev(K₂.comparison, T, x)
    (he₁ T y) (he₂ T x)

set_option backward.isDefEq.respectTransparency false in
/-- Successive vertical factorizations of pulled-back lifts give the factorization
of the composite lift through the pasted section pair. -/
theorem relativeCechSquarePullbackLift_paste
    (s : SM (yoneda.map m) ≅ SM (yoneda.map l) ≫ SM (yoneda.map k))
    (hs : d = ((((whiskerRightIso s a.map ≪≫ (α_ _ _ _)) ≪≫
        whiskerLeftIso (SM (yoneda.map l)) e) ≪≫ (α_ _ _ _).symm) ≪≫
          whiskerRightIso f g) ≪≫ (α_ _ _ _))
    {q₁ : _} (v₁ : points(X, Y, hX, hY, a, b, g, k, e) q₁)
    {q₂ : _} (v₂ : points(Y, Z, hY, hZ, b, c, h, l, f) q₂)
    {q₃ : _} (v₃ : points(X, Z, hX, hZ, a, c, (h ≫ g), m, d) q₃)
    (U : SimplicialSpaceEtaleSite Diag(X, hX, a))
    (W₁ : AlgebraicSpaceEtaleObject (ofAlgSpace (Diag(Y, hY, b).obj U.obj.right)).toSchPseudofunctor)
    (W₂ : AlgebraicSpaceEtaleObject (ofAlgSpace (Diag(Z, hZ, c).obj U.obj.right)).toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (V₂ : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (r : deg(Y, hY, b, U, W₁) ⟶ pullbackObj Src(X, Y, hX, hY, a, b, g, k, e) U)
    (t : deg(Z, hZ, c, U, W₂) ⟶ pullbackObj Src(Y, Z, hY, hZ, b, c, h, l, f) deg(Y, hY, b, U, W₁))
    (j : deg(Z, hZ, c, U, W₂) ⟶ pullbackObj Src(X, Z, hX, hZ, a, c, (h ≫ g), m, d) U)
    (hj : j.hom.left ≫ Proj(Src(X, Z, hX, hZ, a, c, (h ≫ g), m, d), U) =
      (t.hom.left ≫ Proj(Src(Y, Z, hY, hZ, b, c, h, l, f), deg(Y, hY, b, U, W₁))) ≫
        r.hom.left ≫ Proj(Src(X, Y, hX, hY, a, b, g, k, e), U))
    (K : Lift(X, hX, a) U V)
    (K₁ : Lift(Y, hY, b) deg(Y, hY, b, U, W₁) V₁)
    (K₂ : Lift(Z, hZ, c) deg(Z, hZ, c, U, W₂) V₂)
    (s₁ : ((sectionPairFunctor g hX hY).obj V).obj.obj (op V₁))
    (s₂ : ((sectionPairFunctor h hY hZ).obj V₁).obj.obj (op V₂))
    (h₁ : pull(X, Y, hX, hY, a, b, g, k, e, v₁, U, V, K, r) =
      compLift(X, Y, hX, hY, b, g, deg(Y, hY, b, U, W₁), V, V₁, K₁, s₁))
    (h₂ : pull(Y, Z, hY, hZ, b, c, h, l, f, v₂, deg(Y, hY, b, U, W₁), V₁, K₁, t) =
      compLift(Y, Z, hY, hZ, c, h, deg(Z, hZ, c, deg(Y, hY, b, U, W₁), W₂), V₁, V₂, K₂, s₂)) :
    let pair := etaleCompositeSectionPair g h hX hY hZ V V₁ V₂ s₁ s₂
    pull(X, Z, hX, hZ, a, c, (h ≫ g), m, d, v₃, U, V, K, j) =
      compLift(X, Z, hX, hZ, c, (h ≫ g), deg(Z, hZ, c, U, W₂), V, V₂, K₂, pair) := by
  intro pair
  let p := Src(X, Y, hX, hY, a, b, g, k, e)
  let q := Src(Y, Z, hY, hZ, b, c, h, l, f)
  let B := deg(Y, hY, b, U, W₁)
  let C := deg(Z, hZ, c, U, W₂)
  let π₁ : B.obj.left ⟶ U.obj.left := r.hom.left ≫ Proj(p, U)
  let π₂ : C.obj.left ⟶ B.obj.left := t.hom.left ≫ Proj(q, B)
  have he₁ := (factorAt_iff hX hY a b g e v₁ U W₁ r V V₁ K K₁ s₁ π₁ rfl).mp h₁
  have he₂ := (factorAt_iff hY hZ b c h f v₂ B W₂ t V₁ V₂ K₁ K₂ s₂ π₂ rfl).mp h₂
  exact (factorAt_iff hX hZ a c (h ≫ g) d v₃ U W₂ j V V₂ K K₂ pair (π₂ ≫ π₁) hj).mpr
      (factors_comp hX hY hZ a b c g h e f d s hs U W₁ W₂ V V₁ V₂ K K₁ K₂ s₁ s₂ π₁ π₂ he₁ he₂)

end HodgeAtoms.Stack
