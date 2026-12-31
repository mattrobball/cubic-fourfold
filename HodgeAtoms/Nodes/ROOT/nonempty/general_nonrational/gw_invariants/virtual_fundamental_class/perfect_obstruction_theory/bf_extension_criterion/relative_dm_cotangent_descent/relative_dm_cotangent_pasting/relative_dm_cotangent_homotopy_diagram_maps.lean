module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_models.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relative_cech_atlas_point_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v

namespace RelativeDmCotangentPresentationMap

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SelfCech" t:max =>
  relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 _) t

set_option hygiene false in
set_option quotPrecheck false in
local notation "DoubleCover" a:max =>
  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a ≫ a)

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModelsFor" t:max M:max =>
  (∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
    ((SelfCech t).obj ⟨n⟩)
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (Spaces.AlgSpace.toPresheaf.obj (M n))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "IdSquare" k:max =>
  ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) k).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) k).symm)

local notation "ChosenModels" hZ:max Z:max a:max n:max =>
  (relativeCechAlgebraicSpaceModels hZ (𝟙 (StackInGroupoids.toSchPseudofunctor Z))
    (stackIdentity_isRepresentable Z) a n)

set_option quotPrecheck false in
local notation "ChosenDiagram" hZ:max Z:max a:max =>
  strictifyRepresentedDiagram (SelfCech (a).map)
    (fun n => (ChosenModels hZ Z a n).1.1)
    (fun n => (ChosenModels hZ Z a n).1.2)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SquarePoints" k:max c:max E:max E':max p:max =>
  (∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
    relativeCechSquareSourceHasPointsAt E E' p
      (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare k) c (Fin (j.unop.len + 1)) ⟨V⟩ x)
      n W)

set_option hygiene false in
set_option quotPrecheck false in
local notation "FirstOver" a:max =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (DoubleCover a)).symm

set_option hygiene false in
set_option quotPrecheck false in
local notation "SecondOver" a:max =>
  ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a a).symm.trans (FirstOver a))

set_option hygiene false in
set_option quotPrecheck false in
local notation "LiftOver" l:max a:max hb:max cb:max =>
  ((Bicategory.associator l (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a) a).symm.trans
    ((eqToIso (congrArg (· ≫ a) hb)).trans cb))

set_option hygiene false in
set_option quotPrecheck false in
local notation "pn1" =>
  relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
    A.source B.source R1.sourceMap R1.sourceComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "pn2" =>
  relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
    A.source B.source R2.sourceMap R2.sourceComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "qn1" =>
  relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h h
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm)
    A.base B.base R1.baseMap R1.baseComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "qn2" =>
  relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h h
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm)
    A.base B.base R2.baseMap R2.baseComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "dn" =>
  relativeCechSquareSourceMap hS hX.isAlgebraicStack (𝟙 S.toSchPseudofunctor)
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
    (stackIdentity_isRepresentable X) f f
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
    A.base A.source A.chartMap A.chartComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "dn'" =>
  relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor)
    (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S')
    (stackIdentity_isRepresentable X') f' f'
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
    B.base B.source B.chartMap B.chartComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "jSrc" =>
  relativeCechPairDoubleMap A.source.map eAm
    (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2)

set_option hygiene false in
set_option quotPrecheck false in
local notation "jBase" =>
  relativeCechPairDoubleMap A.base.map eSm (fun n => (ChosenModels hS S A.base n).1.2)

/-- Abstract categorical rearrangement used to transfer a first-projection
pasting identity to the second projection along an augmentation relation. -/
private theorem iso_pasting_second
    {C : Type u} [Category.{v} C]
    {A A₁ B B₁ P Q E Z : C}
    (a : A ≅ A₁) (w : A₁ ≅ B₁) (b : B ≅ B₁)
    (e₁ : A ≅ P) (r₁ : P ≅ Q) (r₂ : E ≅ Q) (e₂ : B ≅ E)
    (u : Q ⟶ Z) (t : A₁ ⟶ Z)
    (hAug : a.hom ≫ w.hom ≫ b.inv =
      e₁.hom ≫ r₁.hom ≫ r₂.inv ≫ e₂.inv)
    (hFirst : r₁.hom ≫ u = e₁.inv ≫ a.hom ≫ t) :
    r₂.hom ≫ u = e₂.inv ≫ b.hom ≫ w.inv ≫ t := by
  have hAugIso : a ≪≫ w ≪≫ b.symm = e₁ ≪≫ r₁ ≪≫ r₂.symm ≪≫ e₂.symm := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using hAug
  have hInv : b.hom ≫ w.inv ≫ a.inv =
      e₂.hom ≫ r₂.hom ≫ r₁.inv ≫ e₁.inv := by
    simpa only [Iso.trans_inv, Iso.symm_inv, Category.assoc] using
      congrArg Iso.inv hAugIso
  have hPrefix : e₂.inv ≫ b.hom ≫ w.inv ≫ a.inv ≫ e₁.hom =
      r₂.hom ≫ r₁.inv := by
    calc
      e₂.inv ≫ b.hom ≫ w.inv ≫ a.inv ≫ e₁.hom =
          e₂.inv ≫ (b.hom ≫ w.inv ≫ a.inv) ≫ e₁.hom := by
            simp only [Category.assoc]
      _ = e₂.inv ≫ (e₂.hom ≫ r₂.hom ≫ r₁.inv ≫ e₁.inv) ≫ e₁.hom := by
            rw [hInv]
      _ = r₂.hom ≫ r₁.inv := by
            simp [Category.assoc]
  calc
    r₂.hom ≫ u = (r₂.hom ≫ r₁.inv) ≫ (r₁.hom ≫ u) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (e₂.inv ≫ b.hom ≫ w.inv ≫ a.inv ≫ e₁.hom) ≫ (r₁.hom ≫ u) := by
      rw [← hPrefix]
    _ = e₂.inv ≫ b.hom ≫ w.inv ≫ t := by
      rw [hFirst]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Second-projection pasting identity derived from the first-projection
pasting identity and the double-cover augmentation compatibility. -/
theorem pasting_aux_second
    {Z Z' : StackInGroupoids.{u}}
    (a : SmoothAtlas Z.toSchPseudofunctor) (a' : SmoothAtlas Z'.toSchPseudofunctor)
    (g : Z'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (ℓ : (schemeStack a'.U).toSchPseudofunctor ⟶
      (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (b₁ b₂ : (schemeStack a'.U).toSchPseudofunctor ⟶ (schemeStack a.U).toSchPseudofunctor)
    (hb₁ : ℓ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map = b₁)
    (hb₂ : ℓ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map = b₂)
    (cb₁ : b₁ ≫ a.map ≅ a'.map ≫ g)
    (cb₂ : b₂ ≫ a.map ≅ a'.map ≫ g)
    (hAug :
      (Bicategory.associator ℓ
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map) a.map).hom ≫
        (Bicategory.whiskerLeftIso ℓ
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a.map a.map)).hom ≫
          (Bicategory.associator ℓ
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map) a.map).inv =
        (eqToIso (congrArg (· ≫ a.map) hb₁)).hom ≫ cb₁.hom ≫
          cb₂.inv ≫ (eqToIso (congrArg (· ≫ a.map) hb₂)).inv) :
    cb₂ ≪≫ Bicategory.whiskerLeftIso a'.map (Bicategory.rightUnitor g).symm =
      ((((Bicategory.whiskerRightIso (eqToIso hb₂.symm) a.map ≪≫
        Bicategory.associator ℓ
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map) a.map) ≪≫
        Bicategory.whiskerLeftIso ℓ (SecondOver a.map)) ≪≫
        (Bicategory.associator ℓ (DoubleCover a.map)
          (𝟙 Z.toSchPseudofunctor)).symm) ≪≫
        Bicategory.whiskerRightIso (LiftOver ℓ a.map hb₁ cb₁)
          (𝟙 Z.toSchPseudofunctor)) ≪≫
        Bicategory.associator a'.map g (𝟙 Z.toSchPseudofunctor) := by
  obtain ⟨hra₁, _, _⟩ := HodgeAtoms.Stack.pasting_aux_first a a' g ℓ b₁ hb₁ cb₁
  let α₁ := Bicategory.associator ℓ
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map) a.map
  let α₂ := Bicategory.associator ℓ
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map) a.map
  let w := Bicategory.whiskerLeftIso ℓ
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a.map a.map)
  let e₁ := eqToIso (congrArg (· ≫ a.map) hb₁)
  let e₂ := eqToIso (congrArg (· ≫ a.map) hb₂)
  have he₁sym : Bicategory.whiskerRightIso (eqToIso hb₁.symm) a.map = e₁.symm := by
    apply Iso.ext
    simp only [e₁, Bicategory.whiskerRightIso_hom, CategoryTheory.eqToIso.hom,
      Iso.symm_hom, CategoryTheory.eqToIso.inv, Bicategory.eqToHom_whiskerRight]
  have he₂ : Bicategory.whiskerRightIso (eqToIso hb₂.symm) a.map = e₂.symm := by
    apply Iso.ext
    simp only [e₂, Bicategory.whiskerRightIso_hom, CategoryTheory.eqToIso.hom,
      Iso.symm_hom, CategoryTheory.eqToIso.inv, Bicategory.eqToHom_whiskerRight]
  let u := (Bicategory.whiskerLeftIso a'.map (Bicategory.rightUnitor g).symm).hom
  let t :=
    (((Bicategory.whiskerLeftIso ℓ (FirstOver a.map) ≪≫
      (Bicategory.associator ℓ (DoubleCover a.map)
        (𝟙 Z.toSchPseudofunctor)).symm) ≪≫
      Bicategory.whiskerRightIso (LiftOver ℓ a.map hb₁ cb₁)
        (𝟙 Z.toSchPseudofunctor)) ≪≫
      Bicategory.associator a'.map g (𝟙 Z.toSchPseudofunctor)).hom
  have hFirst : cb₁.hom ≫ u = e₁.inv ≫ α₁.hom ≫ t := by
    simpa only [u, t, α₁, he₁sym, Iso.trans_hom, Iso.symm_hom, Category.assoc] using
      congrArg Iso.hom hra₁
  have hSecond := iso_pasting_second α₁ w α₂ e₁ cb₁ cb₂ e₂ u t hAug hFirst
  apply Iso.ext
  simpa only [u, t, α₂, w, he₂, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using hSecond

set_option backward.isDefEq.respectTransparency false in
/-- The canonical relative Čech square source map satisfies the square-points
property at every degree and test scheme. -/
private theorem sourceMap_squarePoints
    {Z Z' : StackInGroupoids.{u}}
    (hZ : IsAlgebraicStack Z) (hZ' : IsAlgebraicStack Z')
    (a : SmoothAtlas Z.toSchPseudofunctor) (a' : SmoothAtlas Z'.toSchPseudofunctor)
    (g : Z'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (b : a'.U ⟶ a.U) (cb : SchemeMap b ≫ a.map ≅ a'.map ≫ g) :
    SquarePoints g cb
      (fun n => (ChosenModels hZ Z a n).1.2)
      (fun n => (ChosenModels hZ' Z' a' n).1.2)
      (relativeCechSquareSourceMap hZ hZ'
        (𝟙 Z.toSchPseudofunctor) (𝟙 Z'.toSchPseudofunctor)
        (stackIdentity_isRepresentable Z) (stackIdentity_isRepresentable Z') g g
        (IdSquare g) a a' b cb) := by
  obtain ⟨_, hq⟩ := relativeCechSquareSourceMap_hasPoints hZ hZ'
    (𝟙 Z.toSchPseudofunctor) (𝟙 Z'.toSchPseudofunctor)
    (stackIdentity_isRepresentable Z) (stackIdentity_isRepresentable Z') g g
    (IdSquare g) a a' b cb
  intro n W
  exact (relativeCechSquareHasPoints_iff.mp hq n W).1

set_option backward.isDefEq.respectTransparency false in
/-- General factorization of a relative Čech diagram map with prescribed square
points through an intermediate model via a lift and projection. -/
private theorem proj_factorization
    {X X' U U' M : SchPseudofunctor.{u}}
    {a : U ⟶ X} {a' : U' ⟶ X'} {tM : M ⟶ X}
    {g : X' ⟶ X} {ℓ : U' ⟶ M} {k : M ⟶ U} {b : U' ⟶ U}
    (cb : b ≫ a ≅ a' ≫ g)
    (eAtlas : k ≫ a ≅ tM ≫ 𝟙 X)
    (fLift : ℓ ≫ tM ≅ a' ≫ g)
    (hcomm : Bicategory.whiskerRightIso (Bicategory.rightUnitor g) (𝟙 X) ≪≫ IdSquare g =
      IdSquare (g ≫ 𝟙 X) ≪≫ Bicategory.whiskerLeftIso (𝟙 X') (Bicategory.rightUnitor g))
    (hpaste : ∀ (I : Type) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 X') a').obj W)
      (y : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 X) tM).obj W),
      Nonempty (y ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare g) fLift I W x) →
      Nonempty (relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare (𝟙 X)) eAtlas I W y ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare (g ≫ 𝟙 X))
          (cb ≪≫ Bicategory.whiskerLeftIso a' (Bicategory.rightUnitor g).symm) I W x))
    {A A' Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eA : ModelsFor a A} {eA' : ModelsFor a' A'} {eAm : ModelsFor tM Am}
    {π : strictifyRepresentedDiagram (SelfCech tM) Am eAm ⟶
      strictifyRepresentedDiagram (SelfCech a) A eA}
    {p : strictifyRepresentedDiagram (SelfCech a') A' eA' ⟶
      strictifyRepresentedDiagram (SelfCech tM) Am eAm}
    {m : strictifyRepresentedDiagram (SelfCech a') A' eA' ⟶
      strictifyRepresentedDiagram (SelfCech a) A eA}
    (hm : SquarePoints g cb eA eA' m)
    (hπ : SquarePoints (𝟙 X) eAtlas eA eAm π)
    (hp : SquarePoints g fLift eAm eA' p) :
    m = p ≫ π := by
  let z := Bicategory.whiskerLeftIso a' (Bicategory.rightUnitor g)
  let r : b ≫ a ≅ a' ≫ (g ≫ 𝟙 X) := cb ≪≫ z.symm
  have hzsymm : z.symm = Bicategory.whiskerLeftIso a' (Bicategory.rightUnitor g).symm :=
    Iso.ext rfl
  have hcancel : r ≪≫ z = cb := by
    apply Iso.ext
    simp only [r, Iso.trans_hom, Iso.symm_hom, Category.assoc, z.inv_hom_id, Category.comp_id]
  refine HodgeAtoms.Stack.eq_of_sourceHasPointsAt
    (point := fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare g)
      cb (Fin (j.unop.len + 1)) ⟨V⟩ x) hm ?_
  intro n W x
  let I := Fin (n.unop.len + 1)
  let x₀ : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 X') a').obj ⟨W⟩ :=
    ((eA' n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  let y₀ : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 X) tM).obj ⟨W⟩ :=
    ((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨(p.app n).hom.app W x⟩⟩
  obtain ⟨δπ⟩ := hπ n W ((p.app n).hom.app W x)
  have hpaste' := hpaste I ⟨W⟩ x₀ y₀ (hp n W x)
  rw [← hzsymm] at hpaste'
  obtain ⟨δa⟩ := hpaste'
  obtain ⟨δw⟩ := relativeCechSquarePoint_whiskerLeft.{u + 1, u, u, u + 1}
    (F := X) (G := X) (F' := X') (G' := X') (H := U) (H' := U')
    (f := 𝟙 X) (f' := 𝟙 X') (h := g ≫ 𝟙 X) (h' := g ≫ 𝟙 X)
    (h₂ := g) (h₂' := g) (t := a) (t' := a') (b := b)
    (IdSquare (g ≫ 𝟙 X)) (IdSquare g) r
    (Bicategory.rightUnitor g) (Bicategory.rightUnitor g) hcomm I ⟨W⟩ x₀
  rw [hcancel] at δw
  exact ⟨δπ ≪≫ δa ≪≫ δw⟩

set_option backward.isDefEq.respectTransparency false in
/-- First-projection factorization for a Čech diagram map (source or base). -/
private theorem homotopy_first_proj
    {Z Z' : StackInGroupoids.{u}}
    (hZ : IsAlgebraicStack Z) (hZ' : IsAlgebraicStack Z')
    (a : SmoothAtlas Z.toSchPseudofunctor) (a' : SmoothAtlas Z'.toSchPseudofunctor)
    (g : Z'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (ℓ : (schemeStack a'.U).toSchPseudofunctor ⟶
      (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (b₁ : (schemeStack a'.U).toSchPseudofunctor ⟶ (schemeStack a.U).toSchPseudofunctor)
    (hb₁ : ℓ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map = b₁)
    (cb₁ : b₁ ≫ a.map ≅ a'.map ≫ g)
    {Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eAm : ModelsFor (DoubleCover a.map) Am}
    {π₁ : strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm ⟶
      ChosenDiagram hZ Z a}
    {p : ChosenDiagram hZ' Z' a' ⟶
      strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm}
    {m : ChosenDiagram hZ' Z' a' ⟶ ChosenDiagram hZ Z a}
    (hm : SquarePoints g cb₁
      (fun n => (ChosenModels hZ Z a n).1.2)
      (fun n => (ChosenModels hZ' Z' a' n).1.2) m)
    (hπ₁ : SquarePoints (𝟙 Z.toSchPseudofunctor) (FirstOver a.map)
      (fun n => (ChosenModels hZ Z a n).1.2) eAm π₁)
    (hp : SquarePoints g (LiftOver ℓ a.map hb₁ cb₁) eAm
      (fun n => (ChosenModels hZ' Z' a' n).1.2) p) :
    m = p ≫ π₁ := by
  obtain ⟨hra₁, hcomm, _⟩ := HodgeAtoms.Stack.pasting_aux_first a a' g ℓ b₁ hb₁ cb₁
  have hpaste := relativeCechAtlasPoint_paste.{u + 1, u, u, u + 1}
    (C := Scheme.{u}) (X := Z.toSchPseudofunctor) (Y := Z.toSchPseudofunctor)
    (Z := Z'.toSchPseudofunctor) (A := (schemeStack a.U).toSchPseudofunctor)
    (B := (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (D := (schemeStack a'.U).toSchPseudofunctor)
    (a := a.map) (b := DoubleCover a.map) (d := a'.map)
    (g := 𝟙 Z.toSchPseudofunctor) (h := g)
    (k := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map)
    (l := ℓ) (m := b₁) (FirstOver a.map) (LiftOver ℓ a.map hb₁ cb₁)
    (cb₁ ≪≫ Bicategory.whiskerLeftIso a'.map (Bicategory.rightUnitor g).symm)
    (eqToIso hb₁.symm) hra₁
  exact proj_factorization
    (X := Z.toSchPseudofunctor) (X' := Z'.toSchPseudofunctor)
    (U := (schemeStack a.U).toSchPseudofunctor)
    (U' := (schemeStack a'.U).toSchPseudofunctor)
    (M := (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (a := a.map) (a' := a'.map) (tM := DoubleCover a.map) (g := g)
    (ℓ := ℓ) (k := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map)
    (b := b₁) cb₁ (FirstOver a.map) (LiftOver ℓ a.map hb₁ cb₁)
    hcomm hpaste hm hπ₁ hp

set_option backward.isDefEq.respectTransparency false in
/-- Second-projection factorization for a Čech diagram map (source or base). -/
private theorem homotopy_second_proj
    {Z Z' : StackInGroupoids.{u}}
    (hZ : IsAlgebraicStack Z) (hZ' : IsAlgebraicStack Z')
    (a : SmoothAtlas Z.toSchPseudofunctor) (a' : SmoothAtlas Z'.toSchPseudofunctor)
    (g : Z'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (ℓ : (schemeStack a'.U).toSchPseudofunctor ⟶
      (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (b₁ b₂ : (schemeStack a'.U).toSchPseudofunctor ⟶ (schemeStack a.U).toSchPseudofunctor)
    (hb₁ : ℓ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map = b₁)
    (hb₂ : ℓ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map = b₂)
    (cb₁ : b₁ ≫ a.map ≅ a'.map ≫ g)
    (cb₂ : b₂ ≫ a.map ≅ a'.map ≫ g)
    (hAug :
      (Bicategory.associator ℓ
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map) a.map).hom ≫
        (Bicategory.whiskerLeftIso ℓ
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a.map a.map)).hom ≫
          (Bicategory.associator ℓ
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map) a.map).inv =
        (eqToIso (congrArg (· ≫ a.map) hb₁)).hom ≫ cb₁.hom ≫
          cb₂.inv ≫ (eqToIso (congrArg (· ≫ a.map) hb₂)).inv)
    {Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eAm : ModelsFor (DoubleCover a.map) Am}
    {π₂ : strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm ⟶
      ChosenDiagram hZ Z a}
    {p : ChosenDiagram hZ' Z' a' ⟶
      strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm}
    {m : ChosenDiagram hZ' Z' a' ⟶ ChosenDiagram hZ Z a}
    (hm : SquarePoints g cb₂
      (fun n => (ChosenModels hZ Z a n).1.2)
      (fun n => (ChosenModels hZ' Z' a' n).1.2) m)
    (hπ₂ : SquarePoints (𝟙 Z.toSchPseudofunctor) (SecondOver a.map)
      (fun n => (ChosenModels hZ Z a n).1.2) eAm π₂)
    (hp : SquarePoints g (LiftOver ℓ a.map hb₁ cb₁) eAm
      (fun n => (ChosenModels hZ' Z' a' n).1.2) p) :
    m = p ≫ π₂ := by
  obtain ⟨_, hcomm, _⟩ := HodgeAtoms.Stack.pasting_aux_first a a' g ℓ b₁ hb₁ cb₁
  have hra₂ := pasting_aux_second a a' g ℓ b₁ b₂ hb₁ hb₂ cb₁ cb₂ hAug
  have hpaste := relativeCechAtlasPoint_paste.{u + 1, u, u, u + 1}
    (C := Scheme.{u}) (X := Z.toSchPseudofunctor) (Y := Z.toSchPseudofunctor)
    (Z := Z'.toSchPseudofunctor) (A := (schemeStack a.U).toSchPseudofunctor)
    (B := (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (D := (schemeStack a'.U).toSchPseudofunctor)
    (a := a.map) (b := DoubleCover a.map) (d := a'.map)
    (g := 𝟙 Z.toSchPseudofunctor) (h := g)
    (k := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map)
    (l := ℓ) (m := b₂) (SecondOver a.map) (LiftOver ℓ a.map hb₁ cb₁)
    (cb₂ ≪≫ Bicategory.whiskerLeftIso a'.map (Bicategory.rightUnitor g).symm)
    (eqToIso hb₂.symm) hra₂
  exact proj_factorization
    (X := Z.toSchPseudofunctor) (X' := Z'.toSchPseudofunctor)
    (U := (schemeStack a.U).toSchPseudofunctor)
    (U' := (schemeStack a'.U).toSchPseudofunctor)
    (M := (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (a := a.map) (a' := a'.map) (tM := DoubleCover a.map) (g := g)
    (ℓ := ℓ) (k := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map)
    (b := b₂) cb₂ (SecondOver a.map) (LiftOver ℓ a.map hb₁ cb₁)
    hcomm hpaste hm hπ₂ hp

set_option backward.isDefEq.respectTransparency false in
/-- Unitor coherence transporting `IdSquare (𝟙 X ≫ f)` to `IdSquare f` along `λ_ f`. -/
private theorem idSquare_whisker_leftUnitor
    {X S : StackInGroupoids.{u}} (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    Bicategory.whiskerRightIso (Bicategory.leftUnitor f) (𝟙 S.toSchPseudofunctor) ≪≫
      IdSquare f =
    IdSquare (𝟙 X.toSchPseudofunctor ≫ f) ≪≫
      Bicategory.whiskerLeftIso (𝟙 X.toSchPseudofunctor) (Bicategory.leftUnitor f) := by
  apply Iso.ext
  ext W x₀
  change (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _)) = ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _)
  simp only [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Unitor coherence transporting `IdSquare (f ≫ 𝟙 S)` to `IdSquare f` along `ρ_ f`. -/
private theorem idSquare_whisker_rightUnitor
    {X S : StackInGroupoids.{u}} (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    Bicategory.whiskerRightIso (Bicategory.rightUnitor f) (𝟙 S.toSchPseudofunctor) ≪≫
      IdSquare f =
    IdSquare (f ≫ 𝟙 S.toSchPseudofunctor) ≪≫
      Bicategory.whiskerLeftIso (𝟙 X.toSchPseudofunctor) (Bicategory.rightUnitor f) := by
  apply Iso.ext
  ext W x₀
  change (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _)) = ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _)
  simp only [Category.id_comp]

/-- The 2-cell comparing `cA` followed by the base double cover with the source
double cover followed by `f`, built from `hcA1` and `A.chartComm`. -/
private def chartDoubleCoverIso
    {X S : StackInGroupoids.{u}} {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) :
    cA ≫ DoubleCover A.base.map ≅ DoubleCover A.source.map ≫ f :=
  (Bicategory.associator cA
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
    A.base.map).symm ≪≫
  Bicategory.whiskerRightIso hcA1 A.base.map ≪≫
  Bicategory.associator
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
    (SchemeMap A.chartMap) A.base.map ≪≫
  Bicategory.whiskerLeftIso
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
    A.chartComm ≪≫
  (Bicategory.associator
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
    A.source.map f).symm

set_option backward.isDefEq.respectTransparency false in
/-- Chart square commutativity `π ≫ dn = d ≫ κ` from a matching pair of pasted
atlas 2-cells over `m = cA ≫ projS`. -/
private theorem chart_square_factorization
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (projX : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (schemeStack A.source.U).toSchPseudofunctor)
    (projS : (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor ⟶
      (schemeStack A.base.U).toSchPseudofunctor)
    (hcA : cA ≫ projS ≅ projX ≫ SchemeMap A.chartMap)
    (overX : projX ≫ A.source.map ≅ DoubleCover A.source.map ≫ 𝟙 X.toSchPseudofunctor)
    (overS : projS ≫ A.base.map ≅ DoubleCover A.base.map ≫ 𝟙 S.toSchPseudofunctor)
    (e_d : cA ≫ DoubleCover A.base.map ≅ DoubleCover A.source.map ≫ f)
    (hcell :
      (((((Bicategory.whiskerRightIso hcA A.base.map ≪≫
          Bicategory.associator projX (SchemeMap A.chartMap) A.base.map) ≪≫
          Bicategory.whiskerLeftIso projX A.chartComm) ≪≫
          (Bicategory.associator projX A.source.map f).symm) ≪≫
          Bicategory.whiskerRightIso overX f) ≪≫
          Bicategory.associator (DoubleCover A.source.map) (𝟙 X.toSchPseudofunctor) f) ≪≫
        Bicategory.whiskerLeftIso (DoubleCover A.source.map) (Bicategory.leftUnitor f) =
      (((((Bicategory.whiskerRightIso (Iso.refl (cA ≫ projS)) A.base.map ≪≫
          Bicategory.associator cA projS A.base.map) ≪≫
          Bicategory.whiskerLeftIso cA overS) ≪≫
          (Bicategory.associator cA (DoubleCover A.base.map) (𝟙 S.toSchPseudofunctor)).symm) ≪≫
          Bicategory.whiskerRightIso e_d (𝟙 S.toSchPseudofunctor)) ≪≫
          Bicategory.associator (DoubleCover A.source.map) f (𝟙 S.toSchPseudofunctor)) ≪≫
        Bicategory.whiskerLeftIso (DoubleCover A.source.map) (Bicategory.rightUnitor f))
    {Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eAm : ModelsFor (DoubleCover A.source.map) Am}
    {Sm : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eSm : ModelsFor (DoubleCover A.base.map) Sm}
    {π : strictifyRepresentedDiagram (SelfCech (DoubleCover A.source.map)) Am eAm ⟶
      ChosenDiagram hX.isAlgebraicStack X A.source}
    {κ : strictifyRepresentedDiagram (SelfCech (DoubleCover A.base.map)) Sm eSm ⟶
      ChosenDiagram hS S A.base}
    {d : strictifyRepresentedDiagram (SelfCech (DoubleCover A.source.map)) Am eAm ⟶
      strictifyRepresentedDiagram (SelfCech (DoubleCover A.base.map)) Sm eSm}
    (hπ : SquarePoints (𝟙 X.toSchPseudofunctor) overX
      (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2) eAm π)
    (hκ : SquarePoints (𝟙 S.toSchPseudofunctor) overS
      (fun n => (ChosenModels hS S A.base n).1.2) eSm κ)
    (hd : SquarePoints f e_d eSm eAm d) :
    π ≫ dn = d ≫ κ := by
  obtain ⟨_, hqdn⟩ := relativeCechSquareSourceMap_hasPoints hS hX.isAlgebraicStack
    (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f (IdSquare f)
    A.base A.source A.chartMap A.chartComm
  let m := cA ≫ projS
  let rL : m ≫ A.base.map ≅ DoubleCover A.source.map ≫ (𝟙 X.toSchPseudofunctor ≫ f) :=
    ((((Bicategory.whiskerRightIso hcA A.base.map ≪≫
      Bicategory.associator projX (SchemeMap A.chartMap) A.base.map) ≪≫
      Bicategory.whiskerLeftIso projX A.chartComm) ≪≫
      (Bicategory.associator projX A.source.map f).symm) ≪≫
      Bicategory.whiskerRightIso overX f) ≪≫
      Bicategory.associator (DoubleCover A.source.map) (𝟙 X.toSchPseudofunctor) f
  let rR : m ≫ A.base.map ≅ DoubleCover A.source.map ≫ (f ≫ 𝟙 S.toSchPseudofunctor) :=
    ((((Bicategory.whiskerRightIso (Iso.refl m) A.base.map ≪≫
      Bicategory.associator cA projS A.base.map) ≪≫
      Bicategory.whiskerLeftIso cA overS) ≪≫
      (Bicategory.associator cA (DoubleCover A.base.map) (𝟙 S.toSchPseudofunctor)).symm) ≪≫
      Bicategory.whiskerRightIso e_d (𝟙 S.toSchPseudofunctor)) ≪≫
      Bicategory.associator (DoubleCover A.source.map) f (𝟙 S.toSchPseudofunctor)
  let rTarget : m ≫ A.base.map ≅ DoubleCover A.source.map ≫ f :=
    rL ≪≫ Bicategory.whiskerLeftIso (DoubleCover A.source.map) (Bicategory.leftUnitor f)
  refine HodgeAtoms.Stack.eq_of_sourceHasPointsAt
    (point := fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare f)
      rTarget (Fin (j.unop.len + 1)) ⟨V⟩ x) ?_ ?_
  · intro n W x
    let I := Fin (n.unop.len + 1)
    let x₀ : (relativeCechLevel.{u + 1, u, u, u + 1} I
        (𝟙 X.toSchPseudofunctor) (DoubleCover A.source.map)).obj ⟨W⟩ :=
      ((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
    let y₀ : (relativeCechLevel.{u + 1, u, u, u + 1} I
        (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨W⟩ :=
      (((ChosenModels hX.isAlgebraicStack X A.source n).1.2).inv.app ⟨W⟩).toFunctor.obj
        ⟨⟨(π.app n).hom.app W x⟩⟩
    obtain ⟨δdn⟩ := (relativeCechSquareHasPoints_iff.mp hqdn n W).1 ((π.app n).hom.app W x)
    obtain ⟨δa⟩ := relativeCechAtlasPoint_paste.{u + 1, u, u, u + 1}
      (C := Scheme.{u}) (X := S.toSchPseudofunctor) (Y := X.toSchPseudofunctor)
      (Z := X.toSchPseudofunctor) (A := (schemeStack A.base.U).toSchPseudofunctor)
      (B := (schemeStack A.source.U).toSchPseudofunctor)
      (D := (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
      (a := A.base.map) (b := A.source.map) (d := DoubleCover A.source.map)
      (g := f) (h := 𝟙 X.toSchPseudofunctor)
      (k := SchemeMap A.chartMap) (l := projX) (m := m)
      A.chartComm overX rL hcA rfl I ⟨W⟩ x₀ y₀ (hπ n W x)
    obtain ⟨δw⟩ := relativeCechSquarePoint_whiskerLeft.{u + 1, u, u, u + 1}
      (F := S.toSchPseudofunctor) (G := S.toSchPseudofunctor)
      (F' := X.toSchPseudofunctor) (G' := X.toSchPseudofunctor)
      (H := (schemeStack A.base.U).toSchPseudofunctor)
      (H' := (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
      (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 X.toSchPseudofunctor)
      (h := 𝟙 X.toSchPseudofunctor ≫ f) (h' := 𝟙 X.toSchPseudofunctor ≫ f)
      (h₂ := f) (h₂' := f) (t := A.base.map) (t' := DoubleCover A.source.map) (b := m)
      (IdSquare (𝟙 X.toSchPseudofunctor ≫ f)) (IdSquare f) rL
      (Bicategory.leftUnitor f) (Bicategory.leftUnitor f)
      (idSquare_whisker_leftUnitor f) I ⟨W⟩ x₀
    exact ⟨δdn ≪≫ δa ≪≫ δw⟩
  · intro n W x
    let I := Fin (n.unop.len + 1)
    let x₀ : (relativeCechLevel.{u + 1, u, u, u + 1} I
        (𝟙 X.toSchPseudofunctor) (DoubleCover A.source.map)).obj ⟨W⟩ :=
      ((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
    let y₀ : (relativeCechLevel.{u + 1, u, u, u + 1} I
        (𝟙 S.toSchPseudofunctor) (DoubleCover A.base.map)).obj ⟨W⟩ :=
      ((eSm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨(d.app n).hom.app W x⟩⟩
    obtain ⟨δκ⟩ := hκ n W ((d.app n).hom.app W x)
    obtain ⟨δa⟩ := relativeCechAtlasPoint_paste.{u + 1, u, u, u + 1}
      (C := Scheme.{u}) (X := S.toSchPseudofunctor) (Y := S.toSchPseudofunctor)
      (Z := X.toSchPseudofunctor) (A := (schemeStack A.base.U).toSchPseudofunctor)
      (B := (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
      (D := (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
      (a := A.base.map) (b := DoubleCover A.base.map) (d := DoubleCover A.source.map)
      (g := 𝟙 S.toSchPseudofunctor) (h := f)
      (k := projS) (l := cA) (m := m)
      overS e_d rR (Iso.refl m) rfl I ⟨W⟩ x₀ y₀ (hd n W x)
    obtain ⟨δw⟩ := relativeCechSquarePoint_whiskerLeft.{u + 1, u, u, u + 1}
      (F := S.toSchPseudofunctor) (G := S.toSchPseudofunctor)
      (F' := X.toSchPseudofunctor) (G' := X.toSchPseudofunctor)
      (H := (schemeStack A.base.U).toSchPseudofunctor)
      (H' := (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
      (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 X.toSchPseudofunctor)
      (h := f ≫ 𝟙 S.toSchPseudofunctor) (h' := f ≫ 𝟙 S.toSchPseudofunctor)
      (h₂ := f) (h₂' := f) (t := A.base.map) (t' := DoubleCover A.source.map) (b := m)
      (IdSquare (f ≫ 𝟙 S.toSchPseudofunctor)) (IdSquare f) rR
      (Bicategory.rightUnitor f) (Bicategory.rightUnitor f)
      (idSquare_whisker_rightUnitor f) I ⟨W⟩ x₀
    have hcell' : rR ≪≫ Bicategory.whiskerLeftIso (DoubleCover A.source.map)
        (Bicategory.rightUnitor f) = rTarget := hcell.symm
    rw [hcell'] at δw
    exact ⟨δκ ≪≫ δa ≪≫ δw⟩

set_option backward.isDefEq.respectTransparency false in
/-- Matching pasted 2-cells for the first chart square `π₁ ≫ dn = d ≫ κ₁`. -/
private theorem chart_pasting_first
    {X S : StackInGroupoids.{u}} {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) :
    (((((Bicategory.whiskerRightIso hcA1 A.base.map ≪≫
        Bicategory.associator
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
          (SchemeMap A.chartMap) A.base.map) ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
          A.chartComm) ≪≫
        (Bicategory.associator
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
          A.source.map f).symm) ≪≫
        Bicategory.whiskerRightIso (FirstOver A.source.map) f) ≪≫
        Bicategory.associator (DoubleCover A.source.map) (𝟙 X.toSchPseudofunctor) f) ≪≫
      Bicategory.whiskerLeftIso (DoubleCover A.source.map) (Bicategory.leftUnitor f) =
    (((((Bicategory.whiskerRightIso
          (Iso.refl (cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map))
          A.base.map ≪≫
        Bicategory.associator cA
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
          A.base.map) ≪≫
        Bicategory.whiskerLeftIso cA (FirstOver A.base.map)) ≪≫
        (Bicategory.associator cA (DoubleCover A.base.map)
          (𝟙 S.toSchPseudofunctor)).symm) ≪≫
        Bicategory.whiskerRightIso (chartDoubleCoverIso A cA hcA1)
          (𝟙 S.toSchPseudofunctor)) ≪≫
        Bicategory.associator (DoubleCover A.source.map) f (𝟙 S.toSchPseudofunctor)) ≪≫
      Bicategory.whiskerLeftIso (DoubleCover A.source.map) (Bicategory.rightUnitor f) := by
  have hcompapp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} {f₀ g₀ h₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((η ≫ μ).as.app S₀).toNatTrans.app y₀ =
        ((η.as.app S₀).toNatTrans.app y₀) ≫ ((μ.as.app S₀).toNatTrans.app y₀) := by
    intro F₀ G₀ f₀ g₀ h₀ η μ S₀ y₀; rfl
  have hWRm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (φ : G₀ ⟶ Y₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      (((η ▷ φ).as.app S₀).toNatTrans.app y₀) =
        ((φ.app S₀).toFunctor.map ((η.as.app S₀).toNatTrans.app y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ η φ S₀ y₀; rfl
  have hWLm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : G₀ ⟶ Y₀}
      (φ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      (((φ ◁ η).as.app S₀).toNatTrans.app y₀) =
        ((η.as.app S₀).toNatTrans.app ((φ.app S₀).toFunctor.obj y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ φ η S₀ y₀; rfl
  have hAssoc : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀)
      (h₀ : H₀ ⟶ I₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.associator f₀ g₀ h₀).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ H₀ I₀ f₀ g₀ h₀ S₀ y₀; rfl
  have hAssocInv : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀)
      (h₀ : H₀ ⟶ I₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.associator f₀ g₀ h₀).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ H₀ I₀ f₀ g₀ h₀ S₀ y₀; rfl
  have hRUn : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (η : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.rightUnitor η).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ η S₀ y₀; rfl
  have hRUnInv : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (η : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.rightUnitor η).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ η S₀ y₀; rfl
  have hLUn : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (η : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.leftUnitor η).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ η S₀ y₀; rfl
  have hRefl : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (η : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Iso.refl η).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ η S₀ y₀; rfl
  have hIdMap : ∀ {G₀ : SchPseudofunctor.{u}} (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {A₀ B₀ : G₀.obj S₀} (m : A₀ ⟶ B₀),
      ((((𝟙 G₀ : G₀ ⟶ G₀).app S₀).toFunctor.map m)) = m := by
    intro G₀ S₀ A₀ B₀ m; rfl
  have hMapId : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (φ : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((φ.app S₀).toFunctor.map (𝟙 y₀)) = 𝟙 _ := by
    intro F₀ G₀ φ S₀ y₀; exact CategoryTheory.Functor.map_id _ _
  apply Iso.ext
  ext W x₀
  simp only [chartDoubleCoverIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    hcompapp, hWRm, hWLm, hAssoc, hAssocInv, hRUn, hRUnInv, hLUn, hRefl,
    hIdMap, hMapId, Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The compatibility of the two atlas comparisons of `cA`, read on one object. -/
private theorem chart_compat_app
    {X S : StackInGroupoids.{u}} {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap)
    (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap)
    (hcAcompat :
      (Bicategory.associator cA
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso cA
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.base.map A.base.map)).hom ≫
          (Bicategory.associator cA
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map)
            A.base.map).inv =
        (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
          (Bicategory.associator
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
            (SchemeMap A.chartMap) A.base.map).hom ≫
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
              A.chartComm).hom ≫
              (Bicategory.associator
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
                A.source.map f).inv ≫
                (Bicategory.whiskerRightIso
                  (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map)
                  f).hom ≫
                  (Bicategory.associator
                    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                    A.source.map f).hom ≫
                    (Bicategory.whiskerLeftIso
                      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                      A.chartComm).inv ≫
                      (Bicategory.associator
                        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                        (SchemeMap A.chartMap) A.base.map).inv ≫
                        (Bicategory.whiskerRightIso hcA2 A.base.map).inv)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x₀ : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor.obj W) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.base.map A.base.map) W)).app
        ((cA.app W).toFunctor.obj x₀)).hom =
      ((A.base.map.app W).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA1 W)).app x₀)).hom ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).app
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map).app
          W).toFunctor.obj x₀)).hom ≫
      ((f.app W).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) W)).app
          x₀)).hom ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).app
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map).app
          W).toFunctor.obj x₀)).inv ≫
      ((A.base.map.app W).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA2 W)).app x₀)).inv := by
  have hcompapp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} {f₀ g₀ h₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((η ≫ μ).as.app S₀).toNatTrans.app y₀ =
        ((η.as.app S₀).toNatTrans.app y₀) ≫ ((μ.as.app S₀).toNatTrans.app y₀) := by
    intro F₀ G₀ f₀ g₀ h₀ η μ S₀ y₀; rfl
  have hWRm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (φ : G₀ ⟶ Y₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      (((η ▷ φ).as.app S₀).toNatTrans.app y₀) =
        ((φ.app S₀).toFunctor.map ((η.as.app S₀).toNatTrans.app y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ η φ S₀ y₀; rfl
  have hWLm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : G₀ ⟶ Y₀}
      (φ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      (((φ ◁ η).as.app S₀).toNatTrans.app y₀) =
        ((η.as.app S₀).toNatTrans.app ((φ.app S₀).toFunctor.obj y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ φ η S₀ y₀; rfl
  have hAssoc : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀)
      (h₀ : H₀ ⟶ I₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.associator f₀ g₀ h₀).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ H₀ I₀ f₀ g₀ h₀ S₀ y₀; rfl
  have hAssocInv : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀)
      (h₀ : H₀ ⟶ I₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.associator f₀ g₀ h₀).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ H₀ I₀ f₀ g₀ h₀ S₀ y₀; rfl
  have h := congrArg (fun (μ : _ ⟶ _) => (μ.as.app W).toNatTrans.app x₀) hcAcompat
  simp only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
    hcompapp, hWRm, hWLm, hAssoc, hAssocInv,
    Category.id_comp, Category.comp_id] at h
  simpa only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
    Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- Matching pasted 2-cells for the second chart square `π₂ ≫ dn = d ≫ κ₂`,
obtained by inverting `hcAcompat` and cancelling the chart factors. -/
private theorem chart_pasting_second
    {X S : StackInGroupoids.{u}} {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap)
    (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap)
    (hcAcompat :
      (Bicategory.associator cA
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso cA
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.base.map A.base.map)).hom ≫
          (Bicategory.associator cA
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map)
            A.base.map).inv =
        (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
          (Bicategory.associator
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
            (SchemeMap A.chartMap) A.base.map).hom ≫
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
              A.chartComm).hom ≫
              (Bicategory.associator
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
                A.source.map f).inv ≫
                (Bicategory.whiskerRightIso
                  (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map)
                  f).hom ≫
                  (Bicategory.associator
                    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                    A.source.map f).hom ≫
                    (Bicategory.whiskerLeftIso
                      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                      A.chartComm).inv ≫
                      (Bicategory.associator
                        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                        (SchemeMap A.chartMap) A.base.map).inv ≫
                        (Bicategory.whiskerRightIso hcA2 A.base.map).inv) :
    (((((Bicategory.whiskerRightIso hcA2 A.base.map ≪≫
        Bicategory.associator
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
          (SchemeMap A.chartMap) A.base.map) ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
          A.chartComm) ≪≫
        (Bicategory.associator
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
          A.source.map f).symm) ≪≫
        Bicategory.whiskerRightIso (SecondOver A.source.map) f) ≪≫
        Bicategory.associator (DoubleCover A.source.map) (𝟙 X.toSchPseudofunctor) f) ≪≫
      Bicategory.whiskerLeftIso (DoubleCover A.source.map) (Bicategory.leftUnitor f) =
    (((((Bicategory.whiskerRightIso
          (Iso.refl (cA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map))
          A.base.map ≪≫
        Bicategory.associator cA
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map)
          A.base.map) ≪≫
        Bicategory.whiskerLeftIso cA (SecondOver A.base.map)) ≪≫
        (Bicategory.associator cA (DoubleCover A.base.map)
          (𝟙 S.toSchPseudofunctor)).symm) ≪≫
        Bicategory.whiskerRightIso (chartDoubleCoverIso A cA hcA1)
          (𝟙 S.toSchPseudofunctor)) ≪≫
        Bicategory.associator (DoubleCover A.source.map) f (𝟙 S.toSchPseudofunctor)) ≪≫
      Bicategory.whiskerLeftIso (DoubleCover A.source.map) (Bicategory.rightUnitor f) := by
  have hcompapp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} {f₀ g₀ h₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((η ≫ μ).as.app S₀).toNatTrans.app y₀ =
        ((η.as.app S₀).toNatTrans.app y₀) ≫ ((μ.as.app S₀).toNatTrans.app y₀) := by
    intro F₀ G₀ f₀ g₀ h₀ η μ S₀ y₀; rfl
  have hWRm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (φ : G₀ ⟶ Y₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      (((η ▷ φ).as.app S₀).toNatTrans.app y₀) =
        ((φ.app S₀).toFunctor.map ((η.as.app S₀).toNatTrans.app y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ η φ S₀ y₀; rfl
  have hWLm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : G₀ ⟶ Y₀}
      (φ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      (((φ ◁ η).as.app S₀).toNatTrans.app y₀) =
        ((η.as.app S₀).toNatTrans.app ((φ.app S₀).toFunctor.obj y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ φ η S₀ y₀; rfl
  have hAssoc : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀)
      (h₀ : H₀ ⟶ I₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.associator f₀ g₀ h₀).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ H₀ I₀ f₀ g₀ h₀ S₀ y₀; rfl
  have hAssocInv : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀)
      (h₀ : H₀ ⟶ I₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.associator f₀ g₀ h₀).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ H₀ I₀ f₀ g₀ h₀ S₀ y₀; rfl
  have hRUn : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (η : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.rightUnitor η).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ η S₀ y₀; rfl
  have hRUnInv : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (η : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.rightUnitor η).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ η S₀ y₀; rfl
  have hLUn : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (η : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.leftUnitor η).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ η S₀ y₀; rfl
  have hRefl : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (η : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Iso.refl η).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ η S₀ y₀; rfl
  have hIdMap : ∀ {G₀ : SchPseudofunctor.{u}} (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {A₀ B₀ : G₀.obj S₀} (m : A₀ ⟶ B₀),
      ((((𝟙 G₀ : G₀ ⟶ G₀).app S₀).toFunctor.map m)) = m := by
    intro G₀ S₀ A₀ B₀ m; rfl
  have hMapId : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (φ : F₀ ⟶ G₀)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((φ.app S₀).toFunctor.map (𝟙 y₀)) = 𝟙 _ := by
    intro F₀ G₀ φ S₀ y₀; exact CategoryTheory.Functor.map_id _ _
  apply Iso.ext
  ext W x₀
  let isoS := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.base.map A.base.map) W)).app
    ((cA.app W).toFunctor.obj x₀)
  let aS_hcA1 := (A.base.map.app W).toFunctor.mapIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA1 W)).app x₀)
  let chart1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).app
    (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map).app
      W).toFunctor.obj x₀)
  let f_isoX := (f.app W).toFunctor.mapIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) W)).app x₀)
  let chart2 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).app
    (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map).app
      W).toFunctor.obj x₀)
  let aS_hcA2 := (A.base.map.app W).toFunctor.mapIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA2 W)).app x₀)
  have hcompat : isoS.hom =
      aS_hcA1.hom ≫ chart1.hom ≫ f_isoX.hom ≫ chart2.inv ≫ aS_hcA2.inv :=
    chart_compat_app A cA hcA1 hcA2 hcAcompat W x₀
  have hmain : aS_hcA2.hom ≫ chart2.hom ≫ f_isoX.inv =
      isoS.inv ≫ aS_hcA1.hom ≫ chart1.hom := by
    calc aS_hcA2.hom ≫ chart2.hom ≫ f_isoX.inv
        = (isoS.inv ≫ isoS.hom) ≫ aS_hcA2.hom ≫ chart2.hom ≫ f_isoX.inv := by
            rw [Iso.inv_hom_id, Category.id_comp]
      _ = isoS.inv ≫
            (aS_hcA1.hom ≫ chart1.hom ≫ f_isoX.hom ≫ chart2.inv ≫ aS_hcA2.inv) ≫
            aS_hcA2.hom ≫ chart2.hom ≫ f_isoX.inv := by
            rw [hcompat, Category.assoc]
      _ = isoS.inv ≫ aS_hcA1.hom ≫ chart1.hom := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [chartDoubleCoverIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    hcompapp, hWRm, hWLm, hAssoc, hAssocInv, hRUn, hRUnInv, hLUn, hRefl,
    hIdMap, hMapId, Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.comp_id, Category.id_comp, Category.comp_id]
  simpa only [isoS, aS_hcA1, chart1, f_isoX, chart2, aS_hcA2,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
    Category.assoc] using hmain

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms in any fibre of a scheme stack are unique, since the fibre is a
discrete category. -/
private theorem schemeStack_fibre_hom_eq (U : Scheme.{u})
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {a b : (schemeStack U).toSchPseudofunctor.obj W} (f₁ f₂ : a ⟶ b) :
    f₁ = f₂ := by
  have hF : (schemeStack U).toSchPseudofunctor =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) :=
    schemeStack_toSchPseudofunctor U
  have hobj := CategoryTheory.Pseudofunctor.ofPresheaf_obj.{u + 1} (yoneda.obj U) W
  generalize hG : (schemeStack U).toSchPseudofunctor = G at hF a b f₁ f₂
  subst hF
  generalize hC : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj W = C
    at hobj a b f₁ f₂
  subst hobj
  exact Subsingleton.elim (α := a.down ⟶ b.down) f₁ f₂

set_option backward.isDefEq.respectTransparency false in
/-- Extract the `i`-th atlas lift isomorphism from an isomorphism to a
`relativeCechSquarePoint`. -/
private def relativeCechSquarePoint_sndIso
    {F G F' G' H H' : SchPseudofunctor.{u}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {h : G' ⟶ G} {h' : F' ⟶ F}
    {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
    {comm : h' ≫ f ≅ f' ≫ h} {eb : b ≫ t ≅ t' ≫ h}
    {I : Type} {W : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {v : (relativeCechLevel.{u + 1, u, u, u + 1} I f' t').obj W}
    {u : (relativeCechLevel.{u + 1, u, u, u + 1} I f t).obj W}
    (δ : u ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1} comm eb I W v)
    (i : I) :
    u.snd i ≅ (b.app W).toFunctor.obj (v.snd i) := by
  rw [relativeCechSquarePoint_eq] at δ
  exact ⟨δ.hom.snd i, δ.inv.snd i,
    congrFun (congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd δ.hom_inv_id) i,
    congrFun (congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd δ.inv_hom_id) i⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two points in a double-cover Čech fibre are isomorphic whenever their
first-projection `FirstOver` square points are isomorphic and their atlas lift
coordinates are coordinatewise isomorphic. -/
private theorem iso_of_firstOver_and_snd_isos
    {S : StackInGroupoids.{u}} (a : SmoothAtlas S.toSchPseudofunctor)
    {I : Type} {W : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {y z : (relativeCechLevel.{u + 1, u, u, u + 1} I
      (𝟙 S.toSchPseudofunctor) (DoubleCover a.map)).obj W}
    (φ : relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare (𝟙 S.toSchPseudofunctor)) (FirstOver a.map) I W y ≅
      relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare (𝟙 S.toSchPseudofunctor)) (FirstOver a.map) I W z)
    (β : ∀ i : I, y.snd i ≅ z.snd i) :
    Nonempty (y ≅ z) := by
  revert φ
  rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
  intro φ
  let αFst : y.fst ≅ z.fst :=
    ⟨φ.hom.fst, φ.inv.fst,
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst φ.hom_inv_id,
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst φ.inv_hom_id⟩
  refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso αFst
    (CategoryTheory.Pi.isoMk β) ?_⟩
  funext i
  have hunit : ∀ (v : S.toSchPseudofunctor.obj W),
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (IdSquare (𝟙 S.toSchPseudofunctor)) W)).hom.app v = 𝟙 v := by
    intro v
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact Category.id_comp (𝟙 v)
  have hfirst : ∀ (u : (twoFibreProductStack a.map a.map).toSchPseudofunctor.obj W),
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (FirstOver a.map) W)).inv.app u =
        𝟙 (((DoubleCover a.map).app W).toFunctor.obj u) := by
    intro u
    rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    rfl
  have hw := congrFun φ.hom.w i
  change φ.hom.fst ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (IdSquare (𝟙 S.toSchPseudofunctor)) W)).hom.app z.fst ≫
        z.iso.hom i ≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (FirstOver a.map) W)).inv.app (z.snd i)) =
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (IdSquare (𝟙 S.toSchPseudofunctor)) W)).hom.app y.fst ≫
      y.iso.hom i ≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (FirstOver a.map) W)).inv.app (y.snd i)) ≫
    (a.map.app W).toFunctor.map (φ.hom.snd i) at hw
  rw [hunit z.fst, hunit y.fst, hfirst (z.snd i), hfirst (y.snd i)] at hw
  change φ.hom.fst ≫ (𝟙 _ ≫ (z.iso.hom i ≫ 𝟙 _)) =
    (𝟙 _ ≫ (y.iso.hom i ≫ 𝟙 _)) ≫ (a.map.app W).toFunctor.map (φ.hom.snd i) at hw
  rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp] at hw
  change φ.hom.fst ≫ z.iso.hom i =
    y.iso.hom i ≫ (a.map.app W).toFunctor.map
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map).app W).toFunctor.map
        (β i).hom)
  rw [schemeStack_fibre_hom_eq a.U W
    (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map).app W).toFunctor.map
      (β i).hom)
    (φ.hom.snd i)]
  exact hw

/-- The compatibility of the comparison of paired square points at the lifts
tagged `false`, in any categories. -/
private theorem pairSquare_first {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {Q A B Z P S0 S1 : C} {V W U T1 T2 T3 : D}
    (d0 : Q ≅ A) (a : A ≅ B) (c : Z ≅ B) (b : P ≅ Z)
    {piz : P ⟶ F.obj T1} {β : T1 ≅ T2} {ziz : Z ⟶ F.obj T2} {γ : T2 ≅ T3}
    {yf : B ⟶ S1} {ci : S1 ⟶ F.obj U} {h : U ≅ T3}
    {qiso : Q ⟶ F.obj V} {d1 : V ≅ W} {α : W ≅ U} {ci' : S0 ⟶ F.obj W} {fP : A ⟶ S0}
    {σ : S0 ⟶ S1}
    (hb : piz ≫ F.map β.hom = b.hom ≫ ziz)
    (hc : ziz ≫ F.map γ.hom = c.hom ≫ yf ≫ ci ≫ F.map h.hom)
    (hd : qiso ≫ F.map d1.hom = d0.hom ≫ fP ≫ ci')
    (hn : ci' ≫ F.map α.hom = σ ≫ ci)
    (ha : fP ≫ σ = a.hom ≫ yf) :
    (d0.hom ≫ a.hom ≫ c.inv ≫ b.inv) ≫ piz =
      qiso ≫ F.map (d1.hom ≫ α.hom ≫ h.hom ≫ γ.inv ≫ β.inv) := by
  have hβ : piz = b.hom ≫ ziz ≫ F.map β.inv := by
    rw [← Category.assoc, ← hb, Category.assoc, ← F.map_comp, β.hom_inv_id, F.map_id,
      Category.comp_id]
  have hγ : ziz = c.hom ≫ yf ≫ ci ≫ F.map h.hom ≫ F.map γ.inv := by
    calc ziz = (ziz ≫ F.map γ.hom) ≫ F.map γ.inv := by
          rw [Category.assoc, ← F.map_comp, γ.hom_inv_id, F.map_id, Category.comp_id]
      _ = _ := by rw [hc]; simp only [Category.assoc]
  rw [hβ, hγ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]
  rw [reassoc_of% hd, reassoc_of% hn, reassoc_of% ha]

/-- The compatibility of the comparison of paired square points at the lifts
tagged `true`, in any categories. -/
private theorem pairSquare_second {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {Q A B Z P S0 S1 S2 : C} {V W U U2 T1 T2 T2' T3 T3' : D}
    (d0 : Q ≅ A) (a : A ≅ B) (c : Z ≅ B) (b : P ≅ Z)
    {piz : P ⟶ F.obj T1} {β : T1 ≅ T2'} {ziz : Z ⟶ F.obj T2} {γ : T2 ≅ T3}
    {ζ : F.obj T2 ⟶ F.obj T2'} {γ2 : T2' ≅ T3'} {κ : F.obj T3 ⟶ F.obj T3'}
    {yf : B ⟶ S1} {ci : S1 ⟶ F.obj U} {cw : F.obj U ⟶ S1} {h1 : U ≅ T3}
    {fw : S1 ⟶ S2} {cs : S2 ⟶ F.obj U2} {h2 : U2 ≅ T3'}
    {qiso : Q ⟶ F.obj V} {d1 : V ≅ W} {α : W ≅ U2} {ci' : S0 ⟶ F.obj W} {fP : A ⟶ S0}
    {σ : S0 ⟶ S2}
    (hb : piz ≫ F.map β.hom = b.hom ≫ ziz ≫ ζ)
    (hc : ziz ≫ F.map γ.hom = c.hom ≫ yf ≫ ci ≫ F.map h1.hom)
    (hz : F.map γ.hom ≫ κ = ζ ≫ F.map γ2.hom)
    (hκ : κ = F.map h1.inv ≫ cw ≫ fw ≫ cs ≫ F.map h2.hom)
    (hci : ci ≫ cw = 𝟙 S1)
    (hd : qiso ≫ F.map d1.hom = d0.hom ≫ fP ≫ ci')
    (hn : ci' ≫ F.map α.hom = σ ≫ cs)
    (ha : fP ≫ σ = a.hom ≫ yf ≫ fw) :
    (d0.hom ≫ a.hom ≫ c.inv ≫ b.inv) ≫ piz =
      qiso ≫ F.map (d1.hom ≫ α.hom ≫ h2.hom ≫ γ2.inv ≫ β.inv) := by
  have hβ : piz = b.hom ≫ ziz ≫ ζ ≫ F.map β.inv := by
    calc piz = (piz ≫ F.map β.hom) ≫ F.map β.inv := by
          rw [Category.assoc, ← F.map_comp, β.hom_inv_id, F.map_id, Category.comp_id]
      _ = _ := by rw [hb]; simp only [Category.assoc]
  have key : ziz ≫ ζ = c.hom ≫ yf ≫ fw ≫ cs ≫ F.map h2.hom ≫ F.map γ2.inv := by
    have hζ : ζ = F.map γ.hom ≫ κ ≫ F.map γ2.inv := by
      rw [reassoc_of% hz, ← F.map_comp, γ2.hom_inv_id, F.map_id, Category.comp_id]
    rw [hζ, reassoc_of% hc, hκ]
    simp only [Category.assoc]
    rw [← F.map_comp_assoc h1.hom h1.inv, h1.hom_inv_id, F.map_id, Category.id_comp,
      reassoc_of% hci]
  rw [hβ, reassoc_of% key]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]
  rw [reassoc_of% hd, reassoc_of% hn, reassoc_of% ha]

/-- The comparison of a two-fibre product read on one object is the isomorphism
of that object. -/
private theorem twoFiberProductIso_app_hom {P Q R : SchPseudofunctor.{u}} (F : P ⟶ R)
    (G : Q ⟶ R) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} F G).obj W) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} F G) W)).app z).hom = z.iso.hom := by
  rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

/-- The components of a relative Čech square point. -/
private theorem relativeCechSquarePoint_components
    {F G F' G' H H' : SchPseudofunctor.{u}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {h : G' ⟶ G} {h' : F' ⟶ F}
    {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
    (comm : h' ≫ f ≅ f' ≫ h) (e : b ≫ t ≅ t' ≫ h) (I : Type)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (relativeCechLevel.{u + 1, u, u, u + 1} I f' t').obj W) :
    let z := relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I W x
    ∃ (c0 : z.fst ≅ (h'.app W).toFunctor.obj x.fst)
      (c1 : ∀ i, z.snd i ≅ (b.app W).toFunctor.obj (x.snd i)),
      ∀ i, z.iso.hom i ≫ (t.app W).toFunctor.map (c1 i).hom =
        (f.app W).toFunctor.map c0.hom ≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).hom.app x.fst ≫
          (h.app W).toFunctor.map (x.iso.hom i) ≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e W)).inv.app (x.snd i) := by
  intro z
  have hz : z = _ := relativeCechSquarePoint_eq.{u + 1, u, u, u + 1} comm e I W x
  clear_value z
  subst hz
  refine ⟨Iso.refl _, fun _ => Iso.refl _, fun i => ?_⟩
  refine (congrArg₂ (· ≫ ·) rfl ((t.app W).toFunctor.map_id _)).trans
    ((Category.comp_id _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) ((f.app W).toFunctor.map_id _).symm rfl)
  exact (Category.id_comp _).symm

/-- Isomorphic Čech points have isomorphic relative Čech square points. -/
private theorem relativeCechSquarePoint_mapIso
    {X S X' S' : StackInGroupoids.{u}} {U U' : SchPseudofunctor.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {t : U ⟶ S.toSchPseudofunctor} {t' : U' ⟶ S'.toSchPseudofunctor} {b : U' ⟶ U}
    (comm : h' ≫ f ≅ f' ≫ h) (e : b ≫ t ≅ t' ≫ h) (I : Type)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x y : (relativeCechLevel.{u + 1, u, u, u + 1} I f' t').obj W} (δ : x ≅ y) :
    Nonempty (relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I W x ≅
      relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I W y) := by
  obtain ⟨a⟩ := relativeCechSquareLevelMap_point comm e I W x
  obtain ⟨c⟩ := relativeCechSquareLevelMap_point comm e I W y
  exact ⟨a.symm ≪≫ ((relativeCechSquareLevelMap comm e I).1.app W).toFunctor.mapIso δ ≪≫ c⟩

/-- Relative Čech square points commute with reindexing the lifts. -/
private theorem relativeCechSquarePoint_reindex
    {F G F' G' H H' : SchPseudofunctor.{u}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {h : G' ⟶ G} {h' : F' ⟶ F}
    {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
    (comm : h' ≫ f ≅ f' ≫ h) (e : b ≫ t ≅ t' ≫ h) {I J : Type} (r : J → I)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (relativeCechLevel.{u + 1, u, u, u + 1} I f' t').obj W) :
    Nonempty (relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e J W
        (((relativeCechReindex.{u + 1, u, u, u + 1} r f' t').app W).toFunctor.obj x) ≅
      ((relativeCechReindex.{u + 1, u, u, u + 1} r f t).app W).toFunctor.obj
        (relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I W x)) := by
  refine ⟨eqToIso ?_⟩
  rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The double cover comparison built from `hcA1`, read on one object. -/
private theorem chartDoubleCoverIso_inv_app
    {X S : StackInGroupoids.{u}} {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (w : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor.obj W) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (chartDoubleCoverIso A cA hcA1) W)).inv.app w =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).inv.app
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map).app
          W).toFunctor.obj w) ≫
      (A.base.map.app W).toFunctor.map
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA1 W)).inv.app w) := by
  have hcompapp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} {f₀ g₀ h₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((η ≫ μ).as.app S₀).toNatTrans.app y₀ =
        ((η.as.app S₀).toNatTrans.app y₀) ≫ ((μ.as.app S₀).toNatTrans.app y₀) := by
    intro F₀ G₀ f₀ g₀ h₀ η μ S₀ y₀; rfl
  have hWRm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (φ : G₀ ⟶ Y₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      (((η ▷ φ).as.app S₀).toNatTrans.app y₀) =
        ((φ.app S₀).toFunctor.map ((η.as.app S₀).toNatTrans.app y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ η φ S₀ y₀; rfl
  have hWLm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : G₀ ⟶ Y₀}
      (φ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      (((φ ◁ η).as.app S₀).toNatTrans.app y₀) =
        ((η.as.app S₀).toNatTrans.app ((φ.app S₀).toFunctor.obj y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ φ η S₀ y₀; rfl
  have hAssoc : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀)
      (h₀ : H₀ ⟶ I₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.associator f₀ g₀ h₀).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ H₀ I₀ f₀ g₀ h₀ S₀ y₀; rfl
  have hAssocInv : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀)
      (h₀ : H₀ ⟶ I₀) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F₀.obj S₀),
      ((((Bicategory.associator f₀ g₀ h₀).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F₀ G₀ H₀ I₀ f₀ g₀ h₀ S₀ y₀; rfl
  simp only [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
  simp only [chartDoubleCoverIso, Iso.trans_inv, Iso.symm_inv,
    Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv,
    hcompapp, hWRm, hWLm, hAssoc, hAssocInv, Category.id_comp, Category.comp_id]

/-- The identity-square cell of a map has identity components. -/
private theorem idSquare_app {F G : SchPseudofunctor.{u}} (k : F ⟶ G)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : F.obj W) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (IdSquare k) W)).hom.app v = 𝟙 _ := by
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact Category.id_comp (𝟙 ((k.app W).toFunctor.obj v))

set_option backward.isDefEq.respectTransparency false in
/-- Pairing the lifts of a source point and then applying the chart square is
applying the double cover square and then pairing the lifts. -/
private theorem chart_pair_point
    {X S : StackInGroupoids.{u}} {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap)
    (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap)
    (hcAcompat :
      (Bicategory.associator cA
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso cA
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.base.map A.base.map)).hom ≫
          (Bicategory.associator cA
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map)
            A.base.map).inv =
        (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
          (Bicategory.associator
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
            (SchemeMap A.chartMap) A.base.map).hom ≫
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
              A.chartComm).hom ≫
              (Bicategory.associator
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
                A.source.map f).inv ≫
                (Bicategory.whiskerRightIso
                  (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map)
                  f).hom ≫
                  (Bicategory.associator
                    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                    A.source.map f).hom ≫
                    (Bicategory.whiskerLeftIso
                      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                      A.chartComm).inv ≫
                      (Bicategory.associator
                        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                        (SchemeMap A.chartMap) A.base.map).inv ≫
                        (Bicategory.whiskerRightIso hcA2 A.base.map).inv)
    (k : ℕ)
    (hXthin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {x y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool)
        (𝟙 X.toSchPseudofunctor) A.source.map).obj b} (p q : x ⟶ y), p = q)
    (hSthin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {x y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool)
        (𝟙 S.toSchPseudofunctor) A.base.map).obj b} (p q : x ⟶ y), p = q)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k)
      (𝟙 X.toSchPseudofunctor) (DoubleCover A.source.map)).obj W) :
    Nonempty (relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare f) A.chartComm
        (Fin k × Bool) W
        (((relativeCechPairLevelMap A.source.map k hXthin).app W).toFunctor.obj y) ≅
      ((relativeCechPairLevelMap A.base.map k hSthin).app W).toFunctor.obj
        (relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare f)
          (chartDoubleCoverIso A cA hcA1) (Fin k) W y)) := by
  obtain ⟨a0, a1, a2, ha1, ha2⟩ :=
    relativeCechPairLevelMap_components A.source.map k hXthin W y
  obtain ⟨c0, c1, hc⟩ := relativeCechSquarePoint_components (IdSquare f)
    (chartDoubleCoverIso A cA hcA1) (Fin k) W y
  obtain ⟨b0, b1, b2, hb1, hb2⟩ := relativeCechPairLevelMap_components A.base.map k hSthin W
    (relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare f)
      (chartDoubleCoverIso A cA hcA1) (Fin k) W y)
  obtain ⟨d0, d1, hd⟩ := relativeCechSquarePoint_components (IdSquare f) A.chartComm
    (Fin k × Bool) W (((relativeCechPairLevelMap A.source.map k hXthin).app W).toFunctor.obj y)
  refine ⟨Limits.CategoricalPullback.mkIso
    (d0 ≪≫ (f.app W).toFunctor.mapIso a0 ≪≫ c0.symm ≪≫ b0.symm)
    (CategoryTheory.Pi.isoMk fun j => match j with
      | (i, false) =>
        d1 (i, false) ≪≫ ((SchemeMap A.chartMap).app W).toFunctor.mapIso (a1 i) ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA1 W)).app (y.snd i)).symm ≪≫
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map).app
            W).toFunctor.mapIso (c1 i).symm ≪≫ (b1 i).symm
      | (i, true) =>
        d1 (i, true) ≪≫ ((SchemeMap A.chartMap).app W).toFunctor.mapIso (a2 i) ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA2 W)).app (y.snd i)).symm ≪≫
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map).app
            W).toFunctor.mapIso (c1 i).symm ≪≫ (b2 i).symm) ?_⟩
  have hc' : ∀ i, (relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare f)
        (chartDoubleCoverIso A cA hcA1) (Fin k) W y).iso.hom i ≫
        (A.base.map.app W).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map).app
            W).toFunctor.mapIso (c1 i)).hom =
      c0.hom ≫ (f.app W).toFunctor.map (y.iso.hom i) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).app
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map).app
            W).toFunctor.obj (y.snd i))).inv ≫
        (A.base.map.app W).toFunctor.map
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA1 W)).app
            (y.snd i)).symm).hom := by
    intro i
    refine (hc i).trans ?_
    rw [idSquare_app, chartDoubleCoverIso_inv_app]
    exact congrArg (c0.hom ≫ ·) (Category.id_comp _)
  have hd' : ∀ j, (relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare f) A.chartComm
        (Fin k × Bool) W
        (((relativeCechPairLevelMap A.source.map k hXthin).app W).toFunctor.obj y)).iso.hom j ≫
        (A.base.map.app W).toFunctor.map (d1 j).hom =
      d0.hom ≫ (f.app W).toFunctor.map
        ((((relativeCechPairLevelMap A.source.map k hXthin).app W).toFunctor.obj y).iso.hom j) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).app
          ((((relativeCechPairLevelMap A.source.map k hXthin).app W).toFunctor.obj
            y).snd j)).inv := by
    intro j
    refine (hd j).trans ?_
    rw [idSquare_app]
    exact congrArg (d0.hom ≫ ·) (Category.id_comp _)
  have hk : ∀ w : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor.obj W,
      ((cA.app W).toFunctor.obj w).iso.hom =
        (A.base.map.app W).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA1 W)).app w).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).app
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map).app
            W).toFunctor.obj w)).hom ≫
        (f.app W).toFunctor.map w.iso.hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).app
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map).app
            W).toFunctor.obj w)).inv ≫
        (A.base.map.app W).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA2 W)).app w).inv := by
    intro w
    have h := chart_compat_app A cA hcA1 hcA2 hcAcompat W w
    simp only [twoFiberProductIso_app_hom, Functor.mapIso_hom, Functor.mapIso_inv] at h
    exact h
  funext j
  match j with
  | (i, false) =>
    refine pairSquare_first (A.base.map.app W).toFunctor d0
      ((f.app W).toFunctor.mapIso a0) c0 b0 (hb1 i) (hc' i) (hd' (i, false))
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).inv.naturality
        (a1 i).hom).symm ?_
    exact ((f.app W).toFunctor.map_comp _ _).symm.trans
      ((congrArg ((f.app W).toFunctor.map) (ha1 i)).trans ((f.app W).toFunctor.map_comp _ _))
  | (i, true) =>
    refine pairSquare_second (A.base.map.app W).toFunctor d0
      ((f.app W).toFunctor.mapIso a0) c0 b0
      (γ2 := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map).app
        W).toFunctor.mapIso (c1 i))
      (h2 := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcA2 W)).app (y.snd i)).symm)
      (α := ((SchemeMap A.chartMap).app W).toFunctor.mapIso (a2 i))
      (hb2 i) (hc' i)
      (c1 i).hom.w
      (hk (y.snd i))
      (Iso.inv_hom_id _) (hd' (i, true))
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm W)).inv.naturality
        (a2 i).hom).symm ?_
    refine ((f.app W).toFunctor.map_comp _ _).symm.trans
      ((congrArg ((f.app W).toFunctor.map) (ha2 i)).trans ?_)
    exact ((f.app W).toFunctor.map_comp _ _).trans
      (congrArg ((f.app W).toFunctor.map a0.hom ≫ ·) ((f.app W).toFunctor.map_comp _ _))

/-- The doubling maps commute with the chart maps of the two Čech diagrams. -/
private theorem chart_double_square
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap)
    (hpair : ∀ (k : ℕ)
      (hXthin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        {x y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool)
          (𝟙 X.toSchPseudofunctor) A.source.map).obj b} (p q : x ⟶ y), p = q)
      (hSthin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        {x y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool)
          (𝟙 S.toSchPseudofunctor) A.base.map).obj b} (p q : x ⟶ y), p = q)
      (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k)
        (𝟙 X.toSchPseudofunctor) (DoubleCover A.source.map)).obj W),
      Nonempty (relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare f) A.chartComm
          (Fin k × Bool) W
          (((relativeCechPairLevelMap A.source.map k hXthin).app W).toFunctor.obj y) ≅
        ((relativeCechPairLevelMap A.base.map k hSthin).app W).toFunctor.obj
          (relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare f)
            (chartDoubleCoverIso A cA hcA1) (Fin k) W y)))
    {Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eAm : ModelsFor (DoubleCover A.source.map) Am}
    {Sm : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eSm : ModelsFor (DoubleCover A.base.map) Sm}
    {d : strictifyRepresentedDiagram (SelfCech (DoubleCover A.source.map)) Am eAm ⟶
      strictifyRepresentedDiagram (SelfCech (DoubleCover A.base.map)) Sm eSm}
    (hd : SquarePoints f (chartDoubleCoverIso A cA hcA1) eSm eAm d) :
    jSrc ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op dn = d ≫ jBase := by
  obtain ⟨_, hqdn⟩ := relativeCechSquareSourceMap_hasPoints hS hX.isAlgebraicStack
    (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f (IdSquare f)
    A.base A.source A.chartMap A.chartComm
  apply NatTrans.ext
  funext n
  apply ObjectProperty.hom_ext
  ext W x
  refine eq_of_isomorphic_model_points
    ((ChosenModels hS S A.base (semiSimplexDoubleFunctor.op.obj n)).1.2) W _ _
    (Classical.choice ?_)
  have h1 := (relativeCechSquareHasPoints_iff.mp hqdn
    (semiSimplexDoubleFunctor.op.obj n) W).1 (((jSrc).app n).hom.app W x)
  have h2 := relativeCechPairDoubleMap_point A.source.map eAm
    (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2) n W x
  have h3 := relativeCechPairDoubleMap_point A.base.map eSm
    (fun n => (ChosenModels hS S A.base n).1.2) n W ((d.app n).hom.app W x)
  obtain ⟨δ1⟩ := h1
  obtain ⟨δ2⟩ := h2
  obtain ⟨δ3⟩ := h3
  obtain ⟨δ4⟩ := hd n W x
  have hXthin := relativeCechPairMid_thin A.source.map
    ((ChosenModels hX.isAlgebraicStack X A.source (semiSimplexDoubleFunctor.op.obj n)).1.2)
  have hSthin := relativeCechPairMid_thin A.base.map
    ((ChosenModels hS S A.base (semiSimplexDoubleFunctor.op.obj n)).1.2)
  obtain ⟨ε1⟩ := relativeCechSquarePoint_mapIso (IdSquare f) A.chartComm _ ⟨W⟩ δ2
  obtain ⟨ε2⟩ := relativeCechSquarePoint_reindex (IdSquare f) A.chartComm
    (semiSimplexDoubleIdx n.unop).symm ⟨W⟩
    (((relativeCechPairLevelMap A.source.map (n.unop.len + 1) hXthin).app ⟨W⟩).toFunctor.obj
      (((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩))
  obtain ⟨ε3⟩ := hpair (n.unop.len + 1) hXthin hSthin ⟨W⟩
    (((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)
  exact ⟨δ1 ≪≫ ε1 ≪≫ ε2 ≪≫
    ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexDoubleIdx n.unop).symm
      (𝟙 S.toSchPseudofunctor) A.base.map).app ⟨W⟩).toFunctor.mapIso
      (ε3 ≪≫ ((relativeCechPairLevelMap A.base.map (n.unop.len + 1) hSthin).app
        ⟨W⟩).toFunctor.mapIso δ4.symm) ≪≫ δ3.symm⟩

variable {X S X' S' : StackInGroupoids.{u}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}
variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
variable (R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
  A B g h e)
variable (ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
    (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
variable (ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
    (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
variable (hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map =
    SchemeMap R1.sourceMap)
  (hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map =
    SchemeMap R2.sourceMap)
  (hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map =
    SchemeMap R1.baseMap)
  (hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map =
    SchemeMap R2.baseMap)
variable (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
    (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
  (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫ SchemeMap A.chartMap)
  (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map ≅
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map ≫ SchemeMap A.chartMap)
  (hcAcompat :
    (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
      A.base.map).hom ≫
      (Bicategory.whiskerLeftIso cA
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.base.map A.base.map)).hom ≫
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map)
          A.base.map).inv =
      (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
          (SchemeMap A.chartMap) A.base.map).hom ≫
          (Bicategory.whiskerLeftIso
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map) A.chartComm).hom ≫
            (Bicategory.associator
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map) A.source.map f).inv ≫
              (Bicategory.whiskerRightIso
                (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) f).hom ≫
                (Bicategory.associator
                  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map) A.source.map
                  f).hom ≫
                  (Bicategory.whiskerLeftIso
                    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                    A.chartComm).inv ≫
                    (Bicategory.associator
                      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
                      (SchemeMap A.chartMap) A.base.map).inv ≫
                      (Bicategory.whiskerRightIso hcA2 A.base.map).inv)
  (hchart : SchemeMap B.chartMap ≫ ℓS ≅ ℓX ≫ cA)
  (hAugX :
    (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
      A.source.map).hom ≫
      (Bicategory.whiskerLeftIso ℓX
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map)).hom ≫
        (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
          A.source.map).inv =
      (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
        R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)
  (hAugS :
    (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
      A.base.map).hom ≫
      (Bicategory.whiskerLeftIso ℓS
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.base.map A.base.map)).hom ≫
        (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map)
          A.base.map).inv =
      (eqToIso (congrArg (· ≫ A.base.map) hℓS1)).hom ≫ R1.baseComm.hom ≫
        R2.baseComm.inv ≫ (eqToIso (congrArg (· ≫ A.base.map) hℓS2)).inv)

include hchart in
set_option backward.isDefEq.respectTransparency false in
/-- The pasted square `p ≫ d = dn' ≫ q`, deduced from `R1.totalSquares` after
postcomposition with `κ₁` together with lift-coordinate comparison via `hchart`. -/
private theorem homotopy_paste_square
    {Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eAm : ModelsFor (DoubleCover A.source.map) Am}
    {Sm : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eSm : ModelsFor (DoubleCover A.base.map) Sm}
    {π₁ : strictifyRepresentedDiagram (SelfCech (DoubleCover A.source.map)) Am eAm ⟶
      ChosenDiagram hX.isAlgebraicStack X A.source}
    {p : ChosenDiagram hX'.isAlgebraicStack X' B.source ⟶
      strictifyRepresentedDiagram (SelfCech (DoubleCover A.source.map)) Am eAm}
    {κ₁ : strictifyRepresentedDiagram (SelfCech (DoubleCover A.base.map)) Sm eSm ⟶
      ChosenDiagram hS S A.base}
    {q : ChosenDiagram hS' S' B.base ⟶
      strictifyRepresentedDiagram (SelfCech (DoubleCover A.base.map)) Sm eSm}
    {d : strictifyRepresentedDiagram (SelfCech (DoubleCover A.source.map)) Am eAm ⟶
      strictifyRepresentedDiagram (SelfCech (DoubleCover A.base.map)) Sm eSm}
    (hp : SquarePoints g (LiftOver ℓX A.source.map hℓX1 R1.sourceComm) eAm
      (fun n => (ChosenModels hX'.isAlgebraicStack X' B.source n).1.2) p)
    (hκ₁ : SquarePoints (𝟙 S.toSchPseudofunctor) (FirstOver A.base.map)
      (fun n => (ChosenModels hS S A.base n).1.2) eSm κ₁)
    (hq : SquarePoints h (LiftOver ℓS A.base.map hℓS1 R1.baseComm) eSm
      (fun n => (ChosenModels hS' S' B.base n).1.2) q)
    (hd : SquarePoints f (chartDoubleCoverIso A cA hcA1) eSm eAm d)
    (hpn1 : pn1 = p ≫ π₁) (hqn1 : qn1 = q ≫ κ₁) (hchart1 : π₁ ≫ dn = d ≫ κ₁) :
    p ≫ d = dn' ≫ q := by
  obtain ⟨htot, _, _⟩ := (R1.totalSquares hX hX' hS hS').1
  have hproj : (p ≫ d) ≫ κ₁ = (dn' ≫ q) ≫ κ₁ := by
    calc (p ≫ d) ≫ κ₁
        = p ≫ (d ≫ κ₁) := Category.assoc p d κ₁
      _ = p ≫ (π₁ ≫ dn) := by rw [← hchart1]
      _ = (p ≫ π₁) ≫ dn := (Category.assoc p π₁ dn).symm
      _ = pn1 ≫ dn := by rw [← hpn1]
      _ = dn' ≫ qn1 := htot
      _ = dn' ≫ (q ≫ κ₁) := by rw [hqn1]
      _ = (dn' ≫ q) ≫ κ₁ := (Category.assoc dn' q κ₁).symm
  obtain ⟨_, hqdn'⟩ := relativeCechSquareSourceMap_hasPoints hS' hX'.isAlgebraicStack
    (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' (IdSquare f')
    B.base B.source B.chartMap B.chartComm
  apply NatTrans.ext
  funext n
  apply ObjectProperty.hom_ext
  ext W x
  let u₁ := ((p ≫ d).app n).hom.app W x
  let u₂ := ((dn' ≫ q).app n).hom.app W x
  have hκeq : (κ₁.app n).hom.app W u₁ = (κ₁.app n).hom.app W u₂ := by
    have happ := congrArg (fun (m : _ ⟶ _) => (m.app n).hom.app W x) hproj
    exact happ
  let I := Fin (n.unop.len + 1)
  let x₀ := (((ChosenModels hX'.isAlgebraicStack X' B.source n).1.2).inv.app
    ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  let p_pt := ((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨(p.app n).hom.app W x⟩⟩
  let dn'_pt := (((ChosenModels hS' S' B.base n).1.2).inv.app ⟨W⟩).toFunctor.obj
    ⟨⟨((dn').app n).hom.app W x⟩⟩
  let y := ((eSm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨u₁⟩⟩
  let z := ((eSm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨u₂⟩⟩
  obtain ⟨δ₁⟩ := hκ₁ n W u₁
  obtain ⟨δ₂⟩ := hκ₁ n W u₂
  let φ : relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare (𝟙 S.toSchPseudofunctor)) (FirstOver A.base.map) I ⟨W⟩ y ≅
      relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare (𝟙 S.toSchPseudofunctor)) (FirstOver A.base.map) I ⟨W⟩ z :=
    δ₁.symm ≪≫
      eqToIso (congrArg
        (fun t => (((ChosenModels hS S A.base n).1.2).inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)
        hκeq) ≪≫
      δ₂
  let β (i : I) : y.snd i ≅ z.snd i :=
    let βp := relativeCechSquarePoint_sndIso (hp n W x).some i
    let βd := relativeCechSquarePoint_sndIso (hd n W ((p.app n).hom.app W x)).some i
    let βdn' := relativeCechSquarePoint_sndIso
      ((relativeCechSquareHasPoints_iff.mp hqdn' n W).1 x).some i
    let βq := relativeCechSquarePoint_sndIso (hq n W (((dn').app n).hom.app W x)).some i
    let βchart := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hchart ⟨W⟩)).app
      (x₀.snd i)).symm
    βd ≪≫ (cA.app ⟨W⟩).toFunctor.mapIso βp ≪≫ βchart ≪≫
      ((ℓS.app ⟨W⟩).toFunctor.mapIso βdn').symm ≪≫ βq.symm
  obtain ⟨γ⟩ := iso_of_firstOver_and_snd_isos A.base φ β
  exact eq_of_isomorphic_model_points (eSm n) W u₁ u₂ γ

include hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart
  hAugX hAugS in
/-- Strict Čech maps for the two projections, the common lifts, and the intermediate chart. -/
@[blueprint "relative_dm_cotangent_homotopy_diagram_maps"]
theorem homotopyDiagramMaps_exists
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ModelsFor (DoubleCover A.source.map) Am)
    (Sm : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eSm : ModelsFor (DoubleCover A.base.map) Sm) :
    let DA := ChosenDiagram hX.isAlgebraicStack X A.source
    let DB := ChosenDiagram hX'.isAlgebraicStack X' B.source
    let EA := ChosenDiagram hS S A.base
    let EB := ChosenDiagram hS' S' B.base
    let DM := strictifyRepresentedDiagram (SelfCech (DoubleCover A.source.map)) Am eAm
    let EM := strictifyRepresentedDiagram (SelfCech (DoubleCover A.base.map)) Sm eSm
    ∃ (π₁ π₂ : DM ⟶ DA) (p : DB ⟶ DM)
      (κ₁ κ₂ : EM ⟶ EA) (q : EB ⟶ EM) (d : DM ⟶ EM),
      SquarePoints (𝟙 X.toSchPseudofunctor) (FirstOver A.source.map)
        (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2) eAm π₁ ∧
      SquarePoints (𝟙 X.toSchPseudofunctor) (SecondOver A.source.map)
        (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2) eAm π₂ ∧
      SquarePoints g (LiftOver ℓX A.source.map hℓX1 R1.sourceComm) eAm
        (fun n => (ChosenModels hX'.isAlgebraicStack X' B.source n).1.2) p ∧
      pn1 = p ≫ π₁ ∧ pn2 = p ≫ π₂ ∧
      qn1 = q ≫ κ₁ ∧ qn2 = q ≫ κ₂ ∧
      π₁ ≫ dn = d ≫ κ₁ ∧ π₂ ≫ dn = d ≫ κ₂ ∧ p ≫ d = dn' ≫ q ∧
      π₁ = jSrc ≫ semiSimplexDoubleMap₁ _ ∧ π₂ = jSrc ≫ semiSimplexDoubleMap₂ _ ∧
      κ₁ = jBase ≫ semiSimplexDoubleMap₁ _ ∧ κ₂ = jBase ≫ semiSimplexDoubleMap₂ _ ∧
      jSrc ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op dn = d ≫ jBase := by
  intro DA DB EA EB DM EM
  let e_d := chartDoubleCoverIso A cA hcA1
  obtain ⟨π₁, hπ₁⟩ := relativeCechSquareStrictifyMap_exists
    (IdSquare (𝟙 X.toSchPseudofunctor)) (FirstOver A.source.map)
    (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2) eAm
  obtain ⟨π₂, hπ₂⟩ := relativeCechSquareStrictifyMap_exists
    (IdSquare (𝟙 X.toSchPseudofunctor)) (SecondOver A.source.map)
    (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2) eAm
  obtain ⟨p, hp⟩ := relativeCechSquareStrictifyMap_exists (IdSquare g)
    (LiftOver ℓX A.source.map hℓX1 R1.sourceComm) eAm
    (fun n => (ChosenModels hX'.isAlgebraicStack X' B.source n).1.2)
  obtain ⟨κ₁, hκ₁⟩ := relativeCechSquareStrictifyMap_exists
    (IdSquare (𝟙 S.toSchPseudofunctor)) (FirstOver A.base.map)
    (fun n => (ChosenModels hS S A.base n).1.2) eSm
  obtain ⟨κ₂, hκ₂⟩ := relativeCechSquareStrictifyMap_exists
    (IdSquare (𝟙 S.toSchPseudofunctor)) (SecondOver A.base.map)
    (fun n => (ChosenModels hS S A.base n).1.2) eSm
  obtain ⟨q, hq⟩ := relativeCechSquareStrictifyMap_exists (IdSquare h)
    (LiftOver ℓS A.base.map hℓS1 R1.baseComm) eSm
    (fun n => (ChosenModels hS' S' B.base n).1.2)
  obtain ⟨d, hd⟩ := relativeCechSquareStrictifyMap_exists (IdSquare f) e_d eSm eAm
  have hpn1 : pn1 = p ≫ π₁ :=
    homotopy_first_proj hX.isAlgebraicStack hX'.isAlgebraicStack A.source B.source g ℓX
      (SchemeMap R1.sourceMap) hℓX1 R1.sourceComm
      (sourceMap_squarePoints hX.isAlgebraicStack hX'.isAlgebraicStack A.source B.source g
        R1.sourceMap R1.sourceComm) hπ₁ hp
  have hpn2 : pn2 = p ≫ π₂ :=
    homotopy_second_proj hX.isAlgebraicStack hX'.isAlgebraicStack A.source B.source g ℓX
      (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) hℓX1 hℓX2
      R1.sourceComm R2.sourceComm hAugX
      (sourceMap_squarePoints hX.isAlgebraicStack hX'.isAlgebraicStack A.source B.source g
        R2.sourceMap R2.sourceComm) hπ₂ hp
  have hqn1 : qn1 = q ≫ κ₁ :=
    homotopy_first_proj hS hS' A.base B.base h ℓS
      (SchemeMap R1.baseMap) hℓS1 R1.baseComm
      (sourceMap_squarePoints hS hS' A.base B.base h R1.baseMap R1.baseComm) hκ₁ hq
  have hqn2 : qn2 = q ≫ κ₂ :=
    homotopy_second_proj hS hS' A.base B.base h ℓS
      (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) hℓS1 hℓS2
      R1.baseComm R2.baseComm hAugS
      (sourceMap_squarePoints hS hS' A.base B.base h R2.baseMap R2.baseComm) hκ₂ hq
  have hchart1 : π₁ ≫ dn = d ≫ κ₁ :=
    chart_square_factorization hX hS A cA
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
      hcA1 (FirstOver A.source.map) (FirstOver A.base.map) e_d
      (chart_pasting_first A cA hcA1) hπ₁ hκ₁ hd
  have hchart2 : π₂ ≫ dn = d ≫ κ₂ :=
    chart_square_factorization hX hS A cA
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map)
      hcA2 (SecondOver A.source.map) (SecondOver A.base.map) e_d
      (chart_pasting_second A cA hcA1 hcA2 hcAcompat) hπ₂ hκ₂ hd
  have hpaste : p ≫ d = dn' ≫ q :=
    homotopy_paste_square hX hX' hS hS' R1 ℓX ℓS hℓX1 hℓS1 cA hcA1 hchart
      hp hκ₁ hq hd hpn1 hqn1 hchart1
  have hsrc₁ : π₁ = jSrc ≫ semiSimplexDoubleMap₁ _ := by
    apply NatTrans.ext
    funext n
    rw [NatTrans.comp_app, semiSimplexDoubleMap₁_app]
    exact relativeCechPairDoubleMap_proj_eq A.source.map eAm
      (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2) false
      semiSimplexDoubleTheta₁ semiSimplexDoubleIdx_symm_theta₁
      (fun k W y => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare (𝟙 X.toSchPseudofunctor)) (FirstOver A.source.map) (Fin k) W y)
      (fun k h W y => relativeCechPair_first A.source.map k h W y)
      π₁ (fun n W x => hπ₁ n W x) n
  have hsrc₂ : π₂ = jSrc ≫ semiSimplexDoubleMap₂ _ := by
    apply NatTrans.ext
    funext n
    rw [NatTrans.comp_app, semiSimplexDoubleMap₂_app]
    exact relativeCechPairDoubleMap_proj_eq A.source.map eAm
      (fun n => (ChosenModels hX.isAlgebraicStack X A.source n).1.2) true
      semiSimplexDoubleTheta₂ semiSimplexDoubleIdx_symm_theta₂
      (fun k W y => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare (𝟙 X.toSchPseudofunctor)) (SecondOver A.source.map) (Fin k) W y)
      (fun k h W y => relativeCechPair_second A.source.map k h W y)
      π₂ (fun n W x => hπ₂ n W x) n
  have hbase₁ : κ₁ = jBase ≫ semiSimplexDoubleMap₁ _ := by
    apply NatTrans.ext
    funext n
    rw [NatTrans.comp_app, semiSimplexDoubleMap₁_app]
    exact relativeCechPairDoubleMap_proj_eq A.base.map eSm
      (fun n => (ChosenModels hS S A.base n).1.2) false
      semiSimplexDoubleTheta₁ semiSimplexDoubleIdx_symm_theta₁
      (fun k W y => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare (𝟙 S.toSchPseudofunctor)) (FirstOver A.base.map) (Fin k) W y)
      (fun k h W y => relativeCechPair_first A.base.map k h W y)
      κ₁ (fun n W x => hκ₁ n W x) n
  have hbase₂ : κ₂ = jBase ≫ semiSimplexDoubleMap₂ _ := by
    apply NatTrans.ext
    funext n
    rw [NatTrans.comp_app, semiSimplexDoubleMap₂_app]
    exact relativeCechPairDoubleMap_proj_eq A.base.map eSm
      (fun n => (ChosenModels hS S A.base n).1.2) true
      semiSimplexDoubleTheta₂ semiSimplexDoubleIdx_symm_theta₂
      (fun k W y => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare (𝟙 S.toSchPseudofunctor)) (SecondOver A.base.map) (Fin k) W y)
      (fun k h W y => relativeCechPair_second A.base.map k h W y)
      κ₂ (fun n W x => hκ₂ n W x) n
  have hdouble : jSrc ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op dn = d ≫ jBase :=
    chart_double_square hX hS A cA hcA1
      (fun k hXthin hSthin W y =>
        chart_pair_point A cA hcA1 hcA2 hcAcompat k hXthin hSthin W y) hd
  exact ⟨π₁, π₂, p, κ₁, κ₂, q, d, fun n W x => hπ₁ n W x, fun n W x => hπ₂ n W x,
    fun n W x => hp n W x, hpn1, hpn2, hqn1, hqn2, hchart1, hchart2, hpaste,
    hsrc₁, hsrc₂, hbase₁, hbase₂, hdouble⟩

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
