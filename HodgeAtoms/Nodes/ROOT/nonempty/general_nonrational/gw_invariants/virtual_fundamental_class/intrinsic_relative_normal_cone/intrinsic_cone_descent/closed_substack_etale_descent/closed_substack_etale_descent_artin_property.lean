module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

private theorem closedSubstack_artin_subScheme {V : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {M N : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩} (p q : M ⟶ N) : p = q := by
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  rfl

private def closedSubstack_artin_mapPullback {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {U T : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((a ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor
        ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor :=
  let ι := (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects);
  { obj := fun c => ⟨c.fst, c.snd, (ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
    map := fun k => ⟨k.fst, k.snd,
      (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _).symm.trans
        ((congrArg (ι.app ⟨b⟩).toFunctor.map k.w).trans
          (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _))⟩ }

private def closedSubstack_artin_invPullback {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {U T : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback ((a ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor
        ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  let ι := (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects);
  let hff : ((ι.app ⟨b⟩).toFunctor).FullyFaithful := CategoryTheory.ObjectProperty.fullyFaithfulι (D.objects.prop ⟨b⟩);
  { obj := fun c => ⟨c.fst, c.snd, hff.preimageIso c.iso⟩
    map := fun k => ⟨k.fst, k.snd, hff.map_injective (by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      simpa [CategoryTheory.Functor.FullyFaithful.preimageIso] using k.w)⟩ }

private def closedSubstack_artin_pbEquiv {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {U T : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
      CategoricalPullback ((a ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor
        ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor :=
  let ι := (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects);
  let hff : ((ι.app ⟨b⟩).toFunctor).FullyFaithful := CategoryTheory.ObjectProperty.fullyFaithfulι (D.objects.prop ⟨b⟩);
  { functor := closedSubstack_artin_mapPullback D a t b
    inverse := closedSubstack_artin_invPullback D a t b
    unitIso := NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      change (a.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (hff.preimageIso ((ι.app ⟨b⟩).toFunctor.mapIso c.iso)).hom =
        c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
      exact hff.preimage_map c.iso.hom)) (by
      intro c₁ c₂ k
      apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _)
    counitIso := NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      change ((a ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom =
        ((ι.app ⟨b⟩).toFunctor.mapIso (hff.preimageIso c.iso)).hom ≫
          ((t ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact (hff.map_preimage c.iso.hom).symm.trans (Category.comp_id _).symm)) (by
      intro c₁ c₂ k
      apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _) }

private theorem closedSubstack_artin_compNatHom
    {F G : SchPseudofunctor.{u}} (P : G.ObjectProperty) [P.IsClosedUnderMapObj]
    (a : F ⟶ P.fullsubcategory)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : F.obj ⟨b⟩) :
    ((a ≫ P.ι).naturality u.toLoc).hom.toNatTrans.app x =
      ((P.ι).app ⟨b'⟩).toFunctor.map
        ((a.naturality u.toLoc).hom.toNatTrans.app x) := by
  have h := Pseudofunctor.StrongTrans.comp_naturality_hom_app a P.ι u.toLoc x
  refine h.trans ?_
  exact Category.comp_id _

private theorem closedSubstack_artin_compNatInv
    {F G : SchPseudofunctor.{u}} (P : G.ObjectProperty) [P.IsClosedUnderMapObj]
    (a : F ⟶ P.fullsubcategory)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : F.obj ⟨b⟩) :
    ((a ≫ P.ι).naturality u.toLoc).inv.toNatTrans.app x =
      ((P.ι).app ⟨b'⟩).toFunctor.map
        ((a.naturality u.toLoc).inv.toNatTrans.app x) := by
  have h2' : (a.naturality u.toLoc).hom.toNatTrans.app x ≫
      (a.naturality u.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
    congrArg (fun η => η.toNatTrans.app x) (a.naturality u.toLoc).hom_inv_id
  let e := (Cat.Hom.toNatIso ((a ≫ P.ι).naturality u.toLoc)).app x
  have hcomp : e.hom ≫ ((P.ι).app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).inv.toNatTrans.app x) = 𝟙 _ := by
    change ((a ≫ P.ι).naturality u.toLoc).hom.toNatTrans.app x ≫ _ = 𝟙 _
    rw [closedSubstack_artin_compNatHom P a u x]
    exact (CategoryTheory.Functor.map_comp ((P.ι).app ⟨b'⟩).toFunctor _ _).symm.trans
      ((congrArg ((P.ι).app ⟨b'⟩).toFunctor.map h2').trans
        (CategoryTheory.Functor.map_id ((P.ι).app ⟨b'⟩).toFunctor _))
  exact (Category.comp_id e.inv).symm.trans
    ((congrArg (e.inv ≫ ·) hcomp).symm.trans
      ((Category.assoc e.inv e.hom _).symm.trans
        ((congrArg (· ≫ _) e.inv_hom_id).trans (Category.id_comp _))))

private theorem closedSubstack_artin_twoFibreMapEq
    {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
      (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
        (G.map u.toLoc).toFunctor.map c.iso.hom ≫
        (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
  rfl

private def closedSubstack_artin_mapNat {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {U T : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u ⋙ closedSubstack_artin_mapPullback D a t b' ≅
      closedSubstack_artin_mapPullback D a t b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects))
          (t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) u := by
  letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
  refine NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
  · change ((a ≫ D.objects.ι).app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ D.objects.ι) (t ≫ D.objects.ι) u).obj ((closedSubstack_artin_mapPullback D a t b).obj c)).iso.hom =
      ((D.objects.ι).app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u).obj c).iso.hom) ≫
        ((t ≫ D.objects.ι).app ⟨b'⟩).toFunctor.map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    refine Eq.trans ?_ (Category.comp_id _).symm
    rw [closedSubstack_artin_twoFibreMapEq (a ≫ D.objects.ι) (t ≫ D.objects.ι) u ((closedSubstack_artin_mapPullback D a t b).obj c), closedSubstack_artin_twoFibreMapEq a t u c,
      closedSubstack_artin_compNatHom (P := D.objects) (a := a),
      closedSubstack_artin_compNatInv (P := D.objects) (a := t)]
    exact ((CategoryTheory.Functor.map_comp ((D.objects.ι).app ⟨b'⟩).toFunctor _ _).trans
      (congrArg _ (CategoryTheory.Functor.map_comp ((D.objects.ι).app ⟨b'⟩).toFunctor _ _))).symm
  · intro c₁ c₂ k
    apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _

private def closedSubstack_artin_invNat {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {U T : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects))
        (t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) u ⋙
        closedSubstack_artin_invPullback D a t b' ≅
      closedSubstack_artin_invPullback D a t b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u :=
  (CategoryTheory.Functor.leftUnitor _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (closedSubstack_artin_pbEquiv D a t b).counitIso.symm _ ≪≫
    CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (closedSubstack_artin_invPullback D a t b)
      ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight (closedSubstack_artin_mapNat D a t u).symm (closedSubstack_artin_invPullback D a t b') ≪≫
        CategoryTheory.Functor.associator _ _ _ ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u) (closedSubstack_artin_pbEquiv D a t b').unitIso.symm ≪≫
        CategoryTheory.Functor.rightUnitor _)

private theorem closedSubstack_artin_diagonal {Z : StackInGroupoids.{u}}
    (hZ : IsAlgebraicStack Z) (D : ClosedSubstack Z) :
    ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) D.toStack),
      IsRepresentableWith (fun _ _ _ => True) a := by
  intro S a
  refine ⟨(schemeStack S).isGroupoid, D.toStack.isGroupoid, fun T t => ?_⟩
  letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
  let a' : (schemeStack S).toSchPseudofunctor ⟶ D.objects.fullsubcategory := a
  let t' : (schemeStack T).toSchPseudofunctor ⟶ D.objects.fullsubcategory := t
  obtain ⟨R, -⟩ := (hZ.diagonal S (a' ≫ D.objects.ι)).2.2 T (t' ≫ D.objects.ι)
  exact ⟨{
    space := R.space
    isAlgebraicSpace := R.isAlgebraicSpace
    equiv := fun b => R.equiv b ⋙ closedSubstack_artin_invPullback D a' t' b
    isEquivalence := fun b =>
      haveI := R.isEquivalence b
      ((R.equiv b).asEquivalence.trans
        (closedSubstack_artin_pbEquiv D a' t' b).symm).isEquivalence_functor
    naturality := fun u =>
      (CategoryTheory.Functor.associator _ _ _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight (R.naturality u)
          (closedSubstack_artin_invPullback D a' t' _) ≪≫
        CategoryTheory.Functor.associator _ _ _ ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (R.equiv _)
          (closedSubstack_artin_invNat D a' t' u) ≪≫
        (CategoryTheory.Functor.associator _ _ _).symm }, trivial⟩

private theorem closedSubstack_artin_ptEq
    {P : Scheme.{u}ᵒᵖ ⥤ Type u} {b : Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩}
    (h : pt P x = pt P y) : x = y := by
  rcases x with ⟨⟨fx⟩⟩
  rcases y with ⟨⟨fy⟩⟩
  exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (P.obj b)))) h

private theorem closedSubstack_artin_liftMem {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j) :
    ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack U_W).toSchPseudofunctor.obj T),
      D.objects.prop T (((Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.schemeStackMap j) A.map).app T).toFunctor.obj w) := by
  let ι := (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)
  let P : Z.toSchPseudofunctor.ObjectProperty := D.objects
  let _ : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
  let jMap : (schemeStack U_W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap j
  let jA : StackInGroupoids.Hom (schemeStack U_W) Z := jMap ≫ A.map
  rintro ⟨b⟩ ⟨⟨f⟩⟩
  have : (P.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
    D.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨b⟩
  let c := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨e.hom.app b f⟩⟩)
  have hcsnd : c.snd = (jMap.app ⟨b⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (b.unop ⟶ U_W)) from ⟨⟨f⟩⟩) := by
    apply closedSubstack_artin_ptEq
    change R.toBase.app b (e.hom.app b f) = f ≫ j
    have hhe := congrArg (fun η => η.app b f) he
    simpa using hhe
  have hiso : (ι.app ⟨b⟩).toFunctor.obj c.fst ≅
      (jA.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ U_W)) from ⟨⟨f⟩⟩) :=
    c.iso ≪≫ (A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso hcsnd)
  exact (P.prop ⟨b⟩).prop_of_iso hiso c.fst.property

private def closedSubstack_artin_lift {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j) :
    (schemeStack U_W).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory) :=
  D.lift (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.schemeStackMap j) A.map)
    (closedSubstack_artin_liftMem D j R e he)

private def closedSubstack_artin_qObj {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory)) (b : Scheme.{u}ᵒᵖ)
    (d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor
      ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor) :
    CategoricalPullback (((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor
      (A.map.app ⟨b⟩).toFunctor :=
  ⟨(t.app ⟨b⟩).toFunctor.obj d.snd, d.fst, d.iso.symm⟩

private def closedSubstack_artin_rObj {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor}
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory)) (b : Scheme.{u}ᵒᵖ)
    (d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor
      ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor) :
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
  (letI := R.isEquivalence b; (R.equiv b).asEquivalence).inverse.obj
    (closedSubstack_artin_qObj D t b d)

private def closedSubstack_artin_uW {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (_j : U_W ⟶ A.U)
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    (e : yoneda.obj U_W ≅ R.space)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory)) (b : Scheme.{u}ᵒᵖ)
    (d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor
      ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor) :
    (schemeStack U_W).toSchPseudofunctor.obj ⟨b⟩ :=
  ⟨⟨e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d))⟩⟩

private theorem closedSubstack_artin_hj_eq {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory)) (b : Scheme.{u}ᵒᵖ)
    (d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor
      ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor) :
    (((HodgeAtoms.schemeStackMap j : (schemeStack U_W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor).app ⟨b⟩)).toFunctor.obj
        (closedSubstack_artin_uW D j R e t b d) = d.fst := by
  let jMap : (schemeStack U_W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap j
  let E (b : Scheme.{u}ᵒᵖ) := letI := R.isEquivalence b; (R.equiv b).asEquivalence
  apply closedSubstack_artin_ptEq
  change (yoneda.map j).app b (e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d))) = pt (yoneda.obj A.U) d.fst
  have hhe := congrArg (fun η => η.app b (e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d)))) he.symm
  have hinv : e.hom.app b (e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d))) = pt R.space (closedSubstack_artin_rObj D R t b d) :=
    congrArg (fun η => η.app b (pt R.space (closedSubstack_artin_rObj D R t b d))) e.inv_hom_id
  have hcounit : pt (yoneda.obj A.U) ((R.equiv b).obj (closedSubstack_artin_rObj D R t b d)).snd = pt (yoneda.obj A.U) d.fst :=
    hom_eq (yoneda.obj A.U) ((E b).counitIso.app (closedSubstack_artin_qObj D t b d)).hom.snd
  have hmk : (⟨⟨pt R.space (closedSubstack_artin_rObj D R t b d)⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = closedSubstack_artin_rObj D R t b d := by
    rcases closedSubstack_artin_rObj D R t b d with ⟨⟨x⟩⟩
    rfl
  calc (yoneda.map j).app b (e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d)))
      = R.toBase.app b (e.hom.app b (e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d)))) := hhe
    _ = R.toBase.app b (pt R.space (closedSubstack_artin_rObj D R t b d)) := congrArg (R.toBase.app b) hinv
    _ = pt (yoneda.obj A.U) ((R.equiv b).obj (closedSubstack_artin_rObj D R t b d)).snd :=
        congrArg (fun z => pt (yoneda.obj A.U) ((R.equiv b).obj z).snd) hmk
    _ = pt (yoneda.obj A.U) d.fst := hcounit

private def closedSubstack_artin_forward {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback ((closedSubstack_artin_lift D j R e he).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (A.map.app ⟨b⟩).toFunctor
        ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor :=
  let pW := closedSubstack_artin_lift D j R e he;
  let jMap : (schemeStack U_W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap j;
  let ι := (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects);
  { obj := fun c =>
      ⟨(jMap.app ⟨b⟩).toFunctor.obj c.fst, c.snd, (ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
    map := fun k =>
      ⟨(jMap.app ⟨b⟩).toFunctor.map k.fst, k.snd,
        (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _).symm.trans
          ((congrArg (ι.app ⟨b⟩).toFunctor.map k.w).trans
            (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _))⟩
    map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _
    map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _ }

private def closedSubstack_artin_backward {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj;
      CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (A.map.app ⟨b⟩).toFunctor
        ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj;
          CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((closedSubstack_artin_lift D j R e he).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor :=
  letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj;
  let pW := closedSubstack_artin_lift D j R e he;
  let jMap : (schemeStack U_W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap j;
  let ι := CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects;
  let E (b : Scheme.{u}ᵒᵖ) := letI := R.isEquivalence b; (R.equiv b).asEquivalence
  { obj := fun d =>
      ⟨closedSubstack_artin_uW D j R e t b d, d.snd,
        (CategoryTheory.ObjectProperty.fullyFaithfulι (D.objects.prop ⟨b⟩)).preimageIso
        ((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (closedSubstack_artin_hj_eq D j R e he t b d)) ≪≫ d.iso)⟩
    map := fun {d₁ d₂} k =>
      have hkw : (A.map.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom =
          d₁.iso.hom ≫ (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := k.w
      have hq : closedSubstack_artin_qObj D t b d₁ ⟶ closedSubstack_artin_qObj D t b d₂ :=
        { fst := (t.app ⟨b⟩).toFunctor.map k.snd
          snd := k.fst
          w := by
            show (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv =
              d₁.iso.inv ≫ (A.map.app ⟨b⟩).toFunctor.map k.fst
            have h1 : d₁.iso.inv ≫ (d₁.iso.hom ≫ (ι.app ⟨b⟩).toFunctor.map
                ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ d₂.iso.inv =
                (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv :=
              (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d₂.iso.inv)
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) d₁.iso.inv_hom_id).trans (Category.id_comp _))))
            have h2 : d₁.iso.inv ≫ ((A.map.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom) ≫ d₂.iso.inv =
                d₁.iso.inv ≫ (A.map.app ⟨b⟩).toFunctor.map k.fst :=
              congrArg (d₁.iso.inv ≫ ·)
                ((Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) d₂.iso.hom_inv_id).trans (Category.comp_id _)))
            exact h1.symm.trans
              ((congrArg (fun x => d₁.iso.inv ≫ x ≫ d₂.iso.inv) hkw.symm).trans h2) }
      have hr : pt R.space (closedSubstack_artin_rObj D R t b d₁) = pt R.space (closedSubstack_artin_rObj D R t b d₂) :=
        hom_eq R.space ((E b).inverse.map hq)
      have hu : closedSubstack_artin_uW D j R e t b d₁ = closedSubstack_artin_uW D j R e t b d₂ := by
        change (⟨⟨e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d₁))⟩⟩ :
          ULift.{u + 1} (Discrete (b.unop ⟶ U_W))) = ⟨⟨e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d₂))⟩⟩
        rw [hr]
      { fst := eqToHom hu
        snd := k.snd
        w := (CategoryTheory.ObjectProperty.fullyFaithfulι (D.objects.prop ⟨b⟩)).map_injective (by
          dsimp only [CategoryTheory.Functor.FullyFaithful.preimageIso]
          change (A.map.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hu)) ≫
              ((A.map.app ⟨b⟩).toFunctor.map (eqToHom (closedSubstack_artin_hj_eq D j R e he t b d₂)) ≫ d₂.iso.hom) =
            ((A.map.app ⟨b⟩).toFunctor.map (eqToHom (closedSubstack_artin_hj_eq D j R e he t b d₁)) ≫ d₁.iso.hom) ≫
              (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ d₂.iso.hom)
              ((CategoryTheory.Functor.map_comp (A.map.app ⟨b⟩).toFunctor _ _).symm.trans
                ((congrArg (A.map.app ⟨b⟩).toFunctor.map (closedSubstack_artin_subScheme _ _)).trans
                  (CategoryTheory.Functor.map_comp (A.map.app ⟨b⟩).toFunctor _ _)))).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) hkw).trans (Category.assoc _ _ _).symm)))) }
    map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _
    map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _ }

private def closedSubstack_artin_pbEquivW {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback ((closedSubstack_artin_lift D j R e he).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor ≌
      CategoricalPullback (A.map.app ⟨b⟩).toFunctor
        ((t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)).app ⟨b⟩).toFunctor :=
  let pW := closedSubstack_artin_lift D j R e he;
  let jMap : (schemeStack U_W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap j;
  let ι := (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects);
  let hff : ((ι.app ⟨b⟩).toFunctor).FullyFaithful := CategoryTheory.ObjectProperty.fullyFaithfulι (D.objects.prop ⟨b⟩);
  let E (b : Scheme.{u}ᵒᵖ) := letI := R.isEquivalence b; (R.equiv b).asEquivalence
  let forward := closedSubstack_artin_forward D j R e he t;
  let backward := closedSubstack_artin_backward D j R e he t;
  { functor := forward b
    inverse := backward b
    unitIso := NatIso.ofComponents (fun c => by
      have hcfst : c.fst = closedSubstack_artin_uW D j R e t b ((forward b).obj c) := by
        rcases c with ⟨⟨⟨f⟩⟩, s, iso⟩
        let d := (forward b).obj ⟨⟨⟨f⟩⟩, s, iso⟩
        let z := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
          ⟨⟨e.hom.app b f⟩⟩)
        have hzsnd : z.snd = d.fst := by
          apply closedSubstack_artin_ptEq
          change R.toBase.app b (e.hom.app b f) = f ≫ j
          have hhe := congrArg (fun η => η.app b f) he
          simpa using hhe
        let m : z ⟶ closedSubstack_artin_qObj D t b d :=
          { fst := hff.preimage
              (z.iso.hom ≫ (A.map.app ⟨b⟩).toFunctor.map (eqToHom hzsnd) ≫
                (ι.app ⟨b⟩).toFunctor.map iso.hom)
            snd := eqToHom hzsnd
            w := by
              show (ι.app ⟨b⟩).toFunctor.map (hff.preimage _) ≫
                  ((ι.app ⟨b⟩).toFunctor.mapIso iso).inv =
                z.iso.hom ≫ (A.map.app ⟨b⟩).toFunctor.map (eqToHom hzsnd)
              exact (congrArg (· ≫ _) (hff.map_preimage _)).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (z.iso.hom ≫ ·)
                    ((Category.assoc _ _ _).trans
                      ((congrArg (_ ≫ ·) ((ι.app ⟨b⟩).toFunctor.mapIso iso).hom_inv_id).trans
                        (Category.comp_id _))))) }
        let m' : (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
            ⟨⟨e.hom.app b f⟩⟩) ⟶ (R.equiv b).obj (closedSubstack_artin_rObj D R t b d) :=
          m ≫ ((E b).counitIso.app (closedSubstack_artin_qObj D t b d)).inv
        have hreq : e.hom.app b f = pt R.space (closedSubstack_artin_rObj D R t b d) :=
          hom_eq R.space ((letI := R.isEquivalence b; (R.equiv b).preimage m'))
        have hfeq : f = e.inv.app b (pt R.space (closedSubstack_artin_rObj D R t b d)) := by
          rw [← hreq]
          exact (congrArg (fun η => η.app b f) e.hom_inv_id).symm
        exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U_W)))) hfeq
      refine CategoricalPullback.mkIso (eqToIso hcfst) (Iso.refl _) ?_
      apply hff.map_injective
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      change (A.map.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
          (ι.app ⟨b⟩).toFunctor.map (hff.preimage
            (X := (pW.app ⟨b⟩).toFunctor.obj (closedSubstack_artin_uW D j R e t b ((forward b).obj c)))
            (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
            (((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (closedSubstack_artin_hj_eq D j R e he t b ((forward b).obj c))) ≪≫
              ((forward b).obj c).iso).hom)) =
        (ι.app ⟨b⟩).toFunctor.map c.iso.hom ≫
          (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 c.snd))
      have hmp := hff.map_preimage
        (X := (pW.app ⟨b⟩).toFunctor.obj (closedSubstack_artin_uW D j R e t b ((forward b).obj c)))
        (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
        (((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (closedSubstack_artin_hj_eq D j R e he t b ((forward b).obj c))) ≪≫
          ((forward b).obj c).iso).hom)
      rw [hmp, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
      change (A.map.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
          ((A.map.app ⟨b⟩).toFunctor.map (eqToHom (closedSubstack_artin_hj_eq D j R e he t b ((forward b).obj c))) ≫
            (ι.app ⟨b⟩).toFunctor.map c.iso.hom) =
        (ι.app ⟨b⟩).toFunctor.map c.iso.hom
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _)
          ((CategoryTheory.Functor.map_comp (A.map.app ⟨b⟩).toFunctor _ _).symm.trans
            ((congrArg (A.map.app ⟨b⟩).toFunctor.map (closedSubstack_artin_subScheme _ _)).trans
              (CategoryTheory.Functor.map_id (A.map.app ⟨b⟩).toFunctor _)))).trans
          (Category.id_comp _))) (by
      intro c₁ c₂ k
      apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _)
    counitIso := NatIso.ofComponents (fun d =>
      CategoricalPullback.mkIso (eqToIso (closedSubstack_artin_hj_eq D j R e he t b d)) (Iso.refl _) (by
        change (A.map.app ⟨b⟩).toFunctor.map (eqToHom (closedSubstack_artin_hj_eq D j R e he t b d)) ≫ d.iso.hom =
          (ι.app ⟨b⟩).toFunctor.map (hff.preimage
            (X := (pW.app ⟨b⟩).toFunctor.obj (closedSubstack_artin_uW D j R e t b d))
            (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
            (((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (closedSubstack_artin_hj_eq D j R e he t b d)) ≪≫ d.iso).hom)) ≫
            ((t ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 d.snd)
        have hmp := hff.map_preimage
          (X := (pW.app ⟨b⟩).toFunctor.obj (closedSubstack_artin_uW D j R e t b d))
          (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
          (((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (closedSubstack_artin_hj_eq D j R e he t b d)) ≪≫ d.iso).hom)
        rw [hmp, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm)) (by
      intro d₁ d₂ k
      apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _) }

private def closedSubstack_artin_forwardNat {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (closedSubstack_artin_lift D j R e he) t u ⋙
        closedSubstack_artin_forward D j R e he t b' ≅
      closedSubstack_artin_forward D j R e he t b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map (t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) u := by
  letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
  let P : Z.toSchPseudofunctor.ObjectProperty := D.objects
  let _ : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
  let pW := closedSubstack_artin_lift D j R e he
  let jMap : (schemeStack U_W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap j
  let jA : StackInGroupoids.Hom (schemeStack U_W) Z := jMap ≫ A.map
  let forward := closedSubstack_artin_forward D j R e he t
  refine NatIso.ofComponents (fun c =>
    CategoricalPullback.mkIso ((Cat.Hom.toNatIso (jMap.naturality u.toLoc)).app c.fst)
      (Iso.refl _) ?_) (by
    intro c₁ c₂ k
    apply CategoricalPullback.hom_ext <;> exact closedSubstack_artin_subScheme _ _)
  change (A.map.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map (t ≫ (D.objects.ι)) u).obj ((forward b).obj c)).iso.hom =
    ((D.objects.ι).app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pW t u).obj c).iso.hom) ≫
      ((t ≫ (D.objects.ι)).app ⟨b'⟩).toFunctor.map (𝟙 _)
  rw [CategoryTheory.Functor.map_id]
  refine Eq.trans ?_ (Category.comp_id _).symm
  have hlift : ((D.objects.ι).app ⟨b'⟩).toFunctor.map ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst) =
      (jA.naturality u.toLoc).hom.toNatTrans.app c.fst :=
    (P.prop ⟨b'⟩).fullyFaithfulι.map_preimage
      (X := (((schemeStack U_W).toSchPseudofunctor.map u.toLoc ≫ pW.app ⟨b'⟩).toFunctor.obj c.fst))
      (Y := ((pW.app ⟨b⟩ ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory).map u.toLoc).toFunctor.obj c.fst))
      ((jA.naturality u.toLoc).hom.toNatTrans.app c.fst)
  have h2 : ((D.objects.ι).app ⟨b'⟩).toFunctor.map ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst) =
      (A.map.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
        (A.map.naturality u.toLoc).hom.toNatTrans.app ((jMap.app ⟨b⟩).toFunctor.obj c.fst) :=
    hlift.trans (Pseudofunctor.StrongTrans.comp_naturality_hom_app jMap A.map u.toLoc c.fst)
  have h3 : ((D.objects.ι).app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
      ((t ≫ (D.objects.ι)).naturality u.toLoc).inv.toNatTrans.app c.snd :=
    (closedSubstack_artin_compNatInv (P := D.objects) (a := t) u c.snd).symm
  rw [closedSubstack_artin_twoFibreMapEq A.map (t ≫ (D.objects.ι)) u ((forward b).obj c), closedSubstack_artin_twoFibreMapEq pW t u c]
  have hrhs : ((D.objects.ι).app ⟨b'⟩).toFunctor.map
      ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
        ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory).map u.toLoc).toFunctor.map c.iso.hom ≫
        (t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
      ((D.objects.ι).app ⟨b'⟩).toFunctor.map ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
        ((D.objects.ι).app ⟨b'⟩).toFunctor.map
          (((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory).map u.toLoc).toFunctor.map c.iso.hom) ≫
        ((D.objects.ι).app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) :=
    (CategoryTheory.Functor.map_comp ((D.objects.ι).app ⟨b'⟩).toFunctor _ _).trans
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp ((D.objects.ι).app ⟨b'⟩).toFunctor _ _))
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h2.symm).trans
      (congrArg (fun x =>
        ((D.objects.ι).app ⟨b'⟩).toFunctor.map ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
          ((D.objects.ι).app ⟨b'⟩).toFunctor.map
            (((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory).map u.toLoc).toFunctor.map c.iso.hom) ≫ x)
        h3.symm))).trans hrhs.symm

private def closedSubstack_artin_backwardNat {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; D.objects.fullsubcategory))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map (t ≫ (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) u ⋙
        closedSubstack_artin_backward D j R e he t b' ≅
      closedSubstack_artin_backward D j R e he t b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (closedSubstack_artin_lift D j R e he) t u :=
    (CategoryTheory.Functor.leftUnitor _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight (closedSubstack_artin_pbEquivW D j R e he t _).counitIso.symm _ ≪≫
      CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft (closedSubstack_artin_backward D j R e he t _)
        ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (closedSubstack_artin_forwardNat D j R e he t u).symm (closedSubstack_artin_backward D j R e he t _) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (closedSubstack_artin_lift D j R e he) t u)
            (closedSubstack_artin_pbEquivW D j R e he t _).unitIso.symm ≪≫
          CategoryTheory.Functor.rightUnitor _)

private theorem closedSubstack_artin_rep_transport {Z : StackInGroupoids.{u}} (D : ClosedSubstack Z)
    {A : SmoothAtlas Z.toSchPseudofunctor} {U_W : Scheme.{u}} (j : U_W ⟶ A.U)
    (R : SpaceRep ((letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj; CategoryTheory.Pseudofunctor.ObjectProperty.ι D.objects)) A.map)
    (e : yoneda.obj U_W ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map j)
    {Q : BaseHomProperty.{u}} :
    IsRepresentableWith Q A.map →
    IsRepresentableWith Q (closedSubstack_artin_lift D j R e he) := by
  intro hQ
  refine ⟨(schemeStack U_W).isGroupoid, D.toStack.isGroupoid, fun T t => ?_⟩
  letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
  let t' : (schemeStack T).toSchPseudofunctor ⟶ D.objects.fullsubcategory := t
  let pW := closedSubstack_artin_lift D j R e he
  let backward := closedSubstack_artin_backward D j R e he t
  let pbEquivW := closedSubstack_artin_pbEquivW D j R e he t
  let hBackwardNat := fun {b b'} (u : b ⟶ b') =>
    closedSubstack_artin_backwardNat D j R e he t u
  obtain ⟨RA, hRA⟩ := hQ.2.2 T (t' ≫ D.objects.ι)
  let SW : SpaceRep pW t :=
    { space := RA.space
      isAlgebraicSpace := RA.isAlgebraicSpace
      equiv := fun b => RA.equiv b ⋙ backward b
      isEquivalence := fun b =>
        letI := RA.isEquivalence b
        ((RA.equiv b).asEquivalence.trans (pbEquivW b).symm).isEquivalence_functor
      naturality := fun u =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (RA.naturality u) (backward _) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (RA.equiv _) (hBackwardNat u) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }
  have hbase : SW.toBase = RA.toBase := by
    ext b x
    rfl
  exact ⟨SW, hbase.symm ▸ hRA⟩

private theorem closedSubstack_artin_smoothAtlas {Z : StackInGroupoids.{u}} (hZ : IsAlgebraicStack Z)
    (D : ClosedSubstack Z) :
    Nonempty (SmoothAtlas D.toStack.toSchPseudofunctor) := by
  obtain ⟨A⟩ := hZ.nonempty_smoothAtlas
  obtain ⟨R, hRclosed⟩ := D.isClosedImmersion.2.2 A.U A.map
  have hrep_scheme : ∃ (U_W : Scheme.{u}) (j : U_W ⟶ A.U)
      (e : yoneda.obj U_W ≅ R.space), e.hom ≫ R.toBase = yoneda.map j := by
    obtain ⟨U_W, j, fst, hpb⟩ := hRclosed.1 (𝟙 (yoneda.obj A.U))
    have hfst : IsIso fst := hpb.isIso_fst_of_isIso
    refine ⟨U_W, j, asIso fst, ?_⟩
    simpa [asIso_hom] using hpb.w
  obtain ⟨U_W, j, e, he⟩ := hrep_scheme
  exact ⟨⟨U_W, closedSubstack_artin_lift D j R e he,
    closedSubstack_artin_rep_transport (A := A) (U_W := U_W) D j R e he A.isSmooth,
    closedSubstack_artin_rep_transport (A := A) (U_W := U_W) D j R e he A.isSurjective⟩⟩

set_option maxRecDepth 2048 in
@[blueprint "closed_substack_etale_descent_artin_property"]
theorem closedSubstack_etale_descent_artin_property
    {Z : StackInGroupoids.{u}} (hZ : IsAlgebraicStack Z) :
    let inclusion : ∀ {W : StackInGroupoids.{u}} (D : ClosedSubstack W),
        D.toStack.toSchPseudofunctor ⟶ W.toSchPseudofunctor := fun {W} D ↦
      let P : W.toSchPseudofunctor.ObjectProperty := D.objects
      letI : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
      P.ι
    ∀ D : ClosedSubstack Z, IsAlgebraicStack D.toStack ∧
      HodgeAtoms.Stack.IsClosedImmersion (inclusion D) := by
  intro _inclusion D
  refine ⟨?_, D.isClosedImmersion⟩
  exact ⟨closedSubstack_artin_diagonal hZ D, closedSubstack_artin_smoothAtlas hZ D⟩

end HodgeAtoms.IntrinsicConeDescent
