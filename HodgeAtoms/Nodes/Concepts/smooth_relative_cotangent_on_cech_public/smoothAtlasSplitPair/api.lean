module

public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
import all HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.finite_wide_pullback_smooth_presentations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace IsAlgebraicSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a representable smooth morphism along an arbitrary morphism of
groupoid-valued pseudofunctors is representable smooth. -/
private theorem isRepresentableSmooth_twoFiberProduct_fst {X Y Y' : SchPseudofunctor.{u}}
    {f : X.StrongTrans Y} (hf : IsRepresentableWith (HoldsViaSome @Smooth) f)
    (hY' : IsGroupoidValued Y') (g : Y'.StrongTrans Y) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f) := by
  obtain ⟨hX, _, ht⟩ := (isRepresentableWith_iff _).mp hf
  refine (isRepresentableWith_iff _).mpr ⟨?_, hY', fun T t => ?_⟩
  · intro T
    refine ⟨fun {x y} k => ?_⟩
    exact (CategoricalPullback.isIso_iff _ _ k).mpr
      ⟨(hY' T).all_isIso k.fst, (hX T).all_isIso k.snd⟩
  · obtain ⟨R, hR⟩ := ht T (t.vcomp g)
    let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f
    let s := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} π t
    let p := TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f t
    let r := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (t.vcomp g) f
    let σ := s ≫ p ≫ r
    let _ : ∀ b, (σ.app b).toFunctor.IsEquivalence := fun b =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ (s.app b).toFunctor
        ((p.app b).toFunctor ⋙ (r.app b).toFunctor)
        (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} π t b)
        (@Functor.isEquivalence_trans _ _ _ _ _ _ (p.app b).toFunctor (r.app b).toFunctor
          (TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u}
            g f t b)
          (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} (t.vcomp g) f b))
    let e := σ.equivalenceOfIsEquivalence
    let R' : SpaceRep π t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ (e.inv.app ⟨b⟩).toFunctor
        isEquivalence := fun b => by
          have := R.isEquivalence b
          have : (e.inv.app ⟨b⟩).toFunctor.IsEquivalence := by
            rw [σ.equivalenceOfIsEquivalence_inv_app]
            exact (σ.app ⟨b⟩).toFunctor.asEquivalence.isEquivalence_inverse
          exact Functor.isEquivalence_trans _ _
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) _ ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (Cat.Hom.toNatIso (e.inv.naturality u.toLoc)) ≪≫
            (Functor.associator _ _ _).symm }
    have hbase : R'.toBase = R.toBase := by
      ext b x
      have k : (σ.app ⟨b⟩).toFunctor.obj (R'.objOf x) ⟶ R.objOf x :=
        (e.counit.hom.as.app ⟨b⟩).toNatTrans.app (R.objOf x)
      have kt : (R'.objOf x).snd ⟶ (R.objOf x).snd := k.snd
      exact (R'.toBase_app b x).trans
        ((Pseudofunctor.ofPresheaf.eq_of_hom kt).trans (R.toBase_app b x).symm)
    exact ⟨R', hbase.symm ▸ hR⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a 2-cartesian square `P` over `f` and `g`, if `g` is representable smooth then `P.fst`
is representable smooth. -/
private theorem twoCartesianSquare_fst_isRepresentableSmooth
    {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    (P : TwoCartesianSquare f g)
    (hg : IsRepresentableWith (HoldsViaSome @Smooth) g) :
    IsRepresentableWith (HoldsViaSome @Smooth) P.fst := by
  let L : P.apex ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g P.fst P.snd P.comm
  have hL : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (L.app b).toFunctor.IsEquivalence := by
    rintro ⟨b⟩
    let G := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor (P.apex.obj ⟨b⟩)).obj
      { fst := (P.fst.app ⟨b⟩).toFunctor
        snd := (P.snd.app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm ⟨b⟩) }
    have hG : G.IsEquivalence := P.isEquivalence b
    let eG : G ≅ (L.app ⟨b⟩).toFunctor :=
      NatIso.ofComponents (fun x =>
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (f.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (P.comm.hom.as.app ⟨b⟩).toNatTrans.app x =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm ⟨b⟩)).app x).hom ≫
              (g.app ⟨b⟩).toFunctor.map (𝟙 _)
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
            CategoryTheory.Functor.map_id, Category.id_comp]
          exact (Category.comp_id _).symm))
        (fun m => by
          apply CategoricalPullback.hom_ext <;>
            exact (Category.comp_id _).trans (Category.id_comp _).symm)
    exact Functor.isEquivalence_of_iso eG
  let e : Bicategory.Equivalence P.apex (TauCeti.Stack.twoFiberProduct.{u + 1, u} f g) :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ L hL
  have hfst : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
    isRepresentableSmooth_twoFiberProduct_fst hg P.isGroupoidValued_source f
  have hcomp : IsRepresentableWith (HoldsViaSome @Smooth)
      (L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
    IsRepresentableWith.comp_equivalence e hfst
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f g P.fst P.snd P.comm) hcomp

set_option backward.isDefEq.respectTransparency false in
/-- Coordinate projection from `relativeCechLevel I h aS.map` to `twoFibreProductStack h aS.map`. -/
private def relativeCechLevelEval {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (aS : SmoothAtlas S.toSchPseudofunctor)
    (I : Type) (i : I) :
    relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map ⟶
      (twoFibreProductStack h aS.map).toSchPseudofunctor where
  app W := Functor.toCatHom
    { obj z :=
        ⟨z.fst, z.snd i,
          ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i, congrFun z.iso.inv_hom_id i⟩⟩
      map m := ⟨m.fst, m.snd i, congrFun m.w i⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  naturality {W W'} f :=
    Cat.Hom.isoMk (NatIso.ofComponents (fun z =>
      let z' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} h aS.map).obj W :=
        ⟨z.fst, z.snd i,
          ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i, congrFun z.iso.inv_hom_id i⟩⟩
      CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        rcases W with ⟨W⟩
        rcases W' with ⟨W'⟩
        rcases f with ⟨f⟩
        have h1 := congrFun (twoFibreProduct_map_obj_iso_hom.{u, u + 1}
          (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
          (relativeCechPowerHom I aS.map) f z) i
        have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} h aS.map f z'
        have hdiag : (((h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor).naturality f.toLoc).hom.toNatTrans.app z.fst) i =
            (h.naturality f.toLoc).hom.toNatTrans.app z.fst := by
          simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
            relativeCechPowerDiagonal, Iso.refl_hom]
          change (h.naturality f.toLoc).hom.toNatTrans.app z.fst ≫ 𝟙 _ = _
          exact Category.comp_id _
        change (h.app ⟨W'⟩).toFunctor.map (𝟙 _) ≫
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} h aS.map).map f.toLoc).toFunctor.obj z').iso.hom =
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
            (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
            (relativeCechPowerHom I aS.map)).map f.toLoc).toFunctor.obj z).iso.hom i ≫
            (aS.map.app ⟨W'⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
        erw [Category.comp_id, h1, h2]
        change (h.naturality f.toLoc).hom.toNatTrans.app z.fst ≫
            (S.toSchPseudofunctor.map f.toLoc).toFunctor.map (z.iso.hom i) ≫
            (aS.map.naturality f.toLoc).inv.toNatTrans.app (z.snd i) =
          (((h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor).naturality f.toLoc).hom.toNatTrans.app z.fst) i ≫
            (S.toSchPseudofunctor.map f.toLoc).toFunctor.map (z.iso.hom i) ≫
            (aS.map.naturality f.toLoc).inv.toNatTrans.app (z.snd i)
        rw [hdiag]))
      (fun m => by
        apply CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact Discrete.hom_eq))
  naturality_naturality {a b u v} η := by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 u := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    ext z
    apply CategoricalPullback.hom_ext
    · simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
        Cat.Hom₂.id_app, Functor.toCatHom_toFunctor, CategoryTheory.Functor.map_id]
      rfl
    · exact Discrete.hom_eq
  naturality_id a := by
    ext z
    apply CategoricalPullback.hom_ext
    · simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
        Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl,
        Functor.toCatHom_toFunctor, Category.comp_id]
      exact Category.id_comp _
    · exact Discrete.hom_eq
  naturality_comp f g := by
    ext z
    apply CategoricalPullback.hom_ext
    · simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
        Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
        Functor.toCatHom_toFunctor, Category.id_comp, Category.comp_id]
      have hcomp_eq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (m : X ⟶ Y)
          (e₁ : X ⟶ X) (e₂ : Y ⟶ Y) (e₃ : Y ⟶ Y),
          e₁ = 𝟙 X → e₂ = 𝟙 Y → e₃ = 𝟙 Y → e₁ ≫ m = m ≫ (e₂ ≫ e₃) := by
        rintro _ _ _ _ m _ _ _ rfl rfl rfl
        simp only [Category.id_comp, Category.comp_id]
      refine hcomp_eq _ _ _ _ rfl rfl ?_
      exact CategoryTheory.Functor.map_id (B.toSchPseudofunctor.map g).toFunctor _
    · exact Discrete.hom_eq

/-- Cancellation of the two coordinate changes in a pullback square. -/
private theorem smoothAtlas_glue_coordinate
    {A D E : Type (u+1)} [Category.{u} A] [Category.{u} D] [Category.{u} E]
    (F : A ⥤ E) (G : D ⥤ E)
    {a b c : A} {d e f : D}
    (v : a ⟶ b) (w : b ⟶ a) (l : b ⟶ c) (m : c ⟶ b)
    (r : d ⟶ e) (s : e ⟶ d) (t : d ⟶ f)
    (x : F.obj a ⟶ G.obj f) (y : F.obj b ⟶ G.obj d)
    (hv : v ≫ w = 𝟙 a) (hl : l ≫ m = 𝟙 b) (hr : r ≫ s = 𝟙 d)
    (hs : F.map w ≫ x = y ≫ G.map t) :
    F.map (𝟙 a) ≫ x =
      (F.map (v ≫ l) ≫ (F.map m ≫ y ≫ G.map r)) ≫ G.map (s ≫ t) := by
  rw [F.map_id, Category.id_comp]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc (F.map l), ← F.map_comp, hl, F.map_id, Category.id_comp,
    ← Category.assoc (G.map r), ← G.map_comp, hr, G.map_id, Category.id_comp,
    ← hs, ← Category.assoc, ← F.map_comp, hv, F.map_id, Category.id_comp]

section
variable {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
    (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
    (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k)
    (hcomm : smoothAtlasLiftCell h aS aB k r eB eS = comm)
    (I : Type) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor ⟶ relativeCechLevel.{u+1,u,u,u+1} I h aS.map)

set_option backward.isDefEq.respectTransparency false in
private def smoothAtlasCoordinateProject {b : Scheme.{u}ᵒᵖ} (i : I) (c : (CategoricalPullback ((smoothAtlasLevelMap h aS aB k comm I).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) :
    (CategoricalPullback (r.app ⟨b⟩).toFunctor ((t ≫ relativeCechLevelEval h aS I i).app ⟨b⟩).toFunctor) := by
  have hcommInv (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (comm.inv.as.app W).toNatTrans.app v =
        (h.app W).toFunctor.map ((eB.inv.as.app W).toNatTrans.app v) ≫
          ((r.app W).toFunctor.obj v).iso.hom ≫
          (aS.map.app W).toFunctor.map ((eS.hom.as.app W).toNatTrans.app v) := by
    rw [← hcomm]
    exact smoothAtlasLiftCell_inv_app h aS aB k r eB eS W v
  have heB_hi (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eB.hom.as.app W).toNatTrans.app v ≫ (eB.inv.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eB.hom_inv_id
  have heB_ih (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eB.inv.as.app W).toNatTrans.app v ≫ (eB.hom.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eB.inv_hom_id
  have heS_hi (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eS.hom.as.app W).toNatTrans.app v ≫ (eS.inv.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eS.hom_inv_id
  have heS_ih (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eS.inv.as.app W).toNatTrans.app v ≫ (eS.hom.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eS.inv_hom_id
  exact
    let v := c.fst.snd i
    let eBv : ((r.app ⟨b⟩).toFunctor.obj v).fst ≅ (aB.map.app ⟨b⟩).toFunctor.obj v :=
      { hom := (eB.hom.as.app ⟨b⟩).toNatTrans.app v
        inv := (eB.inv.as.app ⟨b⟩).toNatTrans.app v
        hom_inv_id := heB_hi ⟨b⟩ v
        inv_hom_id := heB_ih ⟨b⟩ v }
    let eSv : ((r.app ⟨b⟩).toFunctor.obj v).snd ≅ ((SchemeMap k).app ⟨b⟩).toFunctor.obj v :=
      { hom := (eS.hom.as.app ⟨b⟩).toNatTrans.app v
        inv := (eS.inv.as.app ⟨b⟩).toNatTrans.app v
        hom_inv_id := heS_hi ⟨b⟩ v
        inv_hom_id := heS_ih ⟨b⟩ v }
    let fIso : c.fst.fst ≅ (aB.map.app ⟨b⟩).toFunctor.obj v :=
      { hom := c.fst.iso.hom i
        inv := c.fst.iso.inv i
        hom_inv_id := congrFun c.fst.iso.hom_inv_id i
        inv_hom_id := congrFun c.fst.iso.inv_hom_id i }
    let cFstIso : c.fst.fst ≅ ((t.app ⟨b⟩).toFunctor.obj c.snd).fst :=
      { hom := c.iso.hom.fst
        inv := c.iso.inv.fst
        hom_inv_id := congrArg (·.fst) c.iso.hom_inv_id
        inv_hom_id := congrArg (·.fst) c.iso.inv_hom_id }
    let cSndIso : ((SchemeMap k).app ⟨b⟩).toFunctor.obj v ≅
        ((t.app ⟨b⟩).toFunctor.obj c.snd).snd i :=
      { hom := c.iso.hom.snd i
        inv := c.iso.inv.snd i
        hom_inv_id := congrFun (congrArg (·.snd) c.iso.hom_inv_id) i
        inv_hom_id := congrFun (congrArg (·.snd) c.iso.inv_hom_id) i }
    { fst := v
      snd := c.snd
      iso := CategoricalPullback.mkIso (eBv ≪≫ fIso.symm ≪≫ cFstIso) (eSv ≪≫ cSndIso) (by
        have hcw := congrFun c.iso.hom.w i
        change (h.app ⟨b⟩).toFunctor.map c.iso.hom.fst ≫
            ((t.app ⟨b⟩).toFunctor.obj c.snd).iso.hom i =
          ((h.app ⟨b⟩).toFunctor.map (c.fst.iso.hom i) ≫
            (comm.inv.as.app ⟨b⟩).toNatTrans.app v) ≫
            (aS.map.app ⟨b⟩).toFunctor.map (c.iso.hom.snd i) at hcw
        change (h.app ⟨b⟩).toFunctor.map
            ((eB.hom.as.app ⟨b⟩).toNatTrans.app v ≫ c.fst.iso.inv i ≫ c.iso.hom.fst) ≫
            ((t.app ⟨b⟩).toFunctor.obj c.snd).iso.hom i =
          ((r.app ⟨b⟩).toFunctor.obj v).iso.hom ≫
            (aS.map.app ⟨b⟩).toFunctor.map
              ((eS.hom.as.app ⟨b⟩).toNatTrans.app v ≫ c.iso.hom.snd i)
        have hfih : c.fst.iso.inv i ≫ c.fst.iso.hom i = 𝟙 _ := congrFun c.fst.iso.inv_hom_id i
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, hcw]
        rw [← Category.assoc ((h.app ⟨b⟩).toFunctor.map (c.fst.iso.inv i)),
          ← Category.assoc ((h.app ⟨b⟩).toFunctor.map (c.fst.iso.inv i)),
          ← CategoryTheory.Functor.map_comp]
        erw [hfih, CategoryTheory.Functor.map_id, Category.id_comp]
        rw [hcommInv ⟨b⟩ v, ← Category.assoc, ← Category.assoc,
          ← CategoryTheory.Functor.map_comp]
        erw [heB_hi ⟨b⟩ v, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]) }

set_option backward.isDefEq.respectTransparency false in
private def smoothAtlasCoordinateMap {b : Scheme.{u}ᵒᵖ} (i : I) {c d : (CategoricalPullback ((smoothAtlasLevelMap h aS aB k comm I).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)} (g : c ⟶ d) : (smoothAtlasCoordinateProject h aS aB k comm r eB eS hcomm I T t i c) ⟶ (smoothAtlasCoordinateProject h aS aB k comm r eB eS hcomm I T t i d) :=
    { fst := g.fst.snd i
      snd := g.snd
      w := by
        apply CategoricalPullback.hom_ext
        · have hnat := (eB.hom.as.app ⟨b⟩).toNatTrans.naturality (g.fst.snd i)
          have hgw := congrArg (·.fst) g.w
          have hfstW := congrFun g.fst.w i
          have hcih : c.fst.iso.inv i ≫ c.fst.iso.hom i = 𝟙 _ := congrFun c.fst.iso.inv_hom_id i
          have hdhi : d.fst.iso.hom i ≫ d.fst.iso.inv i = 𝟙 _ := congrFun d.fst.iso.hom_inv_id i
          change g.fst.fst ≫ d.fst.iso.hom i =
            c.fst.iso.hom i ≫ (aB.map.app ⟨b⟩).toFunctor.map (g.fst.snd i) at hfstW
          have hfstWinv : (aB.map.app ⟨b⟩).toFunctor.map (g.fst.snd i) ≫ d.fst.iso.inv i =
              c.fst.iso.inv i ≫ g.fst.fst := by
            calc
              _ = (c.fst.iso.inv i ≫ c.fst.iso.hom i) ≫
                    (aB.map.app ⟨b⟩).toFunctor.map (g.fst.snd i) ≫ d.fst.iso.inv i := by
                erw [hcih, Category.id_comp]
              _ = c.fst.iso.inv i ≫ (c.fst.iso.hom i ≫
                    (aB.map.app ⟨b⟩).toFunctor.map (g.fst.snd i)) ≫ d.fst.iso.inv i := by
                simp only [Category.assoc]
              _ = c.fst.iso.inv i ≫ (g.fst.fst ≫ d.fst.iso.hom i) ≫ d.fst.iso.inv i := by
                rw [hfstW]
              _ = c.fst.iso.inv i ≫ g.fst.fst := by
                rw [Category.assoc, hdhi]
                erw [Category.comp_id]
          change ((r.app ⟨b⟩).toFunctor.map (g.fst.snd i)).fst ≫
              ((eB.hom.as.app ⟨b⟩).toNatTrans.app (d.fst.snd i) ≫
                d.fst.iso.inv i ≫ d.iso.hom.fst) =
            ((eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
              c.fst.iso.inv i ≫ c.iso.hom.fst) ≫
              ((t.app ⟨b⟩).toFunctor.map g.snd).fst
          change ((r.app ⟨b⟩).toFunctor.map (g.fst.snd i)).fst ≫
              (eB.hom.as.app ⟨b⟩).toNatTrans.app (d.fst.snd i) =
            (eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
              (aB.map.app ⟨b⟩).toFunctor.map (g.fst.snd i) at hnat
          change g.fst.fst ≫ d.iso.hom.fst =
            c.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map g.snd).fst at hgw
          rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc ((aB.map.app ⟨b⟩).toFunctor.map _),
            hfstWinv, Category.assoc, hgw]
          simp only [Category.assoc]
        · exact Discrete.hom_eq }

set_option backward.isDefEq.respectTransparency false in
private theorem smoothAtlasCoordinateGlue (R : ∀ i : I, SpaceRep r (t ≫ relativeCechLevelEval h aS I i))
    {b : Scheme.{u}ᵒᵖ} (c d : (CategoricalPullback ((smoothAtlasLevelMap h aS aB k comm I).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) (e : c.snd = d.snd)
      (hp : ∀ i, (R i).pointOf ((smoothAtlasCoordinateProject h aS aB k comm r eB eS hcomm I T t i c)) = (R i).pointOf ((smoothAtlasCoordinateProject h aS aB k comm r eB eS hcomm I T t i d))) : Nonempty (c ≅ d) := by
  have heB_ih (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eB.inv.as.app W).toNatTrans.app v ≫ (eB.hom.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eB.inv_hom_id
  let a (i : I) := ((R i).pointOf_eq_iff.mp (hp i)).some
  let tIso : (t.app ⟨b⟩).toFunctor.obj c.snd ≅ (t.app ⟨b⟩).toFunctor.obj d.snd :=
    (t.app ⟨b⟩).toFunctor.mapIso (eqToIso e)
  let cFstIso : c.fst.fst ≅ ((t.app ⟨b⟩).toFunctor.obj c.snd).fst :=
    { hom := c.iso.hom.fst
      inv := c.iso.inv.fst
      hom_inv_id := congrArg (·.fst) c.iso.hom_inv_id
      inv_hom_id := congrArg (·.fst) c.iso.inv_hom_id }
  let dFstIso : d.fst.fst ≅ ((t.app ⟨b⟩).toFunctor.obj d.snd).fst :=
    { hom := d.iso.hom.fst
      inv := d.iso.inv.fst
      hom_inv_id := congrArg (·.fst) d.iso.hom_inv_id
      inv_hom_id := congrArg (·.fst) d.iso.inv_hom_id }
  let tFstIso : ((t.app ⟨b⟩).toFunctor.obj c.snd).fst ≅ ((t.app ⟨b⟩).toFunctor.obj d.snd).fst :=
    { hom := tIso.hom.fst
      inv := tIso.inv.fst
      hom_inv_id := congrArg (·.fst) tIso.hom_inv_id
      inv_hom_id := congrArg (·.fst) tIso.inv_hom_id }
  let lB : c.fst.fst ≅ d.fst.fst := cFstIso ≪≫ tFstIso ≪≫ dFstIso.symm
  let lSnd : c.fst.snd ≅ d.fst.snd :=
    { hom := fun i => (a i).hom.fst
      inv := fun i => (a i).inv.fst
      hom_inv_id := funext fun i => congrArg (·.fst) (a i).hom_inv_id
      inv_hom_id := funext fun i => congrArg (·.fst) (a i).inv_hom_id }
  let l : c.fst ≅ d.fst := CategoricalPullback.mkIso lB lSnd (by
    funext i
    have haw := congrArg (·.fst) (a i).hom.w
    have hew : (a i).hom.snd = (eqToIso e).hom := Discrete.hom_eq
    rw [hew] at haw
    have hnat := ((eB.hom.as.app ⟨b⟩).toNatTrans.naturality (a i).hom.fst)
    change ((r.app ⟨b⟩).toFunctor.map (a i).hom.fst).fst ≫
        ((eB.hom.as.app ⟨b⟩).toNatTrans.app (d.fst.snd i) ≫
          d.fst.iso.inv i ≫ d.iso.hom.fst) =
      ((eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
        c.fst.iso.inv i ≫ c.iso.hom.fst) ≫ tIso.hom.fst at haw
    change ((r.app ⟨b⟩).toFunctor.map (a i).hom.fst).fst ≫
        (eB.hom.as.app ⟨b⟩).toNatTrans.app (d.fst.snd i) =
      (eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
        (aB.map.app ⟨b⟩).toFunctor.map (a i).hom.fst at hnat
    rw [← Category.assoc, hnat, Category.assoc] at haw
    have hcancel : (aB.map.app ⟨b⟩).toFunctor.map (a i).hom.fst ≫
        d.fst.iso.inv i ≫ d.iso.hom.fst = c.fst.iso.inv i ≫ c.iso.hom.fst ≫ tIso.hom.fst := by
      calc
        _ = ((eB.inv.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
              (eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i)) ≫
              (aB.map.app ⟨b⟩).toFunctor.map (a i).hom.fst ≫
              d.fst.iso.inv i ≫ d.iso.hom.fst := by
          rw [heB_ih ⟨b⟩ (c.fst.snd i), Category.id_comp]
        _ = (eB.inv.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
              ((eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
              (aB.map.app ⟨b⟩).toFunctor.map (a i).hom.fst ≫
              d.fst.iso.inv i ≫ d.iso.hom.fst) := by
          simp only [Category.assoc]
        _ = (eB.inv.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
              ((eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫
              c.fst.iso.inv i ≫ c.iso.hom.fst) ≫ tIso.hom.fst := by
          rw [haw]
        _ = _ := by
          rw [← Category.assoc ((eB.inv.as.app ⟨b⟩).toNatTrans.app _),
            ← Category.assoc ((eB.inv.as.app ⟨b⟩).toNatTrans.app _),
            heB_ih ⟨b⟩ (c.fst.snd i), Category.id_comp, Category.assoc]
    have hchi : c.fst.iso.hom i ≫ c.fst.iso.inv i = 𝟙 _ := congrFun c.fst.iso.hom_inv_id i
    have hdhi : d.iso.hom.fst ≫ d.iso.inv.fst = 𝟙 _ := congrArg (·.fst) d.iso.hom_inv_id
    have hdih : d.fst.iso.inv i ≫ d.fst.iso.hom i = 𝟙 _ := congrFun d.fst.iso.inv_hom_id i
    change (c.iso.hom.fst ≫ tIso.hom.fst ≫ d.iso.inv.fst) ≫ d.fst.iso.hom i =
      c.fst.iso.hom i ≫ (aB.map.app ⟨b⟩).toFunctor.map (a i).hom.fst
    calc
      (c.iso.hom.fst ≫ tIso.hom.fst ≫ d.iso.inv.fst) ≫ d.fst.iso.hom i
          = (c.fst.iso.hom i ≫ (c.fst.iso.inv i ≫ c.iso.hom.fst ≫ tIso.hom.fst)) ≫
              d.iso.inv.fst ≫ d.fst.iso.hom i := by
        rw [← Category.assoc (c.fst.iso.hom i)]
        erw [hchi, Category.id_comp]
        simp only [Category.assoc]
      _ = (c.fst.iso.hom i ≫ ((aB.map.app ⟨b⟩).toFunctor.map (a i).hom.fst ≫
              d.fst.iso.inv i ≫ d.iso.hom.fst)) ≫
              d.iso.inv.fst ≫ d.fst.iso.hom i := by
        rw [hcancel]
      _ = c.fst.iso.hom i ≫ (aB.map.app ⟨b⟩).toFunctor.map (a i).hom.fst := by
        simp only [Category.assoc]
        rw [← Category.assoc d.iso.hom.fst, hdhi, Category.id_comp, hdih]
        erw [Category.comp_id])
  refine ⟨CategoricalPullback.mkIso l (eqToIso e) ?_⟩
  apply CategoricalPullback.hom_ext
  · have hdih2 : d.iso.inv.fst ≫ d.iso.hom.fst = 𝟙 _ := congrArg (·.fst) d.iso.inv_hom_id
    change (c.iso.hom.fst ≫ tIso.hom.fst ≫ d.iso.inv.fst) ≫ d.iso.hom.fst =
      c.iso.hom.fst ≫ tIso.hom.fst
    rw [Category.assoc, Category.assoc, hdih2]
    exact congrArg (c.iso.hom.fst ≫ ·) (Category.comp_id _)
  · funext i
    exact Discrete.hom_eq

set_option backward.isDefEq.respectTransparency false in
private theorem smoothAtlasCoordinateRestrict {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (i : I) (c : (CategoricalPullback ((smoothAtlasLevelMap h aS aB k comm I).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) :
      Nonempty ((smoothAtlasCoordinateProject h aS aB k comm r eB eS hcomm I T t i ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (smoothAtlasLevelMap h aS aB k comm I) t v).obj c)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r (t ≫ relativeCechLevelEval h aS I i) v).obj ((smoothAtlasCoordinateProject h aS aB k comm r eB eS hcomm I T t i c))) := by
  let tests : I → ((schemeStack T).toSchPseudofunctor ⟶
      (twoFibreProductStack h aS.map).toSchPseudofunctor) :=
    fun i => t ≫ relativeCechLevelEval h aS I i
  let L := smoothAtlasLevelMap h aS aB k comm I
  let C := fun b : Scheme.{u}ᵒᵖ =>
    CategoricalPullback (L.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let pr {b : Scheme.{u}ᵒᵖ} (i : I) (c : C b) := smoothAtlasCoordinateProject h aS aB k comm r eB eS hcomm I T t i c
  refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
  apply CategoricalPullback.hom_ext
  · have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} L t v c
    have h1f := congrArg (·.fst) h1
    have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} r (tests i) v (pr i c)
    have h2f := congrArg (·.fst) h2
    have h3 := congrFun (twoFibreProduct_map_obj_iso_hom.{u, u + 1}
      ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
      (relativeCechPowerHom I aB.map) v c.fst) i
    have h3' : (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
          (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.hom i =
        (B.toSchPseudofunctor.map v.toLoc).toFunctor.map (c.fst.iso.hom i) ≫
          (aB.map.naturality v.toLoc).inv.toNatTrans.app (c.fst.snd i) := by
      change _ = (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (B.toSchPseudofunctor.map v.toLoc).toFunctor.map (c.fst.iso.hom i) ≫
        (aB.map.naturality v.toLoc).inv.toNatTrans.app (c.fst.snd i) at h3
      simpa only [Category.id_comp] using h3
    have haBih : (aB.map.naturality v.toLoc).inv.toNatTrans.app (c.fst.snd i) ≫
        (aB.map.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i) = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app (c.fst.snd i)) (aB.map.naturality v.toLoc).inv_hom_id
    have hchi : c.fst.iso.hom i ≫ c.fst.iso.inv i = 𝟙 _ := congrFun c.fst.iso.hom_inv_id i
    have h3ih : (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
          (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.inv i ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
          (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.hom i = 𝟙 _ :=
      congrFun (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
        (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.inv_hom_id i
    have h3inv : (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
          (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.inv i =
        (aB.map.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i) ≫
          (B.toSchPseudofunctor.map v.toLoc).toFunctor.map (c.fst.iso.inv i) := by
      have hcomp : (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
            ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
            (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.hom i ≫
          ((aB.map.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i) ≫
            (B.toSchPseudofunctor.map v.toLoc).toFunctor.map (c.fst.iso.inv i)) = 𝟙 _ := by
        rw [h3', Category.assoc,
          ← Category.assoc ((aB.map.naturality v.toLoc).inv.toNatTrans.app _)]
        erw [haBih, Category.id_comp, ← CategoryTheory.Functor.map_comp, hchi]
        exact CategoryTheory.Functor.map_id _ _
      calc
        _ = (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
              ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
              (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.inv i ≫
              ((((TauCeti.Stack.twoFiberProduct.{u + 1, u}
                ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
                (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.hom i ≫
                ((aB.map.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i) ≫
                  (B.toSchPseudofunctor.map v.toLoc).toFunctor.map (c.fst.iso.inv i))) := by
          rw [hcomp]; exact (Category.comp_id _).symm
        _ = _ := by
          rw [← Category.assoc]
          erw [h3ih, Category.id_comp]
    have heBnat := congrArg (fun m => m.toNatTrans.app (c.fst.snd i)) (eB.hom.as.naturality v.toLoc)
    have heBnat' :
        (eB.hom.as.app ⟨b'⟩).toNatTrans.app
            (((schemeStack aB.U).toSchPseudofunctor.map v.toLoc).toFunctor.obj (c.fst.snd i)) ≫
          (aB.map.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i) =
        ((r.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i)).fst ≫
          (B.toSchPseudofunctor.map v.toLoc).toFunctor.map
            ((eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i)) := by
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app] at heBnat
      change (eB.hom.as.app ⟨b'⟩).toNatTrans.app _ ≫
          (aB.map.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i) =
        (((r.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i)).fst ≫ 𝟙 _) ≫
          (B.toSchPseudofunctor.map v.toLoc).toFunctor.map
            ((eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i)) at heBnat
      simpa only [Category.comp_id] using heBnat
    have htestInv : (((tests i).naturality v.toLoc).inv.toNatTrans.app c.snd).fst =
        ((t.naturality v.toLoc).inv.toNatTrans.app c.snd).fst := by
      simp only [tests, Pseudofunctor.StrongTrans.comp_naturality_inv_app]
      change 𝟙 _ ≫ ((t.naturality v.toLoc).inv.toNatTrans.app c.snd).fst = _
      exact Category.id_comp _
    have hLnat : ((L.naturality v.toLoc).hom.toNatTrans.app c.fst).fst = 𝟙 _ :=
      smoothAtlasLevelMap_naturality_fst h aS aB k comm I v.toLoc c.fst
    change ((r.app ⟨b'⟩).toFunctor.map (𝟙 _)).fst ≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r (tests i) v).obj (pr i c)).iso.hom).fst =
      ((pr i ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L t v).obj c)).iso.hom).fst ≫
        (((tests i).app ⟨b'⟩).toFunctor.map (𝟙 _)).fst
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id, h2f]
    change ((r.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i)).fst ≫
        (B.toSchPseudofunctor.map v.toLoc).toFunctor.map
          ((eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫ c.fst.iso.inv i ≫ c.iso.hom.fst) ≫
        (((tests i).naturality v.toLoc).inv.toNatTrans.app c.snd).fst =
      (eB.hom.as.app ⟨b'⟩).toNatTrans.app _ ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
          (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.inv i ≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L t v).obj c).iso.hom).fst
    erw [h1f]
    change ((r.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i)).fst ≫
        (B.toSchPseudofunctor.map v.toLoc).toFunctor.map
          ((eB.hom.as.app ⟨b⟩).toNatTrans.app (c.fst.snd i) ≫ c.fst.iso.inv i ≫ c.iso.hom.fst) ≫
        (((tests i).naturality v.toLoc).inv.toNatTrans.app c.snd).fst =
      (eB.hom.as.app ⟨b'⟩).toNatTrans.app _ ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
          (relativeCechPowerHom I aB.map)).map v.toLoc).toFunctor.obj c.fst).iso.inv i ≫
        ((L.naturality v.toLoc).hom.toNatTrans.app c.fst).fst ≫
        (B.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom.fst ≫
        ((t.naturality v.toLoc).inv.toNatTrans.app c.snd).fst
    erw [hLnat, Category.id_comp, h3inv, htestInv]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((r.naturality v.toLoc).hom.toNatTrans.app (c.fst.snd i)).fst,
      ← heBnat', Category.assoc]
    rfl
  · exact Discrete.hom_eq

end

set_option backward.isDefEq.respectTransparency false in
/-- When `comm` admits a smooth atlas lift, the levelwise map `smoothAtlasLevelMap`
on any finite index type `I` is representable by algebraic spaces with smooth projections. -/
private theorem smoothAtlasLevelMap_isRepresentableSmooth {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : ∃ (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
        (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
        (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k),
        smoothAtlasLiftCell h aS aB k r eB eS = comm ∧
        IsRepresentableWith (HoldsViaSome @Smooth) r)
    (I : Type) [Finite I] :
    IsRepresentableWith (HoldsViaSome @Smooth) (smoothAtlasLevelMap h aS aB k comm I) := by
  classical
  obtain ⟨r, eB, eS, hcomm, hrSm⟩ := hlift
  refine (isRepresentableWith_iff _).mpr
    ⟨relativeCechLevel_isGroupoidValued (𝟙 B.toSchPseudofunctor) aB I,
      relativeCechLevel_isGroupoidValued h aS I, fun T t => ?_⟩
  have hcommInv (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (comm.inv.as.app W).toNatTrans.app v =
        (h.app W).toFunctor.map ((eB.inv.as.app W).toNatTrans.app v) ≫
          ((r.app W).toFunctor.obj v).iso.hom ≫
          (aS.map.app W).toFunctor.map ((eS.hom.as.app W).toNatTrans.app v) := by
    rw [← hcomm]
    exact smoothAtlasLiftCell_inv_app h aS aB k r eB eS W v
  have heB_hi (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eB.hom.as.app W).toNatTrans.app v ≫ (eB.inv.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eB.hom_inv_id
  have heB_ih (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eB.inv.as.app W).toNatTrans.app v ≫ (eB.hom.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eB.inv_hom_id
  have heS_hi (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eS.hom.as.app W).toNatTrans.app v ≫ (eS.inv.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eS.hom_inv_id
  have heS_ih (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
      (eS.inv.as.app W).toNatTrans.app v ≫ (eS.hom.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app v) eS.inv_hom_id
  let tests : I → ((schemeStack T).toSchPseudofunctor ⟶
      (twoFibreProductStack h aS.map).toSchPseudofunctor) :=
    fun i => t ≫ relativeCechLevelEval h aS I i
  have hrep : ∀ i : I, ∃ R : SpaceRep r (tests i), HoldsViaSome @Smooth R.toBase :=
    fun i => ((isRepresentableWith_iff _).mp hrSm).2.2 T (tests i)
  let R : ∀ i : I, SpaceRep r (tests i) := fun i => (hrep i).choose
  have hR : ∀ i : I, HoldsViaSome @Smooth (R i).toBase := fun i => (hrep i).choose_spec
  obtain ⟨hWspace, hWsm⟩ := finiteWidePullbackPresentations (P := @Smooth)
    (inferInstance : Smooth (𝟙 T)) (fun i => (R i).space) (fun i => (R i).toBase)
    (fun i => (R i).isAlgebraicSpace) hR
  let W := widePullback (yoneda.obj T) (fun i => (R i).space) (fun i => (R i).toBase)
  let q : W ⟶ yoneda.obj T := WidePullback.base (objs := fun i => (R i).space)
    (fun i => (R i).toBase)
  let π : ∀ i, W ⟶ (R i).space := WidePullback.π (objs := fun i => (R i).space)
    (fun i => (R i).toBase)
  let L := smoothAtlasLevelMap h aS aB k comm I
  let C := fun b : Scheme.{u}ᵒᵖ =>
    CategoricalPullback (L.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let D := fun (b : Scheme.{u}ᵒᵖ) (i : I) =>
    CategoricalPullback (r.app ⟨b⟩).toFunctor ((tests i).app ⟨b⟩).toFunctor
  let pr {b : Scheme.{u}ᵒᵖ} (i : I) (c : C b) : D b i :=
    smoothAtlasCoordinateProject h aS aB k comm r eB eS hcomm I T t i c
  have thin {b : Scheme.{u}ᵒᵖ} (c d : C b) : Subsingleton (c ⟶ d) := by
    refine ⟨fun g₁ g₂ => CategoricalPullback.hom_ext ?_ ?_⟩
    · apply CategoricalPullback.hom_ext
      · have hsnd : g₁.snd = g₂.snd := Discrete.hom_eq
        have hw1 : g₁.fst.fst ≫ d.iso.hom.fst =
            c.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map g₁.snd).fst := congrArg (·.fst) g₁.w
        have hw2 : g₂.fst.fst ≫ d.iso.hom.fst =
            c.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map g₂.snd).fst := congrArg (·.fst) g₂.w
        have hdhi : d.iso.hom.fst ≫ d.iso.inv.fst = 𝟙 _ := congrArg (·.fst) d.iso.hom_inv_id
        calc
          g₁.fst.fst = (g₁.fst.fst ≫ d.iso.hom.fst) ≫ d.iso.inv.fst := by
            rw [Category.assoc, hdhi]; exact (Category.comp_id _).symm
          _ = (g₂.fst.fst ≫ d.iso.hom.fst) ≫ d.iso.inv.fst := by
            rw [hw1, hw2, hsnd]
          _ = g₂.fst.fst := by
            rw [Category.assoc, hdhi]; exact Category.comp_id _
      · funext i
        exact Discrete.hom_eq
    · exact Discrete.hom_eq
  have glue {b : Scheme.{u}ᵒᵖ} (c d : C b) (e : c.snd = d.snd)
      (hp : ∀ i, (R i).pointOf (pr i c) = (R i).pointOf (pr i d)) : Nonempty (c ≅ d) :=
    smoothAtlasCoordinateGlue h aS aB k comm r eB eS hcomm I T t R c d e hp
  let B_eq (b : Scheme.{u}ᵒᵖ) := Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) b
  let obj (b : Scheme.{u}ᵒᵖ) (x : W.obj b) (i : I) : D b i := (R i).objOf ((π i).app b x)
  let sec (b : Scheme.{u}ᵒᵖ) (x : W.obj b) := (B_eq b).symm (q.app b x)
  have es (b : Scheme.{u}ᵒᵖ) (x : W.obj b) (i : I) : (obj b x i).snd = sec b x := by
    apply (B_eq b).injective
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
      ((R i).objOf ((π i).app b x)).snd = (B_eq b) ((B_eq b).symm (q.app b x))
    rw [Equiv.apply_symm_apply, ← SpaceRep.toBase_app]
    have hw : π i ≫ (R i).toBase = q :=
      WidePullback.π_arrow (objs := fun i => (R i).space) (fun i => (R i).toBase) i
    exact congrArg (fun m : W ⟶ yoneda.obj T => m.app b x) hw
  let co (b : Scheme.{u}ᵒᵖ) (x : W.obj b) (i : I) :=
    (obj b x i).iso ≪≫ ((tests i).app ⟨b⟩).toFunctor.mapIso (eqToIso (es b x i))
  let pick (b : Scheme.{u}ᵒᵖ) (x : W.obj b) : C b :=
    let tObj := (t.app ⟨b⟩).toFunctor.obj (sec b x)
    let fstObj : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 B.toSchPseudofunctor) aB.map).obj ⟨b⟩ :=
      { fst := tObj.fst
        snd := fun i => (obj b x i).fst
        iso :=
          { hom := fun i =>
              (co b x i).inv.fst ≫ (eB.hom.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst
            inv := fun i =>
              (eB.inv.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst ≫ (co b x i).hom.fst
            hom_inv_id := funext fun i => by
              change ((co b x i).inv.fst ≫ (eB.hom.as.app ⟨b⟩).toNatTrans.app _) ≫
                ((eB.inv.as.app ⟨b⟩).toNatTrans.app _ ≫ (co b x i).hom.fst) = 𝟙 _
              rw [Category.assoc, ← Category.assoc ((eB.hom.as.app ⟨b⟩).toNatTrans.app _),
                heB_hi ⟨b⟩ _, Category.id_comp]
              exact congrArg (·.fst) (co b x i).inv_hom_id
            inv_hom_id := funext fun i => by
              have hcohi : (co b x i).hom.fst ≫ (co b x i).inv.fst = 𝟙 _ :=
                congrArg (·.fst) (co b x i).hom_inv_id
              change ((eB.inv.as.app ⟨b⟩).toNatTrans.app _ ≫ (co b x i).hom.fst) ≫
                ((co b x i).inv.fst ≫ (eB.hom.as.app ⟨b⟩).toNatTrans.app _) = 𝟙 _
              rw [Category.assoc, ← Category.assoc (co b x i).hom.fst]
              erw [hcohi, Category.id_comp, heB_ih ⟨b⟩ _] } }
    let sndIso : (fun i => ((SchemeMap k).app ⟨b⟩).toFunctor.obj (obj b x i).fst) ≅ tObj.snd :=
      { hom := fun i => (eS.inv.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst ≫ (co b x i).hom.snd
        inv := fun i => (co b x i).inv.snd ≫ (eS.hom.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst
        hom_inv_id := funext fun i => Subsingleton.elim _ _
        inv_hom_id := funext fun i => Subsingleton.elim _ _ }
    { fst := fstObj
      snd := sec b x
      iso := CategoricalPullback.mkIso (Iso.refl tObj.fst) sndIso (by
        funext i
        have hcow := (co b x i).hom.w
        have hcoih : (co b x i).inv.fst ≫ (co b x i).hom.fst = 𝟙 _ :=
          congrArg (·.fst) (co b x i).inv_hom_id
        change (h.app ⟨b⟩).toFunctor.map (co b x i).hom.fst ≫ tObj.iso.hom i =
          ((r.app ⟨b⟩).toFunctor.obj (obj b x i).fst).iso.hom ≫
            (aS.map.app ⟨b⟩).toFunctor.map (co b x i).hom.snd at hcow
        change (h.app ⟨b⟩).toFunctor.map (𝟙 tObj.fst) ≫ tObj.iso.hom i =
          ((h.app ⟨b⟩).toFunctor.map ((co b x i).inv.fst ≫
            (eB.hom.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst) ≫
            (comm.inv.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst) ≫
            (aS.map.app ⟨b⟩).toFunctor.map
              ((eS.inv.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst ≫ (co b x i).hom.snd)
        rw [hcommInv ⟨b⟩ (obj b x i).fst]
        exact smoothAtlas_glue_coordinate (h.app ⟨b⟩).toFunctor (aS.map.app ⟨b⟩).toFunctor
          (co b x i).inv.fst (co b x i).hom.fst _ _ _ _ (co b x i).hom.snd
          (tObj.iso.hom i) ((r.app ⟨b⟩).toFunctor.obj (obj b x i).fst).iso.hom
          hcoih (heB_hi ⟨b⟩ (obj b x i).fst) (heS_hi ⟨b⟩ (obj b x i).fst) hcow) }
  have point (b : Scheme.{u}ᵒᵖ) (x : W.obj b) (i : I) :
      (R i).pointOf (pr i (pick b x)) = (π i).app b x := by
    have e : obj b x i ≅ pr i (pick b x) := by
      refine CategoricalPullback.mkIso (Iso.refl _) (eqToIso (es b x i)) ?_
      apply CategoricalPullback.hom_ext
      · change ((r.app ⟨b⟩).toFunctor.map (𝟙 _)).fst ≫
            ((eB.hom.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst ≫
              ((eB.inv.as.app ⟨b⟩).toNatTrans.app (obj b x i).fst ≫ (co b x i).hom.fst) ≫ 𝟙 _) =
          (co b x i).hom.fst
        erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
          ← Category.assoc, heB_hi ⟨b⟩ _, Category.id_comp]
      · exact Discrete.hom_eq
    exact ((R i).pointOf_eq_iff.mpr ⟨e.symm⟩).trans ((R i).pointOf_objOf _)
  have base (b : Scheme.{u}ᵒᵖ) (x : W.obj b) : B_eq b (pick b x).snd = q.app b x :=
    (B_eq b).apply_symm_apply _
  let P := Pseudofunctor.ofPresheaf.{u + 1} W
  let E (b : Scheme.{u}ᵒᵖ) : P.obj ⟨b⟩ ⥤ C b :=
    { obj := fun x => pick b (pt W (T := b.unop) x)
      map := fun g => eqToHom (congrArg (pick b) (hom_eq W (T := b.unop) g))
      map_id := fun _ => (thin _ _).elim _ _
      map_comp := fun _ _ => (thin _ _).elim _ _ }
  have equiv (b : Scheme.{u}ᵒᵖ) : (E b).IsEquivalence := by
    have : (E b).Faithful := ⟨fun {_ _} {_ _} _ => Discrete.hom_eq⟩
    have : (E b).Full := by
      refine ⟨fun {x y} m => ?_⟩
      refine ⟨homOfEq W (T := b.unop) ?_, (thin _ _).elim _ _⟩
      let X := pt W (T := b.unop) x
      let Y := pt W (T := b.unop) y
      change X = Y
      apply (yonedaEquiv (X := b.unop) (F := W)).symm.injective
      apply WidePullback.hom_ext
      · intro i
        change yonedaEquiv.symm X ≫ π i = yonedaEquiv.symm Y ≫ π i
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        apply congrArg
        rw [← point b X i, ← point b Y i]
        have := (R i).isEquivalence b
        exact hom_eq (R i).space (T := b.unop) (((R i).equiv b).inv.map (smoothAtlasCoordinateMap h aS aB k comm r eB eS hcomm I T t i m))
      · change yonedaEquiv.symm X ≫ q = yonedaEquiv.symm Y ≫ q
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        apply congrArg
        rw [← base b X, ← base b Y]
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) m.snd
    have : (E b).EssSurj := by
      refine ⟨fun c => ?_⟩
      let t₀ : yoneda.obj b.unop ⟶ yoneda.obj T := yonedaEquiv.symm (B_eq b c.snd)
      let g : ∀ i, yoneda.obj b.unop ⟶ (R i).space := fun i =>
        yonedaEquiv.symm ((R i).pointOf (pr i c))
      have w (i : I) : g i ≫ (R i).toBase = t₀ := by
        unfold g t₀
        rw [yonedaEquiv_symm_naturality_right, SpaceRep.toBase_app]
        apply congrArg
        obtain ⟨e⟩ := (R i).pointOf_eq_iff.mp ((R i).pointOf_objOf ((R i).pointOf (pr i c)))
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd
      let l : yoneda.obj b.unop ⟶ W :=
        WidePullback.lift (objs := fun i => (R i).space) (arrows := fun i => (R i).toBase) t₀ g w
      let x := yonedaEquiv l
      refine ⟨(show ULift.{u + 1} (Discrete (W.obj b)) from ⟨⟨x⟩⟩), ?_⟩
      apply glue (pick b x) c
      · apply (B_eq b).injective
        rw [base]
        change q.app (op b.unop) (yonedaEquiv l) = B_eq b c.snd
        rw [← yonedaEquiv_comp]
        have h : l ≫ q = t₀ := WidePullback.lift_base _ t₀ g w
        rw [h]
        exact Equiv.apply_symm_apply _ _
      · intro i
        rw [point]
        change (π i).app (op b.unop) (yonedaEquiv l) = _
        rw [← yonedaEquiv_comp]
        have h : l ≫ π i = g i := WidePullback.lift_π _ t₀ g w i
        rw [h]
        exact Equiv.apply_symm_apply _ _
    exact { }
  have nat {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') :
      (P.map v.toLoc).toFunctor ⋙ E b' ≅
        E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L t v := by
    refine NatIso.ofComponents (fun x => ?_) (fun {_ _} _ => (thin _ _).elim _ _)
    let z := pt W (T := b.unop) x
    let c := pick b' (W.map v z)
    let d := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L t v).obj (pick b z)
    refine (glue c d ?_ ?_).some
    · apply (B_eq b').injective
      have hq := ConcreteCategory.congr_hom (q.naturality v) z
      exact (base b' _).trans (hq.trans
        ((congrArg ((yoneda.obj T).map v) (base b z).symm).trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
            (P := yoneda.obj T) v.toLoc (pick b z).snd).symm))
    · intro i
      have hπ := ConcreteCategory.congr_hom ((π i).naturality v) z
      have hpr : (R i).pointOf (pr i d) =
          (R i).pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r (tests i) v).obj
            (pr i (pick b z))) :=
        (R i).pointOf_eq_iff.mpr (smoothAtlasCoordinateRestrict h aS aB k comm r eB eS hcomm I T t v i (pick b z))
      exact (point b' _ i).trans (hπ.trans
        ((congrArg ((R i).space.map v) (point b z i).symm).trans
          (((R i).pointOf_restrict v (pr i (pick b z))).symm.trans hpr.symm)))
  let A : SpaceRep L t := ⟨W, hWspace, E, equiv, nat⟩
  have hbase : A.toBase = q := by
    ext b x
    exact (A.toBase_app b x).trans (base b x)
  exact ⟨A, hbase.symm ▸ hWsm⟩

set_option backward.isDefEq.respectTransparency false in
/-- At every degree `n`, the canonical map `smoothAtlasCechQ` from `U_n` to `B ×_S V_n`
is representable smooth when `comm` admits a smooth atlas lift. -/
private theorem smoothAtlasCechQ_isRepresentableSmooth {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : ∃ (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
        (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
        (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k),
        smoothAtlasLiftCell h aS aB k r eB eS = comm ∧
        IsRepresentableWith (HoldsViaSome @Smooth) r)
    (n : SemiSimplexCategoryᵒᵖ) :
    IsRepresentableWith (HoldsViaSome @Smooth) (smoothAtlasCechQ h hB aS aB k comm n) := by
  let repB := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB n).1.2
  exact IsRepresentableWith.comp_equivalence repB.symm
    (smoothAtlasLevelMap_isRepresentableSmooth h aS aB k comm hlift (Fin (n.unop.len + 1)))

set_option backward.isDefEq.respectTransparency false in
/-- Every degree `n` of the first projection `(smoothAtlasSplitPair ...).p₁` is a smooth
morphism of algebraic spaces when `comm` admits a smooth atlas lift. -/
theorem smoothAtlasSplitPair_p1_smooth {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    (n : SemiSimplexCategoryᵒᵖ) :
    smoothSpaceHom ((smoothAtlasSplitPair h hB hS aS aB k comm).p₁.app n) := by
  obtain ⟨r, eB, eS, he, hr, _⟩ := (isSmoothAtlasLift_iff h aS aB k comm).mp hlift
  have hsm := And.intro he hr
  let I := Fin (n.unop.len + 1)
  let q := smoothAtlasCechQ h hB aS aB k comm n
  let P : TwoCartesianSquare q q :=
    twoFibrePresheafTwoCartesianSquare (relativeCechLevel_isGroupoidValued h aS I) q
  exact twoCartesianSquare_fst_isRepresentableSmooth P
    (smoothAtlasCechQ_isRepresentableSmooth h hB aS aB k comm ⟨r, eB, eS, hsm⟩ n)

set_option backward.isDefEq.respectTransparency false in
/-- At every degree `n`, `smoothAtlasCechMap.app n` factors up to 2-isomorphism through a
representable smooth morphism `q : U_n ⟶ relativeCechLevel I h aS.map` followed by
`relativeCechLevelMap I h aS.map ≫ repS.hom`. -/
theorem smoothAtlasCechMap_exists_smooth_factor_of_comparison {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : ∃ (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
        (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
        (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k),
        smoothAtlasLiftCell h aS aB k r eB eS = comm ∧
        IsRepresentableWith (HoldsViaSome @Smooth) r)
    (n : SemiSimplexCategoryᵒᵖ) :
    let I := Fin (n.unop.len + 1)
    let repS := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) aS n).1.2
    ∃ q : (ofAlgSpace ((representedSmoothCech B hB aB).obj n)).toSchPseudofunctor ⟶
        relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map,
      IsRepresentableWith (HoldsViaSome @Smooth) q ∧
      Nonempty (q ≫ relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map ≫ repS.hom ≅
        HodgeAtoms.Stack.ofPresheafHom
          ((smoothAtlasCechMap h hB hS aS aB k comm).app n).hom) := by
  intro I repS
  let q := smoothAtlasCechQ h hB aS aB k comm n
  refine ⟨q, smoothAtlasCechQ_isRepresentableSmooth h hB aS aB k comm hlift n, ?_⟩
  let t := smoothAtlasCechMap h hB hS aS aB k comm
  let h' : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor := h
  let idB : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := 𝟙 B.toSchPseudofunctor
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 S.toSchPseudofunctor
  let commId : h' ≫ idS ≅ idB ≫ h' :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm
  let repB := (relativeCechAlgebraicSpaceModels hB idB
    (stackIdentity_isRepresentable B) aB n).1.2
  obtain ⟨_, hpts⟩ := relativeCechSquareSourceMap_hasPoints hS hB idS idB
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable B) h h commId aS aB k comm
  have hpt (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace ((representedSmoothCech B hB aB).obj n)).toSchPseudofunctor.obj W) :
      ((q ≫ relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map ≫ repS.hom).app W).toFunctor.obj x ≅
        ((HodgeAtoms.Stack.ofPresheafHom (t.app n).hom).app W).toFunctor.obj x := by
    rcases W with ⟨T⟩
    have hsrc := ((relativeCechSquareHasPoints_iff.mp hpts) n T).1
    have hsrc' := relativeCechSquareSourceHasPointsAtForStacks_iff.mp hsrc
    let e := (hsrc' x.down.as).some
    let z := (repB.inv.app ⟨T⟩).toFunctor.obj x
    let ι := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commId ⟨T⟩)).app z.fst
    let bridge : relativeCechSquarePoint.{u + 1, u, u, u + 1} commId comm I ⟨T⟩ z ≅
        ((relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map).app ⟨T⟩).toFunctor.obj
          (((smoothAtlasLevelMap h aS aB k comm I).app ⟨T⟩).toFunctor.obj z) :=
      (eqToIso (relativeCechSquarePoint_eq commId comm I ⟨T⟩ z)) ≪≫
        CategoricalPullback.mkIso ι (Iso.refl _) (by
          funext i
          have hcinv : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨T⟩)).app
              (z.snd i)).inv = (comm.inv.as.app ⟨T⟩).toNatTrans.app (z.snd i) := by
            simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
          change ι.hom ≫ ((h.app ⟨T⟩).toFunctor.map (z.iso.hom i) ≫
              (comm.inv.as.app ⟨T⟩).toNatTrans.app (z.snd i)) =
            (ι.hom ≫ ((h.app ⟨T⟩).toFunctor.map (z.iso.hom i) ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨T⟩)).app (z.snd i)).inv)) ≫
              (aS.map.app ⟨T⟩).toFunctor.map (𝟙 _)
          rw [hcinv, CategoryTheory.Functor.map_id]
          exact (Category.comp_id _).symm)
    let counit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repS.counit ⟨T⟩)
    exact ((repS.hom.app ⟨T⟩).toFunctor.mapIso (e ≪≫ bridge)).symm ≪≫
      counit.app ⟨⟨(t.app n).hom.app T x.down.as⟩⟩
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun W => Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _
      (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _ (fun x => hpt W x)))
    (fun {_ _} _ => by ext _; exact Subsingleton.elim _ _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- At every degree `n`, `smoothAtlasCechMap.app n` factors up to 2-isomorphism through a
representable smooth morphism `q : U_n ⟶ relativeCechLevel I h aS.map` followed by
`relativeCechLevelMap I h aS.map ≫ repS.hom`. -/
theorem smoothAtlasCechMap_exists_smooth_factor {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    (n : SemiSimplexCategoryᵒᵖ) :
    let I := Fin (n.unop.len + 1)
    let repS := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) aS n).1.2
    ∃ q : (ofAlgSpace ((representedSmoothCech B hB aB).obj n)).toSchPseudofunctor ⟶
        relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map,
      IsRepresentableWith (HoldsViaSome @Smooth) q ∧
      Nonempty (q ≫ relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map ≫ repS.hom ≅
        HodgeAtoms.Stack.ofPresheafHom
          ((smoothAtlasCechMap h hB hS aS aB k comm).app n).hom) := by
  obtain ⟨r, eB, eS, he, hr, _⟩ := (isSmoothAtlasLift_iff h aS aB k comm).mp hlift
  have hsm := And.intro he hr
  exact smoothAtlasCechMap_exists_smooth_factor_of_comparison h hB hS aS aB k comm ⟨r, eB, eS, hsm⟩ n

set_option backward.isDefEq.respectTransparency false in
/-- For any finite index type `I`, when `comm` admits a smooth atlas lift, there exists a
strong transformation `L` from the `I`-indexed source Čech level of `aB` over `B` to
`relativeCechLevel I h aS.map` whose base change in any 2-cartesian square has representable
smooth first projection, and whose composites with the two projections match the first
projection and the `k`-induced coordinate map on `aB.U^I`. -/
theorem smoothAtlasLevelMap_exists_smooth_baseChange {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    (I : Type) [Finite I] :
    ∃ L : relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 B.toSchPseudofunctor) aB.map ⟶
        relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map,
      (∀ {F : SchPseudofunctor.{u}}
        {g : F ⟶ relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map}
        (P : TwoCartesianSquare g L),
        IsRepresentableWith (HoldsViaSome @Smooth) P.fst) ∧
      Nonempty (L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
          (relativeCechPowerHom I aS.map) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
          (relativeCechPowerHom I aB.map)) ∧
      Nonempty (L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
          (relativeCechPowerHom I aS.map) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
          (relativeCechPowerHom I aB.map) ≫
          relativeCechPowerHom I (SchemeMap k)) := by
  obtain ⟨r, eB, eS, he, hr, _⟩ := (isSmoothAtlasLift_iff h aS aB k comm).mp hlift
  have hsm := And.intro he hr
  refine ⟨smoothAtlasLevelMap h aS aB k comm I, ?_, ?_, ?_⟩
  · intro F g P
    exact twoCartesianSquare_fst_isRepresentableSmooth P
      (smoothAtlasLevelMap_isRepresentableSmooth h aS aB k comm ⟨r, eB, eS, hsm⟩ I)
  · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _⟩
  · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _⟩

end HodgeAtoms.Stack
