module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack

import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import TauCeti.RingTheory.Flat.NonZeroDivisors
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

import HodgeAtoms.Nodes.«def».stack_layer.etale_atlas_hom_ext

import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app

import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.etale_local_finite_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite

import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of the two represented fibre products induces a map of presheaves on
their points, computed on arbitrary representatives. -/
private theorem rigid_rep_transfer {F G H I : SchPseudofunctor.{u}}
    {a : F.StrongTrans G} {b : H.StrongTrans I} {U V : Scheme.{u}}
    {i : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {j : (schemeStack V).toSchPseudofunctor.StrongTrans I}
    (R : SpaceRep a i) (Q : SpaceRep b j)
    (m : TauCeti.Stack.twoFiberProduct.{u + 1, u} a i ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} b j) :
    ∃ g : R.space ⟶ Q.space, ∀ (T : Scheme.{u}ᵒᵖ)
      (c : Limits.CategoricalPullback (a.app ⟨T⟩).toFunctor (i.app ⟨T⟩).toFunctor),
      g.app T (R.pointOf c) = Q.pointOf ((m.app ⟨T⟩).toFunctor.obj c) := by
  let g : R.space ⟶ Q.space :=
    { app := fun T => ↾fun x => Q.pointOf ((m.app ⟨T⟩).toFunctor.obj (R.objOf x))
      naturality := by
        intro T T' f
        ext x
        change Q.pointOf ((m.app ⟨T'⟩).toFunctor.obj (R.objOf (R.space.map f x))) =
          Q.space.map f (Q.pointOf ((m.app ⟨T⟩).toFunctor.obj (R.objOf x)))
        refine Eq.trans ?_ (Q.pointOf_restrict f ((m.app ⟨T⟩).toFunctor.obj (R.objOf x)))
        apply Q.pointOf_eq_iff.mpr
        refine ⟨?_⟩
        let e := (R.naturality f).app
          (show ULift.{u + 1} (Discrete (R.space.obj T)) from ⟨⟨x⟩⟩)
        exact (m.app ⟨T'⟩).toFunctor.mapIso e ≪≫
          (Cat.Hom.toNatIso (m.naturality f.toLoc)).app _ }
  refine ⟨g, fun T c => ?_⟩
  obtain ⟨e⟩ := (R.pointOf_eq_iff (d := c)).mp (R.pointOf_objOf (R.pointOf c))
  exact Q.pointOf_eq_iff.mpr ⟨(m.app ⟨T⟩).toFunctor.mapIso e⟩

/-- A flat atlas lets us test maps to a scheme on affine objects flat over the base. -/
private theorem rigid_flat_affine_ext {D A : Scheme.{u}} {F : SchemePresheaf.{u}}
    (π : EtalePresentation F) (p : F ⟶ yoneda.obj A)
    (hp : Etale (yoneda.preimage (π.a ≫ p))) (g h : F ⟶ yoneda.obj D)
    (he : ∀ (E : Type u) [CommRing E] (w : yoneda.obj (Spec (CommRingCat.of E)) ⟶ F),
      AlgebraicGeometry.Flat (yoneda.preimage (w ≫ p)) → w ≫ g = w ≫ h) :
    g = h := by
  apply etaleAtlas_hom_ext π.isEtaleAtlas (Spaces.IsAlgebraicSpace.yoneda_obj D).isSheaf
  let a := yoneda.preimage (π.a ≫ p)
  let b := yoneda.preimage (π.a ≫ g)
  let c := yoneda.preimage (π.a ≫ h)
  have ha : yoneda.map a = π.a ≫ p := yoneda.map_preimage _
  have hb : yoneda.map b = π.a ≫ g := yoneda.map_preimage _
  have hc : yoneda.map c = π.a ≫ h := yoneda.map_preimage _
  have hcvr : b = c := by
    apply π.U.affineCover.hom_ext
    intro i
    let T := π.U.affineCover.X i
    let t := T.isoSpec.inv ≫ π.U.affineCover.f i
    apply (cancel_epi T.isoSpec.inv).mp
    rw [← Category.assoc, ← Category.assoc]
    let w := yoneda.map t ≫ π.a
    have ht : yoneda.preimage (w ≫ p) = t ≫ a := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, Functor.map_comp, ha]
      exact Category.assoc _ _ _
    have ha' : Etale a := hp
    have hflat : AlgebraicGeometry.Flat (yoneda.preimage (w ≫ p)) := by
      rw [ht]
      unfold t
      infer_instance
    apply yoneda.map_injective
    rw [yoneda.map_comp t b, yoneda.map_comp t c, hb, hc, ← Category.assoc, ← Category.assoc]
    exact he (Γ(T, ⊤)) w hflat
  exact hb.symm.trans ((congrArg yoneda.map hcvr).trans hc)

/-- Equality of two represented points over a fixed base component lifts the specified
isomorphism uniquely to the first component. -/
private theorem rigid_lift_of_point_eq {Y Z : StackInGroupoids.{u}} {S : Scheme.{u}}
    {y : StackInGroupoids.Hom Y Z} {v : StackInGroupoids.Hom (schemeStack S) Z}
    (R : SpaceRep y v) {T : Scheme.{u}ᵒᵖ}
    (o : Limits.CategoricalPullback (y.app ⟨T⟩).toFunctor (v.app ⟨T⟩).toFunctor)
    (z : Y.toSchPseudofunctor.obj ⟨T⟩)
    (η : (y.app ⟨T⟩).toFunctor.obj z ≅ (y.app ⟨T⟩).toFunctor.obj o.fst)
    (hp : R.pointOf (b := T) ⟨z, o.snd, η ≪≫ o.iso⟩ = R.pointOf o) :
    ∃! e : z ≅ o.fst, (y.app ⟨T⟩).toFunctor.map e.hom = η.hom := by
  let c : Limits.CategoricalPullback (y.app ⟨T⟩).toFunctor (v.app ⟨T⟩).toFunctor :=
    ⟨z, o.snd, η ≪≫ o.iso⟩
  obtain ⟨e⟩ : Nonempty (c ≅ o) := R.pointOf_eq_iff.mp hp
  have es : e.hom.snd = 𝟙 o.snd := Discrete.hom_eq
  refine ⟨(Limits.CategoricalPullback.π₁ _ _).mapIso e, ?_, ?_⟩
  · apply (cancel_mono o.iso.hom).mp
    change (y.app ⟨T⟩).toFunctor.map e.hom.fst ≫ o.iso.hom = _
    rw [e.hom.w, es, (v.app ⟨T⟩).toFunctor.map_id, Category.comp_id]
    rfl
  · intro e' he'
    let g : c ⟶ o :=
      ⟨e'.hom, 𝟙 o.snd, by
        change (y.app ⟨T⟩).toFunctor.map e'.hom ≫ o.iso.hom = _
        rw [he', (v.app ⟨T⟩).toFunctor.map_id, Category.comp_id]
        rfl⟩
    have hg : g = e.hom := (R.subsingleton_hom T c o).elim _ _
    exact Iso.ext (congrArg (fun m : c ⟶ o => m.fst) hg)

/-- On the double overlap compare the transported point with the second chart point,
first on flat affine tests and then on arbitrary schemes. -/
private theorem rigid_overlap {B : Scheme.{u}} {X Y Z : StackOver B}
    (x : StackOver.Hom X Z) (y : StackOver.Hom Y Z)
    (tX : StackInGroupoids.Hom X.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (tY : StackInGroupoids.Hom Y.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    {SA SC SS : Scheme.{u}} (πA : SA ⟶ SS) (πC : SC ⟶ SS)
    (k : SA ⟶ SC) (v : StackInGroupoids.Hom (schemeStack SS) Z.X)
    (i : StackInGroupoids.Hom (schemeStack SA) X.X)
    (j : StackInGroupoids.Hom (schemeStack SC) Y.X)
    (hiEt : IsRepresentableWith (HoldsViaSome @Etale) i)
    (β : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (j.vcomp y.left) ((schemeStackMap πC).vcomp v))
    (hβ : ∀ T : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} y.left v
      j (schemeStackMap πC) β).app ⟨T⟩).toFunctor.IsEquivalence)
    (hkπ : (schemeStackMap k).vcomp (schemeStackMap πC) = schemeStackMap πA)
    (a₀ : SA ⟶ 𝔸(PUnit.{u + 1}; B)) (c₀ : SC ⟶ 𝔸(PUnit.{u + 1}; B))
    (ha : i.vcomp tX = schemeStackMap a₀) (hc : j.vcomp tY = schemeStackMap c₀)
    (hkrigid : ∀ {E : Type u} [CommRing E] (u : Spec (CommRingCat.of E) ⟶ SA)
      (g : Spec (CommRingCat.of E) ⟶ SC), AlgebraicGeometry.Flat u →
        g ≫ πC = u ≫ πA → g ≫ c₀ = u ≫ a₀ → g = u ≫ k)
    (hparam : ((schemeStackMap k).vcomp j).vcomp tY = i.vcomp tX)
    (δ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (((schemeStackMap k).vcomp j).vcomp y.left) (i.vcomp x.left)) :
    let ψ := (schemeStackMap k).vcomp j
    ∀ (T : Scheme.{u}ᵒᵖ) (a b : (schemeStack SA).toSchPseudofunctor.obj ⟨T⟩)
      (e : (i.app ⟨T⟩).toFunctor.obj a ≅ (i.app ⟨T⟩).toFunctor.obj b),
      ∃! l : (ψ.app ⟨T⟩).toFunctor.obj a ≅ (ψ.app ⟨T⟩).toFunctor.obj b,
        (y.left.app ⟨T⟩).toFunctor.map l.hom =
          (δ.hom.as.app ⟨T⟩).toNatTrans.app a ≫ (x.left.app ⟨T⟩).toFunctor.map e.hom ≫
          (δ.inv.as.app ⟨T⟩).toNatTrans.app b := by
  let ψ := (schemeStackMap k).vcomp j
  let K : (schemeStack SA).toSchPseudofunctor ⟶ (schemeStack SC).toSchPseudofunctor :=
    schemeStackMap k
  let P : (schemeStack SC).toSchPseudofunctor ⟶ (schemeStack SS).toSchPseudofunctor :=
    schemeStackMap πC
  let V : (schemeStack SS).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := v
  let J : (schemeStack SC).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := j
  let YZ : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := y.left
  let eJ : J ≫ YZ ≅ P ≫ V := β
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} y.left v j (schemeStackMap πC) β
  let CY : SpaceRep y.left v :=
    { space := yoneda.obj SC
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj SC
      equiv := fun b => (L.app ⟨b⟩).toFunctor
      isEquivalence := hβ
      naturality := fun u => Cat.Hom.toNatIso (L.naturality u.toLoc) }
  obtain ⟨R, π, hπ⟩ := hiEt.2.2 SA i
  let D := TauCeti.Stack.twoFiberProduct.{u + 1, u} i i
  let p : D ⟶ (schemeStack SA).toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst i i
  let q : D ⟶ (schemeStack SA).toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd i i
  let I : (schemeStack SA).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := i
  let XZ : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := x.left
  let φ : (schemeStack SA).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := ψ
  let δ' : φ ≫ YZ ≅ I ≫ XZ := δ
  let ε : p ≫ I ≅ q ≫ I := TauCeti.Stack.twoFiberProduct.iso I I
  let ζ : (p ≫ φ) ≫ YZ ≅ ((q ≫ K) ≫ P) ≫ V :=
    (α_ p φ YZ) ≪≫ Bicategory.whiskerLeftIso p δ' ≪≫
      (α_ p I XZ).symm ≪≫ Bicategory.whiskerRightIso ε XZ ≪≫
      (α_ q I XZ) ≪≫ Bicategory.whiskerLeftIso q δ'.symm ≪≫
      (α_ q φ YZ).symm ≪≫
      Bicategory.whiskerRightIso (α_ q K J).symm YZ ≪≫
      (α_ (q ≫ K) J YZ) ≪≫ Bicategory.whiskerLeftIso (q ≫ K) eJ ≪≫
      (α_ (q ≫ K) P V).symm
  let m := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} YZ V (p ≫ φ) ((q ≫ K) ≫ P) ζ
  obtain ⟨g, hg⟩ := rigid_rep_transfer R CY m
  have hcompare : (show R.space ⟶ yoneda.obj SC from g) = R.toBase ≫ yoneda.map k := by
    apply rigid_flat_affine_ext π R.toBase hπ
    intro E hE w hw
    let T := Opposite.op (Spec (CommRingCat.of E))
    let z : R.space.obj T := yonedaEquiv w
    let b : T.unop ⟶ SA := R.toBase.app T z
    let l : T.unop ⟶ SC := g.app T z
    have hb : AlgebraicGeometry.Flat b := by
      have he : yoneda.preimage (w ≫ R.toBase) = b := by
        have u := congrArg yonedaEquiv (yoneda.map_preimage (w ≫ R.toBase))
        rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp] at u
        exact u
      exact he ▸ hw
    let rep := R.objOf z
    have ge : CY.pointOf (CY.objOf (g.app T z)) = CY.pointOf ((m.app ⟨T⟩).toFunctor.obj rep) := by
      rw [CY.pointOf_objOf]
      exact (congrArg (g.app T) (R.pointOf_objOf z)).symm.trans (hg T rep)
    obtain ⟨e⟩ := CY.pointOf_eq_iff.mp ge
    have hs : l ≫ πC = b ≫ πA := by
      have h := eq_of_hom_schemeFibre (T := SS) (d := T) e.hom.snd
      rw [CY.objOf_eq] at h
      change ((schemeStackMap πC).app ⟨T⟩).toFunctor.obj ⟨⟨l⟩⟩ =
        ((schemeStackMap k).vcomp (schemeStackMap πC) |>.app ⟨T⟩).toFunctor.obj rep.snd at h
      rw [hkπ, schemeStackMap_def, schemeStackMap_def] at h
      exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj SS) T) h
    have hvect : l ≫ c₀ = b ≫ a₀ := by
      have h1 := eq_of_hom_schemeFibre (T := 𝔸(PUnit.{u + 1}; B)) (d := T)
        ((tY.app ⟨T⟩).toFunctor.map e.hom.fst)
      have h2 := eq_of_hom_schemeFibre (T := 𝔸(PUnit.{u + 1}; B)) (d := T)
        ((tX.app ⟨T⟩).toFunctor.map rep.iso.hom)
      rw [CY.objOf_eq] at h1
      change ((j.vcomp tY).app ⟨T⟩).toFunctor.obj ⟨⟨l⟩⟩ =
        ((ψ.vcomp tY).app ⟨T⟩).toFunctor.obj rep.fst at h1
      change ((i.vcomp tX).app ⟨T⟩).toFunctor.obj rep.fst =
        ((i.vcomp tX).app ⟨T⟩).toFunctor.obj rep.snd at h2
      rw [hparam] at h1
      have h := h1.trans h2
      rw [hc, ha, schemeStackMap_def, schemeStackMap_def] at h
      exact congrArg (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj 𝔸(PUnit.{u + 1}; B)) T) h
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp]
    exact hkrigid b l hb hs hvect
  intro _ T a b e
  let c₁ : Limits.CategoricalPullback (I.app ⟨T⟩).toFunctor (I.app ⟨T⟩).toFunctor := ⟨a,b,e⟩
  let w := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj SA) T b
  have hp : CY.pointOf ((m.app ⟨T⟩).toFunctor.obj c₁) = CY.pointOf (CY.objOf (w ≫ k)) := by
    rw [CY.pointOf_objOf]
    refine (hg T c₁).symm.trans ?_
    exact (congrArg (fun u : R.space ⟶ yoneda.obj SC =>
      u.app T (R.pointOf c₁)) hcompare).trans
        (congrArg (fun v => v ≫ k) (R.toBase_pointOf c₁))
  let o := (L.app ⟨T⟩).toFunctor.obj ((K.app ⟨T⟩).toFunctor.obj b)
  have hb : ((K.app ⟨T⟩).toFunctor.obj b) =
      (show ULift.{u + 1} (Discrete (T.unop ⟶ SC)) from ⟨⟨w ≫ k⟩⟩) := by
    unfold K
    rw [schemeStackMap_def]
    rfl
  have ho : o = CY.objOf (b := T) (w ≫ k) := by
    unfold o
    rw [hb, CY.objOf_eq]
  rw [← ho] at hp
  let d := TauCeti.Stack.twoFiberProduct.liftIso.{u+1,u} YZ XZ φ I δ' ⟨T⟩
  let η := d a ≪≫ (XZ.app ⟨T⟩).toFunctor.mapIso e ≪≫ (d b).symm
  have hζ : ((m.app ⟨T⟩).toFunctor.obj c₁).iso = η ≪≫ o.iso := by
    apply Iso.ext
    change 𝟙 _ ≫ (d a).hom ≫ 𝟙 _ ≫ (XZ.app ⟨T⟩).toFunctor.map e.hom ≫
      𝟙 _ ≫ (d b).inv ≫ 𝟙 _ ≫ (YZ.app ⟨T⟩).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫
      o.iso.hom ≫ 𝟙 _ = η.hom ≫ o.iso.hom
    simp only [η, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
      (YZ.app ⟨T⟩).toFunctor.map_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.assoc, Category.assoc]
  apply rigid_lift_of_point_eq CY o _ η
  erw [← hζ]
  exact hp

/-- Package a componentwise invertible modification as an isomorphism. -/
private theorem rigid_invert {F G : SchPseudofunctor.{u}} {p q : F ⟶ G}
    (η : Pseudofunctor.StrongTrans.Modification p q)
    (h : ∀ (T : Scheme.{u}) (x : F.obj ⟨Opposite.op T⟩),
      IsIso ((η.app ⟨Opposite.op T⟩).toNatTrans.app x)) :
    ∃ e : p ≅ q, e.hom.as = η := by
  have hi (b : LocallyDiscrete Scheme.{u}ᵒᵖ) : IsIso (η.app b).toNatTrans := by
    have hi : ∀ x, IsIso ((η.app b).toNatTrans.app x) := fun x => h b.as.unop x
    exact NatIso.isIso_of_isIso_app (η.app b).toNatTrans
  exact ⟨Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (asIso (η.app b).toNatTrans)) (fun f => η.naturality f), rfl⟩

/-- An atlas comparison compatible with all arrows extends to the whole stack. -/
private theorem rigid_agreement {B : Scheme.{u}} {X Z : StackOver B}
    (p x : StackOver.Hom X Z) (A : SmoothAtlas X.X.toSchPseudofunctor)
    (hZ : IsAlgebraicStack Z.X)
    (σ : @Iso _ Pseudofunctor.StrongTrans.homCategory (A.map.vcomp p.left)
      (A.map.vcomp x.left))
    (hs : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj ⟨Opposite.op T⟩}
      (e : (A.map.app ⟨Opposite.op T⟩).toFunctor.obj a ≅
        (A.map.app ⟨Opposite.op T⟩).toFunctor.obj b),
      (p.left.app ⟨Opposite.op T⟩).toFunctor.map e.hom ≫
        (σ.hom.as.app ⟨Opposite.op T⟩).toNatTrans.app b =
        (σ.hom.as.app ⟨Opposite.op T⟩).toNatTrans.app a ≫
        (x.left.app ⟨Opposite.op T⟩).toFunctor.map e.hom) :
    ∃ γ : @Iso _ Pseudofunctor.StrongTrans.homCategory p.left x.left,
      ∀ (T : Scheme.{u}ᵒᵖ) (a : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩),
        (γ.hom.as.app ⟨T⟩).toNatTrans.app ((A.map.app ⟨T⟩).toFunctor.obj a) =
          (σ.hom.as.app ⟨T⟩).toNatTrans.app a := by
  let W : (schemeStack A.U).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := A.map.vcomp x.left
  let ρ := Iso.refl W
  obtain ⟨γ, hγ, hc⟩ := StacksBridge.modification_unique_of_atlasAgreement
    (𝒳 := X) (𝒴 := Z) A hZ p x (A.map.vcomp x.left) σ.hom.as ρ.hom.as
    (fun T a => (TauCeti.Stack.twoFiberProduct.liftIso.{u+1,u} p.left x.left A.map A.map σ
      ⟨Opposite.op T⟩ a).isIso_hom)
    (fun T a => (Iso.refl _).isIso_hom)
    (fun {T _ _} e => (x.left.app ⟨Opposite.op T⟩).toFunctor.mapIso e) hs (by
      intro T a b e
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨γ', rfl⟩ := rigid_invert γ hγ
  exact ⟨γ', fun T a => (Category.comp_id _).symm.trans (hc T.unop a)⟩

/-- Unique lifts of overlap isomorphisms give effective descent over a third stack. -/
private theorem rigid_map {B : Scheme.{u}} {X Y Z : StackOver B}
    (x : StackOver.Hom X Z) (y : StackOver.Hom Y Z)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (hY : IsAlgebraicStack Y.X)
    (φ : (schemeStack A.U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
    (δ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (φ.vcomp y.left) (A.map.vcomp x.left))
    (hθ : ∀ (T : Scheme.{u}ᵒᵖ) (a b : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩)
      (e : (A.map.app ⟨T⟩).toFunctor.obj a ≅ (A.map.app ⟨T⟩).toFunctor.obj b),
      ∃! l : (φ.app ⟨T⟩).toFunctor.obj a ≅ (φ.app ⟨T⟩).toFunctor.obj b,
        (y.left.app ⟨T⟩).toFunctor.map l.hom =
          (δ.hom.as.app ⟨T⟩).toNatTrans.app a ≫ (x.left.app ⟨T⟩).toFunctor.map e.hom ≫
          (δ.inv.as.app ⟨T⟩).toNatTrans.app b) :
    ∃ (p : StackOver.Hom X Y)
      (η : Pseudofunctor.StrongTrans.Modification (A.map.vcomp p.left) φ),
      (∀ (T : Scheme.{u}) (a : (schemeStack A.U).toSchPseudofunctor.obj ⟨Opposite.op T⟩),
        IsIso ((η.app ⟨Opposite.op T⟩).toNatTrans.app a)) ∧
      ∀ {T : Scheme.{u}ᵒᵖ} {a b : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩}
        (e : (A.map.app ⟨T⟩).toFunctor.obj a ≅ (A.map.app ⟨T⟩).toFunctor.obj b),
        ∃ l : (φ.app ⟨T⟩).toFunctor.obj a ≅ (φ.app ⟨T⟩).toFunctor.obj b,
          (p.left.app ⟨T⟩).toFunctor.map e.hom ≫ (η.app ⟨T⟩).toNatTrans.app b =
            (η.app ⟨T⟩).toNatTrans.app a ≫ l.hom ∧
          (y.left.app ⟨T⟩).toFunctor.map l.hom ≫ (δ.hom.as.app ⟨T⟩).toNatTrans.app b =
            (δ.hom.as.app ⟨T⟩).toNatTrans.app a ≫ (x.left.app ⟨T⟩).toFunctor.map e.hom := by
  let d := TauCeti.Stack.twoFiberProduct.liftIso.{u+1,u} y.left x.left φ A.map δ
  let M := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} y.left x.left φ A.map δ
  have hφ : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      Y.str ((φ.app ⟨Opposite.op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ X.atlasStr A := by
    intro T h
    let a : (schemeStack A.U).toSchPseudofunctor.obj ⟨Opposite.op T⟩ := ⟨⟨h⟩⟩
    exact (y.str_app T _).symm.trans ((StacksBridge.str_eq_of_hom Z
      (d ⟨Opposite.op T⟩ a).hom).trans ((x.str_app T _).trans (StacksBridge.str_atlasMap X A T h)))
  let θ {T : Scheme.{u}ᵒᵖ} {a b : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩}
      (e : (A.map.app ⟨T⟩).toFunctor.obj a ≅ (A.map.app ⟨T⟩).toFunctor.obj b) :=
    (hθ T a b e).exists.choose
  have hw {T : Scheme.{u}ᵒᵖ} {a b : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩}
      (e : (A.map.app ⟨T⟩).toFunctor.obj a ≅ (A.map.app ⟨T⟩).toFunctor.obj b) :
      (y.left.app ⟨T⟩).toFunctor.map (θ e).hom ≫ (d ⟨T⟩ b).hom =
        (d ⟨T⟩ a).hom ≫ (x.left.app ⟨T⟩).toFunctor.map e.hom := by
    apply (Iso.eq_comp_inv (d ⟨T⟩ b)).mp
    erw [Category.assoc]
    exact (hθ T a b e).exists.choose_spec
  have hu {T : Scheme.{u}ᵒᵖ} {a b : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩}
      (e : (A.map.app ⟨T⟩).toFunctor.obj a ≅ (A.map.app ⟨T⟩).toFunctor.obj b)
      (l : (φ.app ⟨T⟩).toFunctor.obj a ≅ (φ.app ⟨T⟩).toFunctor.obj b)
      (w : (y.left.app ⟨T⟩).toFunctor.map l.hom ≫ (d ⟨T⟩ b).hom =
        (d ⟨T⟩ a).hom ≫ (x.left.app ⟨T⟩).toFunctor.map e.hom) :
      θ e = l := by
    apply (hθ T a b e).unique (hθ T a b e).exists.choose_spec
    have he := (Iso.eq_comp_inv (d ⟨T⟩ b)).mpr w
    erw [Category.assoc] at he
    exact he
  obtain ⟨p, η, hη, hηθ⟩ := StacksBridge.exists_hom_of_atlasDescent_toStack
    (𝒳 := X) (𝒴 := Y) A hY φ hφ (fun {_ _ _} e => θ e) (by
      intro T' T f a b e
      let l : (M.app ⟨Opposite.op T⟩).toFunctor.obj a ≅
          (M.app ⟨Opposite.op T⟩).toFunctor.obj b :=
        Limits.CategoricalPullback.mkIso (θ e) e (hw e)
      let r := Cat.Hom.toNatIso (M.naturality f.op.toLoc)
      let l' := r.app a ≪≫
        ((TauCeti.Stack.twoFiberProduct.{u+1,u} y.left x.left).map f.op.toLoc).toFunctor.mapIso l ≪≫
        (r.app b).symm
      let s := Cat.Hom.toNatIso (φ.naturality f.op.toLoc)
      let t := Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)
      have h := hu (t.app a ≪≫ (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
        (t.app b).symm) (s.app a ≪≫ (Y.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
          (θ e) ≪≫ (s.app b).symm) l'.hom.w
      rw [h]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
      erw [(s.app b).inv_hom_id, Category.comp_id]) (by
      intro T a b c e₁ e₂
      apply hu
      simp only [Iso.trans_hom]
      erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, hw e₂, ← Category.assoc, hw e₁, Category.assoc])
  exact ⟨p, η, hη, fun {_ _ _} e => ⟨θ e, hηθ e, hw e⟩⟩

/-- Paste two commuting squares after mapping the first one by a functor. -/
private theorem rigid_paste {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) {a b c d : C} {e f : D}
    {g : a ⟶ b} {h : c ⟶ d} {i : a ⟶ c} {j : b ⟶ d}
    {u₁ : F.obj c ⟶ e} {u₂ : F.obj d ⟶ f} {r : e ⟶ f}
    (s : g ≫ j = i ≫ h) (t : F.map h ≫ u₂ = u₁ ≫ r) :
    F.map g ≫ F.map j ≫ u₂ = (F.map i ≫ u₁) ≫ r := by
  rw [← Category.assoc, ← F.map_comp, s, F.map_comp, Category.assoc, t, Category.assoc]

/-- Descend a comparison over the base together with the morphism. -/
private theorem rigid_glue {B : Scheme.{u}} {X Y Z : StackOver B}
    (x : StackOver.Hom X Z) (y : StackOver.Hom Y Z)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (hY : IsAlgebraicStack Y.X) (hZ : IsAlgebraicStack Z.X)
    (φ : (schemeStack A.U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
    (δ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (φ.vcomp y.left) (A.map.vcomp x.left))
    (hθ : ∀ (T : Scheme.{u}ᵒᵖ) (a b : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩)
      (e : (A.map.app ⟨T⟩).toFunctor.obj a ≅ (A.map.app ⟨T⟩).toFunctor.obj b),
      ∃! l : (φ.app ⟨T⟩).toFunctor.obj a ≅ (φ.app ⟨T⟩).toFunctor.obj b,
        (y.left.app ⟨T⟩).toFunctor.map l.hom =
          (δ.hom.as.app ⟨T⟩).toNatTrans.app a ≫ (x.left.app ⟨T⟩).toFunctor.map e.hom ≫
          (δ.inv.as.app ⟨T⟩).toNatTrans.app b) :
    ∃ (p : StackOver.Hom X Y)
      (η : @Iso _ Pseudofunctor.StrongTrans.homCategory (A.map.vcomp p.left) φ)
      (γ : @Iso _ Pseudofunctor.StrongTrans.homCategory (p.left.vcomp y.left) x.left),
      ∀ (T : Scheme.{u}ᵒᵖ) (a : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩),
        (γ.hom.as.app ⟨T⟩).toNatTrans.app ((A.map.app ⟨T⟩).toFunctor.obj a) =
        (y.left.app ⟨T⟩).toFunctor.map ((η.hom.as.app ⟨T⟩).toNatTrans.app a) ≫
          (δ.hom.as.app ⟨T⟩).toNatTrans.app a := by
  let d := TauCeti.Stack.twoFiberProduct.liftIso.{u+1,u} y.left x.left φ A.map δ
  obtain ⟨p, η, hη, hl⟩ := rigid_map x y A hY φ δ hθ
  obtain ⟨η', rfl⟩ := rigid_invert η hη
  let I : (schemeStack A.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := A.map
  let P : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let V : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := y.left
  let W : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := x.left
  let σ : I ≫ P ≫ V ≅ I ≫ W :=
    (α_ I P V).symm ≪≫ Bicategory.whiskerRightIso η' V ≪≫ δ
  have hs (T : Scheme.{u}ᵒᵖ) (a : (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩) :
      (σ.hom.as.app ⟨T⟩).toNatTrans.app a =
        (V.app ⟨T⟩).toFunctor.map ((η'.hom.as.app ⟨T⟩).toNatTrans.app a) ≫
          (d ⟨T⟩ a).hom := by
    change 𝟙 _ ≫ (V.app ⟨T⟩).toFunctor.map ((η'.hom.as.app ⟨T⟩).toNatTrans.app a) ≫
      (d ⟨T⟩ a).hom = _
    exact Category.id_comp _
  let py : StackOver.Hom X Z := StackOver.Hom.mk' (p.left.vcomp y.left)
    (fun T z => (y.str_app T _).trans (p.str_app T z))
  obtain ⟨γ', hc⟩ := rigid_agreement (X := X) (Z := Z) py x A hZ σ (by
      intro T a b e
      obtain ⟨l, hηθ, hw⟩ := hl e
      let t := Opposite.op T
      change (V.app ⟨t⟩).toFunctor.map ((P.app ⟨t⟩).toFunctor.map e.hom) ≫
        (σ.hom.as.app ⟨t⟩).toNatTrans.app b =
        (σ.hom.as.app ⟨t⟩).toNatTrans.app a ≫ (W.app ⟨t⟩).toFunctor.map e.hom
      erw [hs t b, hs t a]
      exact rigid_paste (V.app ⟨t⟩).toFunctor hηθ hw)
  exact ⟨p, η', γ', fun T a => (hc T a).trans (hs T a)⟩

/-- Maps to a scheme agree if they agree on a smooth atlas. -/
private theorem rigid_param_ext {B D : Scheme.{u}} {X : StackOver B}
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (p q : StackInGroupoids.Hom X.X (schemeStack D))
    (h : A.map.vcomp p = A.map.vcomp q) : p = q := by
  apply strongTrans_ofPresheaf_ext (P := yoneda.obj D)
  intro b x
  obtain ⟨U, e, s, ε, he, hs⟩ := StacksBridge.atlasLift_exists (𝒳 := X) A x
  have : Epi e := AlgebraicGeometry.Flat.epi_of_flat_of_surjective _
  apply (cancel_epi e).mp
  let c := Opposite.op U
  let a : (schemeStack A.U).toSchPseudofunctor.obj ⟨c⟩ := ⟨⟨s⟩⟩
  have hm (r : StackInGroupoids.Hom X.X (schemeStack D)) :
      ((A.map.vcomp r |>.app ⟨c⟩).toFunctor.obj a).down.as =
        e ≫ ((r.app b).toFunctor.obj x).down.as := by
    have h' := eq_of_hom_schemeFibre (T := D) (d := c)
      ((r.app ⟨c⟩).toFunctor.map ε.hom ≫ (r.naturality e.op.toLoc).hom.toNatTrans.app x)
    exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) c) h'
  exact (hm p).symm.trans (by rw [h]; exact hm q)

open CategoryTheory.Limits.CategoricalPullback
open Stacks.CategoryTheory.Limits.CategoricalPullback

/-- Swap both legs of the comparison to a categorical pullback. -/
private theorem rigid_swap {A C X Y : Type (u + 1)}
    [Category.{u} A] [Category.{u} C] [Category.{u} X] [Category.{u} Y]
    (I : A ⥤ X) (K : A ⥤ C) (P : X ⥤ Y) (J : C ⥤ Y)
    (η : I ⋙ P ≅ K ⋙ J) (h : (squareComparison I K P J η).IsEquivalence) :
    (squareComparison K I J P η.symm).IsEquivalence := by
  have he : squareComparison I K P J η ⋙ swap P J = squareComparison K I J P η.symm :=
    CategoryTheory.Functor.hext (fun a => swap_obj P J ((squareComparison I K P J η).obj a))
      (fun _ _ f => swap_map_heq P J ((squareComparison I K P J η).map f))
  rw [← he]
  infer_instance

/-- Cancel the right chart square, allowing specified isomorphisms on both
composite edges of the rectangle. -/
private theorem rigid_cancel {A C S X Y Z : Type (u + 1)}
    [Category.{u} A] [Category.{u} C] [Category.{u} S]
    [Category.{u} X] [Category.{u} Y] [Category.{u} Z]
    (I : A ⥤ X) (J : C ⥤ Y) (V : S ⥤ Z)
    (P : X ⥤ Y) (x : X ⥤ Z) (y : Y ⥤ Z)
    (K : A ⥤ C) (Q : C ⥤ S) (R : A ⥤ S)
    (α : I ⋙ x ≅ R ⋙ V) (β : J ⋙ y ≅ Q ⋙ V)
    (η : I ⋙ P ≅ K ⋙ J) (γ : P ⋙ y ≅ x) (κ : K ⋙ Q ≅ R)
    (ha : (squareComparison I R x V α).IsEquivalence)
    (hb : (squareComparison J Q y V β).IsEquivalence)
    (hc : ∀ a, γ.hom.app (I.obj a) =
      y.map (η.hom.app a) ≫ β.hom.app (K.obj a) ≫ V.map (κ.hom.app a) ≫ α.inv.app a) :
    (squareComparison I K P J η).IsEquivalence := by
  have hβ := rigid_swap J Q y V β hb
  have hα := rigid_swap I R x V α ha
  have houter := (isEquivalence_squareComparison_congr_top R I V x α.symm
    (K ⋙ Q) κ.symm).mp hα
  have hleft : (squareComparison K I J P η.symm).IsEquivalence := by
    apply (isEquivalence_squareComparison_paste_iff K I J P η.symm Q V y β.symm).mp
    refine (isEquivalence_squareComparison_iff_of_transfer (K ⋙ Q) I V (P ⋙ y)
      (pasteFiller K I J P η.symm Q V y β.symm) I V x
      (topIsoFiller R I V x α.symm (K ⋙ Q) κ.symm) (𝟭 X) (𝟭 Z)
      (Iso.refl I) (Iso.refl V) γ.symm ?_).mpr houter
    intro a
    change V.map (κ.hom.app a) ≫ α.inv.app a =
      𝟙 _ ≫ (β.inv.app (K.obj a) ≫ y.map (η.inv.app a)) ≫
        γ.hom.app (I.obj a) ≫ x.map (𝟙 _)
    erw [hc, x.map_id, Category.comp_id, Category.id_comp, Category.assoc,
      ← y.map_comp_assoc, Iso.inv_hom_id_app, y.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
  exact rigid_swap K I J P η.symm hleft

/-- The chart square of the descended morphism is a pullback in every fibre. -/
private theorem rigid_chart {A C S X Y Z : SchPseudofunctor.{u}}
    (I : A ⟶ X) (J : C ⟶ Y) (V : S ⟶ Z)
    (P : X ⟶ Y) (x : X ⟶ Z) (y : Y ⟶ Z)
    (K : A ⟶ C) (Q : C ⟶ S) (R : A ⟶ S)
    (α : I ≫ x ≅ R ≫ V) (β : J ≫ y ≅ Q ≫ V)
    (η : I ≫ P ≅ K ≫ J) (γ : P ≫ y ≅ x) (κ : K ≫ Q ≅ R)
    (ha : ∀ T : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} x V
      I R α).app ⟨T⟩).toFunctor.IsEquivalence)
    (hb : ∀ T : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} y V
      J Q β).app ⟨T⟩).toFunctor.IsEquivalence)
    (hc : let δ := (α_ K J y) ≪≫ Bicategory.whiskerLeftIso K β ≪≫
        ((α_ K Q V).symm ≪≫ Bicategory.whiskerRightIso κ V) ≪≫ α.symm
      ∀ (T : Scheme.{u}ᵒᵖ) (a : A.obj ⟨T⟩),
        (γ.hom.as.app ⟨T⟩).toNatTrans.app ((I.app ⟨T⟩).toFunctor.obj a) =
        (y.app ⟨T⟩).toFunctor.map ((η.hom.as.app ⟨T⟩).toNatTrans.app a) ≫
          (δ.hom.as.app ⟨T⟩).toNatTrans.app a) :
    ∀ T : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} P J
      I K η).app ⟨T⟩).toFunctor.IsEquivalence := by
  intro T
  let b : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨T⟩
  refine rigid_cancel (I.app b).toFunctor (J.app b).toFunctor (V.app b).toFunctor
    (P.app b).toFunctor (x.app b).toFunctor (y.app b).toFunctor
    (K.app b).toFunctor (Q.app b).toFunctor (R.app b).toFunctor
    (Cat.Hom.toNatIso (Iso.mk (α.hom.as.app b) (α.inv.as.app b)
      (congrArg (fun m => m.as.app b) α.hom_inv_id)
      (congrArg (fun m => m.as.app b) α.inv_hom_id)))
    (Cat.Hom.toNatIso (Iso.mk (β.hom.as.app b) (β.inv.as.app b)
      (congrArg (fun m => m.as.app b) β.hom_inv_id)
      (congrArg (fun m => m.as.app b) β.inv_hom_id)))
    (Cat.Hom.toNatIso (Iso.mk (η.hom.as.app b) (η.inv.as.app b)
      (congrArg (fun m => m.as.app b) η.hom_inv_id)
      (congrArg (fun m => m.as.app b) η.inv_hom_id)))
    (Cat.Hom.toNatIso (Iso.mk (γ.hom.as.app b) (γ.inv.as.app b)
      (congrArg (fun m => m.as.app b) γ.hom_inv_id)
      (congrArg (fun m => m.as.app b) γ.inv_hom_id)))
    (Cat.Hom.toNatIso (Iso.mk (κ.hom.as.app b) (κ.inv.as.app b)
      (congrArg (fun m => m.as.app b) κ.hom_inv_id)
      (congrArg (fun m => m.as.app b) κ.inv_hom_id))) (ha T) (hb T) ?_
  intro a
  refine (hc T a).trans ?_
  let k := (K.app b).toFunctor.obj a
  change (y.app b).toFunctor.map ((η.hom.as.app b).toNatTrans.app a) ≫
    𝟙 _ ≫ (β.hom.as.app b).toNatTrans.app k ≫
    (𝟙 _ ≫ (V.app b).toFunctor.map ((κ.hom.as.app b).toNatTrans.app a)) ≫
      (α.inv.as.app b).toNatTrans.app a = _
  erw [Category.id_comp, Category.id_comp]
  rfl

/-- The regularity hypothesis persists after any flat affine test. -/
private theorem rigid_spec {B : Scheme.{u}} {S : Type u} [CommRing S]
    (s : Spec (CommRingCat.of S) ⟶ B)
    {A C : Type u} [CommRing A] [CommRing C] [Algebra S A] [Algebra S C]
    (a : A) (c : C)
    (hreg : Function.Injective fun z : A => a * z)
    (hrigid : ∀ (E : Type u) [CommRing E] [Algebra S E] (g h : C →ₐ[S] E),
      g c = h c → Function.Injective (fun z : E => g c * z) → g = h)
    (f : C →ₐ[S] A) (hf : f c = a) :
    let SA := Spec (CommRingCat.of A)
    let SC := Spec (CommRingCat.of C)
    let SS := Spec (CommRingCat.of S)
    let πA : SA ⟶ SS := Spec.map (CommRingCat.ofHom (algebraMap S A))
    let πC : SC ⟶ SS := Spec.map (CommRingCat.ofHom (algebraMap S C))
    let k : SA ⟶ SC := Spec.map (CommRingCat.ofHom f.toRingHom)
    ∀ {E : Type u} [CommRing E] (u : Spec (CommRingCat.of E) ⟶ SA)
      (g : Spec (CommRingCat.of E) ⟶ SC), AlgebraicGeometry.Flat u →
      g ≫ πC = u ≫ πA →
      g ≫ AffineSpace.homOfVector (πC ≫ s)
          (fun _ : PUnit.{u + 1} => (Scheme.ΓSpecIso (CommRingCat.of C)).inv c) =
        u ≫ AffineSpace.homOfVector (πA ≫ s)
          (fun _ : PUnit.{u + 1} => (Scheme.ΓSpecIso (CommRingCat.of A)).inv a) →
      g = u ≫ k := by
  intro SA SC SS πA πC k E _ u g hu hg hcoord
  obtain ⟨r, rfl⟩ := Spec.map_surjective u
  obtain ⟨l, rfl⟩ := Spec.map_surjective g
  have hr := AlgebraicGeometry.Flat.SpecMap_iff.mp hu
  let : Algebra S E := (r.hom.comp (algebraMap S A)).toAlgebra
  have hbase : CommRingCat.ofHom (algebraMap S C) ≫ l =
      CommRingCat.ofHom (algebraMap S A) ≫ r := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    exact hg
  let L : C →ₐ[S] E :=
    { l.hom with commutes' := fun z => ConcreteCategory.congr_hom hbase z }
  let R : A →ₐ[S] E := { r.hom with commutes' := fun _ => rfl }
  have hLc : L c = R a := by
    have h := congrArg (fun z : Spec (CommRingCat.of E) ⟶ 𝔸(PUnit.{u + 1}; B) =>
      z.appTop (AffineSpace.coord B PUnit.unit)) hcoord
    simp only [AffineSpace.comp_homOfVector, AffineSpace.homOfVector_appTop_coord,
      Function.comp_apply] at h
    have he : (Scheme.ΓSpecIso (CommRingCat.of E)).inv (L c) =
        (Scheme.ΓSpecIso (CommRingCat.of E)).inv (R a) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality l) c).trans
        (h.trans (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality r) a).symm)
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of E)).inv).1 he
  have ha' : a ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_iff_left.mpr fun z hz => hreg (hz.trans (mul_zero _).symm)
  have hLreg : Function.Injective (fun z : E => L c * z) := by
    intro m n hmn
    rw [hLc] at hmn
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp (hr.map_mem_nonZeroDivisors ha')
      (m - n) (by rw [mul_sub]; exact sub_eq_zero.mpr hmn))
  have hsame := hrigid E L (R.comp f) (by rw [AlgHom.comp_apply, hf, hLc]) hLreg
  unfold k
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => DFunLike.congr_fun hsame z))

/-- A fully faithful map that admits a lift of the target atlas is an equivalence
in each fibre. Descend the atlas lift using fullness and faithfulness. -/
private theorem rigid_ess {B : Scheme.{u}} {X Y : StackOver B}
    (p : StackOver.Hom X Y) (hp : IsClosedImmersion p.left)
    (hX : IsAlgebraicStack X.X) (A : SmoothAtlas Y.X.toSchPseudofunctor)
    (φ : (schemeStack A.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (δ : @Iso _ Pseudofunctor.StrongTrans.homCategory (φ.vcomp p.left) A.map) :
    ∀ T : Scheme.{u}ᵒᵖ, (p.left.app ⟨T⟩).toFunctor.IsEquivalence := by
  let r : StackOver.Hom Y Y := StackOver.Hom.mk'
    (Pseudofunctor.StrongTrans.id _) (fun _ _ => rfl)
  let I : (schemeStack A.U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := A.map
  let δ' : @Iso _ Pseudofunctor.StrongTrans.homCategory (φ.vcomp p.left)
      (A.map.vcomp r.left) := δ ≪≫ (ρ_ I).symm
  obtain ⟨q, -, γ, -⟩ := rigid_glue r p A hX (SmoothAtlas.isAlgebraicStack Y.X A) φ δ' (by
    intro T a b e
    obtain ⟨hfaith, hfull⟩ := isClosedImmersion_fibrewise_fullyFaithful p.left hp T.unop
    let F := (p.left.app ⟨T⟩).toFunctor
    let d := TauCeti.Stack.twoFiberProduct.liftIso.{u+1,u} p.left r.left φ A.map δ' ⟨T⟩
    let m := d a ≪≫ (r.left.app ⟨T⟩).toFunctor.mapIso e ≪≫ (d b).symm
    refine ⟨F.preimageIso m, F.map_preimage m.hom, fun l hl => Iso.ext ?_⟩
    exact F.map_injective (hl.trans (F.map_preimage m.hom).symm))
  intro T
  obtain ⟨hfaith, hfull⟩ := isClosedImmersion_fibrewise_fullyFaithful p.left hp T.unop
  refine ⟨hfaith, hfull, ⟨fun a => ⟨(q.left.app ⟨T⟩).toFunctor.obj a, ⟨?_⟩⟩⟩⟩
  exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨T⟩)).app a

/-- A fibrewise equivalence over Z is cartesian over the identity of Z. -/
private theorem rigid_cartesian {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (x : StackInGroupoids.Hom X Z)
    (y : StackInGroupoids.Hom Y Z)
    (γ : @Iso _ Pseudofunctor.StrongTrans.homCategory (p.vcomp y) x)
    (hp : ∀ T : Scheme.{u}ᵒᵖ, (p.app ⟨T⟩).toFunctor.IsEquivalence) :
    IsTwoCartesian p x y (𝟙 Z) := by
  let W : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := x
  let δ : @Iso _ Pseudofunctor.StrongTrans.homCategory (p.vcomp y) (x.vcomp (𝟙 Z)) :=
    γ ≪≫ (ρ_ W).symm
  refine ⟨⟨Y.isGroupoid, Z.isGroupoid, Z.isGroupoid, X.toSchPseudofunctor, p, x, δ, ?_⟩,
    rfl, HEq.rfl, HEq.rfl⟩
  intro T
  let F := (y.app ⟨T⟩).toFunctor
  let G := 𝟭 (Z.toSchPseudofunctor.obj ⟨T⟩)
  let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨T⟩)
  let M := squareComparison (p.app ⟨T⟩).toFunctor (x.app ⟨T⟩).toFunctor F G e
  have hm : (M ⋙ π₁ F G).IsEquivalence := hp T
  exact CategoryTheory.Functor.isEquivalence_of_comp_right M (π₁ F G)

/-- Descend the chart and identify its base change. -/
private theorem rigid_getchart {B : Scheme.{u}} {X Y Z : StackOver B}
    (x : StackOver.Hom X Z) (y : StackOver.Hom Y Z)
    (tX : StackInGroupoids.Hom X.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (tY : StackInGroupoids.Hom Y.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    {SA SC SS : Scheme.{u}} (πA : SA ⟶ SS) (πC : SC ⟶ SS)
    (k : SA ⟶ SC) (v : StackInGroupoids.Hom (schemeStack SS) Z.X)
    (i : StackInGroupoids.Hom (schemeStack SA) X.X)
    (j : StackInGroupoids.Hom (schemeStack SC) Y.X)
    (hi : IsTwoCartesian i (schemeStackMap πA) x.left v)
    (hj : IsTwoCartesian j (schemeStackMap πC) y.left v)
    (hk : k ≫ πC = πA)
    (het : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (a₀ : SA ⟶ 𝔸(PUnit.{u + 1}; B)) (c₀ : SC ⟶ 𝔸(PUnit.{u + 1}; B))
    (ha : i.vcomp tX = schemeStackMap a₀) (hc : j.vcomp tY = schemeStackMap c₀)
    (hkrigid : ∀ {E : Type u} [CommRing E] (u : Spec (CommRingCat.of E) ⟶ SA)
      (g : Spec (CommRingCat.of E) ⟶ SC), AlgebraicGeometry.Flat u →
        g ≫ πC = u ≫ πA → g ≫ c₀ = u ≫ a₀ → g = u ≫ k)
    (hparam : ((schemeStackMap k).vcomp j).vcomp tY = i.vcomp tX) :
    ∃ (p : StackOver.Hom X Y)
      (η : @Iso _ Pseudofunctor.StrongTrans.homCategory (i.vcomp p.left)
        ((schemeStackMap k).vcomp j))
      (_γ : @Iso _ Pseudofunctor.StrongTrans.homCategory (p.left.vcomp y.left) x.left),
      p.left.vcomp tY = tX ∧
      ∀ T : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u}
        p.left j i (schemeStackMap k) η).app ⟨T⟩).toFunctor.IsEquivalence := by
  let ψ := (schemeStackMap k).vcomp j
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) v := by
    obtain ⟨h₁, h₂, h₃⟩ := het
    refine ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := h₃ T t
    have := hπ
    exact ⟨R, π, inferInstance⟩
  let AX : SmoothAtlas X.X.toSchPseudofunctor :=
    ⟨SA, i, isRepresentableWith_fst_of_isTwoCartesian hi hsmooth,
      isRepresentableWith_fst_of_isTwoCartesian hi hsur⟩
  let AY : SmoothAtlas Y.X.toSchPseudofunctor :=
    ⟨SC, j, isRepresentableWith_fst_of_isTwoCartesian hj hsmooth,
      isRepresentableWith_fst_of_isTwoCartesian hj hsur⟩
  have hY := SmoothAtlas.isAlgebraicStack Y.X AY
  obtain ⟨α, hα⟩ := hi.exists_lift_isEquivalence
  obtain ⟨β, hβ⟩ := hj.exists_lift_isEquivalence
  have hkπ : (schemeStackMap k).vcomp (schemeStackMap πC) = schemeStackMap πA :=
    (schemeStackMap_comp_eq k πC).symm.trans (congrArg schemeStackMap hk)
  let K : (schemeStack SA).toSchPseudofunctor ⟶ (schemeStack SC).toSchPseudofunctor :=
    schemeStackMap k
  let P : (schemeStack SC).toSchPseudofunctor ⟶ (schemeStack SS).toSchPseudofunctor :=
    schemeStackMap πC
  let P' : (schemeStack SA).toSchPseudofunctor ⟶ (schemeStack SS).toSchPseudofunctor :=
    schemeStackMap πA
  let V : (schemeStack SS).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := v
  let J : (schemeStack SC).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := j
  let YZ : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := y.left
  have hkP : K ≫ P = P' := hkπ
  let eK : K ≫ P ≫ V ≅ P' ≫ V :=
    (α_ K P V).symm ≪≫ Bicategory.whiskerRightIso (eqToIso hkP) V
  let eJ : J ≫ YZ ≅ P ≫ V := β
  let δ : @Iso ((schemeStack SA).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ψ.vcomp y.left) (i.vcomp x.left) :=
    (α_ K J YZ) ≪≫ Bicategory.whiskerLeftIso K eJ ≪≫ eK ≪≫ α.symm
  have hiEt : IsRepresentableWith (HoldsViaSome @Etale) i :=
    isRepresentableWith_fst_of_isTwoCartesian hi het
  have hθ := rigid_overlap x y tX tY πA πC k v i j hiEt β hβ hkπ _ _ ha hc
    hkrigid hparam δ
  let φ : (schemeStack SA).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := ψ
  let AZ : SmoothAtlas Z.X.toSchPseudofunctor := ⟨SS, v, hsmooth, hsur⟩
  obtain ⟨p₀, η₀, γ₀, hγ₀⟩ := rigid_glue x y AX hY (SmoothAtlas.isAlgebraicStack Z.X AZ) φ δ hθ
  have hchart := rigid_chart i j V p₀.left x.left y.left K P P' α β η₀ γ₀
    (eqToIso hkP) hα hβ hγ₀
  have ht : p₀.left.vcomp tY = tX := by
    apply rigid_param_ext (X := X) AX
    refine Eq.trans ?_ hparam
    apply strongTrans_ofPresheaf_ext (P := yoneda.obj 𝔸(PUnit.{u + 1}; B))
    intro b u
    exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj 𝔸(PUnit.{u + 1}; B)) b.as)
      (eq_of_hom_schemeFibre (T := 𝔸(PUnit.{u + 1}; B)) (d := b.as)
        ((tY.app b).toFunctor.map ((η₀.hom.as.app b).toNatTrans.app u)))
  exact ⟨p₀, η₀, γ₀, ht, hchart⟩

/-- Monicity of the projection for the atlas test forces monicity for each
scheme test represented by a scheme. -/
private theorem rigid_mono {B : Scheme.{u}} {X Y : StackOver B}
    (p : StackOver.Hom X Y) (A : SmoothAtlas Y.X.toSchPseudofunctor)
    (R : SpaceRep p.left A.map) (hm : Mono R.toBase)
    {T U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Y.X)
    (Q : SpaceRep p.left t) (e : yoneda.obj U ≅ Q.space)
    (f : U ⟶ T) (he : e.hom ≫ Q.toBase = yoneda.map f) : Mono f := by
  constructor
  intro D a b h
  let d := Opposite.op D
  let u := e.hom.app d a
  let v := e.hom.app d b
  let c := Q.objOf u
  let c' := Q.objOf v
  have hb : c.snd = c'.snd := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) d).injective
    rw [← Q.toBase_pointOf c, ← Q.toBase_pointOf c']
    unfold c c'
    rw [Q.pointOf_objOf, Q.pointOf_objOf]
    change (e.hom ≫ Q.toBase).app d a = (e.hom ≫ Q.toBase).app d b
    rw [he]
    exact h
  obtain ⟨W, r, s, ε, hr, hs⟩ := StacksBridge.atlasLift_exists (𝒳 := Y) A
    ((t.app ⟨d⟩).toFunctor.obj c.snd)
  let w := Opposite.op W
  let m := TauCeti.Stack.twoFiberProduct.map.{u+1,u} p.left t r.op
  let z : (schemeStack A.U).toSchPseudofunctor.obj ⟨w⟩ := ⟨⟨s⟩⟩
  have hsnd : (m.obj c).snd = (m.obj c').snd :=
    congrArg ((schemeStack T).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj hb
  let l : (t.app ⟨w⟩).toFunctor.obj (m.obj c).snd ≅ (A.map.app ⟨w⟩).toFunctor.obj z :=
    (Cat.Hom.toNatIso (t.naturality r.op.toLoc)).app c.snd ≪≫ ε.symm
  let o : Limits.CategoricalPullback (p.left.app ⟨w⟩).toFunctor (A.map.app ⟨w⟩).toFunctor :=
    ⟨(m.obj c).fst, z, (m.obj c).iso ≪≫ l⟩
  let o' : Limits.CategoricalPullback (p.left.app ⟨w⟩).toFunctor (A.map.app ⟨w⟩).toFunctor :=
    ⟨(m.obj c').fst, z, (m.obj c').iso ≪≫ (t.app ⟨w⟩).toFunctor.mapIso (eqToIso hsnd.symm) ≪≫ l⟩
  have ho : R.pointOf o = R.pointOf o' := by
    apply ((CategoryTheory.mono_iff_injective (R.toBase.app w)).mp inferInstance)
    rw [R.toBase_pointOf, R.toBase_pointOf]
  obtain ⟨i⟩ := R.pointOf_eq_iff.mp ho
  have hi : Nonempty (m.obj c ≅ m.obj c') := by
    refine ⟨Limits.CategoricalPullback.mkIso
      ((π₁ _ _).mapIso i) (eqToIso hsnd) ?_⟩
    have h₀ := i.hom.w
    have h₁ : i.hom.snd = 𝟙 z := Discrete.hom_eq
    erw [h₁, (A.map.app ⟨w⟩).toFunctor.map_id, Category.comp_id] at h₀
    apply (cancel_mono ((t.app ⟨w⟩).toFunctor.map (eqToIso hsnd.symm).hom ≫ l.hom)).mp
    have hl := ((t.app ⟨w⟩).toFunctor.mapIso (eqToIso hsnd)).hom_inv_id_assoc l.hom
    erw [Category.assoc _ (m.obj c').iso.hom, Category.assoc (m.obj c).iso.hom, hl]
    exact h₀
  have hu := Q.pointOf_eq_iff.mpr hi
  unfold m c c' at hu
  rw [Q.pointOf_restrict, Q.pointOf_restrict, Q.pointOf_objOf, Q.pointOf_objOf] at hu
  have : Epi r := AlgebraicGeometry.Flat.epi_of_flat_of_surjective _
  apply (cancel_epi r).mp
  apply ((CategoryTheory.mono_iff_injective (e.hom.app w)).mp inferInstance)
  exact (NatTrans.naturality_apply e.hom r.op a).trans
    (hu.trans (NatTrans.naturality_apply e.hom r.op b).symm)

/-- Finite descent gives a scheme on each test. Monicity descends from the
atlas by comparing objects after an étale lift. -/
private theorem rigid_closed {B : Scheme.{u}} {X Y : StackOver B}
    (p : StackOver.Hom X Y) (A : SmoothAtlas Y.X.toSchPseudofunctor)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) A.map)
    {U : Scheme.{u}} (k : U ⟶ A.U) (hk : AlgebraicGeometry.IsClosedImmersion k)
    (i : StackInGroupoids.Hom (schemeStack U) X.X)
    (η : @Iso _ Pseudofunctor.StrongTrans.homCategory (i.vcomp p.left)
      ((schemeStackMap k).vcomp A.map))
    (hc : ∀ T : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} p.left A.map
      i (schemeStackMap k) η).app ⟨T⟩).toFunctor.IsEquivalence) :
    IsClosedImmersion p.left := by
  let L := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} p.left A.map i (schemeStackMap k) η
  let R : SpaceRep p.left A.map :=
    { space := yoneda.obj U
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj U
      equiv := fun b => (L.app ⟨b⟩).toFunctor
      isEquivalence := hc
      naturality := fun u => Cat.Hom.toNatIso (L.naturality u.toLoc) }
  have hr : R.toBase = yoneda.map k := by
    ext T a
    refine (R.toBase_app T a).trans ?_
    rw [R.objOf_eq]
    change (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) T)
      (((schemeStackMap k).app ⟨T⟩).toFunctor.obj ⟨⟨a⟩⟩) = _
    rw [schemeStackMap_def]
    rfl
  have hm : Mono R.toBase := by rw [hr]; infer_instance
  have hR : Nonempty (Over.mk (yoneda.map k) ≅ Over.mk R.toBase) :=
    ⟨eqToIso (congrArg Over.mk hr.symm)⟩
  refine ⟨X.X.isGroupoid, Y.X.isGroupoid, fun T t => ?_⟩
  obtain ⟨Q⟩ := nonempty_spaceRep_of_etale_atlas p.left A.map hEt A.isSurjective R T t
  obtain ⟨Z, f, e, hf, he⟩ :=
    FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme Q.isAlgebraicSpace
      Q.toBase (spaceRep_etaleLocal_finite_of_atlas p.left A.map hEt A.isSurjective
        k inferInstance R hR T t Q)
  have hclosed : AlgebraicGeometry.IsClosedImmersion f :=
    (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono f).mpr
      ⟨hf, rigid_mono p A R hm t Q e f he⟩
  refine ⟨Q, ?_⟩
  have hmap : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
      (e.hom ≫ Q.toBase) := by
    rw [he]
    exact MorphismProperty.relative_map hclosed
  exact (MorphismProperty.cancel_left_of_respectsIso
    (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion)
    (hP := MorphismProperty.relative_respectsIso (P := @AlgebraicGeometry.IsClosedImmersion)
      (F := yoneda)) e.hom Q.toBase).mp hmap

/-- A surjection on affine charts descends when the parameter on the source
is regular and the target has unique lifts on regular parameter tests. -/
@[blueprint "rigid_affine_comparison_descent"]
theorem rigidAffineComparison_descent {B : Scheme.{u}} {X Y Z : StackOver B}
    (x : StackOver.Hom X Z) (y : StackOver.Hom Y Z)
    (tX : StackInGroupoids.Hom X.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (tY : StackInGroupoids.Hom Y.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    {S : Type u} [CommRing S] (s : Spec (CommRingCat.of S) ⟶ B)
    (v : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of S))) Z.X)
    (hv : v.vcomp Z.toBase = schemeStackMap s)
    (het : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) v)
    {A C : Type u} [CommRing A] [CommRing C] [Algebra S A] [Algebra S C]
    (a : A) (c : C)
    (i : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of A))) X.X)
    (j : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of C))) Y.X)
    (hi : IsTwoCartesian i (schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap S A))))
      x.left v)
    (hj : IsTwoCartesian j (schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap S C))))
      y.left v)
    (ha : i.vcomp tX = schemeStackMap (AffineSpace.homOfVector
      (Spec.map (CommRingCat.ofHom (algebraMap S A)) ≫ s)
      (fun _ => (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).inv a)))
    (hc : j.vcomp tY = schemeStackMap (AffineSpace.homOfVector
      (Spec.map (CommRingCat.ofHom (algebraMap S C)) ≫ s)
      (fun _ => (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of C)).inv c)))
    (hreg : Function.Injective fun z : A => a * z)
    (hrigid : ∀ (E : Type u) [CommRing E] [Algebra S E] (g h : C →ₐ[S] E),
      g c = h c → Function.Injective (fun z : E => g c * z) → g = h)
    (f : C →ₐ[S] A) (hf : f c = a) (honto : Function.Surjective f) :
    ∃ e : StackOver.Hom X Y,
      IsClosedImmersion e.left ∧ e.left.vcomp tY = tX ∧
      Nonempty (@Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (e.left.vcomp y.left) x.left) ∧
      (Function.Injective f → IsTwoCartesian e.left x.left y.left (𝟙 Z.X)) := by
  let SA := Spec (CommRingCat.of A)
  let SC := Spec (CommRingCat.of C)
  let SS := Spec (CommRingCat.of S)
  let πA : SA ⟶ SS := Spec.map (CommRingCat.ofHom (algebraMap S A))
  let πC : SC ⟶ SS := Spec.map (CommRingCat.ofHom (algebraMap S C))
  let k : SA ⟶ SC := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hk : k ≫ πC = πA := by
    unfold k πC πA
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes))
  have hkclosed : AlgebraicGeometry.IsClosedImmersion k :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ honto
  have hkiso (hinj : Function.Injective f) : IsIso k := by
    let e : C ≃+* A := RingEquiv.ofBijective f.toRingHom ⟨hinj, honto⟩
    have : IsIso (CommRingCat.ofHom f.toRingHom) := Iso.isIso_hom e.toCommRingCatIso
    unfold k
    infer_instance
  let ψ := (schemeStackMap k).vcomp j
  have hparam : ψ.vcomp tY = i.vcomp tX := by
    have hassoc : ψ.vcomp tY = (schemeStackMap k).vcomp (j.vcomp tY) :=
      strongTrans_ofPresheaf_ext (P := yoneda.obj 𝔸(PUnit.{u + 1}; B))
        (M := (schemeStack SA).toSchPseudofunctor) _ _ (fun _ _ => rfl)
    rw [hassoc, hc, ha, ← schemeStackMap_comp_eq, AffineSpace.comp_homOfVector]
    have hvect :
        (fun _ : PUnit.{u + 1} => k.appTop ((Scheme.ΓSpecIso (CommRingCat.of C)).inv c)) =
        (fun _ => (Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
      funext _
      rw [← hf]
      exact ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)).symm c
    rw [← Category.assoc, hk]
    exact congrArg (fun w => schemeStackMap (AffineSpace.homOfVector (πA ≫ s) w)) hvect
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) v := by
    obtain ⟨h₁, h₂, h₃⟩ := het
    refine ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := h₃ T t
    have := hπ
    exact ⟨R, π, inferInstance⟩
  let AX : SmoothAtlas X.X.toSchPseudofunctor :=
    ⟨SA, i, isRepresentableWith_fst_of_isTwoCartesian hi hsmooth,
      isRepresentableWith_fst_of_isTwoCartesian hi hsur⟩
  let AY : SmoothAtlas Y.X.toSchPseudofunctor :=
    ⟨SC, j, isRepresentableWith_fst_of_isTwoCartesian hj hsmooth,
      isRepresentableWith_fst_of_isTwoCartesian hj hsur⟩
  obtain ⟨p₀, η₀, γ₀, ht, hchart⟩ := rigid_getchart x y tX tY πA πC k v i j hi hj
    hk het hsur _ _ ha hc (rigid_spec s a c hreg hrigid f hf) hparam
  let K : (schemeStack SA).toSchPseudofunctor ⟶ (schemeStack SC).toSchPseudofunctor :=
    schemeStackMap k
  let J : (schemeStack SC).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := j
  have hp : IsClosedImmersion p₀.left := by
    exact rigid_closed p₀ AY (isRepresentableWith_fst_of_isTwoCartesian hj het) k hkclosed i η₀ hchart
  refine ⟨p₀, hp, ht, ⟨γ₀⟩, fun hinj => ?_⟩
  have := hkiso hinj
  let M : (schemeStack SC).toSchPseudofunctor ⟶ (schemeStack SA).toSchPseudofunctor :=
    schemeStackMap (inv k)
  have hid : M ≫ K = 𝟙 (schemeStack SC).toSchPseudofunctor := by
    change (schemeStackMap (inv k)).vcomp (schemeStackMap k) = _
    rw [← schemeStackMap_comp_eq, IsIso.inv_hom_id, schemeStackMap_def]
    apply strongTrans_ofPresheaf_ext (P := yoneda.obj SC)
    intro b u
    exact Category.comp_id (show b.as.unop ⟶ SC from u.down.as)
  let I : (schemeStack SA).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := i
  let E : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p₀.left
  let σ : (M ≫ I) ≫ E ≅ J :=
    (α_ M I E) ≪≫ Bicategory.whiskerLeftIso M η₀ ≪≫ (α_ M K J).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hid) J ≪≫ (λ_ J)
  exact rigid_cartesian p₀.left x.left y.left γ₀
    (rigid_ess p₀ hp (SmoothAtlas.isAlgebraicStack X.X AX) AY (M ≫ I) σ)

/-- Descent of an isomorphism of charts. Let `X` and `Y` be stacks over `Z` with maps to the affine
line, and let `v : h_S ⟶ Z` be étale and surjective with charts `h_A` of `X` and `h_C` of `Y` over it.
An isomorphism of the charts over `S` that respects the parameters, and is the only map of its kind on
affine schemes flat over `A`, descends to a morphism `X ⟶ Y` over `Z` that respects the parameters and
is an equivalence. -/
theorem rigidComparison_descent {B : Scheme.{u}} {X Y Z : StackOver B}
    (x : StackOver.Hom X Z) (y : StackOver.Hom Y Z)
    (tX : StackInGroupoids.Hom X.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (tY : StackInGroupoids.Hom Y.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    {SA SC SS : Scheme.{u}} (πA : SA ⟶ SS) (πC : SC ⟶ SS) (k : SA ≅ SC)
    (v : StackInGroupoids.Hom (schemeStack SS) Z.X)
    (het : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (i : StackInGroupoids.Hom (schemeStack SA) X.X)
    (j : StackInGroupoids.Hom (schemeStack SC) Y.X)
    (hi : IsTwoCartesian i (schemeStackMap πA) x.left v)
    (hj : IsTwoCartesian j (schemeStackMap πC) y.left v)
    (hk : k.hom ≫ πC = πA)
    (a₀ : SA ⟶ 𝔸(PUnit.{u + 1}; B)) (c₀ : SC ⟶ 𝔸(PUnit.{u + 1}; B))
    (ha : i.vcomp tX = schemeStackMap a₀) (hc : j.vcomp tY = schemeStackMap c₀)
    (hkc : k.hom ≫ c₀ = a₀)
    (hrigid : ∀ {E : Type u} [CommRing E] (r : Spec (CommRingCat.of E) ⟶ SA)
      (g : Spec (CommRingCat.of E) ⟶ SC), AlgebraicGeometry.Flat r →
        g ≫ πC = r ≫ πA → g ≫ c₀ = r ≫ a₀ → g = r ≫ k.hom) :
    ∃ e : StackOver.Hom X Y,
      e.left.vcomp tY = tX ∧ IsTwoCartesian e.left x.left y.left (𝟙 Z.X) := by
  have hparam : ((schemeStackMap k.hom).vcomp j).vcomp tY = i.vcomp tX := by
    have hassoc : ((schemeStackMap k.hom).vcomp j).vcomp tY =
        (schemeStackMap k.hom).vcomp (j.vcomp tY) :=
      strongTrans_ofPresheaf_ext (P := yoneda.obj 𝔸(PUnit.{u + 1}; B))
        (M := (schemeStack SA).toSchPseudofunctor) _ _ (fun _ _ => rfl)
    rw [hassoc, hc, ha, ← schemeStackMap_comp_eq, hkc]
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) v := by
    obtain ⟨h₁, h₂, h₃⟩ := het
    refine ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := h₃ T t
    have := hπ
    exact ⟨R, π, inferInstance⟩
  let AX : SmoothAtlas X.X.toSchPseudofunctor :=
    ⟨SA, i, isRepresentableWith_fst_of_isTwoCartesian hi hsmooth,
      isRepresentableWith_fst_of_isTwoCartesian hi hsur⟩
  let AY : SmoothAtlas Y.X.toSchPseudofunctor :=
    ⟨SC, j, isRepresentableWith_fst_of_isTwoCartesian hj hsmooth,
      isRepresentableWith_fst_of_isTwoCartesian hj hsur⟩
  obtain ⟨p₀, η₀, γ₀, ht, hchart⟩ := rigid_getchart x y tX tY πA πC k.hom v i j hi hj
    hk het hsur _ _ ha hc hrigid hparam
  let K : (schemeStack SA).toSchPseudofunctor ⟶ (schemeStack SC).toSchPseudofunctor :=
    schemeStackMap k.hom
  let J : (schemeStack SC).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := j
  have hp : IsClosedImmersion p₀.left :=
    rigid_closed p₀ AY (isRepresentableWith_fst_of_isTwoCartesian hj het) k.hom inferInstance
      i η₀ hchart
  refine ⟨p₀, ht, ?_⟩
  let M : (schemeStack SC).toSchPseudofunctor ⟶ (schemeStack SA).toSchPseudofunctor :=
    schemeStackMap k.inv
  have hid : M ≫ K = 𝟙 (schemeStack SC).toSchPseudofunctor := by
    change (schemeStackMap k.inv).vcomp (schemeStackMap k.hom) = _
    rw [← schemeStackMap_comp_eq, Iso.inv_hom_id, schemeStackMap_def]
    apply strongTrans_ofPresheaf_ext (P := yoneda.obj SC)
    intro b u
    exact Category.comp_id (show b.as.unop ⟶ SC from u.down.as)
  let I : (schemeStack SA).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := i
  let E : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p₀.left
  let σ : (M ≫ I) ≫ E ≅ J :=
    (α_ M I E) ≪≫ Bicategory.whiskerLeftIso M η₀ ≪≫ (α_ M K J).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hid) J ≪≫ (λ_ J)
  exact rigid_cartesian p₀.left x.left y.left γ₀
    (rigid_ess p₀ hp (SmoothAtlas.isAlgebraicStack X.X AX) AY (M ≫ I) σ)

/-- A rigid affine comparison descends with the prescribed Cartesian chart, without
requiring the chart morphism to be a closed immersion. -/
theorem rigidAffineComparison_chart {B : Scheme.{u}} {X Y Z : StackOver B}
    (x : StackOver.Hom X Z) (y : StackOver.Hom Y Z)
    (tX : StackInGroupoids.Hom X.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (tY : StackInGroupoids.Hom Y.X (schemeStack 𝔸(PUnit.{u + 1}; B)))
    {S : Type u} [CommRing S] (s : Spec (CommRingCat.of S) ⟶ B)
    (v : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of S))) Z.X)
    (_hv : v.vcomp Z.toBase = schemeStackMap s)
    (het : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) v)
    {A C : Type u} [CommRing A] [CommRing C] [Algebra S A] [Algebra S C]
    (a : A) (c : C)
    (i : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of A))) X.X)
    (j : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of C))) Y.X)
    (hi : IsTwoCartesian i (schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap S A))))
      x.left v)
    (hj : IsTwoCartesian j (schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap S C))))
      y.left v)
    (ha : i.vcomp tX = schemeStackMap (AffineSpace.homOfVector
      (Spec.map (CommRingCat.ofHom (algebraMap S A)) ≫ s)
      (fun _ => (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).inv a)))
    (hc : j.vcomp tY = schemeStackMap (AffineSpace.homOfVector
      (Spec.map (CommRingCat.ofHom (algebraMap S C)) ≫ s)
      (fun _ => (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of C)).inv c)))
    (hreg : Function.Injective fun z : A => a * z)
    (hrigid : ∀ (E : Type u) [CommRing E] [Algebra S E] (g h : C →ₐ[S] E),
      g c = h c → Function.Injective (fun z : E => g c * z) → g = h)
    (f : C →ₐ[S] A) (hf : f c = a) :
    ∃ e : StackOver.Hom X Y,
      e.left.vcomp tY = tX ∧
      Nonempty (@Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (e.left.vcomp y.left) x.left) ∧
      IsTwoCartesian i (schemeStackMap (Spec.map (CommRingCat.ofHom f.toRingHom))) e.left j := by
  let SA := Spec (CommRingCat.of A)
  let SC := Spec (CommRingCat.of C)
  let SS := Spec (CommRingCat.of S)
  let πA : SA ⟶ SS := Spec.map (CommRingCat.ofHom (algebraMap S A))
  let πC : SC ⟶ SS := Spec.map (CommRingCat.ofHom (algebraMap S C))
  let k : SA ⟶ SC := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hk : k ≫ πC = πA := by
    unfold k πC πA
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes))
  let ψ := (schemeStackMap k).vcomp j
  have hparam : ψ.vcomp tY = i.vcomp tX := by
    have hassoc : ψ.vcomp tY = (schemeStackMap k).vcomp (j.vcomp tY) :=
      strongTrans_ofPresheaf_ext (P := yoneda.obj 𝔸(PUnit.{u + 1}; B))
        (M := (schemeStack SA).toSchPseudofunctor) _ _ (fun _ _ => rfl)
    rw [hassoc, hc, ha, ← schemeStackMap_comp_eq, AffineSpace.comp_homOfVector]
    have hvect :
        (fun _ : PUnit.{u + 1} => k.appTop ((Scheme.ΓSpecIso (CommRingCat.of C)).inv c)) =
        (fun _ => (Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
      funext _
      rw [← hf]
      exact ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)).symm c
    rw [← Category.assoc, hk]
    exact congrArg (fun w => schemeStackMap (AffineSpace.homOfVector (πA ≫ s) w)) hvect
  obtain ⟨p₀, η₀, γ₀, ht, hchart⟩ := rigid_getchart x y tX tY πA πC k v i j hi hj
    hk het hsur _ _ ha hc (rigid_spec s a c hreg hrigid f hf) hparam
  exact ⟨p₀, ht, ⟨γ₀⟩, isTwoCartesian_of_lift_isEquivalence i (schemeStackMap k) p₀.left j η₀ hchart⟩

end HodgeAtoms.Stack
