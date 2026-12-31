module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.scheme_change
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.section_points
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut_laws
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_projection
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_effect
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_iso

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open TauCeti.AlgebraicGeometry.Spaces CartesianMonoidalCategory MonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

open HodgeAtoms.Stack
namespace HodgeAtoms



attribute [local instance] CategoryTheory.uliftCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false


set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] FrameTestSystem.act

variable {S : Scheme.{0}} {P Z : StackInGroupoids.{0}} {G : SchPseudofunctor.{0}}
    {z : Z.toSchPseudofunctor ⟶ G} {e : (schemeStack S).toSchPseudofunctor ⟶ G}
    {H : Grp (Over S)} {I : Type*} {A : I → Scheme.{0}}
    {v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) Z}
    (D : FrameTestSystem z e H A v)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{1,0} z e)
    (θ : q ≅ L ≫ twoFiberProduct.fst.{1,0} z e)

set_option backward.isDefEq.respectTransparency false in
/-- A cartesian section pair realizing the specified point coordinates of a comparison scheme on an étale test. -/
def FrameTestChart
    (i : I) (hv : IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (Y : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (j : yoneda.obj (D.W i).left ≅ Y.V.obj)
    (s : (sectionPairPresheaf q ⟨AlgSpace.ofScheme.obj (A i), v i, hv⟩ hZ hP).obj (op Y)) : Prop :=
  j.hom ≫ s.1.hom = yoneda.map (D.π i).left ∧
  ∃ y : ∀ X : Scheme.{0}ᵒᵖ, Y.V.obj.obj X → twoFiberProduct.Fiber.{1,0} q (v i) X,
    (∀ (X : Scheme.{0}ᵒᵖ) (x : Y.V.obj.obj X),
      ∃ (h₁ : (y X x).snd = ⟨⟨s.1.hom.app X x⟩⟩)
        (h₂ : (y X x).fst = (Y.v.app ⟨X⟩).toFunctor.obj ⟨⟨x⟩⟩),
        (s.2.hom.as.app ⟨X⟩).toNatTrans.app ⟨⟨x⟩⟩ =
          ((v i).app ⟨X⟩).toFunctor.map (eqToHom h₁.symm) ≫ (y X x).iso.inv ≫
            (q.app ⟨X⟩).toFunctor.map (eqToHom h₂)) ∧
    ∀ (T : Over S) (t : T ⟶ Over.mk (D.b i)) (x : {x : T ⟶ D.W i // x ≫ D.π i = t}),
      let X := op T.left
      let y := y X (j.hom.app X x.val.left)
      let u₀ := (L.app ⟨X⟩).toFunctor.obj y.fst
      let θ₀ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨X⟩)
      (⟨u₀.snd, y.snd, ((z.app ⟨X⟩).toFunctor.mapIso
        (y.iso.symm ≪≫ θ₀.app y.fst) ≪≫ u₀.iso).symm⟩ :
        twoFiberProduct.Fiber.{1,0} e ((v i).vcomp z) X) =
          ⟨⟨⟨T.hom⟩⟩, ⟨⟨t.left⟩⟩, (D.test i).E T t x⟩

set_option backward.isDefEq.respectTransparency false in
/-- An étale member of a system of frame tests has a cartesian chart with precisely the point coordinates of that system. -/
theorem frameTestChartExists
    (hL : ∀ A : Scheme.{0}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence)
    (i : I) (hv : IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (R : SpaceRep q (v i)) :
    let V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj (A i), v i, hv⟩
    ∃ (Y : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
      (j : yoneda.obj (D.W i).left ≅ Y.V.obj) (s : (sectionPairPresheaf q V hZ hP).obj (op Y)),
      FrameTestChart D hP hZ q L θ i hv Y j s ∧
      ∀ Y' : AlgebraicSpaceEtaleObject P.toSchPseudofunctor, Function.Bijective
        (fun f : Y' ⟶ Y => (sectionPairPresheaf q V hZ hP).map f.op s) := by
  intro V
  let M := D.test i
  obtain ⟨j,hj,hpt⟩ := exists_chart_iso_of_lift z e q (v i) L θ hL R (D.W i).left
    (D.π i).left M.d M.bij M.nat M.snd
  obtain ⟨w,hw,c,hc,hpair⟩ := stackProperDirectImageSpaceRepChartPair_explicit hP hZ q (v i) hv R
  refine ⟨⟨⟨R.space,R.isAlgebraicSpace⟩,w,hw⟩,j,⟨ObjectProperty.homMk R.toBase,c⟩,
    ⟨hj,fun _ x => R.objOf x,hc,?_⟩,hpair⟩
  intro T t x
  exact (hpt (op T.left) x.val.left).trans (M.point T t x)

set_option backward.isDefEq.respectTransparency false in
/-- Change between cartesian charts acts on their specified comparison schemes by the pointwise image of the chart isomorphism under the classifying map. -/
theorem frameTestChartChange
    (i i' : I) (hv : IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv' : IsRepresentableWith (HoldsViaSome @Etale) (v i'))
    (Y Y' : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (j : yoneda.obj (D.W i).left ≅ Y.V.obj) (j' : yoneda.obj (D.W i').left ≅ Y'.V.obj) :
    let V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj (A i), v i, hv⟩
    let V' : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj (A i'), v i', hv'⟩
    ∀ (s : (sectionPairPresheaf q V hZ hP).obj (op Y))
      (s' : (sectionPairPresheaf q V' hZ hP).obj (op Y')),
    FrameTestChart D hP hZ q L θ i hv Y j s →
    FrameTestChart D hP hZ q L θ i' hv' Y' j' s' →
    Function.Bijective (fun f : Y ⟶ Y' => (sectionPairPresheaf q V' hZ hP).map f.op s') →
    ∀ d : V ⟶ V', ∃ (f : Y ⟶ Y') (u : D.W i ⟶ D.W i') (k : A i ⟶ A i')
      (β : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
        (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
        (((v i').vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k⟩⟩),
      (sectionPairPresheaf q V' hZ hP).map f.op s' =
        ((sectionPairFunctor q hZ hP).map d).hom.app (op Y) s ∧
      yoneda.map u.left ≫ j'.hom = j.hom ≫ f.φ.hom ∧ yoneda.map k = d.φ.hom ∧
      (∀ T p, β T p ≍ (z.app ⟨op T⟩).toFunctor.map (d.α (op T) p).hom) ∧
      FrameTestEffect D i i' k β u := by
  intro V V' s s' h h' hs' d
  obtain ⟨hj,y,hc,he⟩ := h
  obtain ⟨hj',y',hc',he'⟩ := h'
  obtain ⟨f, u₀, k₀, hf, hu, huf, hkd, hpt⟩ :=
    exists_chart_change_of_representation q hZ hP s s' hs' (D.π i).left (D.π i').left
      (Iso.refl _) (Iso.refl _) j j' (hj.trans (Category.comp_id _).symm)
      (hj'.trans (Category.comp_id _).symm) d
  have hd : yoneda.map k₀ = d.φ.hom :=
    (Category.comp_id _).symm.trans (hkd.trans (Category.id_comp _))
  have ht (X : Scheme.{0}) (t : X ⟶ (A i)) :
      (⟨⟨d.φ.hom.app (op X) t⟩⟩ : (schemeStack (A i')).toSchPseudofunctor.obj ⟨op X⟩) =
        ⟨⟨t ≫ k₀⟩⟩ :=
    congrArg (fun g : yoneda.obj (A i) ⟶ yoneda.obj (A i') =>
      (⟨⟨g.app (op X) t⟩⟩ : (schemeStack (A i')).toSchPseudofunctor.obj ⟨op X⟩)) hd.symm
  let β (X : Scheme.{0}) (t : X ⟶ (A i)) :=
    (z.app ⟨op X⟩).toFunctor.map ((d.α (op X) t).hom ≫
      ((v i').app ⟨op X⟩).toFunctor.map (eqToHom (ht X t)))
  have hk : k₀ ≫ (D.b i') = (D.b i) := D.base i i' k₀ (β (A i) (𝟙 (A i)))
  let k : Over.mk (D.b i) ⟶ Over.mk (D.b i') := Over.homMk k₀ hk
  let u : (D.W i) ⟶ (D.W i') := Over.homMk u₀ (by
    rw [← Over.w (D.π i'), ← Category.assoc, hu, Category.assoc]
    change (D.π i).left ≫ k₀ ≫ (D.b i') = (D.W i).hom
    rw [hk]
    exact Over.w (D.π i))
  have hu' : u ≫ (D.π i') = (D.π i) ≫ k := Over.OverMorphism.ext hu
  refine ⟨f,u,k₀,β,hf,huf,hd,?_,hu,?_⟩
  · intro T p
    dsimp [β]
    rw [Functor.map_comp,eqToHom_map,eqToHom_map]
    exact comp_eqToHom_heq _ _
  intro T t x q' y₀ hy
  have hq : q' = t ≫ k := by
    rw [← y₀.property,← hy,Category.assoc,hu',← Category.assoc,x.property]
  subst q'
  let x' : {x : T ⟶ (D.W i') // x ≫ (D.π i') = t ≫ k} :=
    ⟨x.val ≫ u, by rw [Category.assoc, hu', ← Category.assoc, x.property]⟩
  let X := op T.left
  let ξ := j.hom.app X x.val.left
  obtain ⟨hξ, ht₀, hsq⟩ := hpt T.left x.val.left
  have hbase : s.1.hom.app X ξ = t.left :=
    ht₀.symm.trans (congrArg CommaMorphism.left x.property)
  have : CategoryTheory.IsDiscrete ((schemeStack S).toSchPseudofunctor.obj ⟨X⟩) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj S) ⟨X⟩
  have hcomp := chart_change_of_section_points
    (z.app ⟨X⟩).toFunctor (e.app ⟨X⟩).toFunctor (q.app ⟨X⟩).toFunctor
    ((v i).app ⟨X⟩).toFunctor ((v i').app ⟨X⟩).toFunctor (L.app ⟨X⟩).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨X⟩))
    (y X) (y' X)
    (fun x => (Y.v.app ⟨X⟩).toFunctor.obj ⟨⟨x⟩⟩)
    (fun x => (Y'.v.app ⟨X⟩).toFunctor.obj ⟨⟨x⟩⟩)
    (fun x => ⟨⟨s.1.hom.app X x⟩⟩) (fun x => ⟨⟨s'.1.hom.app X x⟩⟩)
    (fun x => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s.2 ⟨X⟩)).app ⟨⟨x⟩⟩)
    (fun x => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s'.2 ⟨X⟩)).app ⟨⟨x⟩⟩)
    (by simpa only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using hc X)
    (by simpa only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using hc' X) (fun t => ⟨⟨d.φ.hom.app X t.down.as⟩⟩) (fun t => d.α X t.down.as)
    (x := ξ) hξ (f.α X ξ).hom
    (by simpa only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv] using hsq)
    (s := ⟨⟨T.hom⟩⟩) (t := ⟨⟨t.left⟩⟩) (t' := ⟨⟨(t ≫ k).left⟩⟩)
    (congrArg (fun g => ULift.up (Discrete.mk g)) hbase) (ht T.left t.left)
    ((D.test i).E T t x) ((D.test i').E T (t ≫ k) x') (he T t x) (he' T (t ≫ k) x')
  have hy' : y₀ = x' := Subtype.ext hy.symm
  rw [hy']
  exact hcomp.heq

end HodgeAtoms
