module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

section Helpers

open Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory


/-- An étale atlas of an algebraic space is an étale morphism of algebraic spaces. -/
theorem isEtaleSpaceHom_of_etaleAtlas {Q : Scheme.{u}} {B : AlgSpace.{u}}
    (a : AlgSpace.ofScheme.obj Q ⟶ B) (ha : EtaleAtlas a.hom) : IsEtaleSpaceHom a := by
  refine isEtaleSpaceHom_of_isPullback a fun T t => ?_
  have hr := ha.relativelyRepresentable
  refine ⟨yoneda.obj (hr.pullback t), IsAlgebraicSpace.yoneda_obj _, hr.fst t,
    yoneda.map (hr.snd t), hr.isPullback t, ⟨⟨_, 𝟙 _, .of_isIso _⟩, ?_⟩⟩
  simpa using ha.etale_snd t


/-- The base change of an étale morphism of algebraic spaces is étale. -/
theorem isEtaleSpaceHom_of_isPullback_fst {P W U V : AlgSpace.{u}} (p₁ : P ⟶ W) (p₂ : P ⟶ U)
    (f : W ⟶ V) (r : U ⟶ V) (h : IsPullback p₁.hom p₂.hom f.hom r.hom)
    (hr : IsEtaleSpaceHom r) : IsEtaleSpaceHom p₁ := by
  refine isEtaleSpaceHom_of_isPullback _ fun T t => ?_
  rw [isEtaleSpaceHom_iff] at hr
  obtain ⟨R, hR⟩ := hr.2.2 T (HodgeAtoms.Stack.ofPresheafHom (t ≫ f.hom))
  obtain ⟨k, hk⟩ := SpaceRep.exists_isPullback
    (m := HodgeAtoms.Stack.ofPresheafHom r.hom) R
  have hk' : IsPullback k R.toBase r.hom (t ≫ f.hom) := hk
  let l : R.space ⟶ P.obj := h.lift (R.toBase ≫ t) k (by
    rw [Category.assoc, hk'.w])
  have hl₁ : l ≫ p₁.hom = R.toBase ≫ t := h.lift_fst _ _ _
  have hl₂ : l ≫ p₂.hom = k := h.lift_snd _ _ _
  refine ⟨R.space, R.isAlgebraicSpace, l, R.toBase, ?_, hR⟩
  exact IsPullback.of_right (h₁₂ := p₂.hom) (v₁₃ := r.hom) (h₂₂ := f.hom)
    (by rw [hl₂]; exact hk') hl₁ h.flip

/-- A point of `W` and a point of `U` with the same image in `V` lift to a point of any étale
atlas of the fibre product `W ×_V U`. -/
theorem exists_points_lift_of_isPullback {P W U V : SchemePresheaf.{u}} {p₁ : P ⟶ W} {p₂ : P ⟶ U}
    {f : W ⟶ V} {r : U ⟶ V} (h : IsPullback p₁ p₂ f r) {Q : Scheme.{u}}
    {a : yoneda.obj Q ⟶ P} (ha : EtaleAtlas a) (x : Points W) (y : Points U)
    (hxy : Points.map f x = Points.map r y) :
    ∃ q : Points (yoneda.obj Q), Points.map (a ≫ p₁) q = x := by
  obtain ⟨s, rfl⟩ := Points.exists_rep x
  obtain ⟨t, rfl⟩ := Points.exists_rep y
  obtain ⟨L, hL, i, j, e⟩ := points_mk_eq_iff.1 (by simpa only [Points.map_mk] using hxy)
  have e' : f.app (op L) (W.map i.op s.x) = r.app (op L) (U.map j.op t.x) := by
    simpa [NatTrans.naturality_apply] using e
  obtain ⟨z, hz₁, -⟩ := ((Types.isPullback_iff _ _ _ _).1 (h.app (op L))).2.2 _ _ e'
  have hr := ha.relativelyRepresentable
  let z' : yoneda.obj L ⟶ P := yonedaEquiv.symm z
  obtain ⟨l⟩ : Nonempty L := by
    obtain ⟨K, hK, ⟨eL⟩⟩ := hL
    let _ := hK.toField
    let eL : L ≅ Spec (CommRingCat.of K) := eL
    exact ⟨eL.inv default⟩
  obtain ⟨w, -⟩ := (ha.surjective_snd z').surj l
  let κ := (hr.pullback z').residueField w
  let ι : Spec κ ⟶ hr.pullback z' := (hr.pullback z').fromSpecResidueField w
  let φ : hr.pullback z' ⟶ Q := yoneda.preimage (hr.fst z')
  have hφ : yoneda.map φ = hr.fst z' := Functor.map_preimage _ _
  have hsq : yoneda.map (ι ≫ φ) ≫ a = yoneda.map (ι ≫ hr.snd z') ≫ z' := by
    simp only [Functor.map_comp, Category.assoc, hφ, hr.w]
  have hval : a.app (op (Spec κ)) (ι ≫ φ) = P.map (ι ≫ hr.snd z').op z := by
    have h0 := NatTrans.congr_app hsq (op (Spec κ))
    have := ConcreteCategory.congr_hom h0 (𝟙 (Spec κ))
    simpa [z', yonedaEquiv_symm_app_apply] using this
  have h1 : p₁.app (op (Spec κ)) (a.app _ (ι ≫ φ)) = W.map ((ι ≫ hr.snd z') ≫ i).op s.x := by
    rw [hval, NatTrans.naturality_apply, hz₁]
    simp
  refine ⟨Points.mk ⟨Spec κ, ⟨κ, Field.toIsField _, ⟨Iso.refl _⟩⟩, ι ≫ φ⟩, ?_⟩
  rw [Points.map_mk]
  refine Points.sound ⟨Spec κ, ⟨κ, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, (ι ≫ hr.snd z') ≫ i, ?_⟩
  change W.map (𝟙 (Spec κ)).op (p₁.app (op (Spec κ)) (a.app _ (ι ≫ φ))) = _
  refine (congrArg (fun z => W.map (𝟙 (Spec κ)).op z) h1).trans ?_
  simp

/-- Over an étale morphism `r : U ⟶ V` of algebraic spaces and any `f : W ⟶ V`, an étale atlas of
`W ×_V U` is a scheme with an étale map to `W`, a map to `U` over `V`, hitting every point of `W`
whose image in `V` lies in the image of `r`. -/
theorem exists_scheme_refinement_of_etale {W U V : AlgSpace.{u}} (f : W ⟶ V) (r : U ⟶ V)
    (hr : IsEtaleSpaceHom r) :
    ∃ (S : Scheme.{u}) (a : AlgSpace.ofScheme.obj S ⟶ W) (b : AlgSpace.ofScheme.obj S ⟶ U),
      a ≫ f = b ≫ r ∧ IsEtaleSpaceHom a ∧
      ∀ (x : Points W.obj) (y : Points U.obj), Points.map f.hom x = Points.map r.hom y →
        ∃ q : Points (AlgSpace.ofScheme.obj S).obj, Points.map a.hom q = x := by
  have hP := Stack.isAlgebraicSpace_pullback f.hom r.hom W.property U.property V.property
  let PS : AlgSpace.{u} := ⟨_, hP⟩
  let p₁ : PS ⟶ W := ⟨pullback.fst _ _⟩
  let p₂ : PS ⟶ U := ⟨pullback.snd _ _⟩
  have hpb : IsPullback p₁.hom p₂.hom f.hom r.hom := IsPullback.of_hasPullback _ _
  obtain ⟨S, c, hc⟩ := hP.exists_etaleAtlas
  let c' : AlgSpace.ofScheme.obj S ⟶ PS := ⟨c⟩
  refine ⟨S, c' ≫ p₁, c' ≫ p₂, ?_, ?_, fun x y hxy => ?_⟩
  · have hw : p₁ ≫ f = p₂ ≫ r := by
      ext1
      exact hpb.w
    simp only [Category.assoc, hw]
  · exact isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_of_etaleAtlas c' hc)
      (isEtaleSpaceHom_of_isPullback_fst p₁ p₂ f r hpb hr)
  · exact exists_points_lift_of_isPullback hpb hc x y hxy

/-- A morphism `c : A ⟶ V` of the small étale site whose underlying map factors through the
underlying map of `r : U ⟶ V` factors through `r` in the site. -/
theorem etaleSiteHom_exists_lift {X : SchPseudofunctor.{u}}
    {A U V : AlgebraicSpaceEtaleObject X} (c : A ⟶ V) (r : U ⟶ V) (b : A.V ⟶ U.V)
    (hb : b ≫ EtaleSiteHom.φ r = EtaleSiteHom.φ c) : ∃ h : A ⟶ U, h ≫ r = c := by
  obtain ⟨h, _, hcomp⟩ := etaleSite_overLift c r b hb
  exact ⟨h, hcomp⟩

end Helpers

/-- Pull an étale covering presieve back in the small étale site and refine it by a family
of scheme objects. The refining arrows are étale and jointly surjective on points. -/
@[blueprint "def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1"]
theorem etaleSite_pullback_refineBySchemes (X : SchPseudofunctor.{u})
    {V W : AlgebraicSpaceEtaleObject X} (f : W ⟶ V) (R : Presieve V)
    (hR : R ∈ (etalePrecoverage X) V) :
    let I := {p : Σ U : AlgebraicSpaceEtaleObject X, U ⟶ V // R p.2}
    ∃ (Q : I → AlgebraicSpaceEtaleObject X) (g : ∀ i, Q i ⟶ W),
      (∀ i, (Q i).V.obj.IsRepresentable) ∧
      (∀ i, IsEtaleSpaceHom (EtaleSiteHom.φ (g i))) ∧
      (∀ i, ((Sieve.generate R).pullback f) (g i)) ∧
      ∀ x : Points W.V.obj, ∃ (i : I) (y : Points (Q i).V.obj),
        Points.map (EtaleSiteHom.φ (g i)).hom y = x := by
  intro I
  choose S a b hab haet hsurj using fun i : I =>
    exists_scheme_refinement_of_etale (EtaleSiteHom.φ f) (EtaleSiteHom.φ i.1.2) (hR.1 i.1.2 i.2)
  let Q : I → AlgebraicSpaceEtaleObject X := fun i =>
    { V := Spaces.AlgSpace.ofScheme.obj (S i)
      v := (HodgeAtoms.Stack.ofPresheafHom (a i).hom).vcomp W.v
      isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (haet i)) W.isEtale }
  let g : ∀ i, Q i ⟶ W := fun i => (⟨a i, by open scoped Pseudofunctor.StrongTrans in exact Iso.refl _⟩ : EtaleSiteHom (Q i) W)
  refine ⟨Q, g, fun i => ?_, haet, fun i => ?_, fun x => ?_⟩
  · change (yoneda.obj (S i)).IsRepresentable
    infer_instance
  · obtain ⟨h, hh⟩ := etaleSiteHom_exists_lift (g i ≫ f) i.1.2 (b i) (hab i).symm
    exact ⟨_, h, i.1.2, i.2, hh⟩
  · obtain ⟨U, r, hr, y, hy⟩ := hR.2 (Points.map (EtaleSiteHom.φ f).hom x)
    obtain ⟨q, hq⟩ := hsurj ⟨⟨U, r⟩, hr⟩ x y hy.symm
    exact ⟨⟨⟨U, r⟩, hr⟩, q, hq⟩

end HodgeAtoms.Stack
