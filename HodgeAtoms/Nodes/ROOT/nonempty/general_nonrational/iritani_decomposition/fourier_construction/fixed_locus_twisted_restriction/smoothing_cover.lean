module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.charts_cover_component
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Any collection of pointed étale neighbourhoods of an étale atlas
induces affine étale charts on every DM test, with specified comparison cells. -/
theorem bigJFixed_smoothing_cover {Q N : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (z : StackInGroupoids.Hom Q N) {U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) N)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (W : U → Scheme.{0}) (a : ∀ x, W x ⟶ U) (ha : ∀ x, Etale (a x))
    (hc : ∀ x, x ∈ Set.range (a x)) :
    ∃ (I : Type) (R : I → CommRingCat.{0})
      (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (R i))) Q)
      (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i)),
      (etaleTopology Q.toSchPseudofunctor).CoversTop
        (fun i => ⟨AlgSpace.ofScheme.obj (Spec (R i)), t i, ht i⟩) ∧
      ∀ i, ∃ (x : U) (l : Spec (R i) ⟶ W x),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap (l ≫ a x)).vcomp p) ((t i).vcomp z)) := by
  obtain ⟨D,d,hd,hd'⟩ := hQ.exists_etale_atlas
  have paste {B V : Scheme.{0}} (b : B ⟶ V) (u : V ⟶ U) (v : V ⟶ D)
      (α : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap v).vcomp (d.vcomp z)) ((schemeStackMap u).vcomp p)) :
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap (b ≫ u)).vcomp p) (((schemeStackMap (b ≫ v)).vcomp d).vcomp z)) := by
    rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq b v]
    have assoc {C : Type _} [Bicategory C] {B V U D Q N : C}
        (b : B ⟶ V) (u : V ⟶ U) (v : V ⟶ D) (p : U ⟶ N) (d : D ⟶ Q) (z : Q ⟶ N)
        (α : v ≫ d ≫ z ≅ u ≫ p) :
        Nonempty (((b ≫ u) ≫ p) ≅ (((b ≫ v) ≫ d) ≫ z)) :=
      ⟨(α_ b u p) ≪≫ (b ◁ᵢ α.symm) ≪≫ (α_ b v (d ≫ z)).symm ≪≫ (α_ (b ≫ v) d z).symm⟩
    exact assoc (C := SchPseudofunctor.{0}) (schemeStackMap b) (schemeStackMap u)
      (schemeStackMap v) p d z α
  have aux (i : D) : ∃ (R : CommRingCat.{0}) (e : Spec R ⟶ D) (x : U)
      (l : Spec R ⟶ W x), Etale e ∧ i ∈ Set.range e ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap (l ≫ a x)).vcomp p) (((schemeStackMap e).vcomp d).vcomp z)) := by
    obtain ⟨V,v,u,_,hv,⟨y,hy⟩,⟨α⟩⟩ :=
      exists_affine_etale_lift_through_atlas p hp hs (d.vcomp z) i
    let x := u y
    obtain ⟨w,hw⟩ := hc x
    have := ha x
    obtain ⟨r,hr,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := u) (g := a x) y w hw.symm
    let P := pullback u (a x)
    let m := P.affineCover.idx r
    let X := P.affineCover.X m
    let k := X.isoSpec.inv ≫ P.affineCover.f m
    let b := k ≫ pullback.fst u (a x)
    let l := k ≫ pullback.snd u (a x)
    have eq : l ≫ a x = b ≫ u := by simp [l,b,pullback.condition]
    refine ⟨Γ(X,⊤), b ≫ v,x,l,by unfold b k; infer_instance,?_,?_⟩
    · obtain ⟨r',hr'⟩ := P.affineCover.covers r
      refine ⟨X.isoSpec.hom r', ?_⟩
      have hkr : k (X.isoSpec.hom r') = r := by
        rw [← Scheme.Hom.comp_apply]
        simpa [k] using hr'
      change v (pullback.fst u (a x) (k (X.isoSpec.hom r'))) = _
      rw [hkr,hr,hy]
    · rw [eq]
      exact paste b u v α
  choose R e x l he hm hα using aux
  let t := fun i => (ofPresheafHom (yoneda.map (e i))).vcomp d
  have ht (i : D) : IsRepresentableWith (HoldsViaSome @Etale) (t i) :=
    isRepresentableWith_etale_ofPresheafHom_vcomp (e i) d hd
  refine ⟨D,R,t,ht,coversTop_of_etale_over_atlas hQ d hd hd' (fun i => Spec (R i))
    e he (fun i => ⟨i, hm i⟩),fun i => ⟨x i,l i,?_⟩⟩
  have H := hα i
  rw [schemeStackMap_def (e i)] at H
  exact H

end HodgeAtoms.Stack
