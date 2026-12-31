module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mixed_quotient_chart_ff.witness.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.Stack.twoFiberProduct (liftIso)

/-- For a quotient presentation, normalization of a chosen torsor
map by an equivalence over both projections yields unique arrow lifting. -/
theorem mixedWitnessArrowOfNormalization {S : Scheme.{0}} {X B Y : StackOver S}
    (q : StackOver.Hom X Y) (p : StackOver.Hom B Y)
    {D T Z : Type*} [Category* D] [Category* T] [Category* Z]
    (σH : Y.X.toSchPseudofunctor.CoGrothendieck ⥤ Z)
    (σ : X.X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (M : D ⥤ Z) (u : σ ⋙ M ≅ map q.left ⋙ σH)
    (E : D ⥤ T) (R : T ⥤ Z) (v : E ⋙ R ≅ M)
    (t : Z)
    (r : map p.left ⋙ σH ⟶ (Functor.const _).obj t)
    [(σ ⋙ E).Full] [(σ ⋙ E).Faithful] (π : Z ⥤ Scheme.{0})
    (χ : (σ ⋙ E) ⋙ R ⋙ π ≅ Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor) :
    let K := Y.X.toSchPseudofunctor
    let C := TauCeti.Stack.twoFiberProduct.{1,0} q.left p.left
    let W := map (fst.{1,0} q.left p.left) ⋙ σ ⋙ E
    let J := snd.{1,0} q.left p.left ≫ p.left
    ∀ (ρ ψ : W ⋙ R ⟶ (Functor.const _).obj t),
      ρ = mixedCanonicalTorsorMapGen q.left p.left σ σH M u.hom E R v.hom t r →
      (∀ L : StackOver.Hom (StackOver.twoFibreProduct q p) (StackOver.twoFibreProduct q p),
        L.left.vcomp (StackOver.twoFibreProductFst q p).left =
          (StackOver.twoFibreProductFst q p).left →
        L.left.vcomp (StackOver.twoFibreProductSnd q p).left =
          (StackOver.twoFibreProductSnd q p).left →
        L.left.IsFiberwiseEquiv) →
      (∃ (L : StackOver.Hom (StackOver.twoFibreProduct q p) (StackOver.twoFibreProduct q p))
        (e : J ≅ J),
        L.left.vcomp (StackOver.twoFibreProductFst q p).left =
          (StackOver.twoFibreProductFst q p).left ∧
        L.left.vcomp (StackOver.twoFibreProductSnd q p).left =
          (StackOver.twoFibreProductSnd q p).left ∧
        L.left = lift.{1,0} q.left p.left (fst.{1,0} q.left p.left) (snd.{1,0} q.left p.left)
          (iso.{1,0} q.left p.left ≪≫ e) ∧
        ∀ (x : C.CoGrothendieck) (i : ((J.app ⟨op x.base⟩).toFunctor.obj x.fiber) ≅
          ((J.app ⟨op x.base⟩).toFunctor.obj x.fiber)),
          i.hom = (e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber →
          ρ.app ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ i⟩⟩ = ψ.app x) →
    ∀ (V : Scheme.{0}) (x y : C.obj ⟨op V⟩)
      (m : W.obj ⟨V,x⟩ ⟶ W.obj ⟨V,y⟩) (g : x.snd ⟶ y.snd),
      Function.Injective (fun k : (q.left.app ⟨op V⟩).toFunctor.obj x.fst ⟶
          (p.left.app ⟨op V⟩).toFunctor.obj y.snd =>
        σH.map ((Pseudofunctor.CoGrothendieck.ι K V).map k) ≫ r.app ⟨V,y.snd⟩) →
      π.map (R.map m) ≫ χ.hom.app ⟨V,y.fst⟩ = χ.hom.app ⟨V,x.fst⟩ →
      R.map m ≫ ψ.app ⟨V,y⟩ = ψ.app ⟨V,x⟩ →
      ∃! k : x ⟶ y, k.snd = g ∧ W.map ((Pseudofunctor.CoGrothendieck.ι _ V).map k) = m := by
  intro K C W J ρ ψ hρ hM hn V x y m g hi hm hr
  subst ρ
  obtain ⟨L,e,hq,hb,hL,he⟩ := hn
  have hV := (StackInGroupoids.Hom.isFiberwiseEquiv_iff L.left).mp (hM L hq hb) V
  rw [hL] at hV
  refine mixedWitnessTorsorMap_liftArrow σH q.left p.left σ M u E R v t r π χ ψ e V
    ?_ x y m g hi hm hr
  intro z
  let b := snd.{1,0} q.left p.left
  exact he ⟨V,z⟩ (liftIso.{1,0} p.left p.left b b e ⟨op V⟩ z) rfl

end HodgeAtoms
