module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The refined atlas chart has at least one representation of each test fibre whose
projection admits a surjective étale presentation. This is the existence step used to
transfer surjectivity to every representation. -/
@[blueprint "def.stack_layer.users.relative_duality.atlas_chart_lift_proj_surjective_rep_exists"]
theorem atlas_chart_lift_proj_surjective_rep_exists
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (V : SmoothAtlas S.toSchPseudofunctor)
    (A : SmoothAtlas (twoFibreProductStack p V.map).toSchPseudofunctor)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (Z : Scheme.{u}) (q : Z ⟶ T) (hqSurj : Surjective q)
    (v : Z ⟶ V.U)
    (θVT : (ofPresheafHom (yoneda.map v) ≫ V.map) ≅
      (ofPresheafHom (yoneda.map q) ≫ t))
    {A'U : Scheme.{u}} (a : A'U ⟶ A.U) (r : A'U ⟶ Z)
    (hPull : IsPullback a r
      ((⟨twoFibreProductStack p V.map,
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A) v)
    (hAmapSnd : A.map ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map =
      Pseudofunctor.ofPresheafMap (yoneda.map
        ((⟨twoFibreProductStack p V.map,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A)))
    (A₀ : (schemeStack A'U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hA₀ : A₀ = ofPresheafHom (yoneda.map a) ≫
      (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map))
    (B₀ : (schemeStack A'U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (hB₀ : B₀ = ofPresheafHom (yoneda.map (r ≫ q)))
    (hPullIso :
      (ofPresheafHom (yoneda.map a) ≫
        ofPresheafHom (yoneda.map
          ((⟨twoFibreProductStack p V.map,
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A))) ≅
      (ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map v)))
    (_hPullIso : hPullIso = Pseudofunctor.ofPresheafMapCompIsoOfEq
      ((yoneda.map_comp a
        ((⟨twoFibreProductStack p V.map,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A)).symm.trans
        ((congrArg yoneda.map hPull.w).trans (yoneda.map_comp r v))))
    (hRq : ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map q) ≅
      ofPresheafHom (yoneda.map (r ≫ q)))
    (_hRq : hRq =
      (Pseudofunctor.ofPresheafMapComp (yoneda.map r) (yoneda.map q)).symm ≪≫
        eqToIso (congrArg Pseudofunctor.ofPresheafMap (yoneda.map_comp r q).symm))
    (θ₀ : A₀ ≫ p ≅ B₀ ≫ t)
    (_hθ₀ : θ₀ = (by
      let Amap : (schemeStack A.U).toSchPseudofunctor ⟶
          (twoFibreProductStack p V.map).toSchPseudofunctor := A.map
      let Fst : TauCeti.Stack.twoFiberProduct.{u + 1, u} p V.map ⟶ X.toSchPseudofunctor :=
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map
      let Snd : TauCeti.Stack.twoFiberProduct.{u + 1, u} p V.map ⟶
          (schemeStack V.U).toSchPseudofunctor :=
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map
      let ofA : (schemeStack A'U).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map a)
      let ofAtlas : (schemeStack A.U).toSchPseudofunctor ⟶
          (schemeStack V.U).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map
          ((⟨twoFibreProductStack p V.map,
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A))
      let ofR : (schemeStack A'U).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map r)
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack V.U).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map v)
      let ofQ : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map q)
      calc A₀ ≫ p
          ≅ (ofA ≫ (Amap ≫ Fst)) ≫ p := eqToIso (congrArg (· ≫ p) hA₀)
        _ ≅ ofA ≫ ((Amap ≫ Fst) ≫ p) := α_ ofA (Amap ≫ Fst) p
        _ ≅ ofA ≫ (Amap ≫ (Fst ≫ p)) := whiskerLeftIso ofA (α_ Amap Fst p)
        _ ≅ ofA ≫ (Amap ≫ (Snd ≫ V.map)) :=
          whiskerLeftIso ofA (whiskerLeftIso Amap (twoFibreProductComm.{u, u + 1} p V.map))
        _ ≅ ofA ≫ ((Amap ≫ Snd) ≫ V.map) :=
          whiskerLeftIso ofA (α_ Amap Snd V.map).symm
        _ ≅ ofA ≫ (ofAtlas ≫ V.map) :=
          whiskerLeftIso ofA (whiskerRightIso (eqToIso hAmapSnd) V.map)
        _ ≅ (ofA ≫ ofAtlas) ≫ V.map := (α_ ofA ofAtlas V.map).symm
        _ ≅ (ofR ≫ ofV) ≫ V.map := whiskerRightIso hPullIso V.map
        _ ≅ ofR ≫ (ofV ≫ V.map) := α_ ofR ofV V.map
        _ ≅ ofR ≫ (ofQ ≫ t) := whiskerLeftIso ofR θVT
        _ ≅ (ofR ≫ ofQ) ≫ t := (α_ ofR ofQ t).symm
        _ ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t := whiskerRightIso hRq t
        _ ≅ B₀ ≫ t := eqToIso (congrArg (· ≫ t) hB₀).symm))
    (T' : Scheme.{u})
    (t' : (schemeStack T').toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor) :
    ∃ R' : SpaceRep (twoFibreProductLift p t A₀ B₀ θ₀) t',
      HoldsViaSome @Surjective R'.toBase := by
  obtain ⟨R⟩ : Nonempty (SpaceRep (twoFibreProductLift p t A₀ B₀ θ₀) t') := by
    subst A₀
    subst B₀
    exact atlas_chart_lift_space_rep p V A t a (r ≫ q) θ₀ T' t'
  refine ⟨R, ?_⟩
  obtain ⟨b, tW, RW, e, _, _, hcomp⟩ :=
    atlas_chart_lift_factorization p V A t Z q v θVT a r hPull hAmapSnd
      A₀ hA₀ B₀ hB₀ hPullIso _hPullIso hRq θ₀ _hθ₀ T' t' R
  let W := pullback q b
  let w : W ⟶ T' := pullback.snd q b
  have : Surjective q := hqSurj
  have hw : Surjective w := by
    dsimp only [w]
    infer_instance
  obtain ⟨R', hR'⟩ := ((isRepresentableWith_iff A.map).mp A.isSurjective).2.2 W tW
  obtain ⟨U, aU, hU⟩ := RW.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation RW.space := ⟨U, aU, hU⟩
  obtain ⟨π', hπ'⟩ := (holdsViaSome_iff_exists R'.toBase).mp hR'
  have hπ := etalePresentation_surjective_of_spaceRep RW R' π π' hπ'
  let πR : EtalePresentation R.space :=
    ⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩
  apply (holdsViaSome_iff_exists R.toBase).mpr
  refine ⟨πR, ?_⟩
  change Surjective (yoneda.preimage ((π.a ≫ e.hom) ≫ R.toBase))
  rw [hcomp π.a]
  refine ⟨fun y => ?_⟩
  obtain ⟨x, hx⟩ := hw.surj y
  obtain ⟨z, hz⟩ := hπ.surj x
  exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]; exact hx⟩

end HodgeAtoms.Stack
