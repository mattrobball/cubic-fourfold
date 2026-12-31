module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_proj_surjective_rep_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The projection of any algebraic space representing the 2-fibre product of the refined
chart with a test scheme is surjective. The maps from the refining scheme to `V.U` and `T`
are equipped with a specified compatibility 2-isomorphism over `S`; the lift uses the
coherence induced by that 2-isomorphism and the atlas pullback square. -/
@[blueprint "def.stack_layer.users.relative_duality.atlas_chart_lift_proj_surjective"]
theorem atlas_chart_lift_proj_surjective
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
          ≅ (ofA ≫ (Amap ≫ Fst)) ≫ p :=
            eqToIso (congrArg (· ≫ p) hA₀)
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
        _ ≅ B₀ ≫ t :=
          eqToIso (congrArg (· ≫ t) hB₀).symm))
    (T' : Scheme.{u})
    (t' : (schemeStack T').toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor)
      (R : SpaceRep (twoFibreProductLift p t A₀ B₀ θ₀) t') :
    HoldsViaSome @Surjective R.toBase := by
  have hSurjRep : ∃ R' : SpaceRep (twoFibreProductLift p t A₀ B₀ θ₀) t',
      HoldsViaSome @Surjective R'.toBase := by
    exact atlas_chart_lift_proj_surjective_rep_exists
      p V A t Z q hqSurj v θVT a r hPull hAmapSnd A₀ hA₀ B₀ hB₀
      hPullIso _hPullIso hRq _hRq θ₀ _hθ₀ T' t'
  obtain ⟨R', hR'⟩ := hSurjRep
  obtain ⟨U, aU, hU⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation R.space := ⟨U, aU, hU⟩
  obtain ⟨π', hπ'⟩ := hR'
  exact ⟨π, etalePresentation_surjective_of_spaceRep R R' π π' hπ'⟩

end HodgeAtoms.Stack
