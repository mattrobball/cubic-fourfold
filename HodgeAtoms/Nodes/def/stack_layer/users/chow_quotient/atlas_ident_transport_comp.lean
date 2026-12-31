module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_rigid

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transporting an atlas identification (a morphism from the first component of `G x` to the
atlas point `a`) along `f` and then along `g` gives the transport along `g ≫ f`, when `x` factors
through a scheme of `B`, although the naturality isomorphisms of `G` are chosen independently. -/
@[blueprint "atlas_ident_transport_comp"]
theorem atlasIdent_transport_comp
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hF : ∀ T, (F T).IsEquivalence)
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpleft : pHom.left = p)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (G : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨b⟩)
    (hGnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'), Nonempty
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map u.toLoc).toFunctor ⋙ G b' ≅
        G b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p u))
    (A : SmoothAtlas S.X.toSchPseudofunctor)
    {D : Scheme.{u}} (hD : B.Contains D) (x0 : D ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    {M M' M'' : Scheme.{u}} (m : M ⟶ D) (f : M' ⟶ M) (g : M'' ⟶ M') (a : M ⟶ A.U)
    (γ : ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨m ≫ x0⟩⟩)).fst ⟶ ((A.map.app (.mk (op M))).toFunctor.obj (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩))) :
    HEq
      (((Classical.choice (hGnat g.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ m ≫ x0⟩⟩)).hom.fst ≫
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (show ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ m ≫ x0⟩⟩)).fst ⟶ ((A.map.app (.mk (op M'))).toFunctor.obj (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)) from ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨m ≫ x0⟩⟩)).hom.fst ≫
        (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
        ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv)
      (((Classical.choice (hGnat (g ≫ f).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨m ≫ x0⟩⟩)).hom.fst ≫
        (S.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.map γ ≫
        ((Cat.Hom.toNatIso (A.map.naturality (g ≫ f).op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) := by
  subst hpleft
  let aM := (Classical.choice (hGnat f.op)).app
    (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
      from ⟨⟨m ≫ x0⟩⟩)
  let aM' := (Classical.choice (hGnat g.op)).app
    (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M')))
      from ⟨⟨f ≫ m ≫ x0⟩⟩)
  let aMgf := (Classical.choice (hGnat (g ≫ f).op)).app
    (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
      from ⟨⟨m ≫ x0⟩⟩)
  let aD := (Classical.choice (hGnat m.op)).app
    (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
      from ⟨⟨x0⟩⟩)
  let xMobj := (G (op M)).obj (show ULift.{u + 1}
    (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
    from ⟨⟨m ≫ x0⟩⟩)
  let compIso := (Cat.Hom.toNatIso
    ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).mapComp
      f.op.toLoc g.op.toLoc)).app xMobj
  let IL := aM' ≪≫ (TauCeti.Stack.twoFiberProduct.map νproj.left pHom.left g.op).mapIso aM
  let IR := aMgf ≪≫ compIso
  let Ψ := ((TauCeti.Stack.twoFiberProduct.map νproj.left pHom.left g.op).mapIso
      ((TauCeti.Stack.twoFiberProduct.map νproj.left pHom.left f.op).mapIso aD)) ≪≫
    ((TauCeti.Stack.twoFiberProduct.map νproj.left pHom.left g.op).mapIso
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left pHom.left
        m.op f.op (f ≫ m).op rfl).app
          ((G (op D)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
            from ⟨⟨x0⟩⟩)))).symm ≪≫
    ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left pHom.left
      (f ≫ m).op g.op (g ≫ f ≫ m).op rfl).app
        ((G (op D)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
          from ⟨⟨x0⟩⟩))).symm
  let E := IL.symm ≪≫ IR
  let Φ := Ψ.symm ≪≫ E ≪≫ Ψ
  have hΦ : Φ.hom = 𝟙 _ := atlasIdent_rigid K X W U bU B hS h𝒳 S hSAlg hAS νproj V pHom F hF
    hD ((G (op D)).obj (show ULift.{u + 1}
      (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D))) from ⟨⟨x0⟩⟩))
    (g ≫ f ≫ m) Φ.hom
  have h' : Ψ.inv ≫ (IL.inv ≫ IR.hom) ≫ Ψ.hom = 𝟙 _ := hΦ
  have h1 : (IL.inv ≫ IR.hom) ≫ Ψ.hom = Ψ.hom := (Iso.inv_comp_eq_id Ψ).mp h'
  have hX : IL.inv ≫ IR.hom = Ψ.hom ≫ Ψ.inv := (Iso.eq_comp_inv Ψ).mpr h1
  have hE : IL.inv ≫ IR.hom = 𝟙 _ := by rw [hX]; exact Iso.hom_inv_id Ψ
  have key : IL.hom = IR.hom := ((Iso.inv_comp_eq_id IL).mp hE).symm
  have hfst : IL.hom.fst = IR.hom.fst := by rw [key]
  have stepL : IL.hom.fst = aM'.hom.fst ≫
      (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map aM.hom.fst := rfl
  have stepR : IR.hom.fst = aMgf.hom.fst ≫ compIso.hom.fst := rfl
  have hcomp : compIso.hom.fst =
      (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app xMobj.fst := by
    have h : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).mapComp'
        f.op.toLoc g.op.toLoc (f.op.toLoc ≫ g.op.toLoc) rfl).hom.toNatTrans.app xMobj).fst =
      (S.X.toSchPseudofunctor.mapComp' f.op.toLoc g.op.toLoc (f.op.toLoc ≫ g.op.toLoc) rfl).hom.toNatTrans.app xMobj.fst :=
      TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_fst νproj.left pHom.left
        f.op.toLoc g.op.toLoc (f.op.toLoc ≫ g.op.toLoc) rfl xMobj
    simp only [CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp] at h
    exact h
  have hfst2 : aM'.hom.fst ≫
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map aM.hom.fst =
      aMgf.hom.fst ≫ ((S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((G (op M)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
          from ⟨⟨m ≫ x0⟩⟩)).fst) := by
    rw [stepL, stepR, hcomp] at hfst
    exact hfst
  have hAinv : ((Cat.Hom.toNatIso (A.map.naturality (g ≫ f).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv =
      (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((A.map.app (.mk (op M))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)) ≫
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
        (((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv) ≫
        ((A.map.app (.mk (op M''))).toFunctor.map
          ((((schemeStack A.U).toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)))) :=
    CategoryTheory.Pseudofunctor.StrongTrans.naturality_comp_inv_app A.map f.op.toLoc g.op.toLoc _
  have hγnat : (S.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.map γ ≫
      (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((A.map.app (.mk (op M))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)) =
    (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((G (op M)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
          from ⟨⟨m ≫ x0⟩⟩)).fst ≫
      (((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor).map γ) :=
    (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.naturality γ
  have hlast : ((A.map.app (.mk (op M''))).toFunctor.map
        ((((schemeStack A.U).toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)))) = 𝟙 _ := by
    have hdisc : ((((schemeStack A.U).toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩))) = 𝟙 _ :=
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton
        ((show ULift.{u + 1} (Discrete (M'' ⟶ A.U)) from ⟨⟨g ≫ (f ≫ a)⟩⟩) ⟶
          (show ULift.{u + 1} (Discrete (M'' ⟶ A.U)) from ⟨⟨(g ≫ f) ≫ a⟩⟩)))) _ _
    rw [hdisc]
    exact CategoryTheory.Functor.map_id _ _
  apply heq_of_eq
  show aM'.hom.fst ≫ (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (aM.hom.fst ≫ (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ ≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
      ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv =
    aMgf.hom.fst ≫ (S.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.map γ ≫
      ((Cat.Hom.toNatIso (A.map.naturality (g ≫ f).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv
  have hexp1 : (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (aM.hom.fst ≫ (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ ≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) =
      (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map aM.hom.fst ≫
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ ≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) :=
    CategoryTheory.Functor.map_comp _ _ _
  have hexp2 : (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ ≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) =
      (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ) ≫
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) :=
    CategoryTheory.Functor.map_comp _ _ _
  have assocA1 := Category.assoc aM'.hom.fst
    ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map aM.hom.fst ≫
      ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ) ≫
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv)))
    ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv
  have assocA2 := Category.assoc aM'.hom.fst
    ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map aM.hom.fst)
    ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ) ≫
      (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv))
  have assocA3 := Category.assoc
    (aM'.hom.fst ≫ (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map aM.hom.fst)
    ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
      ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ))
    ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
      (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv))
  have hexp3 : (((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor).map γ) =
      (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ) := rfl
  have assocB : (aMgf.hom.fst ≫
        (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((G (op M)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
            from ⟨⟨m ≫ x0⟩⟩)).fst) ≫
      (((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor).map γ) =
    aMgf.hom.fst ≫
      ((S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((G (op M)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
            from ⟨⟨m ≫ x0⟩⟩)).fst ≫
        (((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
          (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor).map γ)) :=
    Category.assoc _ _ _
  have assocC1 := Category.assoc aMgf.hom.fst
    ((S.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.map γ ≫
      (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((A.map.app (.mk (op M))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)))
    ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
      (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv))
  have assocC2 := Category.assoc aMgf.hom.fst
    (((S.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.map γ ≫
      (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((A.map.app (.mk (op M))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩))) ≫
      (S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv))
    ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv
  have assocC3a := Category.assoc
    ((S.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.map γ ≫
      (S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((A.map.app (.mk (op M))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)))
    ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
      (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv))
    ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv
  have assocC3b := Category.assoc
    ((S.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.map γ)
    ((S.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
      ((A.map.app (.mk (op M))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)))
    ((S.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
      ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv)
  have hcompid : ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv ≫ 𝟙 _ =
      ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a⟩⟩)).inv :=
    Category.comp_id _
  erw [hexp1, hexp2, ← assocA1, ← assocA2, ← assocA3, reassoc_of% hfst2, ← hexp3, assocB,
    ← hγnat, hAinv, hlast, hcompid, assocC1, assocC2, assocC3a, assocC3b]
  rfl

end HodgeAtoms.Stack.IntegralSubstack
