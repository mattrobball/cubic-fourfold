module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_restricted_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_eta_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_square_components.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.atlasTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.atlasGeneration

/-! # The structure condition for the two projections

The two maps of inverse images from the composites of the augmentation with the
two projections to the composite with the reindexing morphism agree. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Bicategory Opposite Limits TauCeti.AlgebraicGeometry
  HodgeAtoms.Stack TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Sheaf
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

namespace HodgeAtoms.Stack

open SimplicialSpaceEtaleSite

/-- Two maps out of a left adjoint on sheaves of sets agree if they agree on
sheafified representables. -/
private theorem natTrans_ext_of_representables {C : Type w} [Category.{w} C]
    (J : GrothendieckTopology C) {D : Type u} [Category.{v} D]
    [HasWeakSheafify J (Type w)] {L L' : Sheaf J (Type w) ⥤ D}
    {R : D ⥤ Sheaf J (Type w)} (adj : L ⊣ R) (φ ψ : L ⟶ L')
    (h : ∀ V : C, φ.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) =
      ψ.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) : φ = ψ := by
  ext F
  apply (adj.homEquiv _ _).injective
  have key : ∀ (V : C) (f : (presheafToSheaf J (Type w)).obj (yoneda.obj V) ⟶ F),
      f ≫ adj.homEquiv _ _ (φ.app F) = f ≫ adj.homEquiv _ _ (ψ.app F) := by
    intro V f
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
      φ.naturality, ψ.naturality, h]
  apply ObjectProperty.hom_ext
  ext V x
  let a := sheafificationAdjunction J (Type w)
  let f := (a.homEquiv (yoneda.obj V.unop) F).symm (yonedaEquiv.symm x)
  have hf : a.homEquiv (yoneda.obj V.unop) F f = yonedaEquiv.symm x := Equiv.apply_symm_apply _ _
  have hk := congrArg (fun m => yonedaEquiv (a.homEquiv _ _ m)) (key V.unop f)
  simp only [Adjunction.homEquiv_naturality_right, hf] at hk
  simpa [yonedaEquiv] using hk

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option hygiene false in
set_option quotPrecheck false in
local notation "DoubleCover" a:max => (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a ≫ a)
set_option hygiene false in
set_option quotPrecheck false in
local notation "IdSquare" k:max =>
  ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) k).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) k).symm)
set_option hygiene false in
set_option quotPrecheck false in
local notation "FirstOver" a:max =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (DoubleCover a)).symm
set_option hygiene false in
set_option quotPrecheck false in
local notation "SecondOver" a:max =>
  ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a a).symm.trans (FirstOver a))

section Condition
variable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
  (a : SmoothAtlas X.toSchPseudofunctor)
  (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
  (eAm : ∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
    ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 X.toSchPseudofunctor)
      (DoubleCover a.map)).obj ⟨n⟩)
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (Spaces.AlgSpace.toPresheaf.obj (Am n))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "IdX" => 𝟙 (StackInGroupoids.toSchPseudofunctor X)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Mod" n:max =>
  (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack IdX (stackIdentity_isRepresentable X) a n)
set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) IdX (DoubleCover a.map)) Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DA" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) IdX a.map)
    (fun n => (Mod n).1.1) (fun n => (Mod n).1.2)
set_option hygiene false in
set_option quotPrecheck false in
local notation "HasPoints" e:max π:max =>
  (∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
    relativeCechSquareSourceHasPointsAt (fun n => (Mod n).1.2) eAm π
      (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare IdX) e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Augment" =>
  (relativeCotangentAugmentation hX.isAlgebraicStack IdX (stackIdentity_isRepresentable X) a hX)
set_option hygiene false in
set_option quotPrecheck false in
local notation "jSrc" =>
  (relativeCechPairDoubleMap a.map eAm (fun n => (Mod n).1.2))

set_option backward.isDefEq.respectTransparency false in
/-- The maps of inverse images for the two projections, after the augmentation,
agree through the comparisons of the two composites with the augmentation. -/
theorem relativeCechReindexCell_condition {π₁ π₂ : DM ⟶ DA}
    (h₁ : HasPoints (FirstOver a.map) π₁) (h₂ : HasPoints (SecondOver a.map) π₂)
    (eπ₂ : RingedToposMorphism.Iso ((Augment).comp (Ringed π₂))
      ((RingedToposMorphism.id (structureSheafCommRing X.toSchPseudofunctor)).comp
        ((Augment).comp (Ringed π₁))))
    (hchar : relativeCechDoubleCoverSecondChar hX a Am eAm h₁ h₂ eπ₂)
    (hj₁ : π₁ = jSrc ≫ semiSimplexDoubleMap₁ _)
    (hj₂ : π₂ = jSrc ≫ semiSimplexDoubleMap₂ _)
    (σ₁ : RingedToposMorphism.Iso (Ringed π₁)
      ((Ringed (semiSimplexDoubleMap₁ DA)).comp (Ringed jSrc)))
    (hσ₁ : σ₁.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hj₁) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso (semiSimplexDoubleMap₁ DA) jSrc) (Type (u + 1)) _
          (topology DA) (topology (semiSimplexDoubleFunctor.op ⋙ DA)) (topology DM)
          (pullbackFunctor_isSiteMorphism (semiSimplexDoubleMap₁ DA)).1
          (pullbackFunctor_isSiteMorphism jSrc).1
          (pullbackFunctor_isSiteMorphism (jSrc ≫ semiSimplexDoubleMap₁ DA)).1).symm)
    (σ₂ : RingedToposMorphism.Iso (Ringed π₂)
      ((Ringed (semiSimplexDoubleMap₂ DA)).comp (Ringed jSrc)))
    (hσ₂ : σ₂.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hj₂) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso (semiSimplexDoubleMap₂ DA) jSrc) (Type (u + 1)) _
          (topology DA) (topology (semiSimplexDoubleFunctor.op ⋙ DA)) (topology DM)
          (pullbackFunctor_isSiteMorphism (semiSimplexDoubleMap₂ DA)).1
          (pullbackFunctor_isSiteMorphism jSrc).1
          (pullbackFunctor_isSiteMorphism (jSrc ≫ semiSimplexDoubleMap₂ DA)).1).symm) :
    (ringedToposIsoSymm (RingedToposMorphism.leftUnitor
          ((Augment).comp (Ringed π₁)))).toGeometricIso.alpha.inv ≫
        Functor.whiskerLeft (Augment).geometric.L
          (reindexCounitEta semiSimplexDoubleFunctor semiSimplexDoubleTheta₁
            (semiSimplexDoubleMap₁ DA) (semiSimplexDoubleMap₁_app DA) jSrc π₁ σ₁) =
      eπ₂.toGeometricIso.alpha.inv ≫
        Functor.whiskerLeft (Augment).geometric.L
          (reindexCounitEta semiSimplexDoubleFunctor semiSimplexDoubleTheta₂
            (semiSimplexDoubleMap₂ DA) (semiSimplexDoubleMap₂_app DA) jSrc π₂ σ₂) := by
  refine (Iso.eq_inv_comp _).2 ?_
  refine natTrans_ext_of_representables (etaleTopology X.toSchPseudofunctor)
    ((Augment).comp (Ringed π₂)).geometric.adj _ _ fun V => ?_
  let A := (Augment).geometric.L.obj
    ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V))
  apply ((Ringed π₂).geometric.adj.homEquiv A _).injective
  refine ((Ringed π₂).geometric.adj.homEquiv_unit A _ _).trans
    (Eq.trans ?_ ((Ringed π₂).geometric.adj.homEquiv_unit A _ _).symm)
  apply ObjectProperty.hom_ext
  ext ⟨U⟩ x
  let ident := relativeCechLiftIdentification hX.isAlgebraicStack IdX
    (stackIdentity_isRepresentable X) a hX V
  obtain ⟨k, rfl⟩ : ∃ k, ident.inv.app (op U) k = x :=
    ⟨ident.hom.app (op U) x, by
      exact congrArg (fun m => m.app (op U) x) ident.hom_inv_id⟩
  let W := pullbackObj π₂ U
  obtain ⟨B1, γ1, A1, aat1, s1, ha1, hs1, hcov1⟩ :=
    simplicialSpaceEtaleSite_atlasTriangle DM π₁ W
  obtain ⟨U₁, k₁, r₁, hk⟩ := relativeCechSquareAtlasGeneration_ofModels hX hX.isAlgebraicStack
    IdX (stackIdentity_isRepresentable X) a IdX IdX IdX (IdSquare IdX) (DoubleCover a.map) Am eAm
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map) (FirstOver a.map) h₁ V B1
    (ObjectProperty.FullSubcategory.obj W).right γ1.hom.right A1 aat1 ha1 s1 hs1
    (restrictTwistedAm IdX IdX (DoubleCover a.map) Am eAm γ1
      (relativeCechSquarePullbackLift_ofModels hX.isAlgebraicStack IdX IdX
        (stackIdentity_isRepresentable X) IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map) (SecondOver a.map) π₂ h₂ U V k))
  let F := (((simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor DA).comp
    (Ringed jSrc)).geometric.L.obj A)
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1 F.property).isSeparated _ hcov1
  apply hsep.ext
  rintro B' g ⟨Y', h₀, g', hg', rfl⟩
  cases hg'
  rw [op_comp, F.obj.map_comp]
  change F.obj.map h₀.op (F.obj.map γ1.op _) = F.obj.map h₀.op (F.obj.map γ1.op _)
  refine congrArg (ConcreteCategory.hom (F.obj.map h₀.op)) ?_
  -- restrict both values to `B1`
  refine (NatTrans.naturality_apply (((eπ₂.toGeometricIso.alpha.hom ≫
      (ringedToposIsoSymm (RingedToposMorphism.leftUnitor
          ((Augment).comp (Ringed π₁)))).toGeometricIso.alpha.inv ≫
        Functor.whiskerLeft (Augment).geometric.L
          (reindexCounitEta semiSimplexDoubleFunctor semiSimplexDoubleTheta₁
            (semiSimplexDoubleMap₁ DA) (semiSimplexDoubleMap₁_app DA) jSrc π₁ σ₁)).app
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).hom) γ1.op _).symm.trans
    (Eq.trans ?_ (NatTrans.naturality_apply (((Functor.whiskerLeft (Augment).geometric.L
          (reindexCounitEta semiSimplexDoubleFunctor semiSimplexDoubleTheta₂
            (semiSimplexDoubleMap₂ DA) (semiSimplexDoubleMap₂_app DA) jSrc π₂ σ₂)).app
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).hom) γ1.op _))
  have hchar' := relativeCechDoubleCoverSecondChar_apply hX a Am eAm h₁ h₂ eπ₂ hchar
    (W := B1) (V := V) (U₁ := U₁) (k₁ := k₁) (r₁ := r₁) (U₂ := U) (k₂ := k) (r₂ := γ1) hk
  have hE1 := reindexCounitEta_app_generator semiSimplexDoubleFunctor semiSimplexDoubleTheta₁
    (semiSimplexDoubleMap₁ DA) (semiSimplexDoubleMap₁_app DA) jSrc π₁ hj₁ σ₁ hσ₁ A U₁
    (ident.inv.app (op U₁) k₁) r₁
  have hE2 := reindexCounitEta_app_generator semiSimplexDoubleFunctor semiSimplexDoubleTheta₂
    (semiSimplexDoubleMap₂ DA) (semiSimplexDoubleMap₂_app DA) jSrc π₂ hj₂ σ₂ hσ₂ A U
    (ident.inv.app (op U) k) γ1
  refine Eq.trans ?_ (hE1.trans (Eq.trans ?_ hE2.symm))
  · refine congrArg (ConcreteCategory.hom (((reindexCounitEta semiSimplexDoubleFunctor
      semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ DA) (semiSimplexDoubleMap₁_app DA) jSrc π₁
      σ₁).app A).hom.app (op B1))) ?_
    rw [ringedToposIsoSymm_alpha]
    exact hchar'
  -- the two restrictions of the sections agree on the chart of the doubled degree
  have hiso : ∀ n, IsIso ((jSrc).app n) := relativeCechPairDoubleMap_app_isIso a.map eAm
    (fun n => (Mod n).1.2)
  have hW0 : IsEtaleSpaceHom ((ObjectProperty.FullSubcategory.obj B1).hom ≫ (jSrc).app (ObjectProperty.FullSubcategory.obj B1).right) := by
    have := hiso (ObjectProperty.FullSubcategory.obj B1).right
    exact isEtaleSpaceHom_comp _ _ (ObjectProperty.FullSubcategory.property B1) (iso_isEtaleSpaceHom (asIso ((jSrc).app (ObjectProperty.FullSubcategory.obj B1).right)))
  obtain ⟨s, hs⟩ := exists_pullback_graph_factorization jSrc B1 hW0
  obtain ⟨m₁, hq₁, hm₁l, hm₁r⟩ := hs ((pullbackFunctor (semiSimplexDoubleMap₁ DA)).obj U₁)
    (r₁ ≫ eqToHom (congrArg (fun m => (pullbackFunctor m).obj U₁) hj₁) ≫
      (pullbackFunctorCompIso (semiSimplexDoubleMap₁ DA) jSrc).inv.app U₁)
  obtain ⟨m₂, hq₂, hm₂l, hm₂r⟩ := hs ((pullbackFunctor (semiSimplexDoubleMap₂ DA)).obj U)
    (γ1 ≫ eqToHom (congrArg (fun m => (pullbackFunctor m).obj U) hj₂) ≫
      (pullbackFunctorCompIso (semiSimplexDoubleMap₂ DA) jSrc).inv.app U)
  let W0 : SimplicialSpaceEtaleSite (semiSimplexDoubleFunctor.op ⋙ DA) :=
    ⟨⟨(ObjectProperty.FullSubcategory.obj B1).left, (ObjectProperty.FullSubcategory.obj B1).right, (ObjectProperty.FullSubcategory.obj B1).hom ≫ (jSrc).app (ObjectProperty.FullSubcategory.obj B1).right⟩, hW0⟩
  let B := (simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor DA).geometric.L.obj A
  let unitj := (Ringed jSrc).geometric.adj.unit.app B
  let iota := (simplicialSpaceEtaleSiteReindexInverseImageIso semiSimplexDoubleFunctor DA).inv.app A
  -- moving a generator along a factorization
  have hmove : ∀ (Z : SimplicialSpaceEtaleSite (semiSimplexDoubleFunctor.op ⋙ DA))
      (q : B1 ⟶ (pullbackFunctor jSrc).obj Z) (m : W0 ⟶ Z) (hq : q = s ≫ (pullbackFunctor jSrc).map m)
      (b : B.obj.obj (op Z)),
      ((Ringed jSrc).geometric.L.obj B).obj.map q.op (unitj.hom.app (op Z) b) =
        ((Ringed jSrc).geometric.L.obj B).obj.map s.op
          (unitj.hom.app (op W0) (B.obj.map m.op b)) := by
    intro Z q m hq b
    subst hq
    refine (CategoryTheory.Functor.map_comp_apply ((Ringed jSrc).geometric.L.obj B).obj
      ((pullbackFunctor jSrc).map m).op s.op _).trans ?_
    refine congrArg (ConcreteCategory.hom (((Ringed jSrc).geometric.L.obj B).obj.map s.op)) ?_
    exact (NatTrans.naturality_apply unitj.hom m.op b).symm
  refine (hmove _ _ m₁ hq₁ _).trans (Eq.trans ?_ (hmove _ _ m₂ hq₂ _).symm)
  refine congrArg (fun z => ((Ringed jSrc).geometric.L.obj B).obj.map s.op
    (unitj.hom.app (op W0) z)) ?_
  refine (NatTrans.naturality_apply iota.hom m₁.op _).symm.trans
    (Eq.trans ?_ (NatTrans.naturality_apply iota.hom m₂.op _))
  refine congrArg (ConcreteCategory.hom (iota.hom.app (op W0))) ?_
  let μ₁ := (reindexFunctor semiSimplexDoubleFunctor DA).map m₁ ≫
    (pullbackReindexSquareNatTrans semiSimplexDoubleFunctor DA semiSimplexDoubleTheta₁
      (semiSimplexDoubleMap₁ DA) (semiSimplexDoubleMap₁_app DA)).app U₁
  let μ₂ := (reindexFunctor semiSimplexDoubleFunctor DA).map m₂ ≫
    (pullbackReindexSquareNatTrans semiSimplexDoubleFunctor DA semiSimplexDoubleTheta₂
      (semiSimplexDoubleMap₂ DA) (semiSimplexDoubleMap₂_app DA)).app U
  have hsec : A.obj.map μ₁.op (ident.inv.app (op U₁) k₁) =
      A.obj.map μ₂.op (ident.inv.app (op U) k) := by
    refine (NatTrans.naturality_apply ident.inv μ₁.op k₁).symm.trans
      (Eq.trans ?_ (NatTrans.naturality_apply ident.inv μ₂.op k))
    refine congrArg (ConcreteCategory.hom (ident.inv.app _)) ?_
    have hleft : ∀ {π : DM ⟶ DA} {τ : semiSimplexDoubleFunctor.op ⋙ DA ⟶ DA}
        (hj : π = jSrc ≫ τ) (U' : SimplicialSpaceEtaleSite DA) (r : B1 ⟶ pullbackObj π U')
        (m : W0 ⟶ (pullbackFunctor τ).obj U'),
        HEq m.hom.left ((r ≫ eqToHom (congrArg (fun m => (pullbackFunctor m).obj U') hj) ≫
            (pullbackFunctorCompIso τ jSrc).inv.app U').hom.left ≫
          pullbackProj jSrc ((pullbackFunctor τ).obj U')) →
        m.hom.left ≫ pullbackProj τ U' = r.hom.left ≫ pullbackProj π U' := by
      intro π τ hj U' r m hm
      rw [eq_of_heq hm]
      have h := pullbackSplit_hom_left_proj semiSimplexDoubleFunctor DA τ jSrc π hj U'
      exact (Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (r.hom.left ≫ ·) h))
    have hright : ∀ {π : DM ⟶ DA} {τ : semiSimplexDoubleFunctor.op ⋙ DA ⟶ DA}
        (hj : π = jSrc ≫ τ) (U' : SimplicialSpaceEtaleSite DA) (r : B1 ⟶ pullbackObj π U')
        (m : W0 ⟶ (pullbackFunctor τ).obj U'),
        HEq m.hom.right ((r ≫ eqToHom (congrArg (fun m => (pullbackFunctor m).obj U') hj) ≫
            (pullbackFunctorCompIso τ jSrc).inv.app U').hom.right) →
        HEq m.hom.right r.hom.right := by
      intro π τ hj U' r m hm
      have h := pullbackSplit_hom_right semiSimplexDoubleFunctor DA τ jSrc π hj U'
      refine hm.trans (heq_of_eq ?_)
      exact (congrArg (r.hom.right ≫ ·) (eq_of_heq h)).trans (Category.comp_id _)
    refine relativeCechDoubleRestrictedLift_eq hX.isAlgebraicStack a Am eAm π₁ π₂ h₁ h₂
      k₁ r₁ k γ1 hk (by rw [hj₁, NatTrans.comp_app, semiSimplexDoubleMap₁_app])
      (by rw [hj₂, NatTrans.comp_app, semiSimplexDoubleMap₂_app]) _
      (reindexFunctor_obj semiSimplexDoubleFunctor W0) μ₁ μ₂ ?_ ?_ ?_ ?_
    · exact (reindexSquare_comp_hom_left _ _ _ _ _ m₁).trans
        (heq_of_eq (hleft hj₁ U₁ r₁ m₁ hm₁l))
    · refine (reindexSquare_comp_hom_right _ _ _ _ _ m₁).trans (heq_of_eq ?_)
      exact congrArg (_ ≫ ·) (eq_of_heq (hright hj₁ U₁ r₁ m₁ hm₁r))
    · exact (reindexSquare_comp_hom_left _ _ _ _ _ m₂).trans
        (heq_of_eq (hleft hj₂ U γ1 m₂ hm₂l))
    · refine (reindexSquare_comp_hom_right _ _ _ _ _ m₂).trans (heq_of_eq ?_)
      exact congrArg (_ ≫ ·) (eq_of_heq (hright hj₂ U γ1 m₂ hm₂r))
  have hcomp : ∀ {Z : SimplicialSpaceEtaleSite DA} (τ : semiSimplexDoubleFunctor.op ⋙ DA ⟶ DA)
      (θ : 𝟭 SemiSimplexCategory ⟶ semiSimplexDoubleFunctor)
      (hτ : ∀ n, τ.app n = (DA).map (θ.app n.unop).op)
      (m : W0 ⟶ (pullbackFunctor τ).obj Z) (z : A.obj.obj (op Z)),
      A.obj.map ((reindexFunctor semiSimplexDoubleFunctor DA).map m).op
          (A.obj.map ((pullbackReindexSquareNatTrans semiSimplexDoubleFunctor DA θ τ hτ).app Z).op z) =
        A.obj.map ((reindexFunctor semiSimplexDoubleFunctor DA).map m ≫
          (pullbackReindexSquareNatTrans semiSimplexDoubleFunctor DA θ τ hτ).app Z).op z := by
    intro Z τ θ hτ m z
    exact (CategoryTheory.Functor.map_comp_apply A.obj
      ((pullbackReindexSquareNatTrans semiSimplexDoubleFunctor DA θ τ hτ).app Z).op
      ((reindexFunctor semiSimplexDoubleFunctor DA).map m).op z).symm
  exact (hcomp _ _ _ m₁ _).trans (hsec.trans (hcomp _ _ _ m₂ _).symm)

end Condition
end HodgeAtoms.Stack
