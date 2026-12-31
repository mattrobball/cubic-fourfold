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
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.small_isom_chart
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_rigid
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- First step of `atlasIdent_appCompIso_hom_cast`: unfolding the cast `appCompIso`
of a `pointTrans` to the pseudofunctor composition comparison composed with casts. -/
private theorem atlasIdent_appCompIso_hom_cast₁ {G : SchPseudofunctor.{u}} {D P T : Scheme.{u}}
    (f : T ⟶ P) (q : P ⟶ D) (β : G.obj ⟨op D⟩) :
    (cast (show (((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
            (StacksBridge.mapObj (f ≫ q)) ≅
          (G.map f.op.toLoc).toFunctor.obj
            (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj
              (StacksBridge.mapObj q))) =
        (((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) ≅
          (G.map f.op.toLoc).toFunctor.obj
            (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)))
        from by rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq])
      (StacksBridge.appCompIso (pointTrans G D β) f q)).hom =
    eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
        (StacksBridge.mapObj_eq (f ≫ q))).symm ≫
      ((eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
          (StacksBridge.schemeStack_map_toLoc_mapObj f.op q)).symm ≫
        (G.mapComp (Pseudofunctor.ofPresheaf.objEquiv (op P) (StacksBridge.mapObj q)).op.toLoc
          f.op.toLoc).hom.toNatTrans.app β) ≫
      eqToHom (congrArg (fun o => (G.map f.op.toLoc).toFunctor.obj
          (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj o)) (StacksBridge.mapObj_eq q))) := by
  have castHom : ∀ {A1 A2 B1 B2 : G.obj ⟨op T⟩} (h1 : A1 = A2)
      (h2 : B1 = B2) (i : A1 ≅ B1),
      (cast (show (A1 ≅ B1) = (A2 ≅ B2) from by rw [h1, h2]) i).hom =
        eqToHom h1.symm ≫ i.hom ≫ eqToHom h2 := by
    intro A1 A2 B1 B2 h1 h2 i
    cases h1
    cases h2
    simp
  have h1 : ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
        (StacksBridge.mapObj (f ≫ q)) =
      ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) :=
    congrArg _ (StacksBridge.mapObj_eq _)
  have h2 : (G.map f.op.toLoc).toFunctor.obj
        (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj
          (StacksBridge.mapObj q)) =
      (G.map f.op.toLoc).toFunctor.obj
        (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)) :=
    congrArg _ (congrArg _ (StacksBridge.mapObj_eq q))
  erw [castHom h1 h2, StacksBridge.appCompIso_hom, pointTrans_naturality_hom_app]
  rfl

set_option linter.defProp false in
/-- Proof of `mapObj p = ⟨⟨p⟩⟩` that does not unfold while a later goal is rechecked. -/
@[irreducible]
private def atlasIdent_mapObj_eq_proof {S X : Scheme.{u}} (p : X ⟶ S) :
    StacksBridge.mapObj p = ⟨⟨p⟩⟩ :=
  StacksBridge.mapObj_eq p

set_option linter.defProp false in
/-- Proof that restriction along `f` sends `mapObj q` to `mapObj (f ≫ q)`, kept folded. -/
@[irreducible]
private def atlasIdent_toLoc_mapObj_proof {D P T : Scheme.{u}} (f : T ⟶ P) (q : P ⟶ D) :
    ((schemeStack D).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (StacksBridge.mapObj q) =
      StacksBridge.mapObj (f ≫ q) :=
  StacksBridge.schemeStack_map_toLoc_mapObj f.op q

set_option linter.defProp false in
/-- Proof that `objEquiv (mapObj q) = q`, kept folded so transport does not unfold `mapObj`. -/
@[irreducible]
private def atlasIdent_objEquiv_mapObj_proof {D P : Scheme.{u}} (q : P ⟶ D) :
    Pseudofunctor.ofPresheaf.objEquiv (op P) (StacksBridge.mapObj q) = q := by
  rw [StacksBridge.mapObj_eq]
  rfl

/-- `mapObj q` is the discrete point of the scheme morphism `q`. -/
private theorem atlasIdent_objEquiv_mapObj {D P : Scheme.{u}} (q : P ⟶ D) :
    Pseudofunctor.ofPresheaf.objEquiv (op P) (StacksBridge.mapObj q) = q :=
  atlasIdent_objEquiv_mapObj_proof q

/-- `objEquiv` sends the discrete point `⟨⟨q⟩⟩` of the Yoneda presheaf of `D` to `q`. -/
private theorem atlasIdent_objEquiv_discrete {D P : Scheme.{u}} (q : P ⟶ D) :
    Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D)
        (⟨op P⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ).as
        (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩) = q := by
  exact Equiv.apply_symm_apply _ q

/-- Transport of a composition comparison along an equality of the first leg.
The equality is abstract, so rewriting it does not unfold the pseudofunctor. -/
private theorem atlasIdent_mapComp_hom_app_of_eq
    {G : SchPseudofunctor.{u}} {P T D : Scheme.{u}}
    (f : T ⟶ P) {t q : P ⟶ D} (h : t = q) (β : G.obj ⟨op D⟩) :
    (G.mapComp t.op.toLoc f.op.toLoc).hom.toNatTrans.app β =
      eqToHom (congrArg (fun s : P ⟶ D =>
        (G.map (s.op.toLoc ≫ f.op.toLoc)).toFunctor.obj β) h) ≫
      (G.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app β ≫
      eqToHom (congrArg (fun s : P ⟶ D =>
        (G.map f.op.toLoc).toFunctor.obj
          ((G.map s.op.toLoc).toFunctor.obj β)) h.symm) := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport of the inverse composition comparison along an equality of the first leg. -/
private theorem atlasIdent_mapComp_inv_app_of_eq
    {G : SchPseudofunctor.{u}} {P T D : Scheme.{u}}
    (f : T ⟶ P) {t q : P ⟶ D} (h : t = q) (β : G.obj ⟨op D⟩) :
    (G.mapComp t.op.toLoc f.op.toLoc).inv.toNatTrans.app β =
      eqToHom (congrArg (fun s : P ⟶ D =>
        (G.map f.op.toLoc).toFunctor.obj
          ((G.map s.op.toLoc).toFunctor.obj β)) h) ≫
      (G.mapComp q.op.toLoc f.op.toLoc).inv.toNatTrans.app β ≫
      eqToHom (congrArg (fun s : P ⟶ D =>
        (G.map (s.op.toLoc ≫ f.op.toLoc)).toFunctor.obj β) h.symm) := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- At the discrete point of `q`, the composition comparison is the one along `q`. -/
private theorem atlasIdent_mapComp_hom_at_discrete
    {G : SchPseudofunctor.{u}} {D P T : Scheme.{u}}
    (f : T ⟶ P) (q : P ⟶ D) (β : G.obj ⟨op D⟩) :
    (G.mapComp
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D)
            (⟨op P⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ).as
            (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)).op.toLoc
        f.op.toLoc).hom.toNatTrans.app β =
      (G.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app β := by
  apply eq_of_heq
  rw [atlasIdent_mapComp_hom_app_of_eq f (atlasIdent_objEquiv_discrete q) β]
  apply HEq.trans
  apply eqToHom_comp_heq
  apply comp_eqToHom_heq

/-- At the discrete point of `q`, the inverse composition comparison is the one along `q`. -/
private theorem atlasIdent_mapComp_inv_at_discrete
    {G : SchPseudofunctor.{u}} {D P T : Scheme.{u}}
    (f : T ⟶ P) (q : P ⟶ D) (β : G.obj ⟨op D⟩) :
    (G.mapComp
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D)
            (⟨op P⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ).as
            (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)).op.toLoc
        f.op.toLoc).inv.toNatTrans.app β =
      (G.mapComp q.op.toLoc f.op.toLoc).inv.toNatTrans.app β := by
  apply eq_of_heq
  rw [atlasIdent_mapComp_inv_app_of_eq f (atlasIdent_objEquiv_discrete q) β]
  apply HEq.trans
  apply eqToHom_comp_heq
  apply comp_eqToHom_heq

/-- Identities cancel on either side of a morphism. The identities are hypotheses,
so the proof does not search for them by unfolding. -/
private theorem atlasIdent_cancel_id_context
    {C : Type*} [Category C] {x y : C} (f : x ⟶ x) (g : y ⟶ y) (m : x ⟶ y)
    (hf : f = 𝟙 x) (hg : g = 𝟙 y) : f ≫ m ≫ g = m := by
  rw [hf, hg, Category.id_comp, Category.comp_id]

/-- Reassociate `(u ≫ v ≫ w) ≫ x` and replace `w ≫ x`. -/
private theorem atlasIdent_assoc_tail
    {C : Type*} [Category C] {a b c d e : C}
    (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) (x : d ⟶ e) (y : c ⟶ e)
    (hw : w ≫ x = y) : (u ≫ v ≫ w) ≫ x = u ≫ v ≫ y := by
  rw [Category.assoc, Category.assoc, hw]

/-- The cast sandwich with folded proofs equals the composition comparison at `q`.
The equalities stay hypotheses, so `cases` does not unfold `mapObj`. -/
private theorem atlasIdent_cast₂_aux {G : SchPseudofunctor.{u}} {D P T : Scheme.{u}}
    (f : T ⟶ P) (q : P ⟶ D) (β : G.obj ⟨op D⟩)
    (hmap : StacksBridge.mapObj (f ≫ q) = ⟨⟨f ≫ q⟩⟩)
    (hloc : ((schemeStack D).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (StacksBridge.mapObj q) = StacksBridge.mapObj (f ≫ q))
    (hq : StacksBridge.mapObj q = ⟨⟨q⟩⟩)
    (ht : Pseudofunctor.ofPresheaf.objEquiv (op P) (StacksBridge.mapObj q) = q) :
    eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj hmap).symm ≫
      ((eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj hloc).symm ≫
        (G.mapComp (Pseudofunctor.ofPresheaf.objEquiv (op P) (StacksBridge.mapObj q)).op.toLoc
          f.op.toLoc).hom.toNatTrans.app β) ≫
      eqToHom (congrArg (fun o => (G.map f.op.toLoc).toFunctor.obj
          (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj o)) hq)) =
    (G.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app β := by
  rw [atlasIdent_mapComp_hom_app_of_eq f ht β]
  apply eq_of_heq
  apply HEq.trans
  apply eqToHom_comp_heq
  apply HEq.trans
  apply comp_eqToHom_heq
  apply HEq.trans
  apply eqToHom_comp_heq
  apply HEq.trans
  apply eqToHom_comp_heq
  apply comp_eqToHom_heq

/-- The two ways of writing the cast sandwich agree because their `eqToHom` proofs are
proofs of the same equalities. -/
private theorem atlasIdent_cast₂_irrel {G : SchPseudofunctor.{u}} {D P T : Scheme.{u}}
    (f : T ⟶ P) (q : P ⟶ D) (β : G.obj ⟨op D⟩) :
    eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
        (StacksBridge.mapObj_eq (f ≫ q))).symm ≫
      ((eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
          (StacksBridge.schemeStack_map_toLoc_mapObj f.op q)).symm ≫
        (G.mapComp (Pseudofunctor.ofPresheaf.objEquiv (op P) (StacksBridge.mapObj q)).op.toLoc
          f.op.toLoc).hom.toNatTrans.app β) ≫
      eqToHom (congrArg (fun o => (G.map f.op.toLoc).toFunctor.obj
          (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj o)) (StacksBridge.mapObj_eq q))) =
    eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
        (atlasIdent_mapObj_eq_proof (f ≫ q))).symm ≫
      ((eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
          (atlasIdent_toLoc_mapObj_proof f q)).symm ≫
        (G.mapComp (Pseudofunctor.ofPresheaf.objEquiv (op P) (StacksBridge.mapObj q)).op.toLoc
          f.op.toLoc).hom.toNatTrans.app β) ≫
      eqToHom (congrArg (fun o => (G.map f.op.toLoc).toFunctor.obj
          (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj o)) (atlasIdent_mapObj_eq_proof q))) := by
  have hmap := Subsingleton.elim (StacksBridge.mapObj_eq (f ≫ q)) (atlasIdent_mapObj_eq_proof (f ≫ q))
  have hloc := Subsingleton.elim (StacksBridge.schemeStack_map_toLoc_mapObj f.op q)
    (atlasIdent_toLoc_mapObj_proof f q)
  have hq := Subsingleton.elim (StacksBridge.mapObj_eq q) (atlasIdent_mapObj_eq_proof q)
  cases hmap
  cases hloc
  cases hq
  rfl

/-- Second step of `atlasIdent_appCompIso_hom_cast`: the casts and the composition
comparison at `objEquiv (mapObj q)` collapse to the composition comparison at `q`. -/
private theorem atlasIdent_appCompIso_hom_cast₂ {G : SchPseudofunctor.{u}} {D P T : Scheme.{u}}
    (f : T ⟶ P) (q : P ⟶ D) (β : G.obj ⟨op D⟩) :
    eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
        (StacksBridge.mapObj_eq (f ≫ q))).symm ≫
      ((eqToHom (congrArg ((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
          (StacksBridge.schemeStack_map_toLoc_mapObj f.op q)).symm ≫
        (G.mapComp (Pseudofunctor.ofPresheaf.objEquiv (op P) (StacksBridge.mapObj q)).op.toLoc
          f.op.toLoc).hom.toNatTrans.app β) ≫
      eqToHom (congrArg (fun o => (G.map f.op.toLoc).toFunctor.obj
          (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj o)) (StacksBridge.mapObj_eq q))) =
    (G.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app β :=
  (atlasIdent_cast₂_irrel f q β).trans
    (atlasIdent_cast₂_aux f q β (atlasIdent_mapObj_eq_proof (f ≫ q))
      (atlasIdent_toLoc_mapObj_proof f q) (atlasIdent_mapObj_eq_proof q)
      (atlasIdent_objEquiv_mapObj_proof q))

/-- The hom component of the cast `appCompIso` of a `pointTrans` is the composition
comparison of the pseudofunctor. -/
private theorem atlasIdent_appCompIso_hom_cast {G : SchPseudofunctor.{u}} {D P T : Scheme.{u}}
    (f : T ⟶ P) (q : P ⟶ D) (β : G.obj ⟨op D⟩) :
    (cast (show (((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
            (StacksBridge.mapObj (f ≫ q)) ≅
          (G.map f.op.toLoc).toFunctor.obj
            (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj
              (StacksBridge.mapObj q))) =
        (((pointTrans G D β).app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) ≅
          (G.map f.op.toLoc).toFunctor.obj
            (((pointTrans G D β).app ⟨op P⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)))
        from by rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq])
      (StacksBridge.appCompIso (pointTrans G D β) f q)).hom =
    (G.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app β := by
  rw [atlasIdent_appCompIso_hom_cast₁ f q β, atlasIdent_appCompIso_hom_cast₂ f q β]

/-- Transport along a morphism commutes with converting a `pointTrans` isomorphism
between the two points over `D` to an atlas identification. -/
private theorem atlasIdent_chart_comm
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
    {D : Scheme.{u}} (hD : B.Contains D) (x : D ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin) (a : D ⟶ A.U) :
    ∀ {P T : Scheme.{u}} (q : P ⟶ D) (f : T ⟶ P)
      (iP : ((pointTrans S.X.toSchPseudofunctor D (((G (op D)).obj (show ULift.{u + 1}
      (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
      from ⟨⟨x⟩⟩)).fst)).app ⟨op P⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩) ≅
            ((pointTrans S.X.toSchPseudofunctor D ((A.map.app (.mk (op D))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩))).app ⟨op P⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)),
      HEq
        (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op P)))
            from ⟨⟨q ≫ x⟩⟩)).hom.fst ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (((Classical.choice (hGnat q.op)).app (show ULift.{u + 1}
                (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
                from ⟨⟨x⟩⟩)).hom.fst ≫ iP.hom ≫
              ((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv)
        (((Classical.choice (hGnat (f ≫ q).op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
            from ⟨⟨x⟩⟩)).hom.fst ≫
          (cast (StacksBridge.mapObjIso_eq _ _ (f ≫ q) (f ≫ q))
            (StacksBridge.transpIso f
              (cast (StacksBridge.mapObjIso_eq _ _ q q).symm iP))).hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality (f ≫ q).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) := by
  subst hpleft
  set β1 := (((G (op D)).obj (show ULift.{u + 1}
    (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
    from ⟨⟨x⟩⟩)).fst) with hβ1
  set β2 := ((A.map.app (.mk (op D))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)) with hβ2
  intro P T q f iP
  let xD := (show ULift.{u + 1}
    (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D))) from ⟨⟨x⟩⟩)
  let yD := (G (op D)).obj xD
  let Lq := (Classical.choice (hGnat q.op)).app xD
  let Lf := (Classical.choice (hGnat f.op)).app (show ULift.{u + 1}
    (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op P))) from ⟨⟨q ≫ x⟩⟩)
  let Lfq := (Classical.choice (hGnat (f ≫ q).op)).app xD
  let κ := (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).mapComp
    q.op.toLoc f.op.toLoc)).app yD
  let IL := Lf ≪≫ (TauCeti.Stack.twoFiberProduct.map νproj.left pHom.left f.op).mapIso Lq
  let IR := Lfq ≪≫ κ
  let E := IL.symm ≪≫ IR
  let Φ := κ ≪≫ E ≪≫ κ.symm
  have hΦ : Φ.hom = 𝟙 _ := atlasIdent_rigid K X W U bU B hS h𝒳 S hSAlg hAS νproj V pHom F hF
    hD yD (f ≫ q) Φ.hom
  have hΦ' : κ.hom ≫ E.hom ≫ κ.inv = 𝟙 _ := hΦ
  have hE : E.hom = 𝟙 _ := by
    have h := congrArg (fun t => κ.inv ≫ t ≫ κ.hom) hΦ'
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp, Iso.inv_hom_id] at h
    exact h
  have key : IL.hom = IR.hom := ((Iso.inv_comp_eq_id IL).mp hE).symm
  have hfst : IL.hom.fst = IR.hom.fst := by rw [key]
  have stepL : IL.hom.fst = Lf.hom.fst ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.hom.fst := rfl
  have stepR : IR.hom.fst = Lfq.hom.fst ≫ κ.hom.fst := rfl
  have hκ : κ.hom.fst = (S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app
      yD.fst := by
    have h : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).mapComp'
          q.op.toLoc f.op.toLoc (q.op.toLoc ≫ f.op.toLoc) rfl).hom.toNatTrans.app yD).fst =
        (S.X.toSchPseudofunctor.mapComp' q.op.toLoc f.op.toLoc (q.op.toLoc ≫ f.op.toLoc)
          rfl).hom.toNatTrans.app yD.fst :=
      TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_fst νproj.left pHom.left
        q.op.toLoc f.op.toLoc (q.op.toLoc ≫ f.op.toLoc) rfl yD
    simp only [CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp] at h
    exact h
  have hfst2 : Lf.hom.fst ≫ (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.hom.fst =
      Lfq.hom.fst ≫ (S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app
        β1 := by
    rw [stepL, stepR, hκ] at hfst
    exact hfst
  have hLqhom : Lq.hom.fst ≫ Lq.inv.fst = 𝟙 _ := by
    have h := congrArg (fun φ => φ.fst) Lq.hom_inv_id
    exact h
  have hLqinv : Lq.inv.fst ≫ Lq.hom.fst = 𝟙 _ := by
    have h := congrArg (fun φ => φ.fst) Lq.inv_hom_id
    exact h
  have hmaphom : (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.hom.fst ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.inv.fst = 𝟙 _ := by
    erw [← CategoryTheory.Functor.map_comp, hLqhom, CategoryTheory.Functor.map_id]
  have hmapinv : (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.inv.fst ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.hom.fst = 𝟙 _ := by
    erw [← CategoryTheory.Functor.map_comp, hLqinv, CategoryTheory.Functor.map_id]
  have castHom : ∀ {A1 A2 B1 B2 : S.X.toSchPseudofunctor.obj ⟨op T⟩} (h1 : A1 = A2)
      (h2 : B1 = B2) (i : A1 ≅ B1),
      (cast (show (A1 ≅ B1) = (A2 ≅ B2) from by rw [h1, h2]) i).hom =
        eqToHom h1.symm ≫ i.hom ≫ eqToHom h2 := by
    intro A1 A2 B1 B2 h1 h2 i
    cases h1
    cases h2
    simp
  have castHomInv : ∀ {A1 A2 B1 B2 : S.X.toSchPseudofunctor.obj ⟨op T⟩} (h1 : A1 = A2)
      (h2 : B1 = B2) (i : A1 ≅ B1),
      (cast (show (A1 ≅ B1) = (A2 ≅ B2) from by rw [h1, h2]) i).inv =
        eqToHom h2.symm ≫ i.inv ≫ eqToHom h1 := by
    intro A1 A2 B1 B2 h1 h2 i
    cases h1
    cases h2
    simp
  have happ := atlasIdent_appCompIso_hom_cast (G := S.X.toSchPseudofunctor) f q
  have hA : Lf.hom.fst = Lfq.hom.fst ≫
      (cast (show (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (StacksBridge.mapObj (f ≫ q)) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (StacksBridge.mapObj q))) =
          (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)))
          from by rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq])
        (StacksBridge.appCompIso (pointTrans S.X.toSchPseudofunctor D β1) f q)).hom ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.inv.fst := by
    rw [happ β1]
    erw [← Category.assoc, ← hfst2, Category.assoc, hmaphom, Category.comp_id]
  have hlast : ((A.map.app (.mk (op T))).toFunctor.map
      ((((schemeStack A.U).toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).inv.toNatTrans.app
        (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)))) = 𝟙 _ := by
    have hdisc : ((((schemeStack A.U).toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩))) = 𝟙 _ :=
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton
        ((show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨f ≫ (q ≫ a)⟩⟩) ⟶
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨(f ≫ q) ≫ a⟩⟩)))) _ _
    rw [hdisc]
    exact CategoryTheory.Functor.map_id _ _
  have hB : ((Cat.Hom.toNatIso (A.map.naturality (f ≫ q).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv =
      (S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app β2 ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
      (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv) ≫
      ((A.map.app (.mk (op T))).toFunctor.map
        ((((schemeStack A.U).toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)))) :=
    CategoryTheory.Pseudofunctor.StrongTrans.naturality_comp_inv_app A.map
      q.op.toLoc f.op.toLoc _
  erw [hlast, Category.comp_id] at hB
  have htail2 : (S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).inv.toNatTrans.app β2 ≫
      ((Cat.Hom.toNatIso (A.map.naturality (f ≫ q).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv =
    (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
      (((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
      (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv) := by
    have h0 : (S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).inv.toNatTrans.app β2 ≫
        (S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app β2 = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app β2)
        (Iso.inv_hom_id (S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc))
    rw [hB]
    erw [← Category.assoc, h0, Category.id_comp]
    rfl
  have h1a : ((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
        (StacksBridge.mapObj (f ≫ q)) =
      ((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) :=
    congrArg _ (StacksBridge.mapObj_eq _)
  have h2a : (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
          (StacksBridge.mapObj q)) =
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)) :=
    congrArg _ (congrArg _ (StacksBridge.mapObj_eq q))
  have hexpT := congrArg Iso.hom (StacksBridge.transpIso_cast_eq
    (pointTrans S.X.toSchPseudofunctor D β1) (pointTrans S.X.toSchPseudofunctor D β2) f iP)
  have hexpL : (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (Lq.hom.fst ≫ iP.hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) =
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.hom.fst ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map iP.hom ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) := by
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  apply heq_of_eq
  show Lf.hom.fst ≫ (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (Lq.hom.fst ≫ iP.hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv =
    Lfq.hom.fst ≫ (cast (StacksBridge.mapObjIso_eq _ _ (f ≫ q) (f ≫ q))
        (StacksBridge.transpIso f (cast (StacksBridge.mapObjIso_eq _ _ q q).symm iP))).hom ≫
      ((Cat.Hom.toNatIso (A.map.naturality (f ≫ q).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv
  have step1 : Lf.hom.fst ≫ (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (Lq.hom.fst ≫ iP.hom ≫
            ((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv =
      (Lfq.hom.fst ≫ (cast (show (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (StacksBridge.mapObj (f ≫ q)) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (StacksBridge.mapObj q))) =
          (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)))
          from by rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq])
        (StacksBridge.appCompIso (pointTrans S.X.toSchPseudofunctor D β1) f q)).hom ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.inv.fst) ≫
        ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.hom.fst ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map iP.hom ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv)) ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv := by
        erw [hexpL, hA, Category.assoc]
  have step2 : (Lfq.hom.fst ≫ (cast (show (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (StacksBridge.mapObj (f ≫ q)) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (StacksBridge.mapObj q))) =
          (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)))
          from by rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq])
        (StacksBridge.appCompIso (pointTrans S.X.toSchPseudofunctor D β1) f q)).hom ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.inv.fst) ≫
        ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.hom.fst ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map iP.hom ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv)) ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv =
      Lfq.hom.fst ≫ (cast (show (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (StacksBridge.mapObj (f ≫ q)) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (StacksBridge.mapObj q))) =
          (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)))
          from by rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq])
        (StacksBridge.appCompIso (pointTrans S.X.toSchPseudofunctor D β1) f q)).hom ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map iP.hom ≫
          ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv) := by
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.inv.fst)
        ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map Lq.hom.fst)
        ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map iP.hom ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv),
      hmapinv, Category.id_comp]
    rfl
  have step3 : Lfq.hom.fst ≫ (cast (show (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (StacksBridge.mapObj (f ≫ q)) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (StacksBridge.mapObj q))) =
          (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ D)) from ⟨⟨f ≫ q⟩⟩) ≅
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)))
          from by rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq])
        (StacksBridge.appCompIso (pointTrans S.X.toSchPseudofunctor D β1) f q)).hom ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map iP.hom ≫
          ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv) =
      Lfq.hom.fst ≫ (cast (StacksBridge.mapObjIso_eq _ _ (f ≫ q) (f ≫ q))
          (StacksBridge.transpIso f (cast (StacksBridge.mapObjIso_eq _ _ q q).symm iP))).hom ≫
        ((Cat.Hom.toNatIso (A.map.naturality (f ≫ q).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv := by
    erw [hexpT, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    rw [happ β1]
    conv_rhs =>
      rw [show ((Cat.Hom.toNatIso ((pointTrans S.X.toSchPseudofunctor D β1).naturality
            f.op.toLoc)).app (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)).hom =
          ((pointTrans S.X.toSchPseudofunctor D β1).naturality f.op.toLoc).hom.toNatTrans.app
            (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩) from rfl,
        show ((Cat.Hom.toNatIso ((pointTrans S.X.toSchPseudofunctor D β2).naturality
            f.op.toLoc)).app (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)).inv =
          ((pointTrans S.X.toSchPseudofunctor D β2).naturality f.op.toLoc).inv.toNatTrans.app
            (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩) from rfl]
    erw [pointTrans_naturality_hom_app, pointTrans_naturality_inv_app]
    rw [atlasIdent_mapComp_hom_at_discrete (G := S.X.toSchPseudofunctor) f q β1]
    rw [atlasIdent_mapComp_inv_at_discrete (G := S.X.toSchPseudofunctor) f q β2]
    erw [atlasIdent_assoc_tail
      ((S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).hom.toNatTrans.app β1)
      ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map iP.hom)
      ((S.X.toSchPseudofunctor.mapComp q.op.toLoc f.op.toLoc).inv.toNatTrans.app β2)
      (((Cat.Hom.toNatIso (A.map.naturality (f ≫ q).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv)
      (hw := htail2)]
    rfl
  exact step1.trans (step2.trans step3)

/-- Chart for one atlas identification: over a scheme `D` of `B`, for a point `x` of the
normalisation and an atlas point `a`, there are a scheme `Z` of `B`, `w : Z ⟶ D` and an
isomorphism `γ` from the first component of `G (w ≫ x)` to the atlas point `w ≫ a`, such that
every such isomorphism over `M ⟶ D` is, after an étale surjection, the transport of `γ`. -/
@[blueprint "atlas_ident_chart"]
theorem atlasIdent_chart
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
    {D : Scheme.{u}} (hD : B.Contains D) (x : D ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin) (a : D ⟶ A.U) :
    ∃ (Z : Scheme.{u}) (_ : B.Contains Z) (w : Z ⟶ D)
      (γ : ((G (op Z)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z))) from ⟨⟨w ≫ x⟩⟩)).fst ≅ ((A.map.app (.mk (op Z))).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ A.U)) from ⟨⟨w ≫ a⟩⟩))),
      ∀ (M : Scheme.{u}) (m : M ⟶ D)
        (γM : ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨m ≫ x⟩⟩)).fst ≅ ((A.map.app (.mk (op M))).toFunctor.obj (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨m ≫ a⟩⟩))),
        ∃ (M' : Scheme.{u}) (c : M' ⟶ M), AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧
        ∃ r : M' ⟶ Z, r ≫ w = c ≫ m ∧
          HEq
            (((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨m ≫ x⟩⟩)).hom.fst ≫
        (S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map γM.hom ≫
        ((Cat.Hom.toNatIso (A.map.naturality c.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨m ≫ a⟩⟩)).inv)
            (((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z))) from ⟨⟨w ≫ x⟩⟩)).hom.fst ≫
        (S.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map γ.hom ≫
        ((Cat.Hom.toNatIso (A.map.naturality r.op.toLoc)).app (show ULift.{u + 1} (Discrete (Z ⟶ A.U)) from ⟨⟨w ≫ a⟩⟩)).inv) := by
  subst hpleft
  set β1 := (((G (op D)).obj (show ULift.{u + 1}
    (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
    from ⟨⟨x⟩⟩)).fst) with hβ1
  set β2 := ((A.map.app (.mk (op D))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)) with hβ2
  obtain ⟨Z, hZ, w, γpt, hchart⟩ := StacksBridge.exists_small_isom_chart B S hSAlg hAS hD β1 β2
  -- Transport commutes with conversion between pointTrans isos and atlas identifications.
  have hcomm : ∀ {P T : Scheme.{u}} (q : P ⟶ D) (f : T ⟶ P)
      (iP : ((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op P⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩) ≅
            ((pointTrans S.X.toSchPseudofunctor D β2).app ⟨op P⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P ⟶ D)) from ⟨⟨q⟩⟩)),
      HEq
        (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op P)))
            from ⟨⟨q ≫ x⟩⟩)).hom.fst ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (((Classical.choice (hGnat q.op)).app (show ULift.{u + 1}
                (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
                from ⟨⟨x⟩⟩)).hom.fst ≫ iP.hom ≫
              ((Cat.Hom.toNatIso (A.map.naturality q.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) ≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (P ⟶ A.U)) from ⟨⟨q ≫ a⟩⟩)).inv)
        (((Classical.choice (hGnat (f ≫ q).op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
            from ⟨⟨x⟩⟩)).hom.fst ≫
          (cast (StacksBridge.mapObjIso_eq _ _ (f ≫ q) (f ≫ q))
            (StacksBridge.transpIso f
              (cast (StacksBridge.mapObjIso_eq _ _ q q).symm iP))).hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality (f ≫ q).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) :=
    atlasIdent_chart_comm K X W U bU B hS h𝒳 S hSAlg hAS νproj V pHom F hF
      pHom.left rfl hUfin G hGnat A hD x a
  -- The chart iso over `Z`: convert `γpt`.
  let Lw := (Classical.choice (hGnat w.op)).app (show ULift.{u + 1}
    (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D))) from ⟨⟨x⟩⟩)
  let Aw := (Cat.Hom.toNatIso (A.map.naturality w.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)
  have hLw1 : Lw.hom.fst ≫ Lw.inv.fst = 𝟙 _ := by
    have h := congrArg (fun φ => φ.fst) Lw.hom_inv_id
    exact h
  have hLw2 : Lw.inv.fst ≫ Lw.hom.fst = 𝟙 _ := by
    have h := congrArg (fun φ => φ.fst) Lw.inv_hom_id
    exact h
  let γpt' : ((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op Z⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Z ⟶ D)) from ⟨⟨w⟩⟩) ≅
              ((pointTrans S.X.toSchPseudofunctor D β2).app ⟨op Z⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Z ⟶ D)) from ⟨⟨w⟩⟩) :=
    cast (StacksBridge.mapObjIso_eq _ _ w w) γpt
  refine ⟨Z, hZ, w, ⟨Lw.hom.fst ≫ γpt'.hom ≫ Aw.inv, Aw.hom ≫ γpt'.inv ≫ Lw.inv.fst,
    ?_, ?_⟩, ?_⟩
  · erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, hLw1]
    rfl
  · erw [Category.assoc, Category.assoc,
      ← Category.assoc Lw.inv.fst Lw.hom.fst (γpt'.hom ≫ Aw.inv), hLw2, Category.id_comp,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    rfl
  · intro M m γM
    let Lm := (Classical.choice (hGnat m.op)).app (show ULift.{u + 1}
      (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D))) from ⟨⟨x⟩⟩)
    let Am := (Cat.Hom.toNatIso (A.map.naturality m.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)
    have hLm1 : Lm.hom.fst ≫ Lm.inv.fst = 𝟙 _ := by
      have h := congrArg (fun φ => φ.fst) Lm.hom_inv_id
      exact h
    have hLm2 : Lm.inv.fst ≫ Lm.hom.fst = 𝟙 _ := by
      have h := congrArg (fun φ => φ.fst) Lm.inv_hom_id
      exact h
    let iM' : ((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op M⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (M ⟶ D)) from ⟨⟨m⟩⟩) ≅
              ((pointTrans S.X.toSchPseudofunctor D β2).app ⟨op M⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (M ⟶ D)) from ⟨⟨m⟩⟩) :=
      ⟨Lm.inv.fst ≫ γM.hom ≫ Am.hom, Am.inv ≫ γM.inv ≫ Lm.hom.fst, by erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, hLm2]; rfl, by erw [Category.assoc, Category.assoc, ← Category.assoc Lm.hom.fst Lm.inv.fst (γM.hom ≫ Am.hom), hLm1, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]⟩
    let iM : ((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op M⟩).toFunctor.obj
                (StacksBridge.mapObj m) ≅
              ((pointTrans S.X.toSchPseudofunctor D β2).app ⟨op M⟩).toFunctor.obj
                (StacksBridge.mapObj m) :=
      cast (StacksBridge.mapObjIso_eq _ _ m m).symm iM'
    obtain ⟨M', c, hce, hcs, r, hrw, hHEq⟩ := hchart M m iM
    refine ⟨M', c, hce, hcs, r, hrw, ?_⟩
    have hCm : Lm.hom.fst ≫ iM'.hom ≫ Am.inv = γM.hom := by
      show Lm.hom.fst ≫ (Lm.inv.fst ≫ γM.hom ≫ Am.hom) ≫ Am.inv = γM.hom
      erw [Category.assoc, Category.assoc,
        ← Category.assoc Lm.hom.fst Lm.inv.fst (γM.hom ≫ Am.hom ≫ Am.inv), hLm1,
        Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    have hc := hcomm m c iM'
    have hr := hcomm w r γpt'
    have hC : HEq
        (((Classical.choice (hGnat (c ≫ m).op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
            from ⟨⟨x⟩⟩)).hom.fst ≫
          (cast (StacksBridge.mapObjIso_eq _ _ (c ≫ m) (c ≫ m))
            (StacksBridge.transpIso c iM)).hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality (c ≫ m).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv)
        (((Classical.choice (hGnat (r ≫ w).op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
            from ⟨⟨x⟩⟩)).hom.fst ≫
          (cast (StacksBridge.mapObjIso_eq _ _ (r ≫ w) (r ≫ w))
            (StacksBridge.transpIso r γpt)).hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality (r ≫ w).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) := by
      have hcong : ∀ {q1 q2 : M' ⟶ D} (hq : q1 = q2)
          {i1 : ((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op M'⟩).toFunctor.obj
                  (StacksBridge.mapObj q1) ≅
                ((pointTrans S.X.toSchPseudofunctor D β2).app ⟨op M'⟩).toFunctor.obj
                  (StacksBridge.mapObj q1)}
          {i2 : ((pointTrans S.X.toSchPseudofunctor D β1).app ⟨op M'⟩).toFunctor.obj
                  (StacksBridge.mapObj q2) ≅
                ((pointTrans S.X.toSchPseudofunctor D β2).app ⟨op M'⟩).toFunctor.obj
                  (StacksBridge.mapObj q2)}, HEq i1 i2 →
          HEq
            (((Classical.choice (hGnat q1.op)).app (show ULift.{u + 1}
                (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
                from ⟨⟨x⟩⟩)).hom.fst ≫
              (cast (StacksBridge.mapObjIso_eq _ _ q1 q1) i1).hom ≫
              ((Cat.Hom.toNatIso (A.map.naturality q1.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv)
            (((Classical.choice (hGnat q2.op)).app (show ULift.{u + 1}
                (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
                from ⟨⟨x⟩⟩)).hom.fst ≫
              (cast (StacksBridge.mapObjIso_eq _ _ q2 q2) i2).hom ≫
              ((Cat.Hom.toNatIso (A.map.naturality q2.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) := by
        intro q1 q2 hq i1 i2 hi
        subst hq
        exact heq_of_eq (congrArg (fun i =>
          ((Classical.choice (hGnat q1.op)).app (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
              from ⟨⟨x⟩⟩)).hom.fst ≫
            (cast (StacksBridge.mapObjIso_eq _ _ q1 q1) i).hom ≫
            ((Cat.Hom.toNatIso (A.map.naturality q1.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) (eq_of_heq hi))
      exact hcong hrw.symm hHEq
    have hcastsymm : cast (StacksBridge.mapObjIso_eq _ _ w w).symm γpt' = γpt := by
      show cast (StacksBridge.mapObjIso_eq _ _ w w).symm
          (cast (StacksBridge.mapObjIso_eq _ _ w w) γpt) = γpt
      simp [cast_cast]
    have hrgt : cast (StacksBridge.mapObjIso_eq _ _ (r ≫ w) (r ≫ w))
          (StacksBridge.transpIso r (cast (StacksBridge.mapObjIso_eq _ _ w w).symm γpt')) =
        cast (StacksBridge.mapObjIso_eq _ _ (r ≫ w) (r ≫ w)) (StacksBridge.transpIso r γpt) := by
      rw [hcastsymm]
    have hr' : HEq
        (((Classical.choice (hGnat r.op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨w ≫ x⟩⟩)).hom.fst ≫
          (S.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map
            (Lw.hom.fst ≫ γpt'.hom ≫ Aw.inv) ≫
          ((Cat.Hom.toNatIso (A.map.naturality r.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (Z ⟶ A.U)) from ⟨⟨w ≫ a⟩⟩)).inv)
        (((Classical.choice (hGnat (r ≫ w).op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
            from ⟨⟨x⟩⟩)).hom.fst ≫
          (cast (StacksBridge.mapObjIso_eq _ _ (r ≫ w) (r ≫ w))
            (StacksBridge.transpIso r γpt)).hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality (r ≫ w).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) :=
      hr.trans (heq_of_eq (congrArg (fun j =>
        ((Classical.choice (hGnat (r ≫ w).op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
            from ⟨⟨x⟩⟩)).hom.fst ≫ j.hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality (r ≫ w).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) hrgt))
    have hc' : HEq
        (((Classical.choice (hGnat c.op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
            from ⟨⟨m ≫ x⟩⟩)).hom.fst ≫
          (S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map γM.hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality c.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨m ≫ a⟩⟩)).inv)
        (((Classical.choice (hGnat (c ≫ m).op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op D)))
            from ⟨⟨x⟩⟩)).hom.fst ≫
          (cast (StacksBridge.mapObjIso_eq _ _ (c ≫ m) (c ≫ m))
            (StacksBridge.transpIso c iM)).hom ≫
          ((Cat.Hom.toNatIso (A.map.naturality (c ≫ m).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)).inv) :=
      (heq_of_eq (congrArg (fun t =>
        ((Classical.choice (hGnat c.op)).app (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M)))
            from ⟨⟨m ≫ x⟩⟩)).hom.fst ≫
          (S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map t ≫
          ((Cat.Hom.toNatIso (A.map.naturality c.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨m ≫ a⟩⟩)).inv) hCm)).symm.trans hc
    exact hc'.trans (hC.trans hr'.symm)

end HodgeAtoms.Stack.IntegralSubstack
