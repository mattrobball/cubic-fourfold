module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.schemePresheafTwoFibrePresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom

/-! # The 2-fibre product of an algebraic space and a scheme over an algebraic stack -/

@[expose] public section

open CategoryTheory Bicategory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section AlgSpaceSchemeProduct

attribute [local instance] CategoryTheory.uliftCategory

private def algSpaceSchemeTwoFibrePresheaf {S : SchPseudofunctor.{u}}
    {X : AlgSpace.{u}} (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S)
    {T : Scheme.{u}} (g : (schemeStack T).toSchPseudofunctor ⟶ S) : SchemePresheaf.{u} :=
  schemePresheafTwoFibrePresheaf X.obj (yoneda.obj T) q g

private noncomputable def algSpaceSchemeTwoFibreEquiv {S : SchPseudofunctor.{u}}
    {X : AlgSpace.{u}} (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S)
    {T : Scheme.{u}} (g : (schemeStack T).toSchPseudofunctor ⟶ S) :
    Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q g)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (algSpaceSchemeTwoFibrePresheaf q g)) := by
  let F := algSpaceSchemeTwoFibrePresheaf q g
  have hsub : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (a b : x ⟶ y), a = b :=
    fun a b => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) a b
  have eq_of_hom : ∀ {b : Scheme.{u}ᵒᵖ}
      {c d : CategoricalPullback (q.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor},
      (c ⟶ d) → c = d :=
    fun k => categoricalPullbackULift_eq_of_hom k
  let toFApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).obj b ⥤ (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj b :=
    { obj c := ULift.up (Discrete.mk
        (⟨c.fst.down, c.snd.down, c.iso⟩ : F.obj b.as))
      map {c d} k :=
        homOfEq F (T := b.as.unop) (by cases eq_of_hom (b := b.as) k; rfl)
      map_id _ := hsub _ _
      map_comp _ _ := hsub _ _ }
  let toF : TauCeti.Stack.twoFiberProduct.{u + 1, u} q g ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F :=
    { app b := (toFApp b).toCatHom
      naturality {a b} u := Cat.Hom.isoMk (NatIso.ofComponents
        (fun c =>
          { hom := homOfEq F (T := b.as.unop) rfl
            inv := homOfEq F (T := b.as.unop) rfl
            hom_inv_id := hsub _ _
            inv_hom_id := hsub _ _ })
        (fun _ => hsub _ _))
      naturality_naturality {a b u v} _ := by
        ext x; exact hsub _ _
      naturality_id a := by
        ext x; exact hsub _ _
      naturality_comp {a b c} u v := by
        ext x; exact hsub _ _ }
  have hEquiv : ∀ b, (toF.app b).toFunctor.IsEquivalence := by
    intro ⟨b⟩
    let invF : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ ⥤ (TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).obj ⟨b⟩ :=
      { obj p := ⟨ULift.up p.down.as.fst, ULift.up p.down.as.snd, p.down.as.iso⟩
        map {p₁ p₂} k := eqToHom (by
          have h := hom_eq F (T := b.unop) k
          cases p₁ with | up d₁ => cases d₁ with | mk x₁ =>
          cases p₂ with | up d₂ => cases d₂ with | mk x₂ =>
          cases h; rfl)
        map_id _ := by apply CategoricalPullback.hom_ext <;> exact hsub _ _
        map_comp _ _ := by apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
    refine Functor.IsEquivalence.mk' invF
      (NatIso.ofComponents (fun c => eqToIso (by cases c; rfl))
        (fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _))
      (NatIso.ofComponents (fun p => eqToIso (by
          cases p with | up d => cases d with | mk x => rfl))
        (fun _ => hsub _ _))
  exact toF.equivalenceOfIsEquivalence

private theorem algSpaceSchemeTwoFibrePresheaf_isSheaf {S : StackInGroupoids.{u}}
    {X : AlgSpace.{u}} (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T : Scheme.{u}} (g : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    Presheaf.IsSheaf Scheme.fppfTopology (algSpaceSchemeTwoFibrePresheaf q g) := by
  let F := algSpaceSchemeTwoFibrePresheaf q g
  have hsub : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (a b : x ⟶ y), a = b :=
    fun a b => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) a b
  have eq_of_hom : ∀ {b : Scheme.{u}ᵒᵖ}
      {c d : CategoricalPullback (q.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor},
      (c ⟶ d) → c = d :=
    fun k => categoricalPullbackULift_eq_of_hom k
  let toP : ∀ {b : Scheme.{u}ᵒᵖ}, F.obj b →
      CategoricalPullback (q.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor :=
    fun p => ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
  let ofP : ∀ {b : Scheme.{u}ᵒᵖ},
      CategoricalPullback (q.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor → F.obj b :=
    fun c => ⟨c.fst.down, c.snd.down, c.iso⟩
  have toP_ofP : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (q.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      toP (ofP c) = c := fun c => by cases c; rfl
  have hmap : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (p : F.obj b),
      toP (F.map u p) = ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).map u.toLoc).toFunctor.obj (toP p) :=
    fun u p => toP_ofP _
  have : (ofAlgSpace X).toSchPseudofunctor.IsStack Scheme.fppfTopology := (ofAlgSpace X).isStack
  have : S.toSchPseudofunctor.IsStack Scheme.fppfTopology := S.isStack
  have : (schemeStack T).toSchPseudofunctor.IsStack Scheme.fppfTopology :=
    (schemeStack T).isStack
  have : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).IsStack Scheme.fppfTopology :=
    twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology q g
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR x hx
  have hEq : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).toDescentData
      (fun f : R.arrows.category => f.obj.hom)).IsEquivalence :=
    ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).isStackFor' R hR).isEquivalence
  let D : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).DescentData
      (fun f : R.arrows.category => f.obj.hom) :=
    { obj i := toP (x i.obj.hom i.property)
      hom Y _ i₁ i₂ f₁ f₂ hf₁ hf₂ := eqToHom (by
        have hc : F.map f₁.op (x i₁.obj.hom i₁.property) =
            F.map f₂.op (x i₂.obj.hom i₂.property) :=
          hx f₁ f₂ i₁.property i₂.property (hf₁.trans hf₂.symm)
        exact (hmap f₁.op _).symm.trans ((congrArg toP hc).trans (hmap f₂.op _)))
      pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        apply CategoricalPullback.hom_ext <;> exact hsub _ _
      hom_self := fun _ _ _ _ _ => by
        apply CategoricalPullback.hom_ext <;> exact hsub _ _
      hom_comp := fun _ _ _ _ _ _ _ _ _ _ _ => by
        apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
  let c := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).toDescentData
    (fun f : R.arrows.category => f.obj.hom)).objPreimage D
  let α := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).toDescentData
    (fun f : R.arrows.category => f.obj.hom)).objObjPreimageIso D
  refine ⟨ofP c, ?_, ?_⟩
  · intro V f hf
    have hk := α.hom.hom (R.arrows.categoryMk f hf)
    have heq : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).map f.op.toLoc).toFunctor.obj c =
        toP (x f hf) := eq_of_hom hk
    have h1 : toP (F.map f.op (ofP c)) = toP (x f hf) := by
      erw [hmap, toP_ofP]
      exact heq
    exact congrArg ofP h1
  · intro t' ht'
    let φ : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).toDescentData
        (fun f : R.arrows.category => f.obj.hom)).obj (toP t') ⟶
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).toDescentData
        (fun f : R.arrows.category => f.obj.hom)).obj c :=
      { hom i := eqToHom (by
          have h1 : F.map i.obj.hom.op t' = x i.obj.hom i.property :=
            ht' i.obj.hom i.property
          have h2 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).map i.obj.hom.op.toLoc).toFunctor.obj c =
              toP (x i.obj.hom i.property) := eq_of_hom (α.hom.hom i)
          exact ((hmap i.obj.hom.op t').symm.trans (congrArg toP h1)).trans h2.symm)
        comm := fun _ _ _ _ _ _ _ _ => by
          apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
    have hpre := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q g).toDescentData
      (fun f : R.arrows.category => f.obj.hom)).preimage φ
    have heq : toP t' = c := eq_of_hom hpre
    exact congrArg ofP heq

private lemma isAlgebraicSpace_schemePresheafTwoFibre_of_spaceRep {S : SchPseudofunctor.{u}}
    {U T : Scheme.{u}}
    {qU : (schemeStack U).toSchPseudofunctor.StrongTrans S}
    {g : (schemeStack T).toSchPseudofunctor.StrongTrans S}
    (R : SpaceRep qU g) :
    IsAlgebraicSpace (schemePresheafTwoFibrePresheaf (yoneda.obj U) (yoneda.obj T) qU g) := by
  let G := schemePresheafTwoFibrePresheaf (yoneda.obj U) (yoneda.obj T) qU g
  let toG : ∀ b : Scheme.{u}ᵒᵖ, R.space.obj b → G.obj b := fun b x =>
    let c := (R.equiv b).obj (ULift.up (Discrete.mk x))
    ⟨c.fst.down, c.snd.down, c.iso⟩
  have hbij : ∀ b : Scheme.{u}ᵒᵖ, Function.Bijective (toG b) := by
    intro b
    have := R.isEquivalence b
    refine ⟨fun x₁ x₂ h => ?_, fun p => ?_⟩
    · have hobj : (R.equiv b).obj (ULift.up (Discrete.mk x₁)) =
          (R.equiv b).obj (ULift.up (Discrete.mk x₂)) := by
        cases h1 : (R.equiv b).obj (ULift.up (Discrete.mk x₁)) with
        | mk f₁ s₁ e₁ =>
        cases h2 : (R.equiv b).obj (ULift.up (Discrete.mk x₂)) with
        | mk f₂ s₂ e₂ =>
        dsimp only [toG] at h
        rw [h1, h2] at h
        cases f₁; cases f₂; cases s₁; cases s₂
        cases h
        rfl
      have k : (ULift.up (Discrete.mk x₁) : (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) ⟶
          ULift.up (Discrete.mk x₂) := (R.equiv b).preimage (eqToHom hobj)
      exact Discrete.eq_of_hom k
    · let c : CategoricalPullback (qU.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor :=
        ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
      let y := (R.equiv b).objPreimage c
      have heq : (R.equiv b).obj y = c :=
        categoricalPullbackULift_eq_of_hom ((R.equiv b).objObjPreimageIso c).hom
      refine ⟨y.down.as, ?_⟩
      change (fun d : CategoricalPullback (qU.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor =>
        (⟨d.fst.down, d.snd.down, d.iso⟩ : G.obj b)) ((R.equiv b).obj (ULift.up (Discrete.mk y.down.as))) = p
      have hy : (ULift.up (Discrete.mk y.down.as) :
          (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = y := by
        rcases y with ⟨⟨y⟩⟩; rfl
      rw [hy, heq]
      cases p; rfl
  let e : R.space ≅ G := NatIso.ofComponents
    (fun b => (Equiv.ofBijective (toG b) (hbij b)).toIso)
    (fun {b b'} u => by
      ext x
      have hnat := (R.naturality u).hom.app (ULift.up (Discrete.mk x))
      have heq := categoricalPullbackULift_eq_of_hom hnat
      exact congrArg (fun d : CategoricalPullback (qU.app ⟨b'⟩).toFunctor (g.app ⟨b'⟩).toFunctor =>
        (⟨d.fst.down, d.snd.down, d.iso⟩ : G.obj b')) heq)
  exact R.isAlgebraicSpace.of_iso e

private def algSpaceSchemeTwoFibre_fst {S : SchPseudofunctor.{u}}
    {X : AlgSpace.{u}} (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S)
    {T : Scheme.{u}} (g : (schemeStack T).toSchPseudofunctor ⟶ S) :
    algSpaceSchemeTwoFibrePresheaf q g ⟶ X.obj where
  app _ := TypeCat.ofHom fun p => p.fst.as
  naturality _ _ _ := rfl

private theorem exists_algSpace_pullback_over_first
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)
    {X : AlgSpace.{u}} (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T : Scheme.{u}} (g : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (U : Scheme.{u}) (a : yoneda.obj U ⟶ X.obj) :
    ∃ (G : SchemePresheaf.{u}) (_ : IsAlgebraicSpace G)
      (πU : G ⟶ yoneda.obj U) (α : G ⟶ algSpaceSchemeTwoFibrePresheaf q g),
      IsPullback πU α a (algSpaceSchemeTwoFibre_fst q g) := by
  let F := algSpaceSchemeTwoFibrePresheaf q g
  let πX := algSpaceSchemeTwoFibre_fst q g
  let qU : (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
    (Pseudofunctor.ofPresheafMap.{u + 1} a :
      (schemeStack U).toSchPseudofunctor ⟶ (ofAlgSpace X).toSchPseudofunctor) ≫ q
  let G := schemePresheafTwoFibrePresheaf (yoneda.obj U) (yoneda.obj T) qU g
  obtain ⟨R, -⟩ := (hS.diagonal U qU).2.2 T g
  have hG : IsAlgebraicSpace G := isAlgebraicSpace_schemePresheafTwoFibre_of_spaceRep R
  let πU : G ⟶ yoneda.obj U :=
    { app _ := TypeCat.ofHom fun p => p.fst.as
      naturality _ _ _ := rfl }
  let α : G ⟶ F :=
    { app b := TypeCat.ofHom fun p => ⟨Discrete.mk (a.app b p.fst.as), p.snd, p.iso⟩
      naturality {b b'} u := by
        ext p
        let c₁ : CategoricalPullback (q.app ⟨b'⟩).toFunctor (g.app ⟨b'⟩).toFunctor :=
          ⟨ULift.up (Discrete.mk (a.app b' ((yoneda.obj U).map u p.fst.as))),
           ULift.up (Discrete.mk ((yoneda.obj T).map u p.snd.as)),
           (G.map u p).iso⟩
        let c₂ : CategoricalPullback (q.app ⟨b'⟩).toFunctor (g.app ⟨b'⟩).toFunctor :=
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q g u).obj
            ⟨ULift.up (Discrete.mk (a.app b p.fst.as)), ULift.up p.snd, p.iso⟩
        have hnat : a.app b' ((yoneda.obj U).map u p.fst.as) = X.obj.map u (a.app b p.fst.as) :=
          a.naturality_apply u p.fst.as
        let k₁ : c₁.fst ⟶ c₂.fst := Pseudofunctor.ofPresheaf.homMk (X := b') hnat
        have hcomm : (q.app ⟨b'⟩).toFunctor.map k₁ ≫ c₂.iso.hom = c₁.iso.hom ≫ (g.app ⟨b'⟩).toFunctor.map (𝟙 _) := by
          rw [(g.app ⟨b'⟩).toFunctor.map_id, Category.comp_id]
          change (q.app ⟨b'⟩).toFunctor.map k₁ ≫
              (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} q g u
                ⟨ULift.up (Discrete.mk (a.app b p.fst.as)), ULift.up p.snd, p.iso⟩).hom =
            (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} qU g u
              ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩).hom
          rw [TauCeti.Stack.twoFiberProduct.mapIso_hom, TauCeti.Stack.twoFiberProduct.mapIso_hom]
          have hqU := Pseudofunctor.StrongTrans.comp_naturality_hom_app
            (Pseudofunctor.ofPresheafMap.{u + 1} a :
              (schemeStack U).toSchPseudofunctor ⟶ (ofAlgSpace X).toSchPseudofunctor)
            q u.toLoc (ULift.up p.fst)
          rw [show (qU.naturality u.toLoc).hom.toNatTrans.app (ULift.up p.fst) = _ from hqU]
          erw [Category.assoc]
          have hk : k₁ = ((Pseudofunctor.ofPresheafMap.{u + 1} a).naturality u.toLoc).hom.toNatTrans.app
              (ULift.up p.fst) :=
            @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) _ _
          exact congrArg (· ≫ _) (congrArg (q.app ⟨b'⟩).toFunctor.map hk)
        have heq : c₁ = c₂ := categoricalPullbackULift_eq_of_hom ⟨k₁, 𝟙 _, hcomm⟩
        exact congrArg (fun d : CategoricalPullback (q.app ⟨b'⟩).toFunctor (g.app ⟨b'⟩).toFunctor =>
          (⟨d.fst.down, d.snd.down, d.iso⟩ : F.obj b')) heq }
  have hw : πU ≫ a = α ≫ πX := by
    ext b p; rfl
  have hjoint : ∀ {b : Scheme.{u}ᵒᵖ} {x y : G.obj b},
      πU.app b x = πU.app b y → α.app b x = α.app b y → x = y := by
    intro b ⟨⟨xf⟩, xs, xe⟩ ⟨⟨yf⟩, ys, ye⟩ h₁ h₂
    obtain rfl : xf = yf := h₁
    dsimp only [α] at h₂
    cases h₂
    rfl
  let liftObj : ∀ (s : PullbackCone a πX) (b : Scheme.{u}ᵒᵖ), s.pt.obj b → G.obj b := fun s b z =>
    let u := s.fst.app b z
    let p := s.snd.app b z
    have hu : a.app b u = p.fst.as :=
      congrArg (fun φ : s.pt ⟶ X.obj => φ.app b z) s.condition
    ⟨Discrete.mk u, p.snd,
      (q.app ⟨b⟩).toFunctor.mapIso
        (Pseudofunctor.ofPresheaf.isoMk (P := X.obj) (X := b)
          (M := ULift.up (Discrete.mk (a.app b u))) (N := ULift.up p.fst) hu) ≪≫ p.iso⟩
  have hπ : ∀ (s : PullbackCone a πX) (b : Scheme.{u}ᵒᵖ) (z : s.pt.obj b),
      πU.app b (liftObj s b z) = s.fst.app b z := fun _ _ _ => rfl
  have hα : ∀ (s : PullbackCone a πX) (b : Scheme.{u}ᵒᵖ) (z : s.pt.obj b),
      α.app b (liftObj s b z) = s.snd.app b z := by
    intro s b z
    let u := s.fst.app b z
    let p := s.snd.app b z
    have hu : a.app b u = p.fst.as :=
      congrArg (fun φ : s.pt ⟶ X.obj => φ.app b z) s.condition
    let kIso := Pseudofunctor.ofPresheaf.isoMk (P := X.obj) (X := b)
      (M := ULift.up (Discrete.mk (a.app b u))) (N := ULift.up p.fst) hu
    let c₁ : CategoricalPullback (q.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk (a.app b u)), ULift.up p.snd,
        (q.app ⟨b⟩).toFunctor.mapIso kIso ≪≫ p.iso⟩
    let c₂ : CategoricalPullback (q.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor :=
      ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
    have heq : c₁ = c₂ := categoricalPullbackULift_eq_of_hom
      ⟨kIso.hom, 𝟙 _, by
        dsimp only [c₁, c₂]
        erw [(g.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
        rfl⟩
    exact congrArg (fun d : CategoricalPullback (q.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor =>
      (⟨d.fst.down, d.snd.down, d.iso⟩ : F.obj b)) heq
  refine ⟨G, hG, πU, α, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_⟩⟩⟩
  · intro s
    exact
      { app b := TypeCat.ofHom (liftObj s b)
        naturality {b b'} w := by
          ext z
          apply hjoint
          · change πU.app b' (liftObj s b' (s.pt.map w z)) = πU.app b' (G.map w (liftObj s b z))
            rw [hπ s b' (s.pt.map w z)]
            have h1 := πU.naturality_apply w (liftObj s b z)
            have h2 := s.fst.naturality_apply w z
            rw [hπ s b z] at h1
            exact h2.trans h1.symm
          · change α.app b' (liftObj s b' (s.pt.map w z)) = α.app b' (G.map w (liftObj s b z))
            rw [hα s b' (s.pt.map w z)]
            have h1 := α.naturality_apply w (liftObj s b z)
            have h2 := s.snd.naturality_apply w z
            rw [hα s b z] at h1
            exact h2.trans h1.symm }
  · intro s; ext b z; rfl
  · intro s; ext b z; exact hα s b z
  · intro s m hm₁ hm₂
    ext b z
    apply hjoint
    · exact congrArg (fun φ : s.pt ⟶ yoneda.obj U => φ.app b z) hm₁
    · exact (congrArg (fun φ : s.pt ⟶ F => φ.app b z) hm₂).trans (hα s b z).symm

private theorem algSpaceSchemeTwoFibrePresheaf_representableDiagonal
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)
    {X : AlgSpace.{u}} (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T : Scheme.{u}} (g : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    RepresentableDiagonal (algSpaceSchemeTwoFibrePresheaf q g) := by
  refine representableDiagonal_iff.2 fun V f => ?_
  let πX := algSpaceSchemeTwoFibre_fst q g
  obtain ⟨G, hG, πV, α, hpb⟩ := exists_algSpace_pullback_over_first S hS q g V (f ≫ πX)
  let s : yoneda.obj V ⟶ G := hpb.lift (𝟙 (yoneda.obj V)) f (by simp [πX])
  have hf : s ≫ α = f := hpb.lift_snd (𝟙 (yoneda.obj V)) f (by simp [πX])
  have hs : yoneda.relativelyRepresentable s := hG.representableDiagonal.relativelyRepresentable s
  have ha : yoneda.relativelyRepresentable (f ≫ πX) :=
    X.property.representableDiagonal.relativelyRepresentable (f ≫ πX)
  have hα : yoneda.relativelyRepresentable α :=
    MorphismProperty.of_isPullback hpb ha
  rw [← hf]
  exact MorphismProperty.comp_mem _ s α hs hα

/-- The candidate presheaf has an étale atlas over an algebraic stack. -/
private theorem algSpaceSchemeTwoFibrePresheaf_exists_etaleAtlas
    (hS : IsAlgebraicStack S)
    {X : AlgSpace.{u}} (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T : Scheme.{u}} (g : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    ∃ (W : Scheme.{u}) (a : yoneda.obj W ⟶ algSpaceSchemeTwoFibrePresheaf q g), EtaleAtlas a := by
  obtain ⟨U, a, ha⟩ := X.property.exists_etaleAtlas
  obtain ⟨G, hG, πU, α, hpb⟩ := exists_algSpace_pullback_over_first S hS q g U a
  obtain ⟨W, w, hw⟩ := hG.exists_etaleAtlas
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange @Surjective.{u}
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition @Etale.{u}
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition @Surjective.{u}
  have hα_et : MorphismProperty.presheaf @Etale.{u} α :=
    MorphismProperty.of_isPullback hpb ha.etale
  have hα_surj : MorphismProperty.presheaf @Surjective.{u} α :=
    MorphismProperty.of_isPullback hpb ha.surjective
  refine ⟨W, w ≫ α, ?_, ?_⟩
  · exact MorphismProperty.comp_mem _ w α hw.etale hα_et
  · exact MorphismProperty.comp_mem _ w α hw.surjective hα_surj

end AlgSpaceSchemeProduct

/-- Over an algebraic stack `S`, the 2-fibre product of the stack of an algebraic space `X`
(`q : X ⟶ S`) with the stack of a scheme `T` along a map `g : h_T ⟶ S` representable by
algebraic spaces (with any property `P` of the projections) is equivalent to the stack of an
algebraic space. -/
@[blueprint "def.stack_layer.users.normal_cone.alg_space_scheme_two_fibre_product"]
theorem algSpaceSchemeTwoFibreProduct
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)
    {X : AlgSpace.{u}} (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T : Scheme.{u}} (g : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (P : BaseHomProperty.{u}) (hg : IsRepresentableWith P g) :
    ∃ Y : AlgSpace.{u},
      Nonempty (Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q g)
        (ofAlgSpace Y).toSchPseudofunctor) := by
  let _ := hg
  let F := algSpaceSchemeTwoFibrePresheaf q g
  let hF : IsAlgebraicSpace F :=
    { isSheaf := algSpaceSchemeTwoFibrePresheaf_isSheaf q g
      representableDiagonal := algSpaceSchemeTwoFibrePresheaf_representableDiagonal S hS q g
      exists_etaleAtlas := algSpaceSchemeTwoFibrePresheaf_exists_etaleAtlas hS q g }
  let Y : AlgSpace.{u} := ⟨F, hF⟩
  refine ⟨Y, ?_⟩
  have hEquiv :
      Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q g)
        (ofAlgSpace Y).toSchPseudofunctor := by
    change Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q g)
      (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf ⟨F, hF.isSheaf⟩).toSchPseudofunctor
    exact algSpaceSchemeTwoFibreEquiv q g
  exact ⟨hEquiv⟩

end HodgeAtoms.Stack
