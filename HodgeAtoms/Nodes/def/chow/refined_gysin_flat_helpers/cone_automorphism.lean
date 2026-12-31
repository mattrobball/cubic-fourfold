module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.identity_point
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.dm_automorphism_trivial_locus
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

/-!
# Automorphisms over a cone come from the base

Let `π : C ⟶ W` be a map of stacks that has, over an atlas `U` of `W`, a section `s` into the
scheme `E = C ×_W U` such that every open and closed subset of `E` containing the image of `s` is
all of `E`. For instance, `C` is a cone over `W`. Then every automorphism of a composite
`C ⟶ W ⟶ Q`, with `Q` a separated Deligne-Mumford stack, is the restriction of an automorphism of
`W ⟶ Q`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The map of stacks given by a morphism of schemes, as a strong transformation. -/
private abbrev schemeTrans {E U : Scheme.{u}} (e : E ⟶ U) :
    (schemeStack E).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
  schemeStackMap e

/-- Two modifications of maps from a scheme `E` to a separated Deligne-Mumford stack agree if they
agree at a point `s` of `E` such that every open and closed subset containing the image of `s` is
all of `E`. -/
private theorem modification_eq_of_app_section {S E U : Scheme.{u}} (Q : StackOver S)
    (hQ : IsDeligneMumford Q.X) (hQs : dmFiniteTypeProperStacks.IsSeparatedStack Q) (s : U ⟶ E)
    (hs : ∀ O : E.Opens, IsClosed (O : Set E) → Set.range s ⊆ O → O = ⊤)
    {p q : (schemeStack E).toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor} (ψ₁ ψ₂ : p ⟶ q)
    (h : (ψ₁.as.app ⟨op U⟩).toNatTrans.app (homPoint s) =
      (ψ₂.as.app ⟨op U⟩).toNatTrans.app (homPoint s)) : ψ₁ = ψ₂ := by
  have := Q.X.isGroupoid
  let θ₁ := (ψ₁.as.app ⟨op E⟩).toNatTrans.app (homPoint (𝟙 E))
  let θ₂ := (ψ₂.as.app ⟨op E⟩).toNatTrans.app (homPoint (𝟙 E))
  have key : ∀ (T : Scheme.{u}) (g : T ⟶ E),
      (Q.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ₁ =
          (Q.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ₂ ↔
        (ψ₁.as.app ⟨op T⟩).toNatTrans.app (homPoint g) =
          (ψ₂.as.app ⟨op T⟩).toNatTrans.app (homPoint g) := by
    intro T g
    have := Q.X.isGroupoid T
    have hg : ((schemeStack E).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        (homPoint (𝟙 E)) = homPoint g := ULift.ext (Discrete.ext (Category.comp_id g))
    have hx : ∀ x : (schemeStack E).toSchPseudofunctor.obj ⟨op T⟩, x = homPoint g →
        ((ψ₁.as.app ⟨op T⟩).toNatTrans.app x = (ψ₂.as.app ⟨op T⟩).toNatTrans.app x ↔
          (ψ₁.as.app ⟨op T⟩).toNatTrans.app (homPoint g) =
            (ψ₂.as.app ⟨op T⟩).toNatTrans.app (homPoint g)) := by
      rintro _ rfl
      exact Iff.rfl
    have h₁ := modification_naturality_app ψ₁.as g.op.toLoc (homPoint (𝟙 E))
    have h₂ := modification_naturality_app ψ₂.as g.op.toLoc (homPoint (𝟙 E))
    refine Iff.trans ?_ (hx _ hg)
    constructor
    · intro e
      refine (cancel_mono ((q.naturality g.op.toLoc).hom.toNatTrans.app (homPoint (𝟙 E)))).1 ?_
      exact h₁.trans ((congrArg (_ ≫ ·) e).trans h₂.symm)
    · intro e
      refine (cancel_epi ((p.naturality g.op.toLoc).hom.toNatTrans.app (homPoint (𝟙 E)))).1 ?_
      exact h₁.symm.trans ((congrArg (· ≫ _) e).trans h₂)
  obtain ⟨O, hO, hO'⟩ := dmStackAut_trivialLocus_isClosed Q hQ hQs (θ₁ ≫ inv θ₂)
  have hO'' : ∀ (T : Scheme.{u}) (g : T ⟶ E),
      (Q.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ₁ =
          (Q.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ₂ ↔ Set.range g ⊆ O := by
    intro T g
    rw [← hO' T g, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_inv,
      comp_inv_eq_id]
  have hT : O = ⊤ := hs O hO ((hO'' U s).1 ((key U s).2 h))
  refine modification_eq_of_app_identityPoint _ _ ((key E (𝟙 E)).1 ((hO'' E (𝟙 E)).2 ?_))
  rw [hT]
  exact Set.subset_univ _

/-- Let `e : E ⟶ U` have a section `s` such that every open and closed subset of `E` containing the
image of `s` is all of `E`. Then an automorphism of a composite `E ⟶ U ⟶ Q` comes from an
automorphism of `U ⟶ Q`. -/
private theorem exists_modification_of_section {S E U : Scheme.{u}} (Q : StackOver S)
    (hQ : IsDeligneMumford Q.X) (hQs : dmFiniteTypeProperStacks.IsSeparatedStack Q) (e : E ⟶ U)
    (s : U ⟶ E) (hse : s ≫ e = 𝟙 U)
    (hs : ∀ O : E.Opens, IsClosed (O : Set E) → Set.range s ⊆ O → O = ⊤)
    (k : (schemeStack U).toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
    (γ : schemeTrans e ≫ k ⟶ schemeTrans e ≫ k) :
    ∃ δ : k ⟶ k, ∀ (T : Scheme.{u}) (m : T ⟶ E),
      (δ.as.app ⟨op T⟩).toNatTrans.app (homPoint (m ≫ e)) =
        (γ.as.app ⟨op T⟩).toNatTrans.app (homPoint m) := by
  have := Q.X.isGroupoid U
  let K := (k.app ⟨op U⟩).toFunctor
  let u : homPoint (𝟙 U) ⟶ homPoint (s ≫ e) := eqToHom (by rw [hse])
  let γs : K.obj (homPoint (s ≫ e)) ⟶ K.obj (homPoint (s ≫ e)) :=
    (γ.as.app ⟨op U⟩).toNatTrans.app (homPoint s)
  obtain ⟨δ, hδ⟩ := exists_modification_app_identityPoint (p := k) (q := k)
    (K.map u ≫ γs ≫ inv (K.map u))
  have h : Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeTrans e) δ = γ := by
    refine modification_eq_of_app_section Q hQ hQs s hs _ _ ?_
    have hn : K.map u ≫ (δ.as.app ⟨op U⟩).toNatTrans.app (homPoint (s ≫ e)) =
        (δ.as.app ⟨op U⟩).toNatTrans.app (homPoint (𝟙 U)) ≫ K.map u :=
      (δ.as.app ⟨op U⟩).toNatTrans.naturality u
    have hu : (δ.as.app ⟨op U⟩).toNatTrans.app (homPoint (s ≫ e)) = γs := by
      refine (cancel_epi (K.map u)).1 (hn.trans ((congrArg (· ≫ K.map u) hδ).trans ?_))
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hu
  exact ⟨δ, fun T m => congrArg (fun m' => (m'.as.app ⟨op T⟩).toNatTrans.app (homPoint m)) h⟩

/-- In a 2-Cartesian square, objects over the two corners with an arrow between their images come
from an object of the fibre product. -/
private theorem exists_point_of_isTwoCartesian {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) :
    ∃ cell : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom),
      ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩) (c : C.toSchPseudofunctor.obj ⟨op T⟩)
        (ρ : (right.app ⟨op T⟩).toFunctor.obj b ⟶ (bottom.app ⟨op T⟩).toFunctor.obj c),
        ∃ (x : A.toSchPseudofunctor.obj ⟨op T⟩) (σ : b ⟶ (top.app ⟨op T⟩).toFunctor.obj x)
          (v : c ⟶ (left.app ⟨op T⟩).toFunctor.obj x),
          (right.app ⟨op T⟩).toFunctor.map σ ≫ (cell.hom.as.app ⟨op T⟩).toNatTrans.app x =
            ρ ≫ (bottom.app ⟨op T⟩).toFunctor.map v := by
  obtain ⟨cell, he⟩ := h.exists_lift_isEquivalence
  refine ⟨cell, fun T b c ρ => ?_⟩
  have := D.isGroupoid T
  have := he (op T)
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    right bottom top left cell).app ⟨op T⟩).toFunctor
  let y : CategoricalPullback (Pseudofunctor.StrongTrans.app right ⟨op T⟩).toFunctor
    (Pseudofunctor.StrongTrans.app bottom ⟨op T⟩).toFunctor := ⟨b, c, asIso ρ⟩
  exact ⟨L.objPreimage y, (L.objObjPreimageIso y).inv.fst, (L.objObjPreimageIso y).inv.snd,
    (L.objObjPreimageIso y).inv.w⟩

/-- The automorphism of `C ⟶ W ⟶ Q`, read on the points of the scheme `E = C ×_W U`. -/
private theorem exists_modification_on_chart {C W Q : SchPseudofunctor.{u}} {E U : Scheme.{u}}
    (π : C ⟶ W) (f : W ⟶ Q) (a : (schemeStack U).toSchPseudofunctor ⟶ W)
    (c₀ : (schemeStack E).toSchPseudofunctor ⟶ C) (e : E ⟶ U)
    (cell : c₀ ≫ π ≅ schemeTrans e ≫ a) (τ : π ≫ f ⟶ π ≫ f) :
    ∃ γ : schemeTrans e ≫ a ≫ f ⟶ schemeTrans e ≫ a ≫ f,
      ∀ (T : Scheme.{u}) (m : (schemeStack E).toSchPseudofunctor.obj ⟨op T⟩),
        (f.app ⟨op T⟩).toFunctor.map ((cell.hom.as.app ⟨op T⟩).toNatTrans.app m) ≫
            (γ.as.app ⟨op T⟩).toNatTrans.app m =
          (τ.as.app ⟨op T⟩).toNatTrans.app ((c₀.app ⟨op T⟩).toFunctor.obj m) ≫
            (f.app ⟨op T⟩).toFunctor.map ((cell.hom.as.app ⟨op T⟩).toNatTrans.app m) := by
  let γ₀ := Bicategory.whiskerRight (B := SchPseudofunctor.{u}) cell.inv f ≫
    ((Bicategory.associator (B := SchPseudofunctor.{u}) c₀ π f).hom ≫
      Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) c₀ τ ≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) c₀ π f).inv) ≫
          Bicategory.whiskerRight (B := SchPseudofunctor.{u}) cell.hom f
  refine ⟨(Bicategory.associator (B := SchPseudofunctor.{u}) (schemeTrans e) a f).inv ≫ γ₀ ≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) (schemeTrans e) a f).hom, fun T m => ?_⟩
  let F := (f.app ⟨op T⟩).toFunctor
  let x := (cell.hom.as.app ⟨op T⟩).toNatTrans.app m
  let y := (cell.inv.as.app ⟨op T⟩).toNatTrans.app m
  let t := (τ.as.app ⟨op T⟩).toNatTrans.app ((c₀.app ⟨op T⟩).toFunctor.obj m)
  have hxy : x ≫ y = 𝟙 _ :=
    congrArg (fun n => (n.as.app ⟨op T⟩).toNatTrans.app m) cell.hom_inv_id
  have hF : F.map x ≫ F.map y = 𝟙 _ :=
    (F.map_comp x y).symm.trans ((congrArg F.map hxy).trans (F.map_id _))
  have h₁ : 𝟙 _ ≫ t ≫ 𝟙 _ = t := (Category.id_comp _).trans (Category.comp_id _)
  have h₂ : F.map y ≫ (𝟙 _ ≫ t ≫ 𝟙 _) ≫ F.map x = F.map y ≫ t ≫ F.map x :=
    congrArg (fun w => F.map y ≫ w ≫ F.map x) h₁
  have h₃ : 𝟙 _ ≫ (F.map y ≫ (𝟙 _ ≫ t ≫ 𝟙 _) ≫ F.map x) ≫ 𝟙 _ = F.map y ≫ t ≫ F.map x :=
    ((Category.id_comp _).trans (Category.comp_id _)).trans h₂
  refine (congrArg (F.map x ≫ ·) h₃).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t ≫ F.map x) hF).trans
    (Category.id_comp _))

/-- Let `π : C ⟶ W` be a map of stacks and let `E` be the fibre product of `C` with an atlas `U` of
`W`. Suppose that `E ⟶ U` has a section `s` such that every open and closed subset of `E` containing
the image of `s` is all of `E`. Then for a map `f` from `W` to a separated Deligne-Mumford stack,
every automorphism of `π` followed by `f` is the restriction of an automorphism of `f`. -/
theorem exists_automorphism_of_cone {S : Scheme.{u}} {C : StackInGroupoids.{u}} {W Q : StackOver S}
    (hQ : IsDeligneMumford Q.X) (hQs : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    (π : StackInGroupoids.Hom C W.X) (f : StackOver.Hom W Q)
    (A : SmoothAtlas W.X.toSchPseudofunctor) {E : Scheme.{u}}
    (c₀ : StackInGroupoids.Hom (schemeStack E) C) (e : E ⟶ A.U)
    (hsq : IsTwoCartesian c₀ (schemeStackMap e) π A.map) (s : A.U ⟶ E) (hse : s ≫ e = 𝟙 A.U)
    (hs : ∀ O : E.Opens, IsClosed (O : Set E) → Set.range s ⊆ O → O = ⊤)
    (τ : Pseudofunctor.StrongTrans.Modification (π.vcomp f.left) (π.vcomp f.left)) :
    ∃ τ₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.X.toSchPseudofunctor)
        (G := Q.X.toSchPseudofunctor)) f.left f.left,
      ∀ (T : Scheme.{u}) (c : C.toSchPseudofunctor.obj ⟨op T⟩),
        (τ.app ⟨op T⟩).toNatTrans.app c = (τ₀.hom.as.app ⟨op T⟩).toNatTrans.app
          ((π.app ⟨op T⟩).toFunctor.obj c) := by
  have hG := Q.X.isGroupoid
  obtain ⟨cell, hcell⟩ := exists_point_of_isTwoCartesian hsq
  obtain ⟨γ, hγ⟩ := exists_modification_on_chart π f.left A.map c₀ e cell ⟨τ⟩
  obtain ⟨δ, hδ⟩ := exists_modification_of_section Q hQ hQs e s hse hs
    (A.map.vcomp f.left) γ
  have key : ∀ (T : Scheme.{u}) (c : C.toSchPseudofunctor.obj ⟨op T⟩)
      (b : (schemeStack A.U).toSchPseudofunctor.obj ⟨op T⟩)
      (ρ : (π.app ⟨op T⟩).toFunctor.obj c ⟶ (A.map.app ⟨op T⟩).toFunctor.obj b),
      (τ.app ⟨op T⟩).toNatTrans.app c ≫ (f.left.app ⟨op T⟩).toFunctor.map ρ =
        (f.left.app ⟨op T⟩).toFunctor.map ρ ≫ (δ.as.app ⟨op T⟩).toNatTrans.app b := by
    intro T c b ρ
    have := hG T
    obtain ⟨m, σ, v, hw⟩ := hcell T c b ρ
    let F := (f.left.app ⟨op T⟩).toFunctor
    let P := (π.app ⟨op T⟩).toFunctor
    let a := (A.map.app ⟨op T⟩).toFunctor
    let x := (cell.hom.as.app ⟨op T⟩).toNatTrans.app m
    let t := (τ.app ⟨op T⟩).toNatTrans.app ((c₀.app ⟨op T⟩).toFunctor.obj m)
    have n₁ : F.map (P.map σ) ≫ t = (τ.app ⟨op T⟩).toNatTrans.app c ≫ F.map (P.map σ) :=
      (τ.app ⟨op T⟩).toNatTrans.naturality σ
    have n₂ : F.map (a.map v) ≫ (γ.as.app ⟨op T⟩).toNatTrans.app m =
        (δ.as.app ⟨op T⟩).toNatTrans.app b ≫ F.map (a.map v) :=
      (congrArg (F.map (a.map v) ≫ ·) (hδ T m.down.as).symm).trans
        ((δ.as.app ⟨op T⟩).toNatTrans.naturality v)
    have n₃ : F.map (P.map σ) ≫ F.map x = F.map ρ ≫ F.map (a.map v) :=
      (F.map_comp _ _).symm.trans ((congrArg F.map hw).trans (F.map_comp _ _))
    have n₄ : F.map x ≫ (γ.as.app ⟨op T⟩).toNatTrans.app m = t ≫ F.map x := hγ T m
    refine (cancel_mono (F.map (a.map v))).1 ?_
    calc ((τ.app ⟨op T⟩).toNatTrans.app c ≫ F.map ρ) ≫ F.map (a.map v)
        = (τ.app ⟨op T⟩).toNatTrans.app c ≫ F.map (P.map σ) ≫ F.map x := by
          rw [Category.assoc, n₃]
      _ = F.map (P.map σ) ≫ t ≫ F.map x := by
          rw [← Category.assoc, ← n₁, Category.assoc]
      _ = (F.map ρ ≫ F.map (a.map v)) ≫ (γ.as.app ⟨op T⟩).toNatTrans.app m := by
          rw [← n₄, ← Category.assoc, n₃]
      _ = (F.map ρ ≫ (δ.as.app ⟨op T⟩).toNatTrans.app b) ≫ F.map (a.map v) := by
          rw [Category.assoc, n₂, Category.assoc]
  obtain ⟨τ₀, hi, hτ₀⟩ := StacksBridge.modification_unique_of_atlasAgreement A
    hQ.isAlgebraicStack f f (A.map.vcomp f.left) δ.as (Pseudofunctor.StrongTrans.Modification.id _)
    (fun T a => inferInstance) (fun T a => inferInstanceAs (IsIso (𝟙 _)))
    (fun {T _ _} e => (f.left.app ⟨op T⟩).toFunctor.mapIso e)
    (by
      intro T a b i
      have := hG T
      let F := (f.left.app ⟨op T⟩).toFunctor
      let m : (schemeStack E).toSchPseudofunctor.obj ⟨op T⟩ := homPoint (a.down.as ≫ s)
      let v : (Pseudofunctor.StrongTrans.app (schemeTrans e) ⟨op T⟩).toFunctor.obj m ⟶ a :=
        eqToHom (ULift.ext (Discrete.ext ((Category.assoc _ _ _).trans
          ((congrArg (a.down.as ≫ ·) hse).trans (Category.comp_id _)))))
      let ρ := (cell.hom.as.app ⟨op T⟩).toNatTrans.app m ≫ (A.map.app ⟨op T⟩).toFunctor.map v
      have h₁ := key T ((c₀.app ⟨op T⟩).toFunctor.obj m) a ρ
      have h₂ := key T ((c₀.app ⟨op T⟩).toFunctor.obj m) b (ρ ≫ i.hom)
      have h₃ : F.map (ρ ≫ i.hom) = F.map ρ ≫ F.map i.hom := F.map_comp _ _
      refine (cancel_epi (F.map ρ)).1 ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) h₃.symm).trans (h₂.symm.trans ?_)
      refine (congrArg (_ ≫ ·) h₃).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map i.hom) h₁).trans ?_)
      exact Category.assoc _ _ _)
    (by
      intro T a b i
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have hi' (b : LocallyDiscrete Scheme.{u}ᵒᵖ) : IsIso (τ₀.app b).toNatTrans := by
    have : ∀ x, IsIso ((τ₀.app b).toNatTrans.app x) := fun x => hi b.as.unop x
    exact NatIso.isIso_of_isIso_app (τ₀.app b).toNatTrans
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (asIso (τ₀.app b).toNatTrans)) (fun g => τ₀.naturality g), ?_⟩
  have hloc : ∀ (T : Scheme.{u}) (c : C.toSchPseudofunctor.obj ⟨op T⟩)
      (b : (schemeStack A.U).toSchPseudofunctor.obj ⟨op T⟩)
      (_ : (π.app ⟨op T⟩).toFunctor.obj c ⟶ (A.map.app ⟨op T⟩).toFunctor.obj b),
      (τ.app ⟨op T⟩).toNatTrans.app c =
        (τ₀.app ⟨op T⟩).toNatTrans.app ((π.app ⟨op T⟩).toFunctor.obj c) := by
    intro T c b ρ
    have := hG T
    let F := (f.left.app ⟨op T⟩).toFunctor
    have h₁ : (τ₀.app ⟨op T⟩).toNatTrans.app ((A.map.app ⟨op T⟩).toFunctor.obj b) =
        (δ.as.app ⟨op T⟩).toNatTrans.app b := (Category.comp_id _).symm.trans (hτ₀ T b)
    have h₂ : F.map ρ ≫ (τ₀.app ⟨op T⟩).toNatTrans.app ((A.map.app ⟨op T⟩).toFunctor.obj b) =
        (τ₀.app ⟨op T⟩).toNatTrans.app ((π.app ⟨op T⟩).toFunctor.obj c) ≫ F.map ρ :=
      (τ₀.app ⟨op T⟩).toNatTrans.naturality ρ
    refine (cancel_mono (F.map ρ)).1 ((key T c b ρ).trans ?_)
    exact (congrArg (F.map ρ ≫ ·) h₁.symm).trans h₂
  let τ' : Pseudofunctor.StrongTrans.Modification (π.vcomp f.left) (π.vcomp f.left) :=
    (Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (a := C.toSchPseudofunctor)
      (b := W.X.toSchPseudofunctor) (c := Q.X.toSchPseudofunctor) (g := f.left) (h := f.left)
      π ⟨τ₀⟩).as
  intro T c
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_contains T
  obtain ⟨V, g, b, -, hg, hgs, ⟨i⟩⟩ := StacksBridge.exists_etale_local_lift_atlas B A hB
    ((StackInGroupoids.yonedaEquiv T W.X).inverse.obj ((π.app ⟨op T⟩).toFunctor.obj c))
  have := hG V
  refine StacksBridge.eq_of_pullback_map_eq_of_etale_surjective (𝒴 := Q) g hg hgs ?_
  have h := hloc V ((C.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj c) (homPoint b)
    ((π.naturality g.op.toLoc).hom.toNatTrans.app c ≫
      eqToHom (yonedaEquiv_inverse_obj T V W.X ((π.app ⟨op T⟩).toFunctor.obj c) g).symm ≫ i.hom)
  have h₁ := modification_naturality_app τ g.op.toLoc c
  have h₂ := modification_naturality_app τ' g.op.toLoc c
  refine (cancel_epi (((π.vcomp f.left).naturality g.op.toLoc).hom.toNatTrans.app c)).1 ?_
  exact h₁.symm.trans ((congrArg (· ≫ _) h).trans h₂)

end HodgeAtoms.Stack
