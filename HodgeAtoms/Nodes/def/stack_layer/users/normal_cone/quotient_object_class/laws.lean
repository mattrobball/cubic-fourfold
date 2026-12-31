module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_2
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_lift
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Basic laws for the cokernel class of an object of `[B/A]`

We prove the four functoriality and invariance properties of `quotientObjectClass`:
- invariance under morphisms (isomorphisms) in `[B/A](U)`;
- compatibility with pullback along `g : V ⟶ U`;
- evaluation on a trivialized object `τ_b`;
- compatibility with slice pushforward along a chain map `(φ₀, φ₁)` and `cokernel.map`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- Any morphism (isomorphism) `x ⟶ y` in `[B/A](U)` induces equality of cokernel classes. -/
theorem quotientObjectClass_eq_of_hom (U : C) {x y : sliceQuotientObjects J A B d U}
    (f : x ⟶ y) :
    quotientObjectClass U x = quotientObjectClass U y := by
  refine (quotientObjectClass_unique U x (quotientObjectClass U y) ?_).symm
  intro W p
  rw [← f.compatible W p]
  exact quotientObjectClass_spec U y W (f.toIso.hom.hom.hom.app (op W) p)

/-- The cokernel class of the pullback `g^* x` along `g : V ⟶ U` is the restriction of the
cokernel class of `x` along `g`. -/
theorem quotientObjectClass_pullback {U V : C} (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    quotientObjectClass V (QuotientObject.pullback J A B d g x) =
      (Limits.cokernel d).obj.map g.op (quotientObjectClass U x) := by
  refine (quotientObjectClass_unique V (QuotientObject.pullback J A B d g x)
    ((Limits.cokernel d).obj.map g.op (quotientObjectClass U x)) ?_).symm
  intro W p
  have hspec := quotientObjectClass_spec U x ((Over.map g).obj W) p
  have hmap : (Limits.cokernel d).obj.map ((Over.map g).obj W).hom.op (quotientObjectClass U x) =
      (Limits.cokernel d).obj.map W.hom.op
        ((Limits.cokernel d).obj.map g.op (quotientObjectClass U x)) := by
    change (Limits.cokernel d).obj.map (W.hom ≫ g).op (quotientObjectClass U x) = _
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact hspec.trans hmap

/-- If `x` admits a trivialization at `b ∈ B(U)`, then its cokernel class is `(cokernel.π d)(b)`. -/
theorem quotientObjectClass_of_trivialization (U : C) (x : sliceQuotientObjects J A B d U)
    (b : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
    (τ : QuotientObject.Trivialization J A B d U x b) :
    quotientObjectClass U x = (cokernel.π d).hom.app (op U) b := by
  let top : Over U := Over.mk (𝟙 U)
  let p : x.torsor.sheaf.obj.obj (op top) :=
    τ.iso.hom.hom.hom.app (op top)
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op top) (Multiplicative.ofAdd 0))
  have hspec := quotientObjectClass_spec U x top p
  have hidQ : (Limits.cokernel d).obj.map top.hom.op (quotientObjectClass U x) =
      quotientObjectClass U x := by
    change (Limits.cokernel d).obj.map (𝟙 U).op (quotientObjectClass U x) = _
    rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  have htoB : x.toB top p = b := by
    have h := τ.toB_eq top 0
    have hres : (B.over U).obj.map (Over.homMk top.hom (Category.comp_id (𝟙 U)) : top ⟶ top).op b =
        b := by
      let b0 : B.obj.obj (op U) := b
      rw [Sheaf.over_obj_map_apply]
      change B.obj.map (𝟙 U).op b0 = b0
      rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    rw [h, map_zero, zero_add, hres]
  rw [hidQ, htoB] at hspec
  exact hspec.symm

/-- The cokernel class of the slice pushforward along a chain map `(φ₀, φ₁)` is the image of
the cokernel class under `cokernel.map`. -/
theorem quotientObjectClass_slicePushforward {A' B' : Sheaf J AddCommGrpCat.{w}}
    {d' : A' ⟶ B'} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
    (x : sliceQuotientObjects J A B d U) :
    quotientObjectClass U ((QuotientObject.slicePushforward φ₀ φ₁ comm U).obj x) =
      (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op U) (quotientObjectClass U x) := by
  classical
  let Q := Limits.cokernel d
  let Q' := Limits.cokernel d'
  let F' : Cᵒᵖ ⥤ Type w := Q'.obj ⋙ forget AddCommGrpCat.{w}
  have hF' : Presieve.IsSheaf J F' := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj Q').property
  let top : Over U := Over.mk (𝟙 U)
  let S₀ : Sieve top := Sieve.ofObjects
    (fun W : {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))} ↦ W.val) top
  have hS₀ : S₀ ∈ (J.over U) top := x.torsor.coversTop top
  let S : Sieve U := Sieve.overEquiv top S₀
  have hS : S ∈ J U := (GrothendieckTopology.mem_over_iff J S₀).mp hS₀
  have hasPt : ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      Nonempty (x.torsor.sheaf.obj.obj (op (Over.mk f))) := by
    intro V f hf
    have hf₀ : S₀ (Over.homMk f : Over.mk (f ≫ top.hom) ⟶ top) :=
      (Sieve.overEquiv_iff S₀ f).mp hf
    rcases hf₀ with ⟨⟨W, ⟨w⟩⟩, ⟨h⟩⟩
    let i : Over.mk f ⟶ Over.mk (f ≫ top.hom) := Over.homMk (𝟙 V) (by simp [top])
    exact ⟨x.torsor.sheaf.obj.map (i ≫ h).op w⟩
  apply (hF' S hS).isSeparatedFor.ext
  intro V f hf
  obtain ⟨p⟩ := hasPt f hf
  let W : Over U := Over.mk f
  let R := J.overPullback AddCommGrpCat.{w} U
  let q : ((QuotientObject.slicePushforward φ₀ φ₁ comm U).obj x).torsor.sheaf.obj.obj (op W) :=
    (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (R.map φ₀))).hom.app (op W) p
  let bx : B.obj.obj (op V) := x.toB W p
  change Q'.obj.map f.op
      (quotientObjectClass U ((QuotientObject.slicePushforward φ₀ φ₁ comm U).obj x)) =
    Q'.obj.map f.op
      ((cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op U) (quotientObjectClass U x))
  have hlhs : Q'.obj.map f.op
      (quotientObjectClass U ((QuotientObject.slicePushforward φ₀ φ₁ comm U).obj x)) =
      (cokernel.π d').hom.app (op V) (φ₁.hom.app (op V) bx) := by
    have h1 := (quotientObjectClass_spec U ((QuotientObject.slicePushforward φ₀ φ₁ comm U).obj x)
      W q).symm
    have h2 : ((QuotientObject.slicePushforward φ₀ φ₁ comm U).obj x).toB W q =
        (R.map φ₁).hom.app (op W) (x.toB W p) :=
      QuotientObject.pushforward_toB_toMap (J := J.over U)
        (R.map φ₀) (R.map φ₁) (by rw [← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp, comm]) x W p
    exact h1.trans (congrArg ((cokernel.π d').hom.app (op V)) h2)
  have hpi : cokernel.π d ≫ cokernel.map d d' φ₀ φ₁ comm.symm = φ₁ ≫ cokernel.π d' :=
    cokernel.π_desc d (φ₁ ≫ cokernel.π d') (by rw [← Category.assoc, comm, Category.assoc,
      cokernel.condition, comp_zero])
  have hmid : (cokernel.π d').hom.app (op V) (φ₁.hom.app (op V) bx) =
      (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op V)
        ((cokernel.π d).hom.app (op V) bx) := by
    change (φ₁ ≫ cokernel.π d').hom.app (op V) bx =
      (cokernel.π d ≫ cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op V) bx
    rw [hpi]
  have hrhs : (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op V)
        ((cokernel.π d).hom.app (op V) bx) =
      Q'.obj.map f.op
        ((cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op U) (quotientObjectClass U x)) := by
    have hspec : (cokernel.π d).hom.app (op V) bx =
        Q.obj.map f.op (quotientObjectClass U x) :=
      quotientObjectClass_spec U x W p
    rw [hspec]
    exact NatTrans.naturality_apply (cokernel.map d d' φ₀ φ₁ comm.symm).hom f.op
      (quotientObjectClass U x)
  exact hlhs.trans (hmid.trans hrhs)

end HodgeAtoms.Stack
