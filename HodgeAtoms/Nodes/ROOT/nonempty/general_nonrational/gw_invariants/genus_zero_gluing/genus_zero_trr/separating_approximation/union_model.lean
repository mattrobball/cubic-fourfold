module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The isomorphism classes of a thin stack with small fibres form a sheaf. A representation of this sheaf yields a scheme equivalence over the base. -/
theorem schemeOpenUnion_model (X : StackOver S₀)
    (hthin : ∀ (T : Scheme.{0}ᵒᵖ) (x y : X.X.toSchPseudofunctor.obj ⟨T⟩), Subsingleton (x ⟶ y))
    (hs : ∀ T : Scheme.{0}ᵒᵖ, Small.{0} (Quotient (isIsomorphicSetoid
      (X.X.toSchPseudofunctor.obj ⟨T⟩)))) :
    ∃ (P : SchemePresheaf.{0}) (c : ∀ T : Scheme.{0}, X.X.toSchPseudofunctor.obj ⟨op T⟩ → P.obj (op T)),
      Presieve.IsSheaf Scheme.fppfTopology P ∧
      (∀ T, Function.Surjective (c T)) ∧
      (∀ T x y, c T x = c T y ↔ Nonempty (x ≅ y)) ∧
      (∀ (T S : Scheme.{0}) (g : S ⟶ T) x,
        c S ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = P.map g.op (c T x)) ∧
      (P.IsRepresentable →
    ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) X),
      e.left.IsFiberwiseEquiv) := by
  classical
  let S := X.X
  let F := S.toSchPseudofunctor
  let D : Scheme.{0}ᵒᵖ → Type 1 := fun b => F.obj ⟨b⟩
  let M : ∀ {b b' : Scheme.{0}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun {b b'} v => (F.map v.toLoc).toFunctor
  let mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b) := fun b => Cat.Hom.toNatIso (F.mapId ⟨b⟩)
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{0}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w := fun v w => Cat.Hom.toNatIso (F.mapComp v.toLoc w.toLoc)
  letI : ∀ b, Small.{0} (Quotient (isIsomorphicSetoid (D b))) := hs
  let P : SchemePresheaf.{0} := isoClassPresheaf D M mId mComp
  have hGroupoid : ∀ b : Scheme.{0}ᵒᵖ, IsGroupoid (D b) := fun b => S.isGroupoid b.unop
  have hex : ∀ (b : Scheme.{0}ᵒᵖ) (x : P.obj b), ∃ c : D b, isoClass M mId mComp c = x :=
    fun b x => exists_isoClass_eq M mId mComp x
  choose rep hrep using hex
  let appF (b : Scheme.{0}ᵒᵖ) :
      (Pseudofunctor.ofPresheaf.{1} P).obj ⟨b⟩ ⥤ S.toSchPseudofunctor.obj ⟨b⟩ :=
    { obj := fun x => rep b x.down.as
      map := fun φ => eqToHom (congrArg (rep b) (Discrete.eq_of_hom φ))
      map_id := fun _ => (hthin b _ _).allEq _ _
      map_comp := fun _ _ => (hthin b _ _).allEq _ _ }
  let η : (Pseudofunctor.ofPresheaf.{1} P).StrongTrans S.toSchPseudofunctor :=
    { app := fun b => (appF b.as).toCatHom
      naturality := fun {b b'} v => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => by
          have h1 : isoClass M mId mComp (rep b'.as (P.map v.as x.down.as)) =
              isoClass M mId mComp ((M v.as).obj (rep b.as x.down.as)) :=
            (hrep b'.as (P.map v.as x.down.as)).trans
              ((congrArg (P.map v.as) (hrep b.as x.down.as)).symm.trans
                (map_isoClass M mId mComp v.as (rep b.as x.down.as)))
          exact Classical.choice ((isoClass_eq_iff M mId mComp).mp h1))
        (fun _ => (hthin b'.as _ _).allEq _ _))
      naturality_naturality := fun _ => by
        apply Cat.Hom₂.ext; ext x; exact (hthin _ _ _).allEq _ _
      naturality_id := fun b => by
        apply Cat.Hom₂.ext; ext x; exact (hthin b.as _ _).allEq _ _
      naturality_comp := fun _ _ => by
        apply Cat.Hom₂.ext; ext x; exact (hthin _ _ _).allEq _ _ }
  have hη : ∀ U : Scheme.{0}, (η.app ⟨op U⟩).toFunctor.IsEquivalence := by
    intro U
    refine
      { faithful := ⟨fun _ => Discrete.hom_eq⟩
        full := ⟨fun {X Y} k =>
          ⟨Discrete.eqToHom ((hrep (op U) X.down.as).symm.trans
            (((isoClass_eq_iff M mId mComp).mpr ⟨@asIso _ _ _ _ k ((hGroupoid (op U)).all_isIso k)⟩).trans
              (hrep (op U) Y.down.as))),
           (hthin (op U) _ _).allEq _ _⟩⟩
        essSurj := ⟨fun Y =>
          ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := P) (op U)).symm (isoClass M mId mComp Y),
           ⟨Classical.choice ((isoClass_eq_iff M mId mComp).mp
             (hrep (op U) (isoClass M mId mComp Y)))⟩⟩⟩ }
  have hStackS : S.toSchPseudofunctor.IsStack Scheme.fppfTopology := S.isStack
  have hStackP : (Pseudofunctor.ofPresheaf.{1} P).IsStack Scheme.fppfTopology :=
    (Pseudofunctor.isStack_iff_of_isEquivalence η hη).2 hStackS
  refine ⟨P, fun _ x => isoClass M mId mComp x,
    (Pseudofunctor.isStack_ofPresheaf_iff P Scheme.fppfTopology).1 hStackP,
    fun T y => ⟨rep (op T) y, hrep (op T) y⟩, fun _ _ _ => isoClass_eq_iff M mId mComp,
    fun _ _ g x => (map_isoClass M mId mComp g.op x).symm, ?_⟩
  intro hrepP
  obtain ⟨U, ⟨r⟩⟩ := hrepP.has_representation
  let e : yoneda.obj U ≅ P := Functor.representableByEquiv r
  let t : StackInGroupoids.Hom (schemeStack U) X.X :=
    (Pseudofunctor.ofPresheafMap.{1} e.hom).vcomp η
  obtain ⟨α, hα⟩ : ∃ α : yoneda.obj U ⟶ yoneda.obj S₀, t.vcomp X.toBase = Pseudofunctor.ofPresheafMap α :=
    Pseudofunctor.exists_eq_ofPresheafMap (t.vcomp X.toBase)
  refine ⟨Over.mk (yoneda.preimage α), Over.homMk t (hα.trans
    (congrArg Pseudofunctor.ofPresheafMap (yoneda.map_preimage α).symm)), ?_⟩
  apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff t).mpr
  intro T
  let L := ((Pseudofunctor.ofPresheafMap.{1} e.hom).app ⟨op T⟩).toFunctor
  have hL : L.IsEquivalence := by
    refine { faithful := ⟨fun _ => Discrete.hom_eq⟩, full := ?_, essSurj := ?_ }
    · refine ⟨fun {x y} k => ⟨Discrete.eqToHom ?_, Discrete.hom_eq⟩⟩
      exact (ConcreteCategory.bijective_of_isIso (e.hom.app (op T))).1 (Discrete.eq_of_hom k)
    · refine ⟨fun y => ?_⟩
      obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app (op T))).2 y.down.as
      exact ⟨⟨⟨x⟩⟩, ⟨eqToIso ((Pseudofunctor.ofPresheaf.objEquiv (P := P) (op T)).injective hx)⟩⟩
  have := hη T
  exact inferInstanceAs (L ⋙ (η.app ⟨op T⟩).toFunctor).IsEquivalence

end HodgeAtoms.Stack
