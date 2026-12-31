module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Analysis.Complex.Basic
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_proper
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "GT₁" => (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X

/-- A natural unit coordinate realizing all units and identifying the
equal-coordinate morphism sets with those on X presents the torus product. -/
theorem torusProduct_equivalence_of_coordinates
    {U X : StackOver S} (p : StackOver.Hom U X)
    (c : ∀ T : Scheme.{0}, U.X.toSchPseudofunctor.obj ⟨op T⟩ → Γ(T, ⊤)ˣ)
    (nat : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (y : U.X.toSchPseudofunctor.obj ⟨op T⟩),
      c T' ((U.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y) =
        Units.map f.appTop.hom.toMonoidHom (c T y))
    (hom : ∀ T (y z : U.X.toSchPseudofunctor.obj ⟨op T⟩), (y ⟶ z) → c T y = c T z)
    (ff : ∀ T (y z : U.X.toSchPseudofunctor.obj ⟨op T⟩), c T y = c T z →
      Function.Bijective ((p.left.app ⟨op T⟩).toFunctor.map (X := y) (Y := z)))
    (surj : ∀ T (x : X.X.toSchPseudofunctor.obj ⟨op T⟩) (a : Γ(T, ⊤)ˣ),
      ∃ y, (p.left.app ⟨op T⟩).toFunctor.obj y = x ∧ c T y = a) :
    ∃ e : StackOver.Hom U (groupSchemeActionProduct GT₁ X), e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e.left.vcomp (groupSchemeActionProjectionPseudofunctor GT₁ X)) p.left) := by
  obtain ⟨χ, hχ, -⟩ := exists_splitTorusPoints ℂ (ULift (Fin 1))
  let i : ULift (Fin 1) := ⟨0⟩
  let F := U.X.toSchPseudofunctor
  let A (T : Scheme.{0}) (x : F.obj ⟨op T⟩) : Over.mk (U.str x) ⟶ GT₁ :=
    (χ _).symm (fun _ => c T x)
  have coord (T : Scheme.{0}) (x : F.obj ⟨op T⟩) (j : ULift (Fin 1)) :
      χ _ (A T x) j = c T x :=
    congrFun ((χ (Over.mk (U.str x))).apply_symm_apply (fun _ => c T x)) j
  have point (T : Scheme.{0}) (x : F.obj ⟨op T⟩) {b : T ⟶ S} (g : Over.mk b ⟶ GT₁)
      (hb : U.str x = b) : (A T x).left = g.left ↔ c T x = χ _ g i := by
    subst b
    constructor
    · intro h
      have hg : A T x = g := Over.OverMorphism.ext h
      rw [← hg, coord]
    · intro h
      apply congrArg Over.Hom.left
      apply (χ _).injective
      funext j
      rw [coord, h, Subsingleton.elim j i]
  let a : ∀ T : Scheme.{0}, F.obj ⟨op T⟩ → (T ⟶ (GT₁).left) := fun T x => (A T x).left
  have hm : ∀ {T : Scheme.{0}} {x y : F.obj ⟨op T⟩}, (x ⟶ y) → a T x = a T y := by
    intro T x y f
    have eq : U.str x = U.str y :=
      hom_eq (yoneda.obj S) ((U.toBase.app ⟨op T⟩).toFunctor.map f)
    exact (point T x (A T y) eq).mpr ((hom T x y f).trans (coord T y i).symm)
  have hn : ∀ {T' T : Scheme.{0}} (f : T' ⟶ T) (x : F.obj ⟨op T⟩),
      a T' ((F.map f.op.toLoc).toFunctor.obj x) = f ≫ a T x := by
    intro T' T f x
    let y := (F.map f.op.toLoc).toFunctor.obj x
    have eq : U.str y = f ≫ U.str x :=
      hom_eq (yoneda.obj S) ((U.toBase.naturality f.op.toLoc).hom.toNatTrans.app x)
    let u : Over.mk (U.str y) ⟶ Over.mk (U.str x) := Over.homMk f eq.symm
    apply (point T' y (u ≫ A T x) rfl).mpr
    rw [hχ, coord]
    exact nat f x
  let α := strongTransToSchemeStack (F := F) (Z := (GT₁).left) a hm hn
  let t := (schemeOverStack GT₁).toBase
  have ht : ∀ (T : Scheme.{0}) (x : (schemeStack (GT₁).left).toSchPseudofunctor.obj ⟨op T⟩),
      (schemeOverStack GT₁).str x = x.down.as ≫ (GT₁).hom := by
    intro T x
    change (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (GT₁).hom).hom.app (op T) x.down.as = _
    rw [TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
    rfl
  have heq : α ≫ t = p.left ≫ X.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    exact (ht T ((α.app ⟨op T⟩).toFunctor.obj x)).trans
      ((Over.w (A T x)).trans (p.str_app T x).symm)
  let L := twoFibreProductLift t X.toBase α p.left (eqToIso heq)
  let e : StackOver.Hom U (groupSchemeActionProduct GT₁ X) :=
    StackOver.Hom.mk' L (fun T x => p.str_app T x)
  refine ⟨e, ?_, ⟨twoFibreProductLift_sndIso t X.toBase α p.left (eqToIso heq)⟩⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let D := (L.app ⟨op T⟩).toFunctor
  haveI : D.Faithful := ⟨fun {x y} {f g} eq => by
    apply (ff T x y (hom T x y f)).1
    exact congrArg (fun k => k.snd) eq⟩
  haveI : D.Full := ⟨fun {x y} k => by
    have hs : U.str x = U.str y := (p.str_app T x).symm.trans
      ((hom_eq (yoneda.obj S) ((X.toBase.app ⟨op T⟩).toFunctor.map k.snd)).trans (p.str_app T y))
    have ha : (A T x).left = (A T y).left := hom_eq (yoneda.obj (GT₁).left) k.fst
    obtain ⟨f, hf⟩ := (ff T x y (((point T x (A T y) hs).mp ha).trans (coord T y i))).2 k.snd
    exact ⟨f, CategoricalPullback.hom_ext Discrete.hom_eq hf⟩⟩
  haveI : D.EssSurj := ⟨fun y => by
    have hy : y.fst.down.as ≫ (GT₁).hom = X.str y.snd :=
      (ht T y.fst).symm.trans (hom_eq (yoneda.obj S) y.iso.hom)
    let g : Over.mk (X.str y.snd) ⟶ GT₁ := Over.homMk y.fst.down.as hy
    obtain ⟨x, hx, hc⟩ := surj T y.snd (χ _ g i)
    have hb : U.str x = X.str y.snd :=
      (p.str_app T x).symm.trans (congrArg (fun z => X.str z) hx)
    have hg := (point T x g hb).mpr hc
    let f : D.obj x ⟶ y := ⟨Discrete.eqToHom hg, eqToHom hx, Discrete.hom_eq⟩
    haveI := (groupSchemeActionProduct GT₁ X).X.isGroupoid T
    exact ⟨x, ⟨asIso f⟩⟩⟩
  exact (show D.IsEquivalence from {})

end HodgeAtoms.Stack
