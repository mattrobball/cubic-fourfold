module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.AlgebraicGeometry.Cover.Open
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack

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

/-- A stack with two covering scheme charts whose objects have at most one arrow to each target has thin fibres and small sets of isomorphism classes. -/
theorem schemeOpenUnion_small (X : StackOver S₀) (U : Bool → Scheme.{0}) (a : ∀ i, X.X.toSchPseudofunctor.obj ⟨op (U i)⟩)
    (ht : ∀ (i : Bool) (T : Scheme.{0}) (g : T ⟶ U i) (y : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      Subsingleton ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (a i) ⟶ y))
    (ho : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ O : Bool → T.Opens,
      (O false ⊔ O true = ⊤) ∧ ∀ (i : Bool) (S : Scheme.{0}) (s : S ⟶ T),
        (∃ g : S ⟶ U i, Nonempty ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (a i) ≅
          (X.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj x)) ↔ ∃ v : S ⟶ (O i).toScheme, v ≫ (O i).ι = s) :
    (∀ (T : Scheme.{0}ᵒᵖ) (x y : X.X.toSchPseudofunctor.obj ⟨T⟩), Subsingleton (x ⟶ y)) ∧
    ∀ T : Scheme.{0}ᵒᵖ, Small.{0} (Quotient (isIsomorphicSetoid
      (X.X.toSchPseudofunctor.obj ⟨T⟩))) := by
  classical
  let F := X.X.toSchPseudofunctor
  have hcov {T : Scheme.{0}} (O : Bool → T.Opens) (hO : O false ⊔ O true = ⊤) :
      (F.toDescentData (fun i => (O i).ι)).IsEquivalence := by
    have h : (⨆ i, O i) = ⊤ := by rw [iSup_bool_eq, sup_comm]; exact hO
    have hs : Sieve.ofArrows (fun i => (O i).toScheme) (fun i => (O i).ι) ∈
        Scheme.fppfTopology T :=
      Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage T
        (T.openCoverOfIsOpenCover O h).mem_grothendieckTopology
    exact X.X.toSchPseudofunctor.isEquivalence_toDescentData _ hs
  let Code (T : Scheme.{0}) := Σ O : Bool → T.Opens, ∀ i, (O i).toScheme ⟶ U i
  let Enc {T : Scheme.{0}} (x : F.obj ⟨op T⟩) (c : Code T) : Prop :=
    (c.1 false ⊔ c.1 true = ⊤) ∧ ∀ i, Nonempty
      ((F.map (c.2 i).op.toLoc).toFunctor.obj (a i) ≅
        (F.map (c.1 i).ι.op.toLoc).toFunctor.obj x)
  have encode {T : Scheme.{0}} (x : F.obj ⟨op T⟩) : ∃ c : Code T, Enc x c := by
    obtain ⟨O, hO, h⟩ := ho T x
    have lift (i : Bool) := (h i _ (O i).ι).mpr ⟨𝟙 _, Category.id_comp _⟩
    choose g hg using lift
    exact ⟨⟨O, g⟩, hO, hg⟩
  have thin (T : Scheme.{0}ᵒᵖ) (x y : F.obj ⟨T⟩) : Subsingleton (x ⟶ y) := by
    obtain ⟨c, hc, h⟩ := encode (T := T.unop) x
    have := hcov c.1 hc
    refine ⟨fun m n => (F.toDescentData (fun i => (c.1 i).ι)).map_injective ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    obtain ⟨e⟩ := h i
    apply (cancel_epi e.hom).mp
    exact (ht i _ (c.2 i) _).allEq _ _
  refine ⟨thin, fun b => ?_⟩
  let T := b.unop
  have same (x y : F.obj ⟨op T⟩) (c : Code T) (hx : Enc x c) (hy : Enc y c) :
      Nonempty (x ≅ y) := by
    let G := F.toDescentData (fun i => (c.1 i).ι)
    have hG : G.IsEquivalence := hcov c.1 hx.1
    let l : G.obj x ⟶ G.obj y :=
      { hom := fun i => ((hx.2 i).some.symm ≪≫ (hy.2 i).some).hom
        comm := fun _ _ _ _ _ _ _ _ => (thin _ _ _).allEq _ _ }
    have hgrp : IsGroupoid (F.obj ⟨op T⟩) := X.X.isGroupoid T
    exact ⟨@asIso _ _ _ _ (G.preimage l) (hgrp.all_isIso _)⟩
  let Q := Quotient (isIsomorphicSetoid (F.obj ⟨op T⟩))
  let code (x : Q) := (encode (T := T) x.out).choose
  apply small_of_injective (f := code)
  intro x y h
  have hx : Enc x.out (code x) := (encode (T := T) x.out).choose_spec
  have hy : Enc y.out (code y) := (encode (T := T) y.out).choose_spec
  rw [h] at hx
  exact x.out_eq.symm.trans ((Quotient.sound (same _ _ _ hx hy)).trans y.out_eq)

end HodgeAtoms.Stack
