module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.slice_open_fibre
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.torsor_section_pull

/-! # The 2-fibre product of two schemes over a quotient stack

Let `h_{B_a} ⟶ [P/G]` and `h_{B_b} ⟶ [P/G]` classify torsors `P_a` and `P_b`. If the sections of a
scheme `E` over `B_a` that avoid a closed subset `Z` correspond to the pairs of a map to `B_b` and
an isomorphism of the two torsors, then the open part `E \ Z` is the 2-fibre product.
-/

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Suppose the sections given by pairs of a map `t : T ⟶ B_b` and a map of torsors `q^* P_a ⟶
t^* P_b` are characterised on the torsor `q^* P_a` by the map to `V`. Then the section of a base
change of the pair is the base change of the section. -/
theorem torsorData_pull {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]
    {Ba Bb V : Over S} (x_a : QuotientStackObj G P Ba) (x_b : QuotientStackObj G P Bb)
    (eps_b : x_b.E ⟶ V) {E : Over Ba.left}
    (covE : Limits.pullback x_a.E.hom V.hom ⟶ E.left)
    (sec : ∀ {T : Scheme.{u}} (q : T ⟶ Ba.left) (t : Over.mk (q ≫ Ba.hom) ⟶ Bb),
      QuotientStackHom (QuotientStack.pullbackObj (Over.homMk q rfl : Over.mk (q ≫ Ba.hom) ⟶ Ba) x_a)
        (QuotientStack.pullbackObj t x_b) → (Over.mk q ⟶ E))
    (hsec : ∀ {T : Scheme.{u}} (q : T ⟶ Ba.left) (t : Over.mk (q ≫ Ba.hom) ⟶ Bb)
      (v : QuotientStackHom
        (QuotientStack.pullbackObj (Over.homMk q rfl : Over.mk (q ≫ Ba.hom) ⟶ Ba) x_a)
        (QuotientStack.pullbackObj t x_b)),
      Limits.pullback.lift
          (Limits.pullback.fst x_a.π (Over.homMk q rfl : Over.mk (q ≫ Ba.hom) ⟶ Ba)).left
          ((v.u ≫ Limits.pullback.fst x_b.π t) ≫ eps_b).left
          ((Limits.pullback.fst x_a.π (Over.homMk q rfl : Over.mk (q ≫ Ba.hom) ⟶ Ba)).w.trans
            ((v.u ≫ Limits.pullback.fst x_b.π t) ≫ eps_b).w.symm) ≫ covE =
        (Limits.pullback.snd x_a.π (Over.homMk q rfl : Over.mk (q ≫ Ba.hom) ⟶ Ba)).left ≫
          (sec q t v).left)
    {T' T : Scheme.{u}} (s : T' ⟶ T) (q : T ⟶ Ba.left) (t : Over.mk (q ≫ Ba.hom) ⟶ Bb)
    (v : QuotientStackHom
      (QuotientStack.pullbackObj (Over.homMk q rfl : Over.mk (q ≫ Ba.hom) ⟶ Ba) x_a)
      (QuotientStack.pullbackObj t x_b))
    (s' : Over.mk ((s ≫ q) ≫ Ba.hom) ⟶ Over.mk (q ≫ Ba.hom)) (hs' : s'.left = s)
    (hq : s' ≫ (Over.homMk q rfl : Over.mk (q ≫ Ba.hom) ⟶ Ba) = Over.homMk (s ≫ q) rfl) :
    (sec (s ≫ q) (s' ≫ t) (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
      v s' (Over.homMk (s ≫ q) rfl) (s' ≫ t) hq rfl)).left = s ≫ (sec q t v).left := by
  have e1 := hsec (s ≫ q) (s' ≫ t)
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
      v s' (Over.homMk (s ≫ q) rfl) (s' ≫ t) hq rfl)
  obtain rfl : s' = Over.homMk s (Category.assoc _ _ _).symm := Over.OverMorphism.ext hs'
  have e2 := hsec q t v
  exact torsorSection_pull x_a x_b eps_b covE s q t v _ _ e1 e2

/-- Let `cA : h_{B_a} ⟶ [P/G]` and `cB : h_{B_b} ⟶ [P/G]` classify `x_a` and `x_b`. Let `E` be a
scheme over `B_a` with a map `P_a ×_S V ⟶ E`, and let `Z` be a closed subset of `E`. Suppose that
the maps `T ⟶ E` over `q : T ⟶ B_a` that avoid `Z` correspond to the pairs of `t : T ⟶ B_b` over
`S` and a map of torsors `v : q^* P_a ⟶ t^* P_b`, the section for `(t, v)` being given on
`q^* P_a` by `v` and `P_b ⟶ V`. Then the open part `E \ Z` is the 2-fibre product of `cA` and
`cB`. -/
theorem exists_twoFiber_torsorPair_overEquiv {S : Scheme.{u}} {G P : Over S} [GrpObj G]
    [ModObj G P] [IsAffineHom G.hom] {Ba Bb V : Over S}
    (x_a : QuotientStackObj G P Ba) (x_b : QuotientStackObj G P Bb) (eps_b : x_b.E ⟶ V)
    (cA : StackInGroupoids.Hom (schemeStack Ba.left) (quotientStackOver G P).X)
    (cB : StackInGroupoids.Hom (schemeStack Bb.left) (quotientStackOver G P).X)
    (mA : (cA.app ⟨op Ba.left⟩).toFunctor.obj ⟨⟨𝟙 Ba.left⟩⟩ ≅
      (show (quotientStackOver G P).X.toSchPseudofunctor.obj ⟨op Ba.left⟩ from
        SliceExtension.mk Ba.hom x_a))
    (mB : (cB.app ⟨op Bb.left⟩).toFunctor.obj ⟨⟨𝟙 Bb.left⟩⟩ ≅
      (show (quotientStackOver G P).X.toSchPseudofunctor.obj ⟨op Bb.left⟩ from
        SliceExtension.mk Bb.hom x_b))
    {E : Over Ba.left} (covE : Limits.pullback x_a.E.hom V.hom ⟶ E.left)
    (Z : Set E.left) (hZ : IsClosed Z)
    (H : ∀ (T : Scheme.{u}) (q : T ⟶ Ba.left),
      let qOver : Over.mk (q ≫ Ba.hom) ⟶ Ba := Over.homMk q rfl
      let Data := Σ (t_b : Over.mk (q ≫ Ba.hom) ⟶ Bb),
        QuotientStackHom (QuotientStack.pullbackObj qOver x_a) (QuotientStack.pullbackObj t_b x_b)
      ∃ (toData : ∀ (σ : Over.mk q ⟶ E), Set.range σ.left.base ⊆ Zᶜ → Data)
        (ofData : Data → { σ : Over.mk q ⟶ E // Set.range σ.left.base ⊆ Zᶜ }),
        (∀ σ hσ, (ofData (toData σ hσ)).val = σ) ∧
        (∀ d, toData (ofData d).val (ofData d).property = d) ∧
        (∀ (d : Data),
          let φ := (d.2.u ≫ Limits.pullback.fst x_b.π d.1) ≫ eps_b
          Limits.pullback.lift (Limits.pullback.fst x_a.π qOver).left φ.left
              ((Limits.pullback.fst x_a.π qOver).w.trans φ.w.symm) ≫ covE =
            (Limits.pullback.snd x_a.π qOver).left ≫ (ofData d).val.left)) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} cA cB ⟶
        (schemeStack ((⟨Zᶜ, hZ.isOpen_compl⟩ : E.left.Opens) : Scheme.{u})).toSchPseudofunctor,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ schemeStackMap (Scheme.Opens.ι (X := E.left) ⟨Zᶜ, hZ.isOpen_compl⟩ ≫ E.hom) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cA cB) := by
  choose toData ofData h1 h2 h3 using H
  refine exists_twoFiber_slice_openComplement (quotientSlice G P) Ba.hom Bb.hom x_a x_b
    (fun U => by
      change IsGroupoid (QuotientStackObj G P U.unop)
      infer_instance)
    (quotientSlice_isStack G P) cA cB mA mB Z hZ
    (fun {T} q σ hσ => toData T q σ hσ) (fun {T} q t v => ofData T q ⟨t, v⟩)
    (fun {T} q σ hσ => h1 T q σ hσ) (fun {T} q t v => h2 T q ⟨t, v⟩)
    (fun {T' T} s q t v s' hs' hq => ?_)
  exact torsorData_pull x_a x_b eps_b covE (fun {T} q t v => (ofData T q ⟨t, v⟩).1)
    (fun {T} q t v => h3 T q ⟨t, v⟩) s q t v s' hs' hq

end HodgeAtoms.Stack
