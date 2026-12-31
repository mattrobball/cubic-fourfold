module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.slice_fibre
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.torsor_pair

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme whose sections classify pairs of a second point and an identification
of the pulled-back torsors represents the two-fibre product over the quotient. -/
theorem twoFiber_torsorPair_of_sections {S : Scheme.{u}} {G P : Over S} [GrpObj G]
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
    (inj : ∀ {T : Scheme.{u}} (q : T ⟶ Ba.left),
      Function.Injective (fun d : Σ t : Over.mk (q ≫ Ba.hom) ⟶ Bb,
        QuotientStackHom (QuotientStack.pullbackObj (Over.homMk q rfl : Over.mk (q ≫ Ba.hom) ⟶ Ba) x_a)
          (QuotientStack.pullbackObj t x_b) => sec q d.1 d.2))
    (surj : ∀ {T : Scheme.{u}} (q : T ⟶ Ba.left) (σ : Over.mk q ⟶ E),
      ∃ t v, sec q t v = σ) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} cA cB ⟶ (schemeStack E.left).toSchPseudofunctor,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ schemeStackMap E.hom ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cA cB) := by
  refine exists_twoFiber_slice_overEquiv (quotientSlice G P) Ba.hom Bb.hom x_a x_b
    (fun U => by
      change IsGroupoid (QuotientStackObj G P U.unop)
      infer_instance)
    (quotientSlice_isStack G P) cA cB mA mB E.hom
    (fun {T} q t v => (sec q t v).left) (fun q t v => Over.w (sec q t v))
    (fun {T} q t t' v v' h => inj q (a₁ := ⟨t, v⟩) (a₂ := ⟨t', v'⟩)
      (Over.OverMorphism.ext h)) ?_ ?_
  · intro T g
    obtain ⟨t, v, hv⟩ := surj (g ≫ E.hom) (Over.homMk g rfl)
    exact ⟨t, v, congrArg Over.Hom.left hv⟩
  · intro T' T s q t v s' hs' hq
    exact torsorData_pull x_a x_b eps_b covE sec hsec s q t v s' hs' hq

end HodgeAtoms.Stack
