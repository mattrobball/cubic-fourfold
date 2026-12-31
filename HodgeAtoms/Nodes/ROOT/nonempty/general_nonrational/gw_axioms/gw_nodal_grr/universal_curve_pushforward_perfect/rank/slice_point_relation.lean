module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.slice_projection_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_point_relation

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Pass from points of a family over the slice to points of the absolute
fibre, preserving both the projection and a scheme-valued evaluation. -/
theorem exists_pointRelation_of_sliceProjection
    (S : Scheme.{0}) (M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (U : StackInGroupoids.{0}) (hMg : ∀ b, IsGroupoid ((sliceExtension M₀).obj b))
    (π₁ : U.toSchPseudofunctor ⟶ sliceExtension M₀)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (p₀ : U₀ ⟶ M₀.comp catULift.{1})
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀))
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U₀ iU)
    (eU : sliceExtension U₀ ⟶ U.toSchPseudofunctor.comp catULift.{1})
    (heU : ∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hjM : ∃ eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T,
      ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
        (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
          (jM.naturality f).hom ≫ (eM a).hom ▷
            ((Over.forget S).op.toPseudofunctor.comp
              ((sliceExtension M₀).comp catULift.{1})).map f)
    (sq : (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π₁) ≅ p₀ ≫ jM)
    (hthin : ∀ (d : Over S) (x y : U₀.obj ⟨op d⟩) (χ χ' : x ⟶ y),
      ((p₀.app ⟨op d⟩).toFunctor.map χ).down = ((p₀.app ⟨op d⟩).toFunctor.map χ').down → χ = χ')
    (T : Scheme.{0})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension M₀))
    (c : T ⟶ S) (ξ : M₀.obj ⟨op (Over.mk c)⟩)
    (h : (iM.app ⟨op (Over.mk c)⟩).toFunctor.obj ξ ≅
      (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    (C : Scheme.{0}) (p : C ⟶ T) (Y : Scheme.{0}) (f : C ⟶ Y)
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (hcurve : ∃ lam : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a)
          (x : U₀.obj ⟨op (Over.mk a)⟩),
          (ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk a)⟩)
              ((p₀.app ⟨op (Over.mk a)⟩).toFunctor.obj x) ≅
            (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) →
            (W ⟶ C),
        (∀ W a g ha x ψ, lam W a g ha x ψ ≫ p = g) ∧
        (∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a)
          (x : U₀.obj ⟨op (Over.mk a)⟩) (ψ) (V : Scheme.{0}) (v : V ⟶ W)
          (ha' : (v ≫ g) ≫ c = v ≫ a),
          lam V (v ≫ a) (v ≫ g) ha'
            ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x)
            (ULiftHom.down.mapIso ((Cat.Hom.toNatIso (p₀.naturality
                (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc)).app x) ≪≫
              (M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.mapIso
                ψ ≪≫
              ((Cat.Hom.toNatIso (M₀.mapComp (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc
                (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc)).app ξ).symm) =
            v ≫ lam W a g ha x ψ) ∧
        (∀ (W a g ha) (x x' : U₀.obj ⟨op (Over.mk a)⟩) (ψ ψ'),
          lam W a g ha x ψ = lam W a g ha x' ψ' →
            ∃ χ : x ⟶ x', ((p₀.app ⟨op (Over.mk a)⟩).toFunctor.map χ).down ≫ ψ'.hom = ψ.hom) ∧
        (∀ (W a g ha) (x x' : U₀.obj ⟨op (Over.mk a)⟩) (ψ ψ') (χ : x ⟶ x'),
          ((p₀.app ⟨op (Over.mk a)⟩).toFunctor.map χ).down ≫ ψ'.hom = ψ.hom →
            lam W a g ha x ψ = lam W a g ha x' ψ') ∧
        (∀ (W : Scheme.{0}) (l : W ⟶ C), ∃ x ψ, lam W ((l ≫ p) ≫ c) (l ≫ p) rfl x ψ = l) ∧
        ∀ W a g ha x ψ, lam W a g ha x ψ ≫ f =
          ((F.app ⟨op W⟩).toFunctor.obj
            ((eU.app ⟨op W⟩).toFunctor.obj
              ((iU.app ⟨op (Over.mk a)⟩).toFunctor.obj x))).down.as) :
    ∃ Rel : ∀ (W : Scheme.{0}),
          Limits.CategoricalPullback (π₁.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor →
            (W ⟶ C) → Prop,
        (∀ W z, ∃ l, Rel W z l) ∧
        (∀ W z l l', Rel W z l → Rel W z l' → l = l') ∧
        (∀ W z z' l, (z ⟶ z') → Rel W z l → Rel W z' l) ∧
        (∀ W z z' l, Rel W z l → Rel W z' l → Nonempty (z ≅ z')) ∧
        (∀ (W V : Scheme.{0}) (v : V ⟶ W) z l, Rel W z l →
          Rel V ((TauCeti.Stack.twoFiberProduct.map.{1, 0} π₁ t v.op).obj z) (v ≫ l)) ∧
        (∀ W (l : W ⟶ C), ∃ z, Rel W z l) ∧
        (∀ W z l, Rel W z l → l ≫ p = z.snd.down.as) ∧
        ∀ W z l, Rel W z l → l ≫ f = ((F.app ⟨op W⟩).toFunctor.obj z.fst).down.as := by
  have hi := Exists.choose hiM
  have hiU' := Exists.choose hiU
  let eM := Exists.choose hjM
  have heM := fun {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) => Exists.choose_spec hjM f
  have hUg : ∀ b, IsGroupoid (U.toSchPseudofunctor.obj b) := fun b => U.isGroupoid b.as.unop
  let J₀ : ∀ d : Over S, U₀.obj ⟨op d⟩ ⥤ ULiftHom.{1} (U.toSchPseudofunctor.obj ⟨op d.left⟩) :=
    fun d => (iU.app ⟨op d⟩).toFunctor ⋙ (eU.app ⟨op d.left⟩).toFunctor
  let J : ∀ d : Over S, U₀.obj ⟨op d⟩ ⥤ U.toSchPseudofunctor.obj ⟨op d.left⟩ :=
    fun d => J₀ d ⋙ ULiftHom.down
  obtain ⟨hJ, hess, θ, hθ, hres⟩ :=
    exists_sliceData_of_projection_square S M₀ U.toSchPseudofunctor hUg hMg π₁ iM jM U₀ p₀
      iU eU hiU' heU eM heM sq
  let μ : ∀ (W V : Scheme.{0}) (v : V ⟶ W) (a : W ⟶ S) (x : U₀.obj ⟨op (Over.mk a)⟩),
      ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk (v ≫ a))⟩)
          ((p₀.app ⟨op (Over.mk (v ≫ a))⟩).toFunctor.obj
            ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x)) ≅
        (M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj
          (ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk a)⟩)
            ((p₀.app ⟨op (Over.mk a)⟩).toFunctor.obj x)) := fun W V v a x =>
    ULiftHom.down.mapIso ((Cat.Hom.toNatIso (p₀.naturality
      (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc)).app x)
  obtain ⟨ρ, hρ⟩ := exists_pointTransport_of_sliceData S M₀ iM T t c ξ h
  obtain ⟨lam, lam_base, lam_res, lam_inj, lam_hom, lam_surj, lam_eval⟩ := hcurve
  obtain ⟨Rel, ex, uniq, congr, inj, res, surj, hov, _, src⟩ :=
    exists_pointRelation_of_sliceData S M₀ U.toSchPseudofunctor hUg π₁
      (fun d => (iM.app ⟨op d⟩).toFunctor) hi
      (fun W V v a m =>
        (iM.naturality (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).hom.toNatTrans.app
          m)
      (fun W V v a m m' f =>
        (iM.naturality
          (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).hom.toNatTrans.naturality f)
      U₀
      (fun d x => ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op d⟩)
        ((p₀.app ⟨op d⟩).toFunctor.obj x))
      (fun d x y χ => ((p₀.app ⟨op d⟩).toFunctor.map χ).down) hthin
      J hJ hess θ hθ μ hres T t c ξ ρ hρ C p lam lam_base lam_res lam_inj lam_hom lam_surj
  refine ⟨Rel, ex, uniq, congr, inj, res, surj, hov, ?_⟩
  intro W z l hl
  obtain ⟨a, g, ha, x, ψ, _, ⟨φ⟩, rfl⟩ := src W z l hl
  exact (lam_eval W a g ha x ψ).trans (Discrete.eq_of_hom
    ((F.app ⟨op W⟩).toFunctor.map φ.hom))

end HodgeAtoms.Stack
