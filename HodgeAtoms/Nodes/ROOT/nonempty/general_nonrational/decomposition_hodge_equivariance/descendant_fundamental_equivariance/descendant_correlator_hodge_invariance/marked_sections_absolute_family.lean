module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_of_point_relation
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_iso_of_point_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.slice_extension_point_over_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_point_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_slice_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_transfer

/-! # Cotangent lines along sections of a family described by a slice family -/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent module along a section of `π` is invertible when `π` and the section are
described by a slice family `U₀` whose base changes are the points of prestable curves, the
section landing in their smooth loci. -/
@[blueprint "marked_sections_absolute_family"]
theorem stackSectionCotangent_isInvertible_of_sliceFamily
    (S : Scheme.{0}) (M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (U M : StackInGroupoids.{0}) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (π : StackInGroupoids.Hom U M) (σ : StackInGroupoids.Hom M U)
    (hsec : let σ' : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor := σ
      let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
      Nonempty (σ' ≫ π' ≅ 𝟙 M.toSchPseudofunctor))
    (hG : M.toSchPseudofunctor = sliceExtension M₀)
    (π₁ : U.toSchPseudofunctor ⟶ sliceExtension M₀) (hπ₁ : HEq π₁ π)
    (σ₁ : sliceExtension M₀ ⟶ U.toSchPseudofunctor) (hσ₁ : HEq σ₁ σ)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (p₀ : U₀ ⟶ M₀.comp catULift.{1}) (si : M₀.comp catULift.{1} ⟶ U₀)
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
    (sqσ : jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} σ₁) ≅
      si ≫ (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU))
    (hthin : ∀ (d : Over S) (x y : U₀.obj ⟨op d⟩) (χ χ' : x ⟶ y),
      ((p₀.app ⟨op d⟩).toFunctor.map χ).down = ((p₀.app ⟨op d⟩).toFunctor.map χ').down → χ = χ')
    (hcurve : ∀ (T : Scheme.{0}) (c : T ⟶ S) (ξ : M₀.obj ⟨op (Over.mk c)⟩),
      ∃ (C : Scheme.{0}) (p : C ⟶ T) (_ : TauCeti.AlgebraicGeometry.PrestableFamily p)
        (lam : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a)
          (x : U₀.obj ⟨op (Over.mk a)⟩),
          (ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk a)⟩)
              ((p₀.app ⟨op (Over.mk a)⟩).toFunctor.obj x) ≅
            (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) →
            (W ⟶ C)),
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
        (∀ (W a g ha x ψ),
          (x ⟶ (si.app ⟨op (Over.mk a)⟩).toFunctor.obj (ULiftHom.objUp.{1, 1}
            ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ))) →
          Set.range (lam W a g ha x ψ) ⊆ p.smoothLocus)) :
    TauCeti.SheafOfModules.IsInvertible.{1, 1, 1} (stackSectionCotangentModule hM hU π σ) := by
  have hi := Exists.choose hiM
  have hiU' := Exists.choose hiU
  let eM := Exists.choose hjM
  have heM := fun {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) => Exists.choose_spec hjM f
  have hMg : ∀ b, IsGroupoid ((sliceExtension M₀).obj b) := by
    rw [← hG]
    exact fun b => M.isGroupoid b.as.unop
  have hUg : ∀ b, IsGroupoid (U.toSchPseudofunctor.obj b) := fun b => U.isGroupoid b.as.unop
  obtain ⟨J, hJ, hess, hmark, θ, hθ, hres⟩ :=
    exists_sliceData_of_squares S M₀ U.toSchPseudofunctor hUg hMg π₁ σ₁ iM jM U₀ p₀ si iU eU
      hiU' heU eM heM sq sqσ
  let μ : ∀ (W V : Scheme.{0}) (v : V ⟶ W) (a : W ⟶ S) (x : U₀.obj ⟨op (Over.mk a)⟩),
      ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk (v ≫ a))⟩)
          ((p₀.app ⟨op (Over.mk (v ≫ a))⟩).toFunctor.obj
            ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x)) ≅
        (M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj
          (ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk a)⟩)
            ((p₀.app ⟨op (Over.mk a)⟩).toFunctor.obj x)) := fun W V v a x =>
    ULiftHom.down.mapIso ((Cat.Hom.toNatIso (p₀.naturality
      (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc)).app x)
  -- the points of the 2-fibre product of `π` with a point of `M` are those of the curve
  have key : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension M₀)),
      ∃ (C : Scheme.{0}) (p : C ⟶ T) (_ : TauCeti.AlgebraicGeometry.PrestableFamily p)
        (Rel : ∀ (W : Scheme.{0}),
          Limits.CategoricalPullback (π₁.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor →
            (W ⟶ C) → Prop),
        (∀ W z, ∃ l, Rel W z l) ∧
        (∀ W z l l', Rel W z l → Rel W z l' → l = l') ∧
        (∀ W z z' l, (z ⟶ z') → Rel W z l → Rel W z' l) ∧
        (∀ W z z' l, Rel W z l → Rel W z' l → Nonempty (z ≅ z')) ∧
        (∀ (W V : Scheme.{0}) (v : V ⟶ W) z l, Rel W z l →
          Rel V ((TauCeti.Stack.twoFiberProduct.map.{1, 0} π₁ t v.op).obj z) (v ≫ l)) ∧
        (∀ W (l : W ⟶ C), ∃ z, Rel W z l) ∧
        (∀ W z l, Rel W z l → l ≫ p = z.snd.down.as) ∧
        (∀ (W : Scheme.{0})
          (z z' : Limits.CategoricalPullback (π₁.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
          (f g : z ⟶ z'), f = g) ∧
        (∀ W z l, Rel W z l →
          Nonempty (z.fst ≅ (σ₁.app ⟨op W⟩).toFunctor.obj ((t.app ⟨op W⟩).toFunctor.obj z.snd)) →
          Set.range l ⊆ p.smoothLocus) := by
    intro T t
    obtain ⟨c, ξ, ⟨e⟩⟩ := sliceExtension_point_over_mk T
      ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    have e₁ : (iM.app ⟨op (Over.mk c)⟩).toFunctor.obj ξ = (inclFibre (F := M₀) T c).obj ξ :=
      congrArg (fun F : _ ⥤ _ => F.obj ξ) (hi (Over.mk c))
    obtain ⟨ρ, hρ⟩ := exists_pointTransport_of_sliceData S M₀ iM T t c ξ (eqToIso e₁ ≪≫ e.symm)
    obtain ⟨C, p, _, lam, lam_base, lam_res, lam_inj, lam_hom, lam_surj, lam_mark⟩ :=
      hcurve T c ξ
    obtain ⟨Rel, ex, uniq, congr, inj, res, surj, hov, thin, src⟩ :=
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
    refine ⟨C, p, inferInstance, Rel, ex, uniq, congr, inj, res, surj, hov, thin, ?_⟩
    rintro W z l hl ⟨hz⟩
    obtain ⟨a, g, ha, x, ψ, hg, ⟨φ⟩, rfl⟩ := src W z l hl
    have hz' : z.snd = ⟨⟨g⟩⟩ := by
      rw [hg]
      rfl
    have eJ : (J (Over.mk a)).obj x ≅ (J (Over.mk a)).obj
        ((si.app ⟨op (Over.mk a)⟩).toFunctor.obj (ULiftHom.objUp.{1, 1}
          ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ))) :=
      φ ≪≫ hz ≪≫ (σ₁.app ⟨op W⟩).toFunctor.mapIso
          ((t.app ⟨op W⟩).toFunctor.mapIso (eqToIso hz') ≪≫ (ρ W a g ha).symm) ≪≫
        (hmark (Over.mk a) _).some.symm
    have := hJ (Over.mk a)
    exact lam_mark W a g ha x ψ ((J (Over.mk a)).preimage eJ.hom)
  have hrep : IsRepresentableWith (fun _ _ _ => True) π₁ := by
    refine ⟨fun T => hUg _, fun T => hMg _, fun T t => ?_⟩
    obtain ⟨C, p, _, Rel, ex, uniq, congr, inj, res, surj, _, thin, _⟩ := key T t
    obtain ⟨R, _⟩ := SpaceRep.exists_yoneda_of_pointRelation (π := π₁) C Rel ex uniq congr inj
      res surj thin
    exact ⟨R, trivial⟩
  refine stackSectionCotangent_isInvertible_of_eq_base hM hU π σ hsec (sliceExtension M₀) hG
    π₁ σ₁ hπ₁ hσ₁ hrep (fun T t R a => ?_)
  obtain ⟨C, p, _, Rel, ex, uniq, congr, inj, res, surj, hov, _, mark⟩ := key T t
  obtain ⟨e, he, heRel⟩ := SpaceRep.exists_iso_yoneda_of_pointRelation (π := π₁) R p Rel ex uniq
    congr inj res surj hov
  intro q
  let e' : a.U ⟶ C := yoneda.preimage (a.a ≫ e.hom)
  have he' : yoneda.map e' = a.a ≫ e.hom := yoneda.map_preimage _
  have : Etale e' :=
    ((TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff e').1
      (he' ▸ a.isEtaleAtlas.comp_iso e)).1
  have hq : q = e' ≫ p := by
    apply yoneda.map_injective
    rw [Functor.map_comp, he', Category.assoc, he]
    exact yoneda.map_preimage _
  refine ⟨e' ⁻¹ᵁ p.smoothLocus, fun x => ?_, ?_⟩
  · intro W z hz
    have hr := heRel W (a.a.app (op W) (a.U.fromSpecResidueField x))
    have h1 : e.hom.app (op W) (a.a.app (op W) (a.U.fromSpecResidueField x)) =
        a.U.fromSpecResidueField x ≫ e' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app he' (op W))
        (a.U.fromSpecResidueField x)).symm
    rw [h1] at hr
    have h2 := mark W _ _ hr hz
    have h3 := h2 ⟨IsLocalRing.closedPoint (a.U.residueField x), rfl⟩
    change e' x ∈ p.smoothLocus
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h3
    exact h3
  · rw [hq, ← Category.assoc]
    exact HodgeAtoms.smoothOfRelativeDimension_one_of_mem_smoothLocus p
      ((e' ⁻¹ᵁ p.smoothLocus).ι ≫ e') (fun y => y.2)

end HodgeAtoms.Stack
