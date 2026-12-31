module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.equivariantInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_automorphism_family
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.quotient_point_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.quotient_chart_lift

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge HodgeAtoms.Nodes.«def».stack_layer.slice_extension
universe u v w z r

variable {k : Type u} [Field k]

local notation "T1" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))

/-- Let a rank-one split torus act on the target of an equivariant map through an isogeny, and
suppose that the values of objects fixed by a torus stage come from the source. Then the
automorphisms of a geometric point of the target quotient that does not come from the source
quotient are points of a finite scheme. -/
theorem exists_finite_family_of_no_quotient_lift (X Y : FppfSliceStack (Spec (.of k)))
    (hY : IsSeparatedDMFiniteType (StackOver.ofSlice Y.val Y.property.1 Y.property.2))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T1) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T1) Y.val) (f : A.action ⟶ B.action)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of k)))
      (quotientStackOver (T1).X (Over.mk (𝟙 (Spec (.of k))))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ Spec (.of k)),
      ∃ e : (sliceExtensionTotalComparison
          (quotientSlice (T1).X (Over.mk (𝟙 (Spec (.of k)))))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T1).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (T1).X (Over.mk (𝟙 (Spec (.of k)))))).map e.hom =
          eqToHom h)
    {K : Type u} [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
    {T : Grp (Over (Spec (.of k)))} (ρ : T1 ⟶ T) (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    (B₀ : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val)
    (hB : B = B₀.restrictGroup (yonedaGrp.map ρ))
    (hfix : ∀ (i : TorusReparametrizations T) (y : HomotopyFixedFiber i.overTarget B₀ (Over.mk b))
      (x : Y.val.obj ⟨op (Over.mk b)⟩),
      (HomotopyFixedFiber.evaluate i.overTarget B₀ (Over.mk b)).obj y =
        (actionFiberInclusion B₀ (Over.mk b)).obj x →
      ∃ w : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj
          ⟨op (Spec (.of K))⟩,
        Nonempty (((coherentActionUnderlyingMap T1 X A Y B f).left.app
          ⟨op (Spec (.of K))⟩).toFunctor.obj w ≅
            (show (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj
              ⟨op (Spec (.of K))⟩ from SliceExtension.mk (F := Y.val) b x)))
    (c : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (stackActionQuotient T1 Y B).X)
    (θ : Nonempty (@Iso ((schemeStack (Spec (.of K))).toSchPseudofunctor ⟶
      (quotientStackOver (T1).X (Over.mk (𝟙 (Spec (.of k))))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (stackActionQuotientForget T1 Y B).left) ((schemeStackMap b).vcomp t)))
    (hc : ∀ p : (stackActionQuotient T1 X A).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
      IsEmpty (((stackActionQuotientMap T1 X Y A B f).left.app
        ⟨op (Spec (.of K))⟩).toFunctor.obj p ≅
          (c.app ⟨op (Spec (.of K))⟩).toFunctor.obj (mapObj (𝟙 _)))) :
    let C := fun W : Over (Spec (.of K)) => (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)
    ∃ (E : Over (Spec (.of K))) (_ : IsFinite E.hom)
      (β : ∀ W : Over (Spec (.of K)), (C W ≅ C W) → (W ⟶ E)),
      (∀ W, Function.Injective (β W)) ∧
      ∀ (W : Over (Spec (.of K))) {V : Scheme.{u}} (g : V ⟶ W.left) (i : C W ≅ C W),
        (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ β W i =
          β (Over.mk (g ≫ W.hom)) (transpIso (α := c) (β := c) (p := W.hom) (q := W.hom) g i) := by
  subst hB
  obtain ⟨Ψ, hfull, hfaith, hΨ, ess, hq⟩ := exists_chart_with_quotient_lift T1 X Y A _ f
  obtain ⟨Z, hZ, α, hα, hαv, hαn, eΨ, hv, heΨ⟩ := exists_labelled_family_of_quotient_point T1
    Y _ Ψ hΨ ess t ht b c θ
  obtain h | ⟨n, hn, σ, hσ, hl⟩ := finite_points_or_labelled_power Y hY _ b Z hZ
    (fun W => (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅
      (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))
    (fun W _ g i => transpIso (α := c) (β := c) (p := W.hom) (q := W.hom) g i)
    α hα (fun W i => (hαv W _).mp ⟨i, rfl⟩) hαn
  · exact h
  · have hT : IsSplitTorusOver T1 :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso k (ULift (Fin 1))).symm⟩⟩
    obtain ⟨x, hx, i, y, hy⟩ := exists_evaluate_eq_of_labelled_power hT ρ hρ B₀ b Z hZ n hn σ hσ hl
    obtain ⟨w, hw⟩ := hfix i y x hy
    obtain ⟨q, ⟨eq⟩⟩ := hq b x w hw ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj (mapObj (𝟙 _)))
      (by rw [hx]; exact ⟨eΨ, hv, heΨ⟩)
    exact ((hc q).false eq).elim

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The automorphisms of a geometric point of the quotient of the ambient stack that does not
come from the quotient of the fixed stack are points of a finite scheme. -/
theorem exists_finite_family_of_not_fixed (D : TorusObstructionFixedData k)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of k)))
      (quotientStackOver (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X
        (Over.mk (𝟙 (Spec (.of k))))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ Spec (.of k)),
      ∃ e : (sliceExtensionTotalComparison
          (quotientSlice (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X
            (Over.mk (𝟙 (Spec (.of k)))))).obj ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅
          (trivialTorsorFunctor (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj
            (Over.mk x),
        ∃ h, (totalProj (quotientSlice (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X
          (Over.mk (𝟙 (Spec (.of k)))))).map e.hom = eqToHom h)
    {K : Type u} [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
    (c : StackInGroupoids.Hom (schemeStack (Spec (.of K)))
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        D.ambient.stack D.ambient.action).X)
    (θ : Nonempty (@Iso ((schemeStack (Spec (.of K))).toSchPseudofunctor ⟶
      (quotientStackOver (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X
        (Over.mk (𝟙 (Spec (.of k))))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (stackActionQuotientForget _ D.ambient.stack D.ambient.action).left)
      ((schemeStackMap b).vcomp t)))
    (hc : ∀ p : (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        D.fixed.stack D.fixed.action).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
      IsEmpty (((stackActionQuotientMap _ D.fixed.stack D.ambient.stack D.fixed.action
        D.ambient.action D.equivariantInclusion).left.app ⟨op (Spec (.of K))⟩).toFunctor.obj p ≅
          (c.app ⟨op (Spec (.of K))⟩).toFunctor.obj (mapObj (𝟙 _)))) :
    let C := fun W : Over (Spec (.of K)) => (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)
    ∃ (E : Over (Spec (.of K))) (_ : IsFinite E.hom)
      (β : ∀ W : Over (Spec (.of K)), (C W ≅ C W) → (W ⟶ E)),
      (∀ W, Function.Injective (β W)) ∧
      ∀ (W : Over (Spec (.of K))) {V : Scheme.{u}} (g : V ⟶ W.left) (i : C W ≅ C W),
        (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ β W i =
          β (Over.mk (g ≫ W.hom)) (transpIso (α := c) (β := c) (p := W.hom) (q := W.hom) g i) := by
  exact exists_finite_family_of_no_quotient_lift D.fixed.stack D.ambient.stack D.ambient.isDM
    D.fixed.action D.ambient.action D.equivariantInclusion t ht b
    D.isogeny D.isIsogeny D.space.action rfl
    (fun i y x h => exists_fixed_lift_of_evaluate D b i y x h) c θ hc

end HodgeAtoms.Stack
