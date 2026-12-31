module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Field-valued tests representing the same stack point admit a common field test. -/
@[blueprint "stack_coarse_generic_section_descends_common_field_test"]
theorem coarseGenericSectionDescendsOnSubstack_commonFieldTest
    {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)
    (ξ : StackPoints X.X)
    (T₀ T : Scheme.{u})
    (x₀ : W.W.toStack.toSchPseudofunctor.obj (.mk (op T₀)))
    (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
    (hField₀ : IsSpecOfField T₀)
    (hx₀ : ∀ t : T₀,
      StackPoints.ofObj
        (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T₀))).toFunctor.obj x₀) t = ξ)
    (hField : IsSpecOfField T)
    (hx : ∀ t : T,
      StackPoints.ofObj
        (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T))).toFunctor.obj x) t = ξ) :
    ∃ (L : Scheme.{u}) (hL : IsSpecOfField L) (p₀ : L ⟶ T₀) (p : L ⟶ T),
      IsReduced L ∧
        (∀ t : L, StackPoints.ofObj
          ((X.X.toSchPseudofunctor.map p₀.op.toLoc).toFunctor.obj
            (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T₀))).toFunctor.obj x₀)) t = ξ) ∧
        (∀ t : L, StackPoints.ofObj
          ((X.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
            (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T))).toFunctor.obj x)) t = ξ) ∧
        Nonempty ((X.X.toSchPseudofunctor.map p₀.op.toLoc).toFunctor.obj
          (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T₀))).toFunctor.obj x₀) ≅
          (X.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
            (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op T))).toFunctor.obj x)) := by
  classical
  let i := (ClosedSubstack.inclusionOver X W.W).left
  -- Pullback invariance of the stack point of an object.
  have hPull : ∀ {S U : Scheme.{u}} (q : U ⟶ S)
      (y : X.X.toSchPseudofunctor.obj (.mk (op S))) (t : U),
      StackPoints.ofObj ((X.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y) t =
        StackPoints.ofObj y (q t) := by
    intro S U q y t
    show (Quot.mk _ _) = (Quot.mk _ _)
    refine Quot.sound ⟨Spec (U.residueField t),
      ⟨U.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (q.residueFieldMap t), ⟨?_⟩⟩
    have hComm : Spec.map (q.residueFieldMap t) ≫ S.fromSpecResidueField (q t) =
        U.fromSpecResidueField t ≫ q :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField q t
    have hMid : q.op.toLoc ≫ (U.fromSpecResidueField t).op.toLoc =
        (S.fromSpecResidueField (q t)).op.toLoc ≫ (Spec.map (q.residueFieldMap t)).op.toLoc := by
      change (U.fromSpecResidueField t ≫ q).op.toLoc =
        (Spec.map (q.residueFieldMap t) ≫ S.fromSpecResidueField (q t)).op.toLoc
      rw [hComm]
    exact (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField t)))))).app _ ≪≫
      (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapComp q.op.toLoc (U.fromSpecResidueField t).op.toLoc)).symm.app y ≪≫
      eqToIso (by rw [hMid]) ≪≫
      (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapComp
          (S.fromSpecResidueField (q t)).op.toLoc
          (Spec.map (q.residueFieldMap t)).op.toLoc)).app y
  -- Field-valued schemes are nonempty.
  have hNonempty : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
    rintro S ⟨K, hK, ⟨eS⟩⟩
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
  obtain ⟨t₀⟩ := hNonempty hField₀
  obtain ⟨t⟩ := hNonempty hField
  let y₀ : X.X.toSchPseudofunctor.obj (.mk (op T₀)) := (i.app (.mk (op T₀))).toFunctor.obj x₀
  let y : X.X.toSchPseudofunctor.obj (.mk (op T)) := (i.app (.mk (op T))).toFunctor.obj x
  -- The field points of the two test objects represent ξ.
  have hQuot₀ : (Quot.mk _ ⟨T₀, hField₀, y₀⟩ : StackPoints X.X) = ξ := by
    have h : (Quot.mk _ ⟨T₀, hField₀, y₀⟩ : StackPoints X.X) =
        StackPoints.ofObj y₀ t₀ := by
      show (Quot.mk _ ⟨T₀, hField₀, y₀⟩ : StackPoints X.X) = (Quot.mk _ _)
      refine Quot.sound ⟨Spec (T₀.residueField t₀),
        ⟨T₀.residueField t₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        T₀.fromSpecResidueField t₀, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (T₀.residueField t₀)))))).symm.app _
    rw [h]
    exact hx₀ t₀
  have hQuot : (Quot.mk _ ⟨T, hField, y⟩ : StackPoints X.X) = ξ := by
    have h : (Quot.mk _ ⟨T, hField, y⟩ : StackPoints X.X) =
        StackPoints.ofObj y t := by
      show (Quot.mk _ ⟨T, hField, y⟩ : StackPoints X.X) = (Quot.mk _ _)
      refine Quot.sound ⟨Spec (T.residueField t),
        ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        T.fromSpecResidueField t, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField t)))))).symm.app _
    rw [h]
    exact hx t
  have hEq : (Quot.mk _ ⟨T₀, hField₀, y₀⟩ : StackPoints X.X) =
      (Quot.mk _ ⟨T, hField, y⟩ : StackPoints X.X) := by
    rw [hQuot₀, hQuot]
  obtain ⟨L, hL, p₀, p, hIso⟩ := (stackPoints_exact (A := X.X)).mp hEq
  refine ⟨L, hL, p₀, p, ?_, ?_, ?_, hIso⟩
  · -- L is reduced, being the spectrum of a field.
    obtain ⟨K, hK, ⟨e⟩⟩ := hL
    let _ : Field K := hK.toField
    have hReduced : IsReduced L :=
      ObjectProperty.prop_of_iso (C := Scheme) (IsReduced ·) e.symm (by infer_instance)
    exact hReduced
  · intro s
    rw [hPull p₀ y₀ s]
    exact hx₀ (p₀ s)
  · intro s
    rw [hPull p y s]
    exact hx (p s)

end HodgeAtoms.Stack
