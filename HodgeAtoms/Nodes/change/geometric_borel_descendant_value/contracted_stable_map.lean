module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_push_basis_eq_image_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- The degree pairing satisfies the projection formula for a proper morphism of proper curves:
pairing a pushed-forward one-cycle with a line bundle equals pairing the original one-cycle with
the pulled-back bundle. -/
theorem oneCyclePairing_pushforward
    {V W : Scheme.{0}} {v : V ⟶ Spec (.of ℂ)} {w : W ⟶ Spec (.of ℂ)}
    [IsProper v] [IsProper w] (f : V ⟶ W) [IsProper f] (hbase : f ≫ w = v)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf W) (z : oneCycleGroup V) :
    letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
    letI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace w
    oneCyclePairing w L
        (⟨AlgebraicCycle.map f (fun x : V => Order.height x)
            (fun y : W => Order.height y) z.1,
          HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properCycleMap_support
            f hbase z⟩ : oneCycleGroup W) =
      oneCyclePairing v
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L) z := by
  classical
  letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  letI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace w
  let pushHom : oneCycleGroup V →+ oneCycleGroup W :=
    { toFun := fun z =>
        ⟨AlgebraicCycle.map f (fun x : V => Order.height x)
          (fun y : W => Order.height y) z.1,
          HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properCycleMap_support
            f hbase z⟩
      map_zero' := by
        apply Subtype.ext
        ext y
        simp [AlgebraicCycle.map, Function.locallyFinsupp.map]
      map_add' := by
        intro z₁ z₂
        apply Subtype.ext
        exact AlgebraicCycle.map_add f _ _ z₁.1 z₂.1 }
  let ι := {x : V // Order.height x = 1}
  let rep : ∀ x : ι,
      ∃ (C : Scheme.{0}) (_ : C.Over (Spec (.of ℂ))) (_ : C.IsCurveOver ℂ) (i : C ⟶ V),
        IsClosedImmersion i ∧ i ≫ v = (C ↘ Spec (.of ℂ)) ∧
          i.base (genericPoint C) = x.1 :=
    fun x => HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative
      v x.1 x.2
  let degree : ι → ℤ := fun x => by
    let C : Scheme.{0} := Classical.choose (rep x)
    letI : C.Over (Spec (.of ℂ)) := Classical.choose (Classical.choose_spec (rep x))
    letI : C.IsCurveOver ℂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (rep x)))
    let i : C ⟶ V := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep x))))
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L))
  have hbasis : ∀ x : ι,
      oneCyclePairing w L (pushHom ((curveEquivalence V).symm (Finsupp.single x 1))) =
        degree x := by
    intro x
    have hx := x.2
    let C : Scheme.{0} := Classical.choose (rep x)
    let hCO : C.Over (Spec (.of ℂ)) := Classical.choose (Classical.choose_spec (rep x))
    let hCC : C.IsCurveOver ℂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (rep x)))
    letI := hCO
    letI := hCC
    haveI : IsNoetherian C := hCC.isNoetherian
    letI : W.Over (Spec (.of ℂ)) := ⟨w⟩
    let i : C ⟶ V := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep x))))
    have hi := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep x))))
    obtain ⟨hic, hif, higen⟩ := hi
    letI : IsClosedImmersion i := hic
    have hpush : (pushHom ((curveEquivalence V).symm (Finsupp.single x 1))).1 =
        (imageCycle (i ≫ f)).1 := by
      change AlgebraicCycle.map f (fun x : V => Order.height x)
          (fun y : W => Order.height y)
          (((curveEquivalence V).symm (Finsupp.single x 1)).1) = _
      exact HodgeAtoms.BlowupCoefficientRings.properCyclePairing_pushBasis_eq_imageCycle (k := ℂ)
        f x.1 hx C i higen
    let Lf := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L
    let Lif := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj Lf
    let Lc := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i ≫ f)).obj L
    have hcomp : Lc.eulerDegree ℂ = Lif.eulerDegree ℂ := by
      calc Lc.eulerDegree ℂ
          = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk Lc) :=
            (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ Lc).symm
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (i ≫ f)
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) := by
            rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
                (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f
                  (TauCeti.AlgebraicGeometry.LineBundleClass.mk L))) := by
            rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp i f]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk Lif) := by
            rw [show TauCeti.AlgebraicGeometry.LineBundleClass.mk Lif =
                TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
                  (TauCeti.AlgebraicGeometry.LineBundleClass.mk Lf) from
                (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i Lf).symm,
              show TauCeti.AlgebraicGeometry.LineBundleClass.mk Lf =
                TauCeti.AlgebraicGeometry.LineBundleClass.pullback f
                  (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) from
                (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk f L).symm]
        _ = Lif.eulerDegree ℂ :=
            TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ Lif
    have hpairW : oneCyclePairing w L (pushHom ((curveEquivalence V).symm (Finsupp.single x 1))) =
        Lif.eulerDegree ℂ := by
      have hsub : pushHom ((curveEquivalence V).symm (Finsupp.single x 1)) =
          imageCycle (i ≫ f) := Subtype.ext hpush
      rw [hsub]
      have hcurve : IsProper (W ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper w)
      exact (curveImageCyclePairing C W (i ≫ f)
        (by change i ≫ f ≫ w = C ↘ Spec (.of ℂ); rw [hbase, hif]) L).trans hcomp
    exact hpairW
  -- Uniqueness of the additive map with these values on the basis cycles.
  let φ : oneCycleGroup V →+ ℤ := (oneCyclePairing w L).comp pushHom
  let ψ : oneCycleGroup V →+ ℤ :=
    oneCyclePairing v ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L)
  have hφψ : φ = ψ := by
    exact (oneCyclePairing_basis_and_unique v
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L)).2 φ (fun x => hbasis x)
  exact congrArg (fun g : oneCycleGroup V →+ ℤ => g z) hφψ

/-- Euler degree is unchanged when a pullback is composed on the right. -/
theorem eulerDegree_pullback_comp {C V W : Scheme.{0}}
    [C.Over (Spec (.of ℂ))] [V.Over (Spec (.of ℂ))] [W.Over (Spec (.of ℂ))]
    (i : C ⟶ V) (f : V ⟶ W)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf W) :
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L)).eulerDegree ℂ =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i ≫ f)).obj L).eulerDegree ℂ := by
  let Lf := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L
  let Lif := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj Lf
  let Lc := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i ≫ f)).obj L
  calc Lif.eulerDegree ℂ
      = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk Lif) :=
        (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ Lif).symm
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
            (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk L))) := by
        rw [show TauCeti.AlgebraicGeometry.LineBundleClass.mk Lif =
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk Lf) from
            (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i Lf).symm,
          show TauCeti.AlgebraicGeometry.LineBundleClass.mk Lf =
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback f
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) from
            (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk f L).symm]
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (i ≫ f)
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp i f]
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk Lc) := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    _ = Lc.eulerDegree ℂ :=
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ Lc


end HodgeAtoms
