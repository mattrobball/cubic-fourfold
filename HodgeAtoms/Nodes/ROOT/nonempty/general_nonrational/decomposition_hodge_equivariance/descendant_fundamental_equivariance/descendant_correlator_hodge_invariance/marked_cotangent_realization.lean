module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


/-- The universe lift of a slice inclusion, transported along reassociation of pseudofunctor
composition to land in `abs.comp (Mabs.comp catULift)`. -/
noncomputable def transportedLiftStrongTrans {M₀ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {Mabs : SchPseudofunctor.{0}}
    (abs : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    (hComp : abs.comp (Mabs.comp catULift.{1}) = (abs.comp Mabs).comp catULift.{1})
    (iM : M₀ ⟶ abs.comp Mabs) :
    M₀.comp catULift.{1} ⟶ abs.comp (Mabs.comp catULift.{1}) where
  app := (liftStrongTrans.{1} iM).app
  naturality := (liftStrongTrans.{1} iM).naturality
  naturality_naturality := by
    intro a b f g θ
    convert (liftStrongTrans.{1} iM).naturality_naturality θ using 2
    all_goals
      first
        | (congr 1 <;> exact hComp)
        | (congr 1 <;> congr 1 <;> exact hComp)
  naturality_id := by
    intro a
    convert (liftStrongTrans.{1} iM).naturality_id a using 2
    all_goals
      first
        | (congr 1 <;> exact hComp)
        | (congr 1 <;> congr 1 <;> exact hComp)
        | (congr 1 <;> congr 1 <;> congr 1 <;> exact hComp)
  naturality_comp := by
    intro a b c f g
    convert (liftStrongTrans.{1} iM).naturality_comp f g using 2
    all_goals
      first
        | (congr 1 <;> exact hComp)
        | (congr 1 <;> congr 1 <;> exact hComp)
        | (congr 1 <;> congr 1 <;> congr 1 <;> exact hComp)

/-- Invertible modification for the transported lift composite, from component isomorphisms for
the untransported composites and their naturality equation. -/
theorem transportLiftIsoMk {U₀ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{1, 1}} {M₀ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {Mabs U : SchPseudofunctor.{0}}
    {abs : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ}
    (hComp : abs.comp (Mabs.comp catULift.{1}) = (abs.comp Mabs).comp catULift.{1})
    (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
    (eAbs : sliceExtension U₀ ⟶ U.comp catULift.{1})
    (π : U ⟶ Mabs) (π₀ : U₀ ⟶ M₀.comp catULift.{1}) (iM : M₀ ⟶ abs.comp Mabs)
    (eπ : ∀ T, (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)).app T ≅
      (π₀ ≫ liftStrongTrans.{1} iM).app T)
    (hnπ : ∀ {a b : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : a ⟶ b),
      U₀.map f ◁ (eπ b).hom ≫ ((π₀ ≫ liftStrongTrans.{1} iM).naturality f).hom =
        ((iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)).naturality f).hom ≫
          (eπ a).hom ▷ ((abs.comp Mabs).comp catULift.{1}).map f) :
    Nonempty ((iU ≫ abs.whiskerLeft eAbs) ≫ abs.whiskerLeft (liftStrongTrans.{1} π) ≅
      π₀ ≫ transportedLiftStrongTrans abs hComp iM) := by
  refine ⟨?_⟩
  let bridge :
      (iU ≫ abs.whiskerLeft eAbs) ≫ abs.whiskerLeft (liftStrongTrans.{1} π) ≅
        iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π) :=
    (Pseudofunctor.StrongTrans.associator iU (abs.whiskerLeft eAbs)
        (abs.whiskerLeft (liftStrongTrans.{1} π))).trans
      (whiskerLeftIso iU
        (Pseudofunctor.whiskerLeftComp abs eAbs (liftStrongTrans.{1} π)).symm)
  have mid :
      iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π) ≅
        π₀ ≫ transportedLiftStrongTrans abs hComp iM := by
    set_option backward.isDefEq.respectTransparency false in
    exact Pseudofunctor.StrongTrans.isoMk eπ fun {a b} f => hnπ f
  exact bridge.trans mid

@[expose] public section

set_option backward.isDefEq.respectTransparency false in
/-- Child of `stableMapMarkedCotangentLines`: the base realization from the universal square,
without marked sections or cotangent line. -/
@[blueprint "marked_cotangent_realization"]
theorem markedCotangentRealization
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let M := (stableMapDMRealization Y n β).X
    let lift : Cat.{0, 1} ⥤ᵖ Cat.{1, 1} := catULift.{1}
    let U₀ := tautologicalCurve Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    ∃ (U : StackInGroupoids.{0}) (hU : IsDeligneMumford U)
        (π : StackInGroupoids.Hom U M)
        (iM : M₀ ⟶ abs.comp Mabs)
        (jM : M₀.comp lift ⟶ abs.comp (Mabs.comp lift))
        (iU : U₀.1 ⟶ abs.comp (sliceExtension U₀.1))
        (eU : sliceExtension U₀.1 ⟶ U.toSchPseudofunctor.comp catULift.{1}),
      let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
      have hMabs : Mabs = M.toSchPseudofunctor := congrArg sliceExtension rfl
      let πAbs := cast (congrArg (fun W => U.toSchPseudofunctor ⟶ W) hMabs.symm) π'
      let lifted := liftStrongTrans.{1} iM
      let jU := iU ≫ abs.whiskerLeft eU
      IsSliceInclusion.{1, 0, 0, 1} M₀ iM ∧ IsSliceInclusion.{1, 0, 1, 1} U₀.1 iU ∧
      (∃ eM : ∀ T, jM.app T ≅ lifted.app T,
        ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          (M₀.comp lift).map f ◁ (eM b).hom ≫ (lifted.naturality f).hom =
            (jM.naturality f).hom ≫ (eM a).hom ▷ (abs.comp (Mabs.comp lift)).map f) ∧
      (∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (jU ≫ abs.whiskerLeft (liftStrongTrans.{1} πAbs) ≅ U₀.2 ≫ jM) := by
  letI := degreeStableMapProperty_isClosed Y n β
  have hCompGen (P : SchPseudofunctor.{0}) :
      ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (P.comp catULift.{1}))
        = (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P).comp catULift.{1}) := by
    dsimp only [Pseudofunctor.comp]
    congr 1
    · funext a
      ext
      simp
      rfl
    · funext a b c f g
      ext
      simp
      rfl
  have hComp := hCompGen (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
  have h := stableMapUniversalSquare Y n β
  rw [stableMapUniversalSquareWith_eq] at h
  rcases h with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq, hData⟩
  rcases hData with ⟨hiM, -, -, -, -, -, -, -, -, -, hCompS⟩
  rcases hCompS with ⟨hUG, hUS, hUDM, -, -, iU, eAbs, eπ, ep', hnπ, -, hiU, heq, -⟩
  refine ⟨⟨TauCeti.Stack.twoFiberProduct p q, hUG, hUS⟩, hUDM, ?_,
    iM, transportedLiftStrongTrans ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor)
      hComp iM,
    iU, eAbs, hiM, hiU, ?_, heq, ?_⟩
  · exact Eq.rec (motive := fun X _ => TauCeti.Stack.twoFiberProduct p q ⟶ X)
      (TauCeti.Stack.twoFiberProduct.fst p q) (congrArg sliceExtension rfl)
  · refine ⟨fun T => Iso.refl _, ?_⟩
    intro a b f
    simp only [transportedLiftStrongTrans]
    simp only [Iso.refl_hom, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
  · exact transportLiftIsoMk hComp iU eAbs (TauCeti.Stack.twoFiberProduct.fst p q)
      (tautologicalCurve Y n β).2 iM eπ hnπ

end
end HodgeAtoms.Stack
