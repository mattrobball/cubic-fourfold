module
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_component
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
/-- The ordered projection sends a complex matching object to a component realizing
the shape of its glued stable map. -/
theorem bigJFixed_matching_component
    (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (m : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let n := m+1
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c)
      (A : FppfSliceStack S) (α : A.val ⟶ X.stack.val)
      (ψ : StackOver.Hom (OnBase A) R.stackOver),
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ψ.left.vcomp R.toOriginalOver.left)
      (StackOver.ofSliceMap A.property.1 X.stack.property.1 A.property.2 X.stack.property.2 α).left) →
    let pt := Over.mk (𝟙 S)
    let q := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op pt)
    ∀ g : Σ t, effectiveNumericalCurveClasses F.over.hom × (Fin m → Fin t) ×
        (Fin t → effectiveNumericalCurveClasses Y.over.hom),
    (∀ a, IsBigJFixedShape Y F i (((α.app ⟨op pt⟩).toFunctor.obj a).obj) g) →
    ∀ (c : ConnectedComponents (StackPoints R.stackOver.X))
      (x : (OnBase A).X.toSchPseudofunctor.obj ⟨op S⟩), (OnBase A).str x = 𝟙 S →
    (∀ u : S, ConnectedComponents.mk (show StackPoints R.stackOver.X from
      stackPointsMap ψ.left (StackPoints.ofObj x u)) = c) →
    ∃ w : (I c).stack.val.obj ⟨op pt⟩,
      IsBigJFixedShape Y F i (((I c).equivariant.app ⟨q⟩).toFunctor.obj w).obj g := by
  intro n X R I A α ψ he pt q g hg c x hx hc
  let := (torusReparametrizations_isFiltered hT).1
  obtain ⟨f,a,ha⟩ := exists_inclFibre_obj_eq (F := A.val) x
  subst x
  change f = 𝟙 S at hx
  subst f
  let y := (inclFibre (F := A.val) S (𝟙 S)).obj a
  let z := (ψ.left.app ⟨op S⟩).toFunctor.obj y
  refine bigJFixed_projected_component Y F i hT m β R I c z ?_
    ((α.app ⟨op pt⟩).toFunctor.obj a) ?_ g (hg a)
  · intro u
    have h := hc u
    rw [stackPointsMap_ofObj_eq] at h
    exact h
  · let θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{0, 1}
      (⟨op S⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)).toPrelaxFunctor.map₂Iso he.some
    exact ⟨(Cat.Hom.toNatIso θ).app y ≪≫ eqToIso (Functor.congr_obj
      (sliceMap_inclFibre_eq α S (𝟙 S)) a)⟩
end HodgeAtoms
