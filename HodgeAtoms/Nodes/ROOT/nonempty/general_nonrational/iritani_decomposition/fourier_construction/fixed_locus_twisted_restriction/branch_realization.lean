module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_types
public noncomputable section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)


open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

/-- Realize each inverse component label by its complex marked maps.
The relation includes every projection from a test stack and distinguishes
the labels of isomorphic marked maps. -/
theorem bigJFixed_branch_realization (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (k : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom) :
    let J := ↥(representedStableMapNumericalFiber Y d)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ ρ : J → {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun j : J =>
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T hT (k+1) j.val.2 (𝟙 T)
    ∀ R : ∀ j, ReparametrizedHomotopyFixedData (Z j).stack (Z j).action,
    let K := fun j => ConnectedComponents (StackPoints (R j).stackOver.X)
    ∀ [∀ j, Fintype (K j)] (inc : ∀ j c, FixedComponentLocalizationInclusion (Z j)
        (R j).toOriginalOver c) (ok : ∀ j, K j → Prop),
    let e := fun j => (Fintype.equivFin (K j)).symm
    let U := Σ j, {a : Fin (Fintype.card (K j)) // ok j (e j a)}
    let I := fun x : U => inc x.1 (e x.1 x.2.val)
    let pt := Over.mk (𝟙 S)
    let arm := fun (x : U) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (I x).stack)) =>
      ((sliceMapOfStackOverHom (F := B) (H := (Z x.1).stack)
        (cmp (cmp p (I x).component) (R x.1).toOriginalOver)).app ⟨op pt⟩).toFunctor
    let M := MarkedMapObject Y.over.hom (𝟙 S) (k+1)
    ∃ tag : U → M → Prop,
      (∀ x B p z, tag x (((arm x B p).obj z).obj)) ∧
      (∀ x L, tag x L → ∃ j : J, (degreeStableMapProperty Y (k+1) j.val.2).prop ⟨op pt⟩ L) ∧
      ∀ x y L N, tag x L → tag y N → (L ≅ N) → x = y := by
  intro J
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K ft inc ok e U I pt arm M
  let tag := fun (x : U) (L : M) => ∃ (B : FppfSliceStack S)
    (p : StackOver.Hom (OnBase B) (OnBase (I x).stack))
    (z : B.val.obj ⟨op pt⟩), ((arm x B p).obj z).obj = L
  refine ⟨tag,fun x B p z => ⟨B,p,z,rfl⟩,?_,?_⟩
  · rintro x L ⟨B,p,z,rfl⟩
    exact ⟨x.1,((arm x B p).obj z).property⟩
  · rintro x y L N ⟨B,p,z,rfl⟩ ⟨B',p',z',rfl⟩ h
    exact bigJFixed_branch_types Y hT k d ρ R inc ok x y B B' p p' z z' h
end HodgeAtoms
