module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.ringed_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.solution_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.algebra_extension.api
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Deformation.ToposThickening.RingedToposExtensionProblem
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
universe u v w z

open Stacks.Deformation

set_option backward.isDefEq.respectTransparency false in
/-- For the algebra extension used to compare local lifts, the project
obstruction map computes minus the two-term extension class. -/
theorem traceKernel_algebra_extension
    {Y : RingedSite.{u+1,u+1,u+1}} {S : RingedSite.{v,w,z}}
    [S.J.HasSheafCompose (forget RingCat.{z})]
    [S.J.HasSheafCompose (forget₂ CommRingCat.{z} RingCat.{z})]
    [Y.J.HasSheafCompose (forget RingCat.{u+1})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasSheafify Y.J AddCommGrpCat.{u+1}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasWeakSheafify Y.J CommRingCat.{u+1}]
    {f : RingedToposHom Y S} {G : SheafOfModules.{u+1} (ringCatSheaf Y.O)}
    [Y.J.WEqualsLocallyBijective CommRingCat.{u+1}]
    [Y.J.HasSheafCompose (forget CommRingCat.{u+1})]
    (E : AlgebraExtension f.fSharpInverseImage G)
    [hD : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf Y.O))] :
    let sq := traceKernel_extension_squareZero E.reduction E.squareZero
    let _ : HasDerivedCategory.{u+1} (targetModules.{u+1,u+1,u+1} Y.J Y.O) := hD
    let J := Y.J
    let A := (inverseImageCommRingFunctor f.toToposHom).obj S.O
    let B := Y.O
    let g := E.algebraMap
    let r := E.reduction
    let φ := g ≫ r
    ∀ (H : RingedToposMorphism B B) (η : RingedToposMorphism.Iso H (RingedToposMorphism.id B)),
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B H).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B H).choose_spec.2
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose_spec.2
    let l := RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageIdentityComparison J
    let k := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)
    let t := (totalPullbackTwoMorphismComparison η).app k ≪≫
      (totalPullbackIdentityComparison B).app k
    ∀ (p : (ringedInverseImage H.geometric).obj A ⟶ E.extension)
      (hp : (ringedInverseImage H.geometric).map φ ≫ H.structureMap = p ≫ r)
      (_hg : l.inv.app A ≫ p = g),
    let e := cotangentSquareZeroQuotientTruncation r E.locallySurjective sq
    let c := (cotangentComplexComparison_with_faces (g ≫ r)).choose_spec.choose_spec.choose
    let N := Stacks.SheafOfModules.naiveCotangentComplex.{u+1,u+1,u+1,u+1} J A B
    ∃ θ : cotangentKernelInQuotientRing r ⟶ G,
      (∀ (V : Y.C) (s : (cotangentKernelInSourceRing r).val.obj (op V)),
        E.incl (U := op V) (θ.val.app (op V) (cotangentKernelSectionClass r s)) =
          cotangentKernelSectionValue r s) ∧
      t.inv ≫ ringedToposCotangentMap φ r H p hp ≫ conormalTruncationMap e ≫
          (DerivedCategory.singleFunctor _ (-1)).map θ ≫
          ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app G =
        DerivedCategory.Q.map (c.hom ≫ canonicalNaiveComparison.{u+1,u+1,u+1} J (g ≫ r)) ≫
          DerivedCategory.Q.map (eqToHom (congrArg N E.algebraMap_reduction)) ≫
          (-E.extClass) := by
  intro sq inst J A B g r φ H η addH addI derH derI l k t p hp hg e c N
  let R := ofTrivialBase f G
  have hR : IsIso R.baseReduction := IsIso.id S.O
  let Q : R.CompatibleFirstOrderThickening :=
    { extension := E.extension
      reduction := E.reduction
      locallySurjective := E.locallySurjective
      squareZero := E.squareZero
      baseMap := E.algebraMap
      baseMap_reduction := E.algebraMap_reduction.trans
        ((congrArg (· ≫ f.fSharpInverseImage)
          ((inverseImageCommRingFunctor f.toToposHom).map_id S.O)).trans (Category.id_comp _)).symm
      kernelInclusion := E.kernelInclusion
      kernelZero := E.kernelZero
      kernelUniversal := E.kernelUniversal
      baseMap_ideal := fun U a => by
        rw [R.idealInclusion_val_app_eq_zero hR U a, R.c_val_app_eq_zero hR U a, map_zero]
        exact (map_zero _).symm }
  obtain ⟨θ, ht, he⟩ := traceKernel_ringed_extension Q sq H η p hp hg
  refine ⟨θ, ht, ?_⟩
  rw [squareZeroExtensionClassesEquiv_neg_extClass Q] at he
  exact he

end HodgeAtoms.Stack
