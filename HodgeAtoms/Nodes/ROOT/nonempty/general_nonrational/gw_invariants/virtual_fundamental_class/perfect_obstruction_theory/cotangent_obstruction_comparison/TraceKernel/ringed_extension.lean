module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.transfer_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_derived
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Deformation.ToposThickening.RingedToposExtensionProblem
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
universe u v w z

local notation "P(" f ")" => cotangentSimplicialModuleOfSheafMap f
set_option quotPrecheck false in
local notation "X(" f "," n ")" =>
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj (P(f))).extendXIso
    ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f n)

set_option backward.isDefEq.respectTransparency false in
/-- The transfer of polynomial differentials calculates the class of the
actual extension, with coefficients normalized by its kernel inclusion. -/
theorem traceKernel_ringed_extension
    {Y : RingedSite.{u+1,u+1,u+1}} {S : RingedSite.{v,w,z}}
    [S.J.HasSheafCompose (forget RingCat.{z})]
    [S.J.HasSheafCompose (forget₂ CommRingCat.{z} RingCat.{z})]
    [Y.J.HasSheafCompose (forget RingCat.{u+1})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasSheafify Y.J AddCommGrpCat.{u+1}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasWeakSheafify Y.J CommRingCat.{u+1}]
    {f : RingedToposHom Y S} {G : SheafOfModules.{u+1} (ringCatSheaf Y.O)}
    (E : (ofTrivialBase f G).CompatibleFirstOrderThickening)
    [hD : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf Y.O))]
    (sq : cotangentStructureKernelSquareZero E.reduction) :
    let _ : HasDerivedCategory.{u+1} (targetModules.{u+1,u+1,u+1} Y.J Y.O) := hD
    let J := Y.J
    let A := (inverseImageCommRingFunctor f.toToposHom).obj S.O
    let B := Y.O
    let g := E.baseMap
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
          DerivedCategory.Q.map (eqToHom (congrArg N (baseMap_comp_reduction_ofTrivialBase E))) ≫
          squareZeroExtensionClassesEquiv f G
            (Quotient.mk (CompatibleFirstOrderThickening.isomorphicSetoid _) E) := by
  intro inst J A B g r φ H η addH addI derH derI l k t p hp hg e c N
  let K := cotangentCochainComplexOfSheafMap φ
  let j := (NatIso.mapHomologicalComplex (modulePullbackTwoIso η) (ComplexShape.up ℤ)).app K ≪≫
    (NatIso.mapHomologicalComplex (modulePullbackIdIso B) (ComplexShape.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app K
  let d := j.inv ≫ cotangentTransferComplexMap φ r H p hp
  have h : ringedToposCotangentMap φ r H p hp = t.hom ≫ DerivedCategory.Q.map d :=
    affineObstruction_transfer_derived_fixed φ H η r p hp
  obtain ⟨_, ha, hb⟩ := affineObstruction_transfer_base_fixed φ H η
  obtain ⟨θ, ht, he⟩ := traceKernel_transfer_extension E sq d (by
    intro n V x
    have hx := affineObstruction_transfer_generator φ r H η p hp n V x
    dsimp only at hx
    have hv := ha p V
    change _ = ((l.inv.app A ≫ p).hom.app (op V)).hom at hv
    rw [hg] at hv
    rw [hv, hb V] at hx
    exact hx)
  refine ⟨θ, ht, ?_⟩
  rw [h, Category.assoc, Iso.inv_hom_id_assoc]
  exact he

end HodgeAtoms.Stack
