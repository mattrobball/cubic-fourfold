module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.transfer_conormal
public import StacksFrontier.Deformation.ToposThickening.SquareZeroExtensionClassCanonical

public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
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
theorem traceKernel_transfer_extension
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
    ∀ (d : cotangentCochainComplexOfSheafMap (g ≫ r) ⟶ cotangentCochainComplexOfSheafMap r)
    (hd : ∀ (n : ℕ) (V : Y.C)
      (x : ((presheafCotangentAugmentedStages (g ≫ r).hom).obj (op ⦋n⦌)).left.right.obj (op V)),
      ((X(g ≫ r,n)).inv ≫ d.f (-(n : ℤ)) ≫ (X(r,n)).hom).val.app (op V)
        (cotangentSheafGenerator (g ≫ r) n V x) =
      cotangentSheafGenerator r n V
        ((PresheafPolynomial.stageEquiv r.hom (op V) (n+1)).symm
          (TauCeti.PolynomialResolution.map (g.hom.app (op V)).hom
            ((𝟙 B : B ⟶ B).hom.app (op V)).hom (n+1)
            (PresheafPolynomial.stageEquiv (g ≫ r).hom (op V) (n+1) x)))),
    let e := cotangentSquareZeroQuotientTruncation r E.locallySurjective sq
    let c := (cotangentComplexComparison_with_faces (g ≫ r)).choose_spec.choose_spec.choose
    let N := Stacks.SheafOfModules.naiveCotangentComplex.{u+1,u+1,u+1,u+1} J A B
    ∃ θ : cotangentKernelInQuotientRing r ⟶ G,
      (∀ (V : Y.C) (s : (cotangentKernelInSourceRing r).val.obj (op V)),
        E.incl (U := op V) (θ.val.app (op V) (cotangentKernelSectionClass r s)) =
          cotangentKernelSectionValue r s) ∧
      DerivedCategory.Q.map d ≫ conormalTruncationMap e ≫
          (DerivedCategory.singleFunctor _ (-1)).map θ ≫
          ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app G =
        DerivedCategory.Q.map (c.hom ≫ canonicalNaiveComparison.{u+1,u+1,u+1} J (g ≫ r)) ≫
          DerivedCategory.Q.map (eqToHom (congrArg N (baseMap_comp_reduction_ofTrivialBase E))) ≫
          squareZeroExtensionClassesEquiv f G
            (Quotient.mk (CompatibleFirstOrderThickening.isomorphicSetoid _) E) := by
  intro inst J A B g r d hd e c N
  have hs : Presheaf.IsLocallySurjective J r.hom := E.locallySurjective
  obtain ⟨θ, ht, he⟩ := traceKernel_transfer_conormal g r sq d hd
  refine ⟨θ.hom ≫ E.kernelConormalToModule, ?_, ?_⟩
  · intro V s
    let a : Stacks.Sites.Conormal.kernelIdeal r.hom (op V) :=
      ⟨cotangentKernelSectionValue r s, RingHom.mem_ker.mpr (map_cotangentKernelSectionValue r s)⟩
    refine Eq.trans (congrArg (fun z => E.incl (U := op V) (E.kernelConormalToModule.val.app (op V) z))
      (ht V s)) ?_
    exact (congrArg (fun z => E.incl (U := op V) z)
      (Stacks.Sites.Conormal.conormalDesc_toAssociatedModule E.reduction G E.kernelIdentification
        (op V) a)).trans (E.incl_kernelPreimage a)
  · have hn (t : A ⟶ B) (h : g ≫ r = t) :
        eqToHom (congrArg N h) ≫ Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u+1,u+1,u+1,u+1}
          J A B t E.extension r g h.symm =
        Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u+1,u+1,u+1,u+1}
          J A B (g ≫ r) E.extension r g rfl := by
      subst t
      exact Category.id_comp _
    rw [E.squareZeroExtensionClassesEquiv_mk_eq_canonical]
    rw [← Category.assoc (DerivedCategory.Q.map (eqToHom _)), ← Functor.map_comp]
    unfold CompatibleFirstOrderThickening.naiveCotangentBaseChange
    rw [hn _ (baseMap_comp_reduction_ofTrivialBase E), Functor.map_comp]
    simp only [Category.assoc] at he ⊢
    have hh := congrArg (fun z => z ≫ (DerivedCategory.singleFunctor _ (-1)).map E.kernelConormalToModule ≫
      ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app G) he
    simp only [Category.assoc] at hh
    exact hh

end HodgeAtoms.Stack
