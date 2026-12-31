module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_natural.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.conormal_derived.api
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonChangeOfBase

public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe u

local notation "P(" f ")" => cotangentSimplicialModuleOfSheafMap f
set_option quotPrecheck false in
local notation "X(" f "," n ")" =>
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj (P(f))).extendXIso
    ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f n)

set_option backward.isDefEq.respectTransparency false in
/-- A transfer of polynomial differentials over a square-zero quotient
followed by conormal truncation is the canonical naive base change,
with the coefficient identification evaluated on every kernel section. -/
theorem traceKernel_transfer_conormal
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasWeakSheafify J CommRingCat.{u+1}]
    {A D B : Sheaf J CommRingCat.{u+1}} (g : A ⟶ D) (r : D ⟶ B)
    [hD : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    [hs : Presheaf.IsLocallySurjective J r.hom] (sq : cotangentStructureKernelSquareZero r)
    (d : cotangentCochainComplexOfSheafMap (g ≫ r) ⟶ cotangentCochainComplexOfSheafMap r)
    (hd : ∀ (n : ℕ) (V : C)
      (x : ((presheafCotangentAugmentedStages (g ≫ r).hom).obj (op ⦋n⦌)).left.right.obj (op V)),
      ((X(g ≫ r,n)).inv ≫ d.f (-(n : ℤ)) ≫ (X(r,n)).hom).val.app (op V)
        (cotangentSheafGenerator (g ≫ r) n V x) =
      cotangentSheafGenerator r n V
        ((PresheafPolynomial.stageEquiv r.hom (op V) (n+1)).symm
          (TauCeti.PolynomialResolution.map (g.hom.app (op V)).hom
            ((𝟙 B : B ⟶ B).hom.app (op V)).hom (n+1)
            (PresheafPolynomial.stageEquiv (g ≫ r).hom (op V) (n+1) x)))) :
    letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hD
    let e := cotangentSquareZeroQuotientTruncation r hs sq
    let i := Stacks.SheafOfModules.conormalToNaiveCotangentComplex J D B r
    letI : IsIso (DerivedCategory.Q.map i) := Stacks.SheafOfModules.isIso_Q_map_conormalToNaiveCotangentComplex J D B r
    let c := (cotangentComplexComparison_with_faces (g ≫ r)).choose_spec.choose_spec.choose
    ∃ θ : cotangentKernelInQuotientRing r ≅ Stacks.Sites.Conormal.conormalSheaf.{u+1,u+1,u+1,u+1} J D B r,
      (∀ (V : C) (s : (cotangentKernelInSourceRing r).val.obj (op V)),
        θ.hom.val.app (op V) (cotangentKernelSectionClass r s) =
          Stacks.Sites.Conormal.conormalClass.{u+1,u+1,u+1,u+1} J D D B (𝟙 D) r (op V)
            ⟨cotangentKernelSectionValue r s, RingHom.mem_ker.mpr (map_cotangentKernelSectionValue r s)⟩) ∧
      DerivedCategory.Q.map d ≫ conormalTruncationMap e ≫
          (DerivedCategory.singleFunctor _ (-1)).map θ.hom =
        DerivedCategory.Q.map (c.hom ≫ canonicalNaiveComparison.{u+1,u+1,u+1} J (g ≫ r)) ≫
          DerivedCategory.Q.map (Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u+1,u+1,u+1,u+1}
            J A B (g ≫ r) D r g rfl) ≫ inv (DerivedCategory.Q.map i) := by
  let _ : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hD
  intro e i
  have : IsIso (DerivedCategory.Q.map i) := Stacks.SheafOfModules.isIso_Q_map_conormalToNaiveCotangentComplex J D B r
  intro c
  obtain ⟨θ, ht, he⟩ := traceKernel_conormal_derived r sq
  refine ⟨θ, ht, ?_⟩
  let v := (cotangentComplexComparison_with_faces r).choose_spec.choose_spec.choose
  have h : d ≫ v.hom = c.hom ≫ towerCotangentChangeOfBase.{u+1,u+1,u+1} J g r :=
    affineObstruction_transfer_fixed (g ≫ r) r g (Category.comp_id _) d hd
  rw [← he, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (fun z => DerivedCategory.Q.map z ≫ inv (DerivedCategory.Q.map i)) ?_
  rw [← Category.assoc, h, Category.assoc,
    towerCotangentChangeOfBase_comp_canonicalNaiveComparison, Category.assoc]

end HodgeAtoms.Stack
