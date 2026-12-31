module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.AnalyticExponentialSequencePullbackNaturalityChild1
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Pullback on holomorphic-unit sheaf cohomology

The degree-one pullback is the map on Ext induced by the inverse-image functor, the canonical
comparison of the pulled-back constant sheaf with the source constant sheaf, and the existing
holomorphic-unit coefficient morphism. This names the same composite used in the exponential
sequence naturality statement.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Abelian
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The map on degree-one cohomology of the holomorphic-unit sheaf induced by a holomorphic map.
It is the inverse-image map on Ext, transported along the canonical constant-sheaf comparison,
then followed by the existing coefficient morphism on holomorphic units. -/
@[blueprint "change.978db74dc5f22d4fd0da236f"]
noncomputable def holomorphicUnitSheafCohomologyPullback
    {d e : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace (Fin e → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin e → ℂ) ω Y]
    (f : C^ω⟮𝓘(ℂ, Fin d → ℂ), X; 𝓘(ℂ, Fin e → ℂ), Y⟯) :
    ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) Y)).H 1 → ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).H 1 :=
  let fTop : TopCat.of X ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨f, f.contMDiff.continuous⟩
  let JX := Opens.grothendieckTopology (TopCat.of X)
  let JY := Opens.grothendieckTopology (TopCat.of Y)
  letI : HasExt.{0} (CategoryTheory.Sheaf JX AddCommGrpCat.{0}) := inferInstance
  letI : HasExt.{0} (CategoryTheory.Sheaf JY AddCommGrpCat.{0}) := inferInstance
  letI : HasDerivedCategory.{1} (CategoryTheory.Sheaf JX AddCommGrpCat.{0}) :=
    HasDerivedCategory.standard (CategoryTheory.Sheaf JX AddCommGrpCat.{0})
  letI : HasDerivedCategory.{1} (CategoryTheory.Sheaf JY AddCommGrpCat.{0}) :=
    HasDerivedCategory.standard (CategoryTheory.Sheaf JY AddCommGrpCat.{0})
  letI : RepresentablyFlat (Opens.map fTop) :=
    instRepresentablyFlatOpensCarrierMap fTop
  letI : (Opens.map fTop).IsContinuous JY JX :=
    instIsContinuousOpensCarrierMapGrothendieckTopology fTop
  let P : CategoryTheory.Sheaf JY AddCommGrpCat ⥤ CategoryTheory.Sheaf JX AddCommGrpCat :=
    TopCat.Sheaf.pullback AddCommGrpCat fTop
  let ZY : CategoryTheory.Sheaf JY AddCommGrpCat :=
    (constantSheaf JY AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  let ZX : CategoryTheory.Sheaf JX AddCommGrpCat :=
    (constantSheaf JX AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  letI : Limits.PreservesFiniteLimits P :=
    Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
      (Opens.map fTop) AddCommGrpCat JY JX
  letI : P.IsLeftAdjoint := TopCat.Sheaf.instIsLeftAdjointPullback fTop AddCommGrpCat
  letI : Limits.PreservesColimits P :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat fTop).leftAdjoint_preservesColimits
  letI : P.Additive := Functor.additive_of_preserves_binary_products P
  let α : P.obj ZY ≅ ZX :=
    ((constantSheafAdj JY AddCommGrpCat Limits.isTerminalTop).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat fTop)).leftAdjointUniq
        (constantSheafAdj JX AddCommGrpCat Limits.isTerminalTop) |>.app _
  let coefficientMap :=
    holomorphicUnitPullback (d := d) (e := e) (Y := X) (X := Y) f
  fun ξ => Sheaf.H.map coefficientMap 1
    ((Abelian.Ext.mk₀ α.inv).comp (ξ.mapExactFunctor P) (zero_add 1))

end HodgeAtoms
