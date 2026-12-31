module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Algebra.Homology.TriangleOfSESHomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.boundary_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.section_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_boundary_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option hygiene false in
set_option quotPrecheck false in
/-- The ring map `φ` as a map to the direct image along the identity. -/
local notation "RingMap" J:max φ:max B:max =>
  ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B))

open DerivedCategory

/-- Evaluate the third square on the normalized kernel generators. It suffices
to compute the image of their ordinary differentials in a smooth model. -/
theorem towerBoundary_of_generator_law
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {T A B : Sheaf J CommRingCat.{w}} (a : T ⟶ A) (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e)
    (r : (cotangentTowerRow a φ).X₃ ⟶ cotangentCochainComplexOfSheafMap φ)
    (hr : IsCotangentTowerComparison a φ r)
    {I : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))}
    (k : I ≅ Q.obj (cotangentTowerRow a φ).X₃)
    (d : I ⟶ (Q.obj (cotangentTowerRow a φ).X₁)⟦(1 : ℤ)⟧) :
    let S := cotangentTowerRow a φ
    let hS := cotangentTowerRow_shortExact a φ
    let Y := towerStages a.hom φ.hom
    let n := op (SimplexCategory.mk 0)
    let M := Y ⋙ towerLeftAug a.hom φ.hom ⋙ PresheafCotangent.augmentedDifferentials (a.hom ≫ φ.hom)
    let ι := kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) (RingMap J φ B))
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
        (RingMap J φ B)).unit.app (cotangentKernelInSourceRing φ)
    let L := cotangentCochainComplexOfSheafMap φ
    let E := SheafOfModules.{w} (ringCatSheaf B)
    let H := DerivedCategory.homologyFunctor E (-1)
    letI := towerThirdSheaf_isIso a φ r hr
    let v := H.map (inv (Q.map r)) ≫ (DerivedCategory.homologyFunctor E 0).shiftMap
      (k.inv ≫ d) (-1) 0 (by decide) ≫ (homologyFunctorFactors E 0).hom.app S.X₁
    let θ := H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app (Q.obj L) ≫ e.hom ≫
        (((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).app
          (cotangentKernelInQuotientRing φ)).hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso E (-1)).hom.app
          (cotangentKernelInQuotientRing φ)
    ∀ (G : E) (p : S.X₁.homology 0 ⟶ G) (_ : Mono p) (p₀ : S.X₁.X 0 ⟶ G)
      (c : cotangentKernelInQuotientRing φ ⟶ G),
      S.X₁.homologyπ 0 ≫ p = S.X₁.iCycles 0 ≫ p₀ →
      v ≫ p = θ ≫ c →
      (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        let gen := PresheafCotangent.generator ((towerLeftAug a.hom φ.hom).obj (Y.obj n)) (op V)
        let aug := (Y.obj n).hom.left.right.app (op V)
        ∃ (x y : (Y.obj n).left.left.right.obj (op V)),
          aug x = ι.val.app (op V) s ∧ aug y = 0 ∧
          c.val.app (op V) (η.val.app (op V) s) =
            p₀.val.app (op V) ((towerCochainSection B M 0).app (op V) (gen x - gen y))) →
      H.map d = H.map (k.hom ≫ (triangleOfSES hS).mor₃) := by
  intro S hS Y n M ι η L E H v θ G p hp p₀ c hcomp hv hgen
  have hi := towerThirdSheaf_isIso a φ r hr
  let π := L.homologyπ (-1) ≫ (homologyFunctorFactors E (-1)).inv.app L
  let t := H.map (inv (Q.map r)) ≫ (homologyFunctorFactors E (-1)).hom.app S.X₃
  have rel : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  have eq : v = t ≫ hS.δ (-1) 0 rel := by
    apply (cancel_mono p).mp
    rw [hv]
    apply conormalBoundary_on_generators φ he
    intro V s z hz
    obtain ⟨x, y, hx, hy, hxy⟩ := hgen V s
    have hs : φ.hom.app (op V) (ι.val.app (op V) s) = 0 := by
      exact congrArg (fun f => f.val.app (op V) s) (kernel.condition
        (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) (RingMap J φ B)))
    obtain ⟨u, hu, hδ⟩ := cotangentTower_boundary_relation a φ r hr V _ hs x y hx hy z hz
    obtain ⟨z', hz', hval⟩ := he.exists_homology_value φ V s
    have hinj : Function.Injective ((L.iCycles (-1)).val.app (op V)) :=
      (ModuleCat.mono_iff_injective ((SheafOfModules.evaluation.{w} (ringCatSheaf B)
        (op V)).map (L.iCycles (-1)))).mp inferInstance
    have heq := hinj (hz.trans hz'.symm)
    subst z'
    have hv' : (π ≫ θ).val.app (op V) z = η.val.app (op V) s := by
      dsimp only [π]
      rw [Category.assoc]
      exact hval
    exact (congrArg (c.val.app (op V)) hv').trans (hxy.trans
      ((congrArg (p₀.val.app (op V)) hu.symm).trans
        ((congrArg (fun f => f.val.app (op V) u) hcomp.symm).trans
          (congrArg (p.val.app (op V)) hδ.symm))))
  dsimp only [v, t] at eq
  rw [Category.assoc, cancel_epi,
    Stacks.DerivedCategory.homologySequenceδ_triangleOfSES hS (-1) 0 rel, cancel_mono] at eq
  unfold HomologySequence.δ Functor.shiftMap at eq
  have eq := (cancel_mono (((DerivedCategory.homologyFunctor E 0).shiftIso
    (1 : ℤ) (-1) 0 (by decide)).hom.app (Q.obj S.X₁))).mp eq
  change H.map (k.inv ≫ d) = H.map (triangleOfSES hS).mor₃ at eq
  rw [H.map_comp, ← eq, ← H.map_comp, k.hom_inv_id_assoc]

end HodgeAtoms.Stack
