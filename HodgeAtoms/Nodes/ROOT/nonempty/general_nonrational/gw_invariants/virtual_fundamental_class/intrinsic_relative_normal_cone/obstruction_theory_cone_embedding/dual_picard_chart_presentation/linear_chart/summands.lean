module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.derived_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.terms
public import Mathlib.Algebra.Homology.Double
import StacksFrontier.Algebra.Homology.DoubleMapFunctor
import StacksFrontier.Homology.DoubleMappingCone
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import TauCeti.AlgebraicGeometry.Limits.Coproduct

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "Oₑ" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "Modₑ" X:arg => SheafOfModules.{1} (ringCatSheaf (Oₑ X))

/-- An isomorphism in the derived category of a coproduct can be
constructed on the summand schemes themselves. -/
theorem dmDerivedIso_of_coproduct {I : Type} (V : I → Scheme.{0})
    (hY : IsDeligneMumford (schemeStack (∐ V)))
    (hv : ∀ i, IsDeligneMumford (schemeStack (V i)))
    [HasDerivedCategory.{1} (Modₑ (schemeStack (∐ V)))]
    [∀ i, HasDerivedCategory.{1} (Modₑ (schemeStack (V i)))]
    (P : CochainComplex (Modₑ (schemeStack (∐ V))) ℤ)
    (Z : DerivedCategory (Modₑ (schemeStack (∐ V))))
    (h : ∀ i, let L := dmStackDerivedPullback (schemeStackMap (Sigma.ι V i)) hY (hv i)
      Nonempty (L.obj Z ≅ L.obj (DerivedCategory.Q.obj P))) :
    Nonempty (Z ≅ DerivedCategory.Q.obj P) := by
  let W := fun i => (Sigma.ι V i).opensRange
  let hw := fun i => schemeStack_isDeligneMumford (W i).toScheme
  let : ∀ i, HasDerivedCategory.{1} (Modₑ (schemeStack (W i).toScheme)) :=
    fun i => smallEtaleHasDerivedCategory _
  refine dmDerivedIso_of_disjointOpenCover hY W ?_ ?_ hw P Z ?_
  · intro y
    obtain ⟨i, x, rfl⟩ := sigmaι_jointly_surjective V y
    exact ⟨i, x, rfl⟩
  · intro i j hij y hy hz
    obtain ⟨x, rfl⟩ := hy
    exact hij ((sigmaι_apply_mem_range_sigmaι_iff (j := j) x).mp hz)
  · intro i
    let f := Sigma.ι V i
    let g := f.isoOpensRange.inv
    have e : (schemeStackMap g).vcomp (schemeStackMap f) = schemeStackMap (W i).ι :=
      (schemeStackMap_comp_eq g f).symm.trans (congrArg schemeStackMap f.isoOpensRange_inv_comp)
    let j := (dmDerivedPullbackCompIso (schemeStackMap f) (schemeStackMap g) hY (hv i) (hw i)).symm ≪≫
      dmEtaleDerivedTwoMorphism hY (hw i) (eqToIso e)
    exact ⟨(j.app Z).symm ≪≫ (dmStackDerivedPullback (schemeStackMap g) (hv i) (hw i)).mapIso
      (h i).some ≪≫ j.app _⟩

/-- Termwise comparison of a differential with an exact functor's
image gives an identification of its two-term derived image. -/
theorem mapDerivedCategory_doubleIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [HasDerivedCategory.{1} C] [HasDerivedCategory.{1} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {G : E ⥤ C} {H : E ⥤ D} (c : H ≅ G ⋙ F)
    {M N : E} (d : M ⟶ N) (P : CochainComplex D ℤ)
    (hz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (a : H.obj M ≅ P.X (-1)) (b : H.obj N ≅ P.X 0)
    (hd : H.map d ≫ b.hom = a.hom ≫ P.d (-1) 0) :
    let K := HomologicalComplex.double (G.map d) (show (ComplexShape.up ℤ).Rel (-1) 0 from by decide)
    Nonempty (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj P) := by
  intro K
  have r : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let m := G.map d
  let a' := c.symm.app M ≪≫ a
  let b' := c.symm.app N ≪≫ b
  have comm : a'.hom ≫ P.d (-1) 0 = F.map m ≫ b'.hom := by
    change (c.inv.app M ≫ a.hom) ≫ _ = _ ≫ c.inv.app N ≫ b.hom
    rw [Category.assoc, ← hd, ← Category.assoc]
    exact (congrArg (· ≫ b.hom) (c.inv.naturality d).symm).trans (Category.assoc _ _ _)
  let j := Stacks.HomologicalComplex.doubleIsoOfIsZero (F.map m) r (by decide) P a' b'
    comm (by
      intro n hn
      change 0 + 1 = n at hn
      subst n
      exact (hz _ (by decide) (by decide)).eq_of_tgt _ _) hz
  exact ⟨F.mapDerivedCategoryFactors.app K ≪≫ DerivedCategory.Q.mapIso
      ((Stacks.HomologicalComplex.doubleMapFunctorIso F m r (by decide)).symm ≪≫ j)⟩

/-- An étale pullback of the realization of a bundle differential agrees
with a supported complex whenever the two terms and differential agree. -/
theorem dmDerivedPullback_doubleIso {Y V : Scheme.{0}} (f : V ⟶ Y) [Etale f]
    [HasDerivedCategory.{1} (Modₑ (schemeStack Y))]
    [HasDerivedCategory.{1} (Modₑ (schemeStack V))]
    {M N : Scheme.Modules Y} (d : M ⟶ N)
    (P : CochainComplex (Modₑ (schemeStack V)) ℤ)
    (hz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (a : (normalChartEtaleModule V).obj ((Scheme.Modules.pullback f).obj M) ≅ P.X (-1))
    (b : (normalChartEtaleModule V).obj ((Scheme.Modules.pullback f).obj N) ≅ P.X 0)
    (hd : (normalChartEtaleModule V).map ((Scheme.Modules.pullback f).map d) ≫ b.hom =
      a.hom ≫ P.d (-1) 0) :
    let K := HomologicalComplex.double ((normalChartEtaleModule Y).map d)
      (show (ComplexShape.up ℤ).Rel (-1) 0 from by decide)
    Nonempty ((dmStackDerivedPullback (schemeStackMap f) (schemeStack_isDeligneMumford Y)
      (schemeStack_isDeligneMumford V)).obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj P) := by
  intro K
  let y := schemeStack_isDeligneMumford Y
  let v := schemeStack_isDeligneMumford V
  let g := schemeStackMap f
  let F := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism g y v)
  have he := schemeStackMap_representableEtale f
  have := modulePullback_additive _ _ (inducedEtaleRingedToposMorphism g y v)
  have := (etaleModulePullback_exact_and_kInjective g y v he).1
  have := (etaleModulePullback_exact_and_kInjective g y v he).2.1
  have c := mapDerivedCategory_doubleIso F (normalChartEtaleModulePullbackComparison f)
    d P hz a b hd
  exact ⟨((dmDerivedPullback_of_etale g y v he).some.app (DerivedCategory.Q.obj K)).symm ≪≫ c.some⟩

end HodgeAtoms.Stack
