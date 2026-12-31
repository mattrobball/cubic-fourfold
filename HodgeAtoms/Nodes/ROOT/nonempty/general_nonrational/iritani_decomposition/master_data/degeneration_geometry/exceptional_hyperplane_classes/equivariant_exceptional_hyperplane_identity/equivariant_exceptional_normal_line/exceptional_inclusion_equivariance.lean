module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.flf_dual_compare
import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.line_inclusion_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.tautological_inclusion_equivariance

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "P1" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "pback" => Scheme.Modules.pullback
local notation "pc" => Scheme.Modules.pullbackComp
local notation "dm[" f "]" => (MonoidalClosed.pre f).app (𝟙_ _)

/-- The torus character of weight `n` on the one dimensional split torus. -/
local notation "chr[" n "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) n)) 1))

/-- An equivariant map to the product with the projective line is equivariant for the second
factor and invariant for the first. -/
theorem scalingProduct_factors {X W : Over S} [ModObj T W] (φ : W ⟶ X ⊗ P1)
    (hφ : ModObj.smul (M := T) (X := W) ≫ φ = (T ◁ φ) ≫
      projectiveLineScalingProductMorphism X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))) :
    (ModObj.smul (M := T) (X := W)).left ≫ (φ ≫ snd X P1).left =
        (T ◁ (φ ≫ snd X P1)).left ≫
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left ∧
      (ModObj.smul (M := T) (X := W)).left ≫ φ.left ≫ (fst X P1).left =
        (snd T W).left ≫ φ.left ≫ (fst X P1).left := by
  have h1 : ModObj.smul (M := T) (X := W) ≫ φ ≫ snd X P1 =
      (T ◁ (φ ≫ snd X P1)) ≫
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul := by
    rw [← Category.assoc, hφ, projectiveLineScalingProductMorphism_def, Category.assoc,
      lift_snd, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2 : ModObj.smul (M := T) (X := W) ≫ φ ≫ fst X P1 = snd T W ≫ φ ≫ fst X P1 := by
    rw [← Category.assoc, hφ, projectiveLineScalingProductMorphism_def, Category.assoc,
      lift_fst, whiskerLeft_snd_assoc]
  exact ⟨congrArg CommaMorphism.left h1, congrArg CommaMorphism.left h2⟩

private theorem characterInverse : chr[-1] * chr[1] = 1 := by
  rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single, ← ofAdd_add,
    ← Finsupp.single_add]
  simp only [neg_add_cancel, Finsupp.single_zero, ofAdd_zero, mul_one,
    ← MonoidAlgebra.one_def, map_one]

/-- The tautological inclusion pulled back to the exceptional divisor intertwines the
linearization of the tautological line with the linearization of the split bundle, as soon as
the two summands do. -/
theorem exceptionalInclusion_equivariant
    {Z0 : Scheme.{0}}
    {D : Over S}
    [ModObj T D]
    {N : Z0.Modules}
    (hN : Scheme.Modules.isFiniteLocallyFree Z0 N)
    (hE : Scheme.Modules.isFiniteLocallyFree Z0 (N ⊞ 𝟙_ Z0.Modules))
    (j1 : N ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (j2 : 𝟙_ Z0.Modules ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (pr1 : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ N)
    (pr2 : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ 𝟙_ Z0.Modules)
    (htot : pr1 ≫ j1 + pr2 ≫ j2 = 𝟙 (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (e : D.left ⟶ Scheme.Modules.projectiveBundle
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)
    (hbase : (ModObj.smul (M := T) (X := D)).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) =
      (snd T D).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj))
    (linA : (pback (ModObj.smul (M := T) (X := D)).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ≅
      (pback (snd T D).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (linB : (pback (ModObj.smul (M := T) (X := D)).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ⟶
      (pback (snd T D).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (dB : ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ⟶
      SheafOfModules.dual ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hdB : dB = eqToHom (InvertibleSheaf.pullback_obj_obj e
          (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
        (pback e).map (eqToHom (InvertibleSheaf.dual_obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))) ≫
        (flfDualCompare e ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))).hom)
    (hlinB : ((pback (ModObj.smul (M := T) (X := D)).left).map dB ≫
        (flfDualCompare (ModObj.smul (M := T) (X := D)).left
          ((InvertibleSheaf.toFiniteLocallyFree D.left).obj ((InvertibleSheaf.pullback e).obj
            (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
              (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))).hom) ≫ dm[linA.inv] =
      linB ≫ (pback (snd T D).left).map dB ≫ (flfDualCompare (snd T D).left
        ((InvertibleSheaf.toFiniteLocallyFree D.left).obj ((InvertibleSheaf.pullback e).obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))).hom)
    (linE : (pback (ModObj.smul (M := T) (X := D)).left).obj
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ
          (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
          (N ⊞ 𝟙_ Z0.Modules)) ⟶
      (pback (snd T D).left).obj
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ
          (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
          (N ⊞ 𝟙_ Z0.Modules)))
    (h1 : (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j1) ≫ linE =
      ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫ (pc (snd T D).left _).inv.app _) ≫
        (pback (snd T D).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j1))
    (h2 : (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j2) ≫ linE =
      ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫ (pc (snd T D).left _).inv.app _) ≫
        Scheme.Modules.globalSectionsSmul ((pback (snd T D).left).obj ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (𝟙_ Z0.Modules)))
          ((fst T D).left.appTop.hom chr[-1]) ≫
        (pback (snd T D).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j2))
    (hsN : (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map dm[pr1] ≫
      ((pc e (Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app
        (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ≫
      (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫ linA.hom =
    ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app (SheafOfModules.dual N) ≫
      (Scheme.Modules.pullbackCongr hbase).hom.app (SheafOfModules.dual N) ≫
      (pc (snd T D).left _).inv.app (SheafOfModules.dual N)) ≫
      (pback (snd T D).left).map ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map dm[pr1] ≫
      ((pc e (Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app
        (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ≫
      (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))
    (hsO : (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map dm[pr2] ≫
      ((pc e (Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app
        (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ≫
      (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫ linA.hom =
    ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app (SheafOfModules.dual (𝟙_ Z0.Modules)) ≫
      (Scheme.Modules.pullbackCongr hbase).hom.app (SheafOfModules.dual (𝟙_ Z0.Modules)) ≫
      (pc (snd T D).left _).inv.app (SheafOfModules.dual (𝟙_ Z0.Modules))) ≫
      Scheme.Modules.globalSectionsSmul ((pback (snd T D).left).obj ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
          (SheafOfModules.dual (𝟙_ Z0.Modules)))) ((fst T D).left.appTop.hom chr[1]) ≫
      (pback (snd T D).left).map ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map dm[pr2] ≫
      ((pc e (Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app
        (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ≫
      (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))) :
    (pback (ModObj.smul (M := T) (X := D)).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) ≫ linE =
      linB ≫ (pback (snd T D).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) := by
  have hχ : (fst T D).left.appTop.hom chr[-1] * (fst T D).left.appTop.hom chr[1] = 1 := by
    rw [← map_mul, characterInverse, map_one]
  exact lineInclusion_equivariant (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0) _ e _ _ hbase
    ⟨N, hN⟩ ⟨𝟙_ Z0.Modules, (𝟙_ (FiniteLocallyFreeSheaf Z0)).property⟩
    j1 j2 pr1 pr2 htot _ _ hχ
    (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
      (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))
    (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
      (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))
    (Stack.schemeTautologicalIncl (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))
    (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))
    (tautologicalInclusion_dualData (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))
    linA linB linE dB
    (InvertibleSheaf.dual_obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
      (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))
    hdB hlinB h1 h2 hsN hsO

end HodgeAtoms
