module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.cech_cotangent_levelwise_qcoh
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.two_term.api
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_single_zero_map_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option linter.style.haveILetI false

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Cartesianness along a face is invariant under isomorphism of modules on the
total small étale site of a semisimplicial algebraic space. -/
theorem simplicialFaceCartesian_of_iso {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n)
    {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
    (e : M ≅ N) (hN : simplicialFaceCartesian φ N) :
    simplicialFaceCartesian φ M := by
  obtain ⟨τ, _, hiff⟩ := faceMap_isIso_iff_simplicialFaceCartesian (D := D) φ
  let Rn := structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor
  let Rm := structureSheafCommRing (ofAlgSpace (D.obj m)).toSchPseudofunctor
  let g := inducedEtaleRingedToposMorphism
    (HodgeAtoms.Stack.ofPresheafHom
      (InducedCategory.Hom.hom (D.map φ) : AlgSpace.toPresheaf.obj (D.obj m) ⟶
        AlgSpace.toPresheaf.obj (D.obj n)))
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj m))
  let F : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf Rm) :=
    SimplicialSpaceEtaleSite.degreeModuleRestriction D n ⋙ modulePullback Rn Rm g
  let G := SimplicialSpaceEtaleSite.degreeModuleRestriction D m
  have hIsoN : IsIso (τ.app N) := (hiff N).mp hN
  have hNat := τ.naturality e.hom
  have : IsIso (τ.app N) := hIsoN
  have : IsIso (G.map e.hom) := inferInstance
  have hcomp : IsIso (τ.app M ≫ G.map e.hom) := by
    rw [← hNat]
    exact inferInstance
  have : IsIso (τ.app M ≫ G.map e.hom) := hcomp
  exact (hiff M).mpr (IsIso.of_isIso_comp_right (τ.app M) (G.map e.hom))

/-- A zero module is cartesian along every face. -/
theorem simplicialFaceCartesian_of_isZero {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
    (hM : IsZero M) : simplicialFaceCartesian φ M := by
  obtain ⟨τ, _, hiff⟩ := faceMap_isIso_iff_simplicialFaceCartesian (D := D) φ
  rw [hiff]
  let Rn := structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor
  let Rm := structureSheafCommRing (ofAlgSpace (D.obj m)).toSchPseudofunctor
  let g := inducedEtaleRingedToposMorphism
    (HodgeAtoms.Stack.ofPresheafHom
      (InducedCategory.Hom.hom (D.map φ) : AlgSpace.toPresheaf.obj (D.obj m) ⟶
        AlgSpace.toPresheaf.obj (D.obj n)))
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj m))
  let G : SheafOfModules.{u + 1} (ringCatSheaf Rn) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf Rm) :=
    modulePullback Rn Rm g
  letI : G.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Rn Rm g).choose
  have h1 : IsZero ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M) :=
    Functor.map_isZero _ hM
  have h2 : IsZero ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M) :=
    Functor.map_isZero _ hM
  have hF : IsZero (G.obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M)) :=
    Functor.map_isZero G h1
  letI : IsZero (G.obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M)) := hF
  letI : IsZero ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M) := h2
  have heq : τ.app M = (hF.iso h2).hom := hF.eq_of_src _ _
  rw [heq]
  infer_instance

/-- All cohomology sheaves of the corrected Čech cotangent model in degrees
other than `0` and `1` vanish. -/
theorem smoothRelativeCotangentOnCech_homology_isZero_of_not_mem
    {B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S₀))
    (hSm : IsSmoothOver ⟨B, h⟩)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB aB))))]
    (i : ℤ) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    IsZero ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
      (DerivedCategory.Q.obj
        (smoothRelativeCotangentOnCech h hB hS aS aB k comm))) := by
  let t := smoothAtlasCechMap h hB hS aS aB k comm
  let D := smoothAtlasSplitPair h hB hS aS aB k comm
  have htS : ∀ q : SemiSimplexCategoryᵒᵖ, smoothSpaceHom (t.app q) :=
    smoothAtlasCechMap_smooth h hB hSm aS aB k comm hlift
  have hAug : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique (Ringed t).structureMap).choose) :=
    (simplicial_smooth_cotangent_comparison t htS).1
  obtain ⟨M, m, _, ⟨eC⟩⟩ :=
    cechCotangentCochainSplit_exists_twoTerm_iso t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht hAug
  let G : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB aB)))) ℤ :=
    CochainComplex.mappingCocone
      ((CochainComplex.singleFunctor (SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
          (representedSmoothCech B hB aB)))) 0).map m)
  have hCeq : smoothRelativeCotangentOnCech h hB hS aS aB k comm =
      cechCotangentCochainSplit t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht := by
    dsimp only [t, D]
    exact smoothRelativeCotangentOnCech_eq h hB hS aS aB k comm
  let eQ : DerivedCategory.Q.obj
        (smoothRelativeCotangentOnCech h hB hS aS aB k comm) ≅
      DerivedCategory.Q.obj G :=
    (eqToIso (congrArg (fun Z => DerivedCategory.Q.obj Z) hCeq)) ≪≫ eC
  have hG : IsZero (G.homology i) := by
    apply (HomologicalComplex.exactAt_iff_isZero_homology G i).mp
    apply HomologicalComplex.ExactAt.of_isZero
    exact mappingCocone_single_zero_map_support m i hi0 hi1
  let e : (DerivedCategory.homologyFunctor _ i).obj
        (DerivedCategory.Q.obj
          (smoothRelativeCotangentOnCech h hB hS aS aB k comm)) ≅
      G.homology i :=
    ((DerivedCategory.homologyFunctor _ i).mapIso eQ) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app G
  exact Limits.IsZero.of_iso hG e

/-- In all cohomological degrees other than `0` and `1`, the corrected Čech
cotangent model is cartesian along every face. -/
theorem smoothRelativeCotangentOnCech_homology_faceCartesian_of_not_mem
    {B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S₀))
    (hSm : IsSmoothOver ⟨B, h⟩)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB aB))))]
    (i : ℤ) {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n)
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    simplicialFaceCartesian φ
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (DerivedCategory.Q.obj
          (smoothRelativeCotangentOnCech h hB hS aS aB k comm))) :=
  simplicialFaceCartesian_of_isZero (D := representedSmoothCech B hB aB) φ
    (smoothRelativeCotangentOnCech_homology_isZero_of_not_mem h hB hS hSm aS aB k comm
      hlift i hi0 hi1)

end HodgeAtoms.Stack
