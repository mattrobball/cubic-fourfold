module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_trans_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_unit_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_base_change_comp

/-!
The pointwise identifications of tautological lines through an isomorphism `θ` of the
underlying sheaves commute with the base-change transitions, for sheaves, sections and
comparison isomorphisms given as variables.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "pbF" => FiniteLocallyFreeSheaf.pullback
local notation "pcF" => FiniteLocallyFreeSheaf.pullbackComp
local notation "tline[" E "]" =>
  Functor.obj (InvertibleSheaf.toFiniteLocallyFree _) (schemeTautologicalLine (dualQuasicoherent E))
local notation "pbm[" g ", " E ", " E' ", " e "]" =>
  @Scheme.Modules.projectiveBundleMap _ _ g
    (ObjectProperty.FullSubcategory.obj (dualQuasicoherent E))
    (ObjectProperty.FullSubcategory.obj (dualQuasicoherent E'))
    (ObjectProperty.FullSubcategory.property (dualQuasicoherent E))
    (ObjectProperty.FullSubcategory.property (dualQuasicoherent E'))
    (Iso.hom e) (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom e))
local notation "eθ[" T ", " E ", " θ "]" =>
  Iso.app (Scheme.Modules.pullbackId T) (ObjectProperty.FullSubcategory.obj (dualQuasicoherent E)) ≪≫
    Functor.mapIso (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree T))
      (Functor.mapIso FiniteLocallyFreeSheaf.dualFunctor (Iso.op θ))

/-- The identification of the tautological line of `E` pulled back along a section `sz` with the
tautological line of `E₁` pulled back along `sb`, through an isomorphism `θ : E₁ ≅ E` and a
section relation `sz = sb ≫ u`, where `u` is the projective-bundle map of the dual of `θ`. -/
noncomputable def projectiveBundleLineIdIso {T : Scheme.{u}} {E E₁ : FiniteLocallyFreeSheaf T}
    (θ : E₁ ≅ E)
    (sz : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (sb : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E₁).obj : T.Modules))
    (hs : sz = sb ≫ pbm[𝟙 T, E, E₁, eθ[T, E, θ]]) :
    (pbF sz).obj tline[E] ≅ (pbF sb).obj tline[E₁] :=
  finiteLocallyFreePullbackCongr hs tline[E] ≪≫
    (pcF sb _).symm.app tline[E] ≪≫
    (pbF sb).mapIso (schemeTautologicalLineBaseChange (𝟙 T) (dualQuasicoherent E)
      (dualQuasicoherent E₁) eθ[T, E, θ])

/-- The identification of tautological lines through `θ : E₁ ≅ E` along sections `s_E = s_{E₁} ≫ u`
commutes with the base-change transitions along `g : T' ⟶ T`, given the square of the
comparison isomorphisms. -/
theorem projectiveBundleLine_transSquare {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E E₁ : FiniteLocallyFreeSheaf T} {E' E₁' : FiniteLocallyFreeSheaf T'}
    (θ : E₁ ≅ E) (θ' : E₁' ≅ E')
    (nc : (pbF g).obj E ≅ E') (na : (pbF g).obj E₁ ≅ E₁')
    (hsq : (pbF g).map θ.hom ≫ nc.hom = na.hom ≫ θ'.hom)
    (sz : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (sb : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E₁).obj : T.Modules))
    (sz' : T' ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T'.Modules))
    (sb' : T' ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E₁').obj : T'.Modules))
    (hP : sz' ≫ pbm[g, E, E', dualPullbackIsoOfIso g E E' nc] = g ≫ sz)
    (hP' : sb' ≫ pbm[g, E₁, E₁', dualPullbackIsoOfIso g E₁ E₁' na] = g ≫ sb)
    (hs : sz = sb ≫ pbm[𝟙 T, E, E₁, eθ[T, E, θ]])
    (hs' : sz' = sb' ≫ pbm[𝟙 T', E', E₁', eθ[T', E', θ']]) :
    (pbF g).mapIso (projectiveBundleLineIdIso θ sz sb hs) ≪≫
      ((pcF g sb).app tline[E₁] ≪≫ finiteLocallyFreePullbackCongr hP'.symm tline[E₁] ≪≫
        (pcF sb' _).symm.app tline[E₁] ≪≫
        (pbF sb').mapIso (schemeTautologicalLineBaseChange g (dualQuasicoherent E₁)
          (dualQuasicoherent E₁') (dualPullbackIsoOfIso g E₁ E₁' na))) =
    ((pcF g sz).app tline[E] ≪≫ finiteLocallyFreePullbackCongr hP.symm tline[E] ≪≫
        (pcF sz' _).symm.app tline[E] ≪≫
        (pbF sz').mapIso (schemeTautologicalLineBaseChange g (dualQuasicoherent E)
          (dualQuasicoherent E') (dualPullbackIsoOfIso g E E' nc))) ≪≫
      projectiveBundleLineIdIso θ' sz' sb' hs' := by
  unfold projectiveBundleLineIdIso
  have hcomp1 := schemeTautologicalLineBaseChange_comp g (𝟙 T) (dualQuasicoherent E)
    (dualQuasicoherent E₁) (dualQuasicoherent E₁') eθ[T, E, θ] (dualPullbackIsoOfIso g E₁ E₁' na)
  have hcomp2 := schemeTautologicalLineBaseChange_comp (𝟙 T') g (dualQuasicoherent E)
    (dualQuasicoherent E') (dualQuasicoherent E₁') (dualPullbackIsoOfIso g E E' nc)
    eθ[T', E', θ']
  have hg : g ≫ 𝟙 T = 𝟙 T' ≫ g := by simp
  have hcongr := schemeTautologicalLineBaseChange_congr hg (dualQuasicoherent E)
    (dualQuasicoherent E₁')
    ((Scheme.Modules.pullbackComp g (𝟙 T)).symm.app (dualQuasicoherent E).obj ≪≫
      (Scheme.Modules.pullback g).mapIso eθ[T, E, θ] ≪≫ dualPullbackIsoOfIso g E₁ E₁' na)
    ((Scheme.Modules.pullbackComp (𝟙 T') g).symm.app (dualQuasicoherent E).obj ≪≫
      (Scheme.Modules.pullback (𝟙 T')).mapIso (dualPullbackIsoOfIso g E E' nc) ≪≫
      eθ[T', E', θ'])
    (lineBaseChange_unitSquare g θ θ' nc na hsq hg)
  extract_lets e12a f1a f2a f12a hf1 at hcomp1
  extract_lets e12b f1b f2b f12b hf2 at hcomp2
  extract_lets fc1 fc2 hf12 at hcongr
  exact flfLineTransCoherence (hs := hs) (hs' := hs') (hP := hP) (hP' := hP')
    (hf1 := hf1) (hf2 := hf2) (hf12 := hf12)
    (hcomp1 := hcomp1) (hcomp2 := hcomp2) (hcongr := hcongr)

end HodgeAtoms.Stack
