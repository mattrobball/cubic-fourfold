module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_casts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback

/-!
The comparison isomorphisms between the native test modules of a pulled-back finite locally
free module and of the module itself, with the section law and the square of native comparisons they
satisfy, for étale modules, stacks and families given as variables.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "pbF" => FiniteLocallyFreeSheaf.pullback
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
local notation "cgm" => Pseudofunctor.CoGrothendieck.map
local notation "TM" => projectiveBundleTestModule

/-- The fibers of the two images of a test point of the pulled-back projective bundle agree, when
the base change of projections commutes. -/
theorem projectiveBundleLine_fib
    {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (gl : StackInGroupoids.Hom Y'.X Y.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    (G_et : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor))
    (hG_et : EtaleModuleHasRank G_et ρ)
    (gpl : StackInGroupoids.Hom (stackProjectiveBundleStack Y' hY' G_et hG_et).X
      (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (hfun : cgm gpl ⋙ cgm (stackProjectiveBundleProj Y hY F_et hF_et).left =
      cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left ⋙ cgm gl)
    (b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck) :
    ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b)).fiber = ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).fiber :=
  (eq_of_heq
    ((Pseudofunctor.CoGrothendieck.ext_iff.mp (Functor.congr_obj hfun b)).2)).symm

/-- The section law for the comparison isomorphism `θ₀ b = ψG ≪≫ (φF)⁻¹` (up to the transport of
fibers): the section of the image test point is the pulled-back section composed with the
projective-bundle map of the dual of `θ₀ b`. -/
theorem projectiveBundleLine_sectionLaw
    {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (gl : StackInGroupoids.Hom Y'.X Y.X) (F : StackFiniteLocallyFreeModule Y.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    (G_et : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor))
    (hG_et : EtaleModuleHasRank G_et ρ)
    (gpl : StackInGroupoids.Hom (stackProjectiveBundleStack Y' hY' G_et hG_et).X
      (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (φF : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      TM hY F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x)
    (ψG : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      TM hY' G_et hG_et (projectiveBundlePoint y) ≅
        (stackFiniteLocallyFree_pullback gl F).pullback y)
    (hfib : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b)).fiber = ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).fiber)
    (hθe : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      F.pullback (Pseudofunctor.CoGrothendieck.mk b.base ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b)).fiber) =
        F.pullback (Pseudofunctor.CoGrothendieck.mk b.base ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).fiber))
    (hsec : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      HEq (stackProjTestSection Y hY F_et hF_et ((cgm gpl).obj b)).1
        ((stackProjTestSection Y' hY' G_et hG_et b).1 ≫
          (projectiveBundleTestPullbackPoint gl hY' hY G_et F_et hG_et hF_et (stackProjTestPoint Y' hY' G_et hG_et b)
            (ψG (stackProjTestPoint Y' hY' G_et hG_et b) ≪≫ (φF ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b))).symm)).val.hom)) :
    ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck, (stackProjTestSection Y hY F_et hF_et ((cgm gpl).obj b)).1 =
      (stackProjTestSection Y' hY' G_et hG_et b).1 ≫
        pbm[𝟙 b.base, TM hY F_et hF_et (projectiveBundlePoint ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b)))),
          TM hY' G_et hG_et (projectiveBundlePoint ((stackProjTestPoint Y' hY' G_et hG_et b))),
          eθ[b.base, TM hY F_et hF_et (projectiveBundlePoint ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b)))), (ψG (stackProjTestPoint Y' hY' G_et hG_et b) ≪≫ eqToIso (hθe b) ≪≫ (φF (stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).symm)]] := by
  intro b
  have h := hsec b
  rw [projectiveBundleTestPullbackPoint_val_hom] at h
  exact projectiveBundleSection_indexCast (T := b.base)
    (fun (φ : Y.X.toSchPseudofunctor.obj ⟨Opposite.op b.base⟩) =>
      TM hY F_et hF_et (projectiveBundlePoint (Pseudofunctor.CoGrothendieck.mk b.base φ)))
    (fun (φ : Y.X.toSchPseudofunctor.obj ⟨Opposite.op b.base⟩) =>
      F.pullback (Pseudofunctor.CoGrothendieck.mk b.base φ))
    (fun (φ : Y.X.toSchPseudofunctor.obj ⟨Opposite.op b.base⟩) =>
      φF (Pseudofunctor.CoGrothendieck.mk b.base φ))
    (hfib b) (ψG (stackProjTestPoint Y' hY' G_et hG_et b)) _ _ h

/-- The square of native comparisons for the comparison isomorphisms `θ₀`. -/
theorem projectiveBundleLine_square
    {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (gl : StackInGroupoids.Hom Y'.X Y.X) (F : StackFiniteLocallyFreeModule Y.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    (G_et : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor))
    (hG_et : EtaleModuleHasRank G_et ρ)
    (gpl : StackInGroupoids.Hom (stackProjectiveBundleStack Y' hY' G_et hG_et).X
      (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (φF : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      TM hY F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x)
    (ψG : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      TM hY' G_et hG_et (projectiveBundlePoint y) ≅
        (stackFiniteLocallyFree_pullback gl F).pullback y)
    (hfib : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b)).fiber = ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).fiber)
    (hθe : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      F.pullback (Pseudofunctor.CoGrothendieck.mk b.base ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b)).fiber) =
        F.pullback (Pseudofunctor.CoGrothendieck.mk b.base ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).fiber))
    (hφF : ∀ {x' x : Y.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison Y.X hY F_et hF_et a ≪≫ φF x' =
        (pbF a.base).mapIso (φF x) ≪≫ stackFiniteLocallyFree_trans F a)
    (hψG : ∀ {y' y : Y'.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y'.X hY' G_et hG_et a ≪≫ ψG y' =
        (pbF a.base).mapIso (ψG y) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback gl F) a)
    (hfun : cgm gpl ⋙ cgm (stackProjectiveBundleProj Y hY F_et hF_et).left =
      cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left ⋙ cgm gl)
    {b' b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck} (f : b' ⟶ b) :
    (pbF f.base).map ((ψG (stackProjTestPoint Y' hY' G_et hG_et b) ≪≫ eqToIso (hθe b) ≪≫ (φF (stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).symm)).hom ≫
        (stackProjNativeComparison Y.X hY F_et hF_et
          ((cgm (stackProjectiveBundleProj Y hY F_et hF_et).left).map ((cgm gpl).map f))).hom =
      (stackProjNativeComparison Y'.X hY' G_et hG_et
          ((cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left).map f)).hom ≫ ((ψG (stackProjTestPoint Y' hY' G_et hG_et b') ≪≫ eqToIso (hθe b') ≪≫ (φF (stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b'))).symm)).hom := by
  have hc : HEq ((cgm (stackProjectiveBundleProj Y hY F_et hF_et).left).map ((cgm gpl).map f))
      ((cgm gl).map ((cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left).map f)) :=
    (conj_eqToHom_iff_heq _ _ (Functor.congr_obj hfun b') (Functor.congr_obj hfun b)).mp
      (Functor.congr_hom hfun f)
  have hcf := (coGrothendieckHom_fiber_heq (Functor.congr_obj hfun b) (Functor.congr_obj hfun b')
    _ _ hc).symm
  have hX := stackFiniteLocallyFree_trans_fiberCast (T' := b'.base) (T := b.base) F f.base
    (hfib b) (hfib b') _ _ hcf
  have hψ'' := (hψG ((cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left).map f)).trans
    (congrArg (fun t => (pbF ((cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left).map f).base).mapIso
      (ψG (stackProjTestPoint Y' hY' G_et hG_et b)) ≪≫ t)
      (stackFiniteLocallyFree_trans_pullback gl F
        ((cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left).map f)))
  exact iso_square_of_triangles (pbF f.base) (ψG (stackProjTestPoint Y' hY' G_et hG_et b)) (eqToIso (hθe b)) (φF ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))))
    (ψG (stackProjTestPoint Y' hY' G_et hG_et b')) (eqToIso (hθe b')) (φF ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b')))) _ _ _ _ hψ'' (hφF _) hX

/-- The comparison isomorphisms of the native test modules, with the section law and the square
of native comparisons. -/
theorem projectiveBundleLine_thetaData
    {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (gl : StackInGroupoids.Hom Y'.X Y.X) (F : StackFiniteLocallyFreeModule Y.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    (G_et : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor))
    (hG_et : EtaleModuleHasRank G_et ρ)
    (gpl : StackInGroupoids.Hom (stackProjectiveBundleStack Y' hY' G_et hG_et).X
      (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (φF : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      TM hY F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x)
    (ψG : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      TM hY' G_et hG_et (projectiveBundlePoint y) ≅
        (stackFiniteLocallyFree_pullback gl F).pullback y)
    (hfib : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b)).fiber = ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).fiber)
    (hθe : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      F.pullback (Pseudofunctor.CoGrothendieck.mk b.base ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b)).fiber) =
        F.pullback (Pseudofunctor.CoGrothendieck.mk b.base ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).fiber))
    (hφF : ∀ {x' x : Y.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison Y.X hY F_et hF_et a ≪≫ φF x' =
        (pbF a.base).mapIso (φF x) ≪≫ stackFiniteLocallyFree_trans F a)
    (hψG : ∀ {y' y : Y'.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y'.X hY' G_et hG_et a ≪≫ ψG y' =
        (pbF a.base).mapIso (ψG y) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback gl F) a)
    (hfun : cgm gpl ⋙ cgm (stackProjectiveBundleProj Y hY F_et hF_et).left =
      cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left ⋙ cgm gl)
    (hsec : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      HEq (stackProjTestSection Y hY F_et hF_et ((cgm gpl).obj b)).1
        ((stackProjTestSection Y' hY' G_et hG_et b).1 ≫
          (projectiveBundleTestPullbackPoint gl hY' hY G_et F_et hG_et hF_et (stackProjTestPoint Y' hY' G_et hG_et b)
            (ψG (stackProjTestPoint Y' hY' G_et hG_et b) ≪≫ (φF ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b))).symm)).val.hom)) :
    ∃ θ : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck, TM hY' G_et hG_et (projectiveBundlePoint ((stackProjTestPoint Y' hY' G_et hG_et b))) ≅
        TM hY F_et hF_et (projectiveBundlePoint ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b)))),
      (∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck, (stackProjTestSection Y hY F_et hF_et ((cgm gpl).obj b)).1 =
        (stackProjTestSection Y' hY' G_et hG_et b).1 ≫
          pbm[𝟙 b.base, TM hY F_et hF_et (projectiveBundlePoint ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b)))),
            TM hY' G_et hG_et (projectiveBundlePoint ((stackProjTestPoint Y' hY' G_et hG_et b))),
            eθ[b.base, TM hY F_et hF_et (projectiveBundlePoint ((stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b)))), θ b]]) ∧
      ∀ {b' b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck} (f : b' ⟶ b), (pbF f.base).map (θ b).hom ≫
          (stackProjNativeComparison Y.X hY F_et hF_et
            ((cgm (stackProjectiveBundleProj Y hY F_et hF_et).left).map ((cgm gpl).map f))).hom =
        (stackProjNativeComparison Y'.X hY' G_et hG_et
            ((cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left).map f)).hom ≫ (θ b').hom :=
  ⟨fun b => (ψG (stackProjTestPoint Y' hY' G_et hG_et b) ≪≫ eqToIso (hθe b) ≪≫ (φF (stackProjTestPoint Y hY F_et hF_et ((cgm gpl).obj b))).symm),
    projectiveBundleLine_sectionLaw Y Y' hY hY' gl F F_et hF_et G_et hG_et gpl φF ψG hfib hθe hsec,
    fun f => projectiveBundleLine_square Y Y' hY hY' gl F F_et hF_et G_et hG_et gpl φF ψG hfib hθe
      hφF hψG hfun f⟩

end HodgeAtoms.Stack
