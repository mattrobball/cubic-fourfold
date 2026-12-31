module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.dual_map_epi_scheme
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Scheme-level specialization of `dual_map_epi_of_scheme_factor` to the exact shape of
`tautologicalInclAtPoint`: takes all stack-dependent objects as plain arguments so the kernel
never unfolds `stackProjectiveBundleStack`. -/
private theorem projTautDualMap_epi_aux {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X)
    (s : X ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : X.Modules))
    (hs : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : X.Modules) = 𝟙 X)
    (G : FiniteLocallyFreeSheaf X)
    (compatIso : E ≅ G) :
    let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : X.Modules)
    let L : FiniteLocallyFreeSheaf X :=
      (FiniteLocallyFreeSheaf.pullback s).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E)))
    let i : L ⟶ G :=
      ObjectProperty.homMk
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s _) ≫
          (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
          (Scheme.Modules.pullbackComp s π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
          (Scheme.Modules.pullbackId X).hom.app E.obj ≫
          compatIso.hom.hom)
    Epi (FiniteLocallyFreeSheaf.dualFunctor.map i.op).hom := by
  intro π L i
  obtain ⟨inclf, Qf, codIso, hincl, hQ, hdual⟩ := schemeTautologicalIncl_flf E
  have hQf_epi : Epi Qf.hom := by
    have hcomp : Epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual).symm ≫ Qf.hom) := by
      rw [hQ, schemeDegreeOneQuotient_eq_quasicoherent]
      exact schemeTautologicalQuotient_epi (dualQuasicoherent E)
    exact epi_of_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual).symm) Qf.hom
  let compatIsoMod : E.obj ≅ G.obj :=
    { hom := compatIso.hom.hom
      inv := compatIso.inv.hom
      hom_inv_id := congrArg (fun f => f.hom) compatIso.hom_inv_id
      inv_hom_id := congrArg (fun f => f.hom) compatIso.inv_hom_id }
  let tail : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback π).obj E.obj) ≅ G.obj :=
    (Scheme.Modules.pullbackComp s π).app E.obj ≪≫
      (Scheme.Modules.pullbackCongr hs).app E.obj ≪≫
      (Scheme.Modules.pullbackId X).app E.obj ≪≫
      compatIsoMod
  let compIsoMod : ((FiniteLocallyFreeSheaf.pullback s).obj
      ((FiniteLocallyFreeSheaf.pullback π).obj E)).obj ≅ G.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s _) ≪≫
      (Scheme.Modules.pullback s).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) ≪≫ tail
  let compIso : (FiniteLocallyFreeSheaf.pullback s).obj
      ((FiniteLocallyFreeSheaf.pullback π).obj E) ≅ G :=
    { hom := ObjectProperty.homMk compIsoMod.hom
      inv := ObjectProperty.homMk compIsoMod.inv
      hom_inv_id := by apply ObjectProperty.hom_ext; exact compIsoMod.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext; exact compIsoMod.inv_hom_id }
  have hfactor : i = (FiniteLocallyFreeSheaf.pullback s).map inclf ≫ compIso.hom := by
    apply ObjectProperty.hom_ext
    exact flf_pullback_factor_hom s π E
      ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent E)))
      inclf (schemeTautologicalIncl E) hincl tail compIsoMod rfl
  rw [hfactor]
  exact dual_map_epi_of_scheme_factor s π E inclf Qf codIso hQf_epi hdual compIso

section ProjTautDualMap

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (F.pullback x).rank t = ρ)

/-- The tautological inclusion at a test point, as a morphism of finite locally free sheaves. -/
noncomputable def projTautInclFLF
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y ⟶
      F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y) :=
  ObjectProperty.homMk (tautologicalInclAtPoint Y hY F hF y)

/-- The underlying module morphism of `projTautInclFLF` is `tautologicalInclAtPoint`. -/
theorem projTautInclFLF_hom
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (projTautInclFLF Y hY F hF y).hom = tautologicalInclAtPoint Y hY F hF y := by
  rfl

/-- The dual of the tautological inclusion at a test point. -/
noncomputable def projTautDualMap
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    FiniteLocallyFreeSheaf.dual (F.pullback (stackProjTestPoint Y hY
        (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ⟶
      FiniteLocallyFreeSheaf.dual (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y) :=
  FiniteLocallyFreeSheaf.dualFunctor.map (projTautInclFLF Y hY F hF y).op

/-- The underlying module morphism of `projTautDualMap` is the monoidal-closed precomposition
with `projTautInclFLF`. -/
theorem projTautDualMap_hom
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (projTautDualMap Y hY F hF y).hom =
      (MonoidalClosed.pre (projTautInclFLF Y hY F hF y).hom).app (𝟙_ y.base.Modules) := by
  rfl

/-- The dual of the tautological inclusion at a test point is an epimorphism. -/
theorem projTautDualMap_epi
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    Epi (projTautDualMap Y hY F hF y).hom :=
  projTautDualMap_epi_aux
    (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
      (projectiveBundlePoint (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)))
    (stackProjTestSection Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).1
    (stackProjTestSection Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).2
    (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF
      (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))

end ProjTautDualMap

end HodgeAtoms.Stack
