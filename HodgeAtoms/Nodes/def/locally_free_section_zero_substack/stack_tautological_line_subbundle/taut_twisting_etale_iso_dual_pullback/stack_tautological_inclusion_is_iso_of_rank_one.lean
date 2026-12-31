module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison.degree_correction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Abstract helper: a six-fold composite of isomorphisms is an isomorphism. -/
private theorem isIso_comp6 {C : Type*} [Category* C] {A B D E F G H : C}
    (f₁ : A ⟶ B) (f₂ : B ⟶ D) (f₃ : D ⟶ E) (f₄ : E ⟶ F) (f₅ : F ⟶ G) (f₆ : G ⟶ H)
    (h₁ : IsIso f₁) (h₂ : IsIso f₂) (h₃ : IsIso f₃) (h₄ : IsIso f₄) (h₅ : IsIso f₅)
    (h₆ : IsIso f₆) :
    IsIso (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆) :=
  inferInstance

/-- The scheme tautological inclusion of a rank-one finite locally free sheaf is an isomorphism. -/
private theorem schemeIncl_isIso_of_rank_one {T : Scheme.{u}}
    (M : FiniteLocallyFreeSheaf T) (hr : ∀ t, M.rank t = 1) :
    IsIso (schemeTautologicalIncl M) := by
  let D := dualQuasicoherent M
  let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
  have hDomFLF : SheafOfModules.isInvertible _ ((FiniteLocallyFreeSheaf.pullback π).obj M.dual).obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
      ((FiniteLocallyFreeSheaf.pullback π).obj M.dual)).2 fun t => by
        rw [FiniteLocallyFreeSheaf.rank_pullback]
        change M.dual.rank (π.base t) = 1
        rw [FiniteLocallyFreeSheaf.rank_dual_apply]
        exact hr (π.base t)
  have hDomEq : ((FiniteLocallyFreeSheaf.pullback π).obj M.dual).obj =
      (Scheme.Modules.pullback π).obj D.obj :=
    FiniteLocallyFreeSheaf.pullback_obj_obj π M.dual
  have hDom : SheafOfModules.isInvertible _ ((Scheme.Modules.pullback π).obj D.obj) :=
    hDomEq ▸ hDomFLF
  have hCod : SheafOfModules.isInvertible _ (schemeTautologicalO1 D).obj :=
    (schemeTautologicalO1 D).property
  have hEpi : Epi (schemeQuasicoherentDegreeOneQuotient D) :=
    schemeTautologicalQuotient_epi D
  have hIsoQ0 : IsIso (schemeQuasicoherentDegreeOneQuotient D) :=
    Scheme.Modules.Hom.isIso_of_epi_of_isInvertible (schemeQuasicoherentDegreeOneQuotient D)
  obtain ⟨c0, hc0⟩ := schemeQuasicoherentDegreeOneQuotient_correction M
  have hIsoQ : IsIso (schemeDegreeOneQuotient M) :=
    hc0 ▸ IsIso.comp_isIso' hIsoQ0 c0.isIso_hom
  obtain ⟨j, Q, c, hj, hQf, hjdual⟩ := schemeTautologicalIncl_flf M
  have : IsIso Q.hom := IsIso.of_isIso_fac_left hQf
  have : IsIso Q := (ObjectProperty.isIso_hom_iff _).1 inferInstance
  let P := Scheme.Modules.projectiveBundle (dualQuasicoherent M).obj
  let dual := FiniteLocallyFreeSheaf.dualFunctor (X := P)
  have hD := (FiniteLocallyFreeSheaf.pullbackDualIso π M).isIso_hom
  have hQV : IsIso (dual.map j.op ≫ c.hom) := @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hD
    (inferInstanceAs (IsIso Q)) hjdual
  have hcancel : (dual.map j.op ≫ c.hom) ≫ c.inv = dual.map j.op :=
    (Category.assoc (dual.map j.op) c.hom c.inv).trans
      ((congrArg (dual.map j.op ≫ ·) c.hom_inv_id).trans (Category.comp_id _))
  have : IsIso (dual.map j.op) :=
    hcancel ▸ IsIso.comp_isIso' hQV c.isIso_inv
  have : dual.IsEquivalence :=
    (FiniteLocallyFreeSheaf.dualEquiv (X := P)).isEquivalence_inverse
  have : IsIso j.op := isIso_of_reflects_iso j.op dual
  have : IsIso j := isIso_of_op j
  have : IsIso j.hom := (ObjectProperty.isIso_hom_iff _).2 inferInstance
  rw [← hj]
  infer_instance

/-- At every test point of the projective bundle of a rank-one module, the tautological inclusion
at the point is an isomorphism. -/
private theorem inclAtPoint_isIso_of_rank_one {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F 1 hF)).X.toSchPseudofunctor.CoGrothendieck) :
    IsIso (tautologicalInclAtPoint Y hY F hF y) := by
  dsimp only [tautologicalInclAtPoint]
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F 1 hF
  let x := stackProjTestPoint Y hY F_et hF_et y
  let E := projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint x)
  have hE : ∀ t, E.rank t = 1 :=
    fun t => (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).1
      (projectiveBundleTestModule_isConstantRank hY F_et hF_et (projectiveBundlePoint x)) t
  have hsc : IsIso (schemeTautologicalIncl E) := schemeIncl_isIso_of_rank_one E hE
  refine isIso_comp6 _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)).isIso_hom
  · exact @Functor.map_isIso _ _ _ _ _ _ (Scheme.Modules.pullback _) (schemeTautologicalIncl E) hsc
  · exact NatIso.hom_app_isIso _ _
  · exact NatIso.hom_app_isIso _ _
  · exact NatIso.hom_app_isIso _ _
  · exact (ObjectProperty.isIso_hom_iff _).2
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).isIso_hom

/-- For a rank-one Cartesian finite locally free module on a Deligne–Mumford stack, the
tautological inclusion `𝒪(-1) ⟶ p^* F` on the big fppf site of its projective bundle is an
isomorphism. -/
theorem stackTautologicalInclusion_isIso_of_rank_one {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1) :
    IsIso (stackTautologicalInclusion Y hY F hF) := by
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F 1 hF
  refine Stacks.SheafOfModules.isIso_of_isIso_val_app (stackTautologicalInclusion Y hY F hF) fun z => ?_
  let x := stackProjTestPoint Y hY F_et hF_et z.unop
  let e₁ := @asIso _ _ _ _ (tautologicalInclAtPoint Y hY F hF z.unop)
    (inclAtPoint_isIso_of_rank_one Y hY F hF z.unop)
  have i₁ : IsIso ((tautologicalInclAtPoint Y hY F hF z.unop).val.app (op ⊤)) :=
    ⟨⟨e₁.inv.val.app (op ⊤),
      congrArg (fun φ => φ.val.app (op ⊤)) e₁.hom_inv_id,
      congrArg (fun φ => φ.val.app (op ⊤)) e₁.inv_hom_id⟩⟩
  let e₂ := (Scheme.Modules.pullbackId x.base).app (F.pullback x).obj
  have i₂ : IsIso (((Scheme.Modules.pullbackId x.base).inv.app (F.pullback x).obj).val.app (op ⊤)) :=
    ⟨⟨e₂.hom.val.app (op ⊤),
      congrArg (fun φ => φ.val.app (op ⊤)) e₂.inv_hom_id,
      congrArg (fun φ => φ.val.app (op ⊤)) e₂.hom_inv_id⟩⟩
  let e₃ := F.pullbackIso x
  have i₃ : IsIso ((F.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) :=
    ⟨⟨e₃.hom.app (op (Over.mk (𝟙 x))),
      congrArg (fun φ => φ.app (op (Over.mk (𝟙 x)))) e₃.inv_hom_id,
      congrArg (fun φ => φ.app (op (Over.mk (𝟙 x)))) e₃.hom_inv_id⟩⟩
  exact IsIso.comp_isIso' i₁ (IsIso.comp_isIso' i₂ i₃)

end HodgeAtoms.Stack
