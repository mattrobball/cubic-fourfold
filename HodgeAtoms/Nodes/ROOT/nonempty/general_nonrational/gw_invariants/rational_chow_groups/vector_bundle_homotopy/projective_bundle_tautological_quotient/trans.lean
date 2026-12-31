module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_id
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import StacksFrontier.AlgebraicGeometry.Modules.ExteriorGradedOpenSubspaceAlgebras
import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.ModuliMap
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.MixedDerivedTensor.SecondVariableOnSheaves

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance] CategoryTheory.uliftCategory

/-- Abstract helper: `trans (𝟙 y) = pullbackId` from naturality of a pointwise epimorphism. -/
private theorem quotTrans_id_of_epi {Z : StackInGroupoids.{u}}
    (pF : StackFiniteLocallyFreeModule Z)
    (Qobj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (π : ∀ y, pF.pullback y ⟶ Qobj y)
    (transQ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (Qobj y) ≅ Qobj y')
    (y : Z.toSchPseudofunctor.CoGrothendieck)
    (hcanc : ∀ {a b : (FiniteLocallyFreeSheaf.pullback (𝟙 y : y ⟶ y).base).obj (Qobj y) ⟶ Qobj y},
      (FiniteLocallyFreeSheaf.pullback (𝟙 y : y ⟶ y).base).map (π y) ≫ a =
        (FiniteLocallyFreeSheaf.pullback (𝟙 y : y ⟶ y).base).map (π y) ≫ b → a = b)
    (hpi : (FiniteLocallyFreeSheaf.pullback (𝟙 y : y ⟶ y).base).map (π y) ≫ (transQ (𝟙 y)).hom =
      (stackFiniteLocallyFree_trans pF (𝟙 y)).hom ≫ π y) :
    transQ (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (Qobj y) := by
  apply Iso.ext
  apply hcanc
  have hId := stackFiniteLocallyFree_trans_id pF y
  have hR := (FiniteLocallyFreeSheaf.pullbackId y.base).hom.naturality (π y)
  exact hpi.trans (by
    rw [show (stackFiniteLocallyFree_trans pF (𝟙 y)).hom =
      ((FiniteLocallyFreeSheaf.pullbackId y.base).app (pF.pullback y)).hom from
      congrArg Iso.hom hId]
    exact hR.symm)

/-- Abstract helper: `trans (f ≫ g)` cocycle law from naturality of a pointwise epimorphism. -/
private theorem quotTrans_comp_of_epi {Z : StackInGroupoids.{u}}
    (Eobj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (Etrans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (Eobj y) ≅ Eobj y')
    (Qobj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (π : ∀ y, Eobj y ⟶ Qobj y)
    (transQ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (Qobj y) ≅ Qobj y')
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y)
    (hComp : Etrans (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (Eobj y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (Etrans g)) ≪≫ Etrans f)
    (hcanc : ∀ {a b : (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).obj (Qobj y) ⟶ Qobj y''},
      (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).map (π y) ≫ a =
        (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).map (π y) ≫ b → a = b)
    (hpi_fg : (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).map (π y) ≫ (transQ (f ≫ g)).hom =
      (Etrans (f ≫ g)).hom ≫ π y'')
    (hpi_g : (FiniteLocallyFreeSheaf.pullback g.base).map (π y) ≫ (transQ g).hom =
      (Etrans g).hom ≫ π y')
    (hpi_f : (FiniteLocallyFreeSheaf.pullback f.base).map (π y') ≫ (transQ f).hom =
      (Etrans f).hom ≫ π y'') :
    transQ (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (Qobj y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (transQ g)) ≪≫ transQ f := by
  apply Iso.ext
  apply hcanc
  have hnatComp := (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.naturality (π y)
  calc (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).map (π y) ≫ (transQ (f ≫ g)).hom
      = (Etrans (f ≫ g)).hom ≫ π y'' := hpi_fg
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Eobj y) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (Etrans g).hom ≫
          (Etrans f).hom) ≫ π y'' := by
        rw [show (Etrans (f ≫ g)).hom =
          (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Eobj y) ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map (Etrans g).hom ≫
            (Etrans f).hom from by
          simpa only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
            Category.assoc] using congrArg Iso.hom hComp]
    _ = (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Eobj y) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (Etrans g).hom ≫
          (Etrans f).hom ≫ π y'' := by
        simp only [Category.assoc]
    _ = (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Eobj y) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (Etrans g).hom ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (π y') ≫ (transQ f).hom := by
        rw [← hpi_f]
    _ = (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Eobj y) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            ((Etrans g).hom ≫ π y') ≫ (transQ f).hom := by
        rw [← Functor.map_comp_assoc]
    _ = (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Eobj y) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            ((FiniteLocallyFreeSheaf.pullback g.base).map (π y) ≫ (transQ g).hom) ≫
          (transQ f).hom := by
        rw [← hpi_g]
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Eobj y) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            ((FiniteLocallyFreeSheaf.pullback g.base).map (π y))) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (transQ g).hom ≫ (transQ f).hom := by
        rw [Functor.map_comp, Category.assoc, Category.assoc]
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Eobj y) ≫
          (FiniteLocallyFreeSheaf.pullback g.base ⋙ FiniteLocallyFreeSheaf.pullback f.base).map
            (π y)) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (transQ g).hom ≫ (transQ f).hom := by
        rfl
    _ = ((FiniteLocallyFreeSheaf.pullback (f.base ≫ g.base)).map (π y) ≫
          (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Qobj y)) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (transQ g).hom ≫ (transQ f).hom := by
        rw [← hnatComp]
    _ = _ := by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
        rfl

section ProjTautQuot

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (F.pullback x).rank t = ρ)

/-- Abstract transition isomorphism for cokernels along a commuting square under pullback. -/
private noncomputable def cokernelTransIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    {L₁ E₁ : X.Modules} {L₂ E₂ : Y.Modules}
    (i₁ : L₁ ⟶ E₁) (i₂ : L₂ ⟶ E₂)
    (tL : (Scheme.Modules.pullback f).obj L₂ ≅ L₁)
    (tE : (Scheme.Modules.pullback f).obj E₂ ≅ E₁)
    (hsq : (Scheme.Modules.pullback f).map i₂ ≫ tE.hom = tL.hom ≫ i₁) :
    (Scheme.Modules.pullback f).obj (cokernel i₂) ≅ cokernel i₁ := by
  have hμ : (Scheme.Modules.pullback f).map i₂ ≫ (tE.hom ≫ cokernel.π i₁) = 0 := by
    rw [← Category.assoc, hsq, Category.assoc, cokernel.condition, Limits.comp_zero]
  have hsqInv : i₁ ≫ tE.inv = tL.inv ≫ (Scheme.Modules.pullback f).map i₂ := by
    have h1 := congrArg (fun m => tL.inv ≫ m ≫ tE.inv) hsq
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h1
    exact h1.symm
  have hν : i₁ ≫ (tE.inv ≫ (Scheme.Modules.pullback f).map (cokernel.π i₂)) = 0 := by
    rw [← Category.assoc, hsqInv, Category.assoc, ← Functor.map_comp, cokernel.condition,
      Functor.map_zero, Limits.comp_zero]
  let Piso := PreservesCokernel.iso (Scheme.Modules.pullback f) i₂
  have hν' : i₁ ≫ tE.inv ≫ (Scheme.Modules.pullback f).map (cokernel.π i₂) ≫ Piso.hom = 0 := by
    have h := congrArg (· ≫ Piso.hom) hν
    simpa only [Category.assoc, Limits.zero_comp] using h
  refine
    { hom := Piso.hom ≫ cokernel.desc ((Scheme.Modules.pullback f).map i₂)
        (tE.hom ≫ cokernel.π i₁) hμ
      inv := cokernel.desc i₁ (tE.inv ≫ (Scheme.Modules.pullback f).map (cokernel.π i₂) ≫
        Piso.hom) hν' ≫ Piso.inv
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [Category.assoc]
    have hmid : cokernel.desc ((Scheme.Modules.pullback f).map i₂) (tE.hom ≫ cokernel.π i₁) hμ ≫
        cokernel.desc i₁ (tE.inv ≫ (Scheme.Modules.pullback f).map (cokernel.π i₂) ≫ Piso.hom) hν' =
        𝟙 _ := by
      rw [← cancel_epi (cokernel.π ((Scheme.Modules.pullback f).map i₂))]
      rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, Category.comp_id,
        ← Category.assoc, Iso.hom_inv_id, Category.id_comp, PreservesCokernel.π_iso_hom]
    rw [← Category.assoc (cokernel.desc _ _ _), hmid, Category.id_comp, Iso.hom_inv_id]
  · rw [Category.assoc]
    rw [← cancel_epi (cokernel.π i₁)]
    rw [cokernel.π_desc_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp, Category.comp_id]

private theorem pullbackComp_inv_apply_congr {A B C : Scheme.{u}}
    {u u' : A ⟶ B} {v v' : B ⟶ C} (hu : u = u') (hv : v = v')
    (M : FiniteLocallyFreeSheaf C) (N : FiniteLocallyFreeSheaf B) (K : FiniteLocallyFreeSheaf A)
    (tG : (FiniteLocallyFreeSheaf.pullback v).obj M ⟶ N)
    (tF : (FiniteLocallyFreeSheaf.pullback u).obj N ⟶ K)
    (tG' : (FiniteLocallyFreeSheaf.pullback v').obj M ⟶ N)
    (tF' : (FiniteLocallyFreeSheaf.pullback u').obj N ⟶ K)
    (htG : HEq tG tG') (htF : HEq tF tF') :
    HEq ((FiniteLocallyFreeSheaf.pullbackComp u v).inv.app M ≫
          (FiniteLocallyFreeSheaf.pullback u).map tG ≫ tF)
        ((FiniteLocallyFreeSheaf.pullbackComp u' v').inv.app M ≫
          (FiniteLocallyFreeSheaf.pullback u').map tG' ≫ tF') := by
  cases hu; cases hv; cases htG; cases htF; rfl

private theorem eqToHom_cancel_left_three {C : Type*} [Category C] {A B D E G : C}
    (p : A = B) (t : A ⟶ D) (π : D ⟶ E) (q : E ⟶ G) :
    t ≫ π ≫ q = (eqToHom p ≫ (eqToHom p.symm ≫ t) ≫ π) ≫ q := by
  subst p; simp

private theorem cancel_mid_pair {C : Type*} [Category C] {A B D E G : C}
    (i : A ⟶ B) (bInv : B ⟶ D) (cInv : D ⟶ E) (cHom : E ⟶ D) (bHom : D ⟶ B)
    (q : B ⟶ G) (h1 : cInv ≫ cHom = 𝟙 D) (h2 : bInv ≫ bHom = 𝟙 B) :
    (i ≫ bInv ≫ cInv) ≫ cHom ≫ bHom ≫ q = i ≫ q := by
  simp only [Category.assoc, ← Category.assoc cInv cHom, h1, Category.id_comp,
    ← Category.assoc bInv bHom, h2]

private noncomputable def isoConjEqToHom {C : Type*} [Category C] {A B D : C}
    (p : B = A) (e : B ≅ D) : A ≅ D :=
  { hom := eqToHom p.symm ≫ e.hom
    inv := e.inv ≫ eqToHom p
    hom_inv_id := by subst p; simp
    inv_hom_id := by subst p; simp }

/-- Helper: the tautological line transition iso lifted to `Scheme.Modules`. -/
private noncomputable def projTautLineTransMod
    {y' y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    (Scheme.Modules.pullback f.base).obj
      (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).obj ≅
      (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y').obj :=
  isoConjEqToHom
    (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
      (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))
    ((ObjectProperty.ι _).mapIso
      (tautologicalLineTrans Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) f))

/-- Helper: the pullback bundle transition iso lifted to `Scheme.Modules`. -/
private noncomputable def projTautBundleTransMod
    {y' y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    (Scheme.Modules.pullback f.base).obj
      (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)).obj ≅
      (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y')).obj :=
  isoConjEqToHom
    (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
      (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)))
    ((ObjectProperty.ι _).mapIso
      (stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_pullback
          (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F) f))

/-- Helper: the base-change square for `projTautInclFLF` in `Scheme.Modules`. -/
private theorem projTautIncl_trans_mod
    {y' y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    (Scheme.Modules.pullback f.base).map (projTautInclFLF Y hY F hF y).hom ≫
        (projTautBundleTransMod Y hY F hF f).hom =
      (projTautLineTransMod Y hY F hF f).hom ≫ (projTautInclFLF Y hY F hF y').hom := by
  have h1 :
      (tautologicalLineTrans Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) f).hom.hom ≫
          (projTautInclFLF Y hY F hF y').hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫
          (Scheme.Modules.pullback f.base).map (projTautInclFLF Y hY F hF y).hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))).symm ≫
          (stackFiniteLocallyFree_trans
            (stackFiniteLocallyFree_pullback
              (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F) f).hom.hom := by
    have hBase := tautologicalInclAtPoint_baseChange Y hY F hF f
    have h2 := stackFiniteLocallyFree_trans_pullback
      (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F f
    rw [projTautInclFLF_hom, projTautInclFLF_hom, h2]
    exact hBase
  exact Stacks.CategoryTheory.eq_eqToHom_comp_of _ _ _ h1.symm

/-- The transition isomorphism of the tautological quotient along a test-point arrow. -/
noncomputable def projTautQuotTrans (hρ : 1 ≤ ρ)
    {y' y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    (FiniteLocallyFreeSheaf.pullback f.base).obj (projTautQuotObj Y hY F hF hρ y) ≅
      projTautQuotObj Y hY F hF hρ y' :=
  let cIso := cokernelTransIso f.base (projTautInclFLF Y hY F hF y').hom
    (projTautInclFLF Y hY F hF y).hom
    (projTautLineTransMod Y hY F hF f)
    (projTautBundleTransMod Y hY F hF f)
    (projTautIncl_trans_mod Y hY F hF f)
  let fullIso := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
    (projTautQuotObj Y hY F hF hρ y)) ≪≫
    (Scheme.Modules.pullback f.base).mapIso (eqToIso (projTautQuotObj_obj Y hY F hF hρ y)) ≪≫
    cIso ≪≫
    eqToIso (projTautQuotObj_obj Y hY F hF hρ y').symm
  { hom := ObjectProperty.homMk fullIso.hom
    inv := ObjectProperty.homMk fullIso.inv
    hom_inv_id := by apply ObjectProperty.hom_ext; exact fullIso.hom_inv_id
    inv_hom_id := by apply ObjectProperty.hom_ext; exact fullIso.inv_hom_id }

/-- The quotient map at a test point is compatible with transitions. -/
theorem projTautQuotπ_trans (hρ : 1 ≤ ρ)
    {y' y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    (stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_pullback
          (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F) f).hom.hom ≫
        (projTautQuotπ Y hY F hF hρ y').hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))) ≫
        (Scheme.Modules.pullback f.base).map (projTautQuotπ Y hY F hF hρ y).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (projTautQuotObj Y hY F hF hρ y)).symm ≫
        (projTautQuotTrans Y hY F hF hρ f).hom.hom := by
  let eF := FiniteLocallyFreeSheaf.pullback_obj_obj f.base
    (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))
  let eQ := FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projTautQuotObj Y hY F hF hρ y)
  let cIso := cokernelTransIso f.base (projTautInclFLF Y hY F hF y').hom
    (projTautInclFLF Y hY F hF y).hom
    (projTautLineTransMod Y hY F hF f)
    (projTautBundleTransMod Y hY F hF f)
    (projTautIncl_trans_mod Y hY F hF f)
  have hRHS : eqToHom eQ.symm ≫ (projTautQuotTrans Y hY F hF hρ f).hom.hom =
      (Scheme.Modules.pullback f.base).map (eqToHom (projTautQuotObj_obj Y hY F hF hρ y)) ≫
        cIso.hom ≫ eqToHom (projTautQuotObj_obj Y hY F hF hρ y').symm := by
    rw [projTautQuotTrans]
    simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ObjectProperty.homMk_hom]
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [hRHS, projTautQuotπ_hom Y hY F hF hρ y', projTautQuotπ_hom Y hY F hF hρ y]
  have hcancelMap :
      (Scheme.Modules.pullback f.base).map
        (cokernel.π (projTautInclFLF Y hY F hF y).hom ≫
          eqToHom (projTautQuotObj_obj Y hY F hF hρ y).symm) ≫
      (Scheme.Modules.pullback f.base).map (eqToHom (projTautQuotObj_obj Y hY F hF hρ y)) =
      (Scheme.Modules.pullback f.base).map (cokernel.π (projTautInclFLF Y hY F hF y).hom) := by
    rw [← Functor.map_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← Category.assoc ((Scheme.Modules.pullback f.base).map
      (cokernel.π (projTautInclFLF Y hY F hF y).hom ≫ _)), hcancelMap]
  have hcIso_hom : cIso.hom =
      (PreservesCokernel.iso (Scheme.Modules.pullback f.base)
          (projTautInclFLF Y hY F hF y).hom ≪≫
        cokernel.mapIso ((Scheme.Modules.pullback f.base).map
            (projTautInclFLF Y hY F hF y).hom)
          (projTautInclFLF Y hY F hF y').hom
          (projTautLineTransMod Y hY F hF f)
          (projTautBundleTransMod Y hY F hF f)
          (projTautIncl_trans_mod Y hY F hF f)).hom := rfl
  rw [← Category.assoc ((Scheme.Modules.pullback f.base).map (cokernel.π _)), hcIso_hom,
    Stacks.CategoryTheory.Limits.map_cokernelπ_comp_preservesCokernelIso_trans_cokernelMapIso]
  rw [← Category.assoc (eqToHom eF)]
  rw [show (projTautBundleTransMod Y hY F hF f).hom =
      eqToHom eF.symm ≫ (stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_pullback
          (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F) f).hom.hom from rfl]
  exact eqToHom_cancel_left_three eF _ _ _

/-- Helper: cancelling an epimorphism on the left of `projTautQuotTrans`. -/
private theorem eq_of_projTautQuotπ_comp {hρ : 1 ≤ ρ}
    {y' y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y)
    {a b : (FiniteLocallyFreeSheaf.pullback f.base).obj (projTautQuotObj Y hY F hF hρ y) ⟶
      projTautQuotObj Y hY F hF hρ y'}
    (h : (FiniteLocallyFreeSheaf.pullback f.base).map (projTautQuotπ Y hY F hF hρ y) ≫ a =
      (FiniteLocallyFreeSheaf.pullback f.base).map (projTautQuotπ Y hY F hF hρ y) ≫ b) :
    a = b := by
  have hpiEpi : Epi (projTautQuotπ Y hY F hF hρ y).hom :=
    (projTautSchemeShortExact Y hY F hF hρ y).epi_g
  have hmapEpi : Epi ((Scheme.Modules.pullback f.base).map (projTautQuotπ Y hY F hF hρ y).hom) :=
    @schemeModulesPullback_map_epi _ _ f.base _ _ (projTautQuotπ Y hY F hF hρ y).hom hpiEpi
  apply ObjectProperty.hom_ext
  have hhom : ((FiniteLocallyFreeSheaf.pullback f.base).map (projTautQuotπ Y hY F hF hρ y)).hom ≫
      a.hom = ((FiniteLocallyFreeSheaf.pullback f.base).map (projTautQuotπ Y hY F hF hρ y)).hom ≫
      b.hom := congrArg (fun m => m.hom) h
  have hmap : ((FiniteLocallyFreeSheaf.pullback f.base).map (projTautQuotπ Y hY F hF hρ y)).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base _) ≫
      (Scheme.Modules.pullback f.base).map (projTautQuotπ Y hY F hF hρ y).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base _).symm :=
    FiniteLocallyFreeSheaf.pullback_map_hom f.base (projTautQuotπ Y hY F hF hρ y)
  rw [hmap] at hhom
  have hepi : Epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
      (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))) ≫
      (Scheme.Modules.pullback f.base).map (projTautQuotπ Y hY F hF hρ y).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        (projTautQuotObj Y hY F hF hρ y)).symm) :=
    epi_comp' (IsIso.epi_of_iso _) (epi_comp' hmapEpi (IsIso.epi_of_iso _))
  exact (cancel_epi _).1 hhom

/-- The transition isomorphism of the tautological quotient along an identity is the
identity-pullback comparison. -/
theorem projTautQuotTrans_id (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    projTautQuotTrans Y hY F hF hρ (𝟙 y) =
      (FiniteLocallyFreeSheaf.pullbackId y.base).app (projTautQuotObj Y hY F hF hρ y) := by
  let pF := stackFiniteLocallyFree_pullback
    (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F
  let idY : y ⟶ y := 𝟙 y
  exact quotTrans_id_of_epi pF
    (projTautQuotObj Y hY F hF hρ)
    (projTautQuotπ Y hY F hF hρ)
    (fun f => projTautQuotTrans Y hY F hF hρ f)
    y
    (eq_of_projTautQuotπ_comp Y hY F hF idY)
    (by
      apply ObjectProperty.hom_ext
      have hL : ((FiniteLocallyFreeSheaf.pullback idY.base).map
          (projTautQuotπ Y hY F hF hρ y)).hom =
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj idY.base
            (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))) ≫
          (Scheme.Modules.pullback idY.base).map (projTautQuotπ Y hY F hF hρ y).hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj idY.base
            (projTautQuotObj Y hY F hF hρ y)).symm :=
        FiniteLocallyFreeSheaf.pullback_map_hom idY.base
          (projTautQuotπ Y hY F hF hρ y)
      change ((FiniteLocallyFreeSheaf.pullback idY.base).map
          (projTautQuotπ Y hY F hF hρ y)).hom ≫
          (projTautQuotTrans Y hY F hF hρ idY).hom.hom =
        (stackFiniteLocallyFree_trans
          (stackFiniteLocallyFree_pullback
            (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F) idY).hom.hom ≫
          (projTautQuotπ Y hY F hF hρ y).hom
      rw [hL, Category.assoc, Category.assoc]
      exact (projTautQuotπ_trans Y hY F hF hρ idY).symm)

/-- Abstract helper: `trans (f ≫ g)` cocycle law for a quotient of `p^* F`. -/
private theorem quotTrans_comp_of_epi_map {Z Yb : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z Yb) (F : StackFiniteLocallyFreeModule Yb)
    (Qobj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (π : ∀ y, F.pullback ((Pseudofunctor.CoGrothendieck.map p).obj y) ⟶ Qobj y)
    (transQ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (Qobj y) ≅ Qobj y')
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y)
    (hcanc : ∀ {a b : (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).obj (Qobj y) ⟶ Qobj y''},
      (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).map (π y) ≫ a =
        (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).map (π y) ≫ b → a = b)
    (hpi : ∀ {a b : Z.toSchPseudofunctor.CoGrothendieck} (u : a ⟶ b),
      (FiniteLocallyFreeSheaf.pullback u.base).map (π b) ≫ (transQ u).hom =
        (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map p).map u)).hom ≫ π a) :
    transQ (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (Qobj y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (transQ g)) ≪≫ transQ f := by
  let P := Pseudofunctor.CoGrothendieck.map p
  have hComp : (stackFiniteLocallyFree_trans F (P.map f ≫ P.map g)).hom =
      (FiniteLocallyFreeSheaf.pullbackComp (P.map f).base (P.map g).base).inv.app
          (F.pullback (P.obj y)) ≫
        (FiniteLocallyFreeSheaf.pullback (P.map f).base).map
          (stackFiniteLocallyFree_trans F (P.map g)).hom ≫
        (stackFiniteLocallyFree_trans F (P.map f)).hom := by
    have h := congrArg Iso.hom (stackFiniteLocallyFree_trans_comp F (P.map f) (P.map g))
    simpa only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
      Category.assoc] using h
  have hpi_fg :
      (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).map (π y) ≫ (transQ (f ≫ g)).hom =
      (stackFiniteLocallyFree_trans F (P.map f ≫ P.map g)).hom ≫ π y'' := by
    have h := hpi (f ≫ g)
    have htrans_eq : ∀ {a b : Yb.toSchPseudofunctor.CoGrothendieck} {u v : a ⟶ b}
        (huv : u = v) {Q : FiniteLocallyFreeSheaf a.base} (q : F.pullback a ⟶ Q),
        (stackFiniteLocallyFree_trans F u).hom ≫ q =
          eqToHom (congrArg (fun w =>
              (FiniteLocallyFreeSheaf.pullback w.base).obj (F.pullback b)) huv) ≫
            (stackFiniteLocallyFree_trans F v).hom ≫ q := by
      intro _ _ _ _ huv _ _; cases huv; simp
    have h1 := htrans_eq (P.map_comp f g) (π y'')
    exact h.trans (h1.trans ((congrArg (· ≫ _)
      (eqToHom_refl ((FiniteLocallyFreeSheaf.pullback (f ≫ g).base).obj (F.pullback (P.obj y))) rfl)).trans
      (Category.id_comp _)))
  apply Iso.ext
  apply hcanc
  have hnatComp := (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.naturality (π y)
  have hbase_f : (P.map f).base = f.base := rfl
  have hbase_g : (P.map g).base = g.base := rfl
  have hComp' : (stackFiniteLocallyFree_trans F (P.map f ≫ P.map g)).hom =
      (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (F.pullback (P.obj y)) ≫
        (FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans F (P.map g)).hom ≫
        (stackFiniteLocallyFree_trans F (P.map f)).hom :=
    hComp.trans (eq_of_heq (pullbackComp_inv_apply_congr hbase_f hbase_g _ _ _ _ _ _ _
      HEq.rfl HEq.rfl))
  refine (hpi_fg.trans (congrArg (· ≫ π y'') hComp')).trans ?_
  have hAssocLHS :
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (F.pullback (P.obj y)) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            (stackFiniteLocallyFree_trans F (P.map g)).hom ≫
          (stackFiniteLocallyFree_trans F (P.map f)).hom) ≫ π y'' =
        (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (F.pullback (P.obj y)) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            (stackFiniteLocallyFree_trans F (P.map g)).hom ≫
          (stackFiniteLocallyFree_trans F (P.map f)).hom ≫ π y'' :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  have hSq := (Stacks.Cohomology.MixedDerivedTensor.eq_of_three_squares
    hnatComp
    (((FiniteLocallyFreeSheaf.pullback f.base).map_comp _ _).symm.trans
      ((congrArg (FiniteLocallyFreeSheaf.pullback f.base).map (hpi g)).trans
        ((FiniteLocallyFreeSheaf.pullback f.base).map_comp _ _)))
    (hpi f)).symm
  have hRHS :
      (FiniteLocallyFreeSheaf.pullback (f.base ≫ g.base)).map (π y) ≫
          (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (Qobj y) ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (transQ g).hom ≫ (transQ f).hom =
        (FiniteLocallyFreeSheaf.pullback (f.base ≫ g.base)).map (π y) ≫
          (((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (Qobj y) ≪≫
            (FiniteLocallyFreeSheaf.pullback f.base).mapIso (transQ g)) ≪≫
            transQ f).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  exact (hAssocLHS.trans hSq).trans hRHS

/-- The transition isomorphism of the tautological quotient along a composite is the
composite of the transition isomorphisms. -/
theorem projTautQuotTrans_comp (hρ : 1 ≤ ρ)
    {y'' y' y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck}
    (f : y'' ⟶ y') (g : y' ⟶ y) :
    projTautQuotTrans Y hY F hF hρ (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app
          (projTautQuotObj Y hY F hF hρ y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          (projTautQuotTrans Y hY F hF hρ g)) ≪≫
        projTautQuotTrans Y hY F hF hρ f := by
  exact quotTrans_comp_of_epi_map
    (Z := (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (Yb := Y.X)
    (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left
    F
    (projTautQuotObj Y hY F hF hρ)
    (projTautQuotπ Y hY F hF hρ)
    (fun u => projTautQuotTrans Y hY F hF hρ u)
    f g
    (eq_of_projTautQuotπ_comp Y hY F hF (f ≫ g))
    (fun {a b} (u : a ⟶ b) => by
      have h : (FiniteLocallyFreeSheaf.pullback u.base).map
          (projTautQuotπ Y hY F hF hρ b) ≫ (projTautQuotTrans Y hY F hF hρ u).hom =
          (stackFiniteLocallyFree_trans
            (stackFiniteLocallyFree_pullback
              (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F) u).hom ≫
            projTautQuotπ Y hY F hF hρ a := by
        apply ObjectProperty.hom_ext
        have hL : ((FiniteLocallyFreeSheaf.pullback u.base).map
            (projTautQuotπ Y hY F hF hρ b)).hom =
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj u.base
              (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) b))) ≫
            (Scheme.Modules.pullback u.base).map
              (projTautQuotπ Y hY F hF hρ b).hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj u.base
              (projTautQuotObj Y hY F hF hρ b)).symm :=
          FiniteLocallyFreeSheaf.pullback_map_hom u.base
            (projTautQuotπ Y hY F hF hρ b)
        change ((FiniteLocallyFreeSheaf.pullback u.base).map
            (projTautQuotπ Y hY F hF hρ b)).hom ≫
            (projTautQuotTrans Y hY F hF hρ u).hom.hom =
          (stackFiniteLocallyFree_trans
            (stackFiniteLocallyFree_pullback
              (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F) u).hom.hom ≫
            (projTautQuotπ Y hY F hF hρ a).hom
        rw [hL, Category.assoc, Category.assoc]
        exact (projTautQuotπ_trans Y hY F hF hρ u).symm
      have hpb := stackFiniteLocallyFree_trans_pullback
        (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F u
      have hpb' : (stackFiniteLocallyFree_trans
          (stackFiniteLocallyFree_pullback
            (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F) u).hom =
          (stackFiniteLocallyFree_trans F
            ((Pseudofunctor.CoGrothendieck.map
              (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map u)).hom :=
        congrArg Iso.hom hpb
      rw [hpb'] at h
      exact h)


end ProjTautQuot

end HodgeAtoms.Stack
