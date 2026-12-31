module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.presentation_square_cochain_compat_double
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.compat_square_quasi_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.two_term_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift
import Mathlib.Algebra.Homology.Double
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- In degree `-1`, the isomorphism from the two-term double complex to a supported complex
intertwines the termwise linearization of the supported complex with the all-degrees
linearization of the two-term presentation. -/
theorem equivariantPresentation_intertwine_neg_one
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hT : IsDeligneMumford (tripDom (G := G) X.toBase))
    (K : DerivedCategory (DifferentialStackModules X.X))
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _))
    (B : EquivariantVectorBundlePresentation hX act hGX hT K desc)
    (ewit : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
      (i₀ := -1) (i₁ := 0) (B.complex.d (-1) 0) (by decide)) ≅ K)
    (Lterm : EquivariantTwoTermLinearization S G hX act K
      (RingedSiteGlobalTwoTermPresentation.mk
        (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
        (B.locallyFree (-1)) (B.locallyFree 0) ewit) hGX)
    (g : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (B.complex.d (-1) 0) (by decide) ⟶ B.complex)
    (hgneg : g.f (-1) =
      eqToHom (cochainDoubleFunctor_obj_X_left (-1)
        (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)))
    (hln : Lterm.linNeg = B.lin (-1)) :
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
        (g.f (-1)) ≫ (B.lin (-1)).lin.hom =
      (twoTermDoubleLinearization hX Lterm (-1)).lin.hom ≫
        (dmModulePullback act.smul hX hGX).map (g.f (-1)) := by
  have hAmap :
      (dmModulePullback act.smul hX hGX).map
          (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)).symm) ≫
        (dmModulePullback act.smul hX hGX).map
          (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) =
        𝟙 ((dmModulePullback act.smul hX hGX).obj (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).neg) := by
    rw [← Functor.map_comp, eqToHom_trans,
      show (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)).symm.trans
          (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)) = rfl from
        Subsingleton.elim _ _, eqToHom_refl]
    exact CategoryTheory.Functor.map_id _ _
  calc (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
          (g.f (-1)) ≫ (B.lin (-1)).lin.hom
        = (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) ≫
          (B.lin (-1)).lin.hom := by rw [hgneg]
      _ = (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) ≫
          Lterm.linNeg.lin.hom :=
        (congrArg (fun l => (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) ≫
          l.lin.hom) hln).symm
      _ = ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) ≫
          Lterm.linNeg.lin.hom ≫
          (dmModulePullback act.smul hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)).symm)) ≫
          (dmModulePullback act.smul hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) := by
        simp only [Category.assoc, hAmap]
        rw [CategoryTheory.Category.comp_id Lterm.linNeg.lin.hom]
      _ = (twoTermDoubleLinearization hX Lterm (-1)).lin.hom ≫
          (dmModulePullback act.smul hX hGX).map (g.f (-1)) := by
        rw [hgneg]
        exact (congrArg (fun x => x ≫ (dmModulePullback act.smul hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))))
          (twoTermDoubleLinearization_lin_hom_neg_one hX Lterm)).symm

/-- In degree `0`, the isomorphism from the two-term double complex to a supported complex
intertwines the termwise linearization of the supported complex with the all-degrees
linearization of the two-term presentation. -/
theorem equivariantPresentation_intertwine_sub_one
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hT : IsDeligneMumford (tripDom (G := G) X.toBase))
    (K : DerivedCategory (DifferentialStackModules X.X))
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _))
    (B : EquivariantVectorBundlePresentation hX act hGX hT K desc)
    (ewit : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
      (i₀ := -1) (i₁ := 0) (B.complex.d (-1) 0) (by decide)) ≅ K)
    (Lterm : EquivariantTwoTermLinearization S G hX act K
      (RingedSiteGlobalTwoTermPresentation.mk
        (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
        (B.locallyFree (-1)) (B.locallyFree 0) ewit) hGX)
    (g : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (B.complex.d (-1) 0) (by decide) ⟶ B.complex)
    (hgzero : g.f 0 =
      eqToHom (cochainDoubleFunctor_obj_X_right (-1)
        (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)))
    (hln0 : Lterm.linZero = B.lin 0) :
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
        (g.f ((-1 : ℤ) + 1)) ≫ (B.lin ((-1 : ℤ) + 1)).lin.hom =
      (twoTermDoubleLinearization hX Lterm ((-1 : ℤ) + 1)).lin.hom ≫
        (dmModulePullback act.smul hX hGX).map (g.f ((-1 : ℤ) + 1)) := by
  have hg1 : g.f ((-1 : ℤ) + 1) =
      eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)) :=
    hgzero
  have hAmap :
      (dmModulePullback act.smul hX hGX).map
          (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)).symm) ≫
        (dmModulePullback act.smul hX hGX).map
          (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) =
        𝟙 ((dmModulePullback act.smul hX hGX).obj (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).zero) := by
    rw [← Functor.map_comp, eqToHom_trans,
      show (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)).symm.trans
          (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)) = rfl from
        Subsingleton.elim _ _, eqToHom_refl]
    exact CategoryTheory.Functor.map_id _ _
  calc (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
          (g.f ((-1 : ℤ) + 1)) ≫ (B.lin ((-1 : ℤ) + 1)).lin.hom
        = (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) ≫
          (B.lin ((-1 : ℤ) + 1)).lin.hom := by rw [hg1]
      _ = (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) ≫
          Lterm.linZero.lin.hom :=
        (congrArg (fun l => (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) ≫
          l.lin.hom) hln0).symm
      _ = ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) ≫
          Lterm.linZero.lin.hom ≫
          (dmModulePullback act.smul hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential)).symm)) ≫
          (dmModulePullback act.smul hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))) := by
        simp only [Category.assoc, hAmap]
        rw [CategoryTheory.Category.comp_id Lterm.linZero.lin.hom]
      _ = (twoTermDoubleLinearization hX Lterm ((-1 : ℤ) + 1)).lin.hom ≫
          (dmModulePullback act.smul hX hGX).map (g.f ((-1 : ℤ) + 1)) := by
        rw [hg1]
        exact (congrArg (fun x => x ≫ (dmModulePullback act.smul hX hGX).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk (RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
          (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
          (B.locallyFree (-1)) (B.locallyFree 0) ewit).differential))))
          (twoTermDoubleLinearization_lin_hom_sub_one hX Lterm)).symm

/-- From an equivariant vector-bundle presentation whose complex is supported in degrees
`-1` and `0`, the two-term presentation built from its terms in those degrees, with its
termwise linearizations, satisfies the presentation square. -/
theorem equivariantPresentation_of_supported
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hT : IsDeligneMumford (tripDom (G := G) X.toBase))
    (K : DerivedCategory (DifferentialStackModules X.X))
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _))
    (B : EquivariantVectorBundlePresentation hX act hGX hT K desc)
    (hs : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → Limits.IsZero (B.complex.X n))
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) act.smul) :
    ∃ e : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
          (i₀ := -1) (i₁ := 0) (B.complex.d (-1) 0) (by decide)) ≅ K,
      let A : GlobalTwoTermPresentation X.X hX K := RingedSiteGlobalTwoTermPresentation.mk (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
        (B.locallyFree (-1)) (B.locallyFree 0) e
      let L : EquivariantTwoTermLinearization S G hX act K A hGX :=
        ⟨hT, by exact B.lin (-1), by exact B.lin 0, by have h := B.diff_equivariant (-1); rw [show (-1:ℤ) + 1 = 0 from rfl] at h; exact h⟩
      L.PresentationSquare S G hX (smallEtaleHasDerivedCategory _) desc := by
  have hout : ∀ j : ℤ, (ComplexShape.up ℤ).Rel 0 j →
      (𝟙 (B.complex.X 0)) ≫ B.complex.d 0 j = 0 := by
    intro j hj
    change (0 : ℤ) + 1 = j at hj
    have hz : B.complex.d 0 j = 0 := (hs j (by omega) (by omega)).eq_of_tgt _ _
    simp [hz]
  have hcomm : (𝟙 (B.complex.X (-1))) ≫ B.complex.d (-1) 0 =
      B.complex.d (-1) 0 ≫ (𝟙 (B.complex.X 0)) := by simp
  let g : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        (B.complex.d (-1) 0) (by decide) ⟶ B.complex :=
    HomologicalComplex.mkHomFromDouble (K := B.complex) (by decide) (by decide)
      (𝟙 (B.complex.X (-1))) (𝟙 (B.complex.X 0)) hcomm hout
  haveI : ∀ j : ℤ, IsIso (g.f j) := by
    intro j
    by_cases h0 : j = -1
    · subst h0
      dsimp only [g]
      rw [HomologicalComplex.mkHomFromDouble_f₀]
      infer_instance
    · by_cases h1 : j = 0
      · subst h1
        dsimp only [g]
        rw [HomologicalComplex.mkHomFromDouble_f₁]
        infer_instance
      · have he : g.f j =
            ((HomologicalComplex.isZero_double_X (B.complex.d (-1) 0) (by decide) j h0 h1).iso
              (hs j h0 h1)).hom :=
          (HomologicalComplex.isZero_double_X (B.complex.d (-1) 0) (by decide) j h0 h1).eq_of_src _ _
        rw [he]
        infer_instance
  haveI := HomologicalComplex.Hom.isIso_of_components g
  let ciso : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        (B.complex.d (-1) 0) (by decide) ≅ B.complex := asIso g
  let ewit : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) (B.complex.d (-1) 0) (by decide)) ≅ K :=
    DerivedCategory.Q.mapIso ciso ≪≫ B.iso
  refine ⟨ewit, ?_⟩
  let Apres : GlobalTwoTermPresentation X.X hX K :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
      (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
      (B.locallyFree (-1)) (B.locallyFree 0) ewit
  let Lterm : EquivariantTwoTermLinearization S G hX act K Apres hGX :=
    ⟨hT, B.lin (-1), B.lin 0, by
      have h := B.diff_equivariant (-1)
      rw [show (-1 : ℤ) + 1 = 0 from rfl] at h
      exact h⟩
  have hiso : ewit.hom = DerivedCategory.Q.map g ≫ B.iso.hom := by
    show ((DerivedCategory.Q.mapIso ciso) ≪≫ B.iso).hom = _
    rw [Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  have hgneg : g.f (-1) =
      eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk Apres.differential)) := by
    dsimp only [g]
    rw [HomologicalComplex.mkHomFromDouble_f₀]
    simp only [Category.comp_id]
    rfl
  have hgzero : g.f 0 =
      eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk Apres.differential)) := by
    dsimp only [g]
    rw [HomologicalComplex.mkHomFromDouble_f₁]
    simp only [Category.comp_id]
    rfl
  have hln : Lterm.linNeg = B.lin (-1) := rfl
  have hln0 : Lterm.linZero = B.lin 0 := rfl
  letI : (dmModulePullback act.smul hX hGX).Additive := by
    unfold dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing (groupSchemeActionProduct G X).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism act.smul hX hGX)).choose
  have he_equiv : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X.X, X.toBase⟩) hX hGX).map
          (g.f n) ≫ (B.lin n).lin.hom =
        (twoTermDoubleLinearization hX Lterm n).lin.hom ≫
          (dmModulePullback act.smul hX hGX).map (g.f n) := by
    intro n
    by_cases hn : n = -1
    · subst hn
      exact equivariantPresentation_intertwine_neg_one hX act hGX hT K desc B ewit Lterm g
        hgneg hln
    · by_cases hn0 : n = 0
      · subst hn0
        exact equivariantPresentation_intertwine_sub_one hX act hGX hT K desc B ewit Lterm g
          hgzero hln0
      · exact (Functor.map_isZero _ (hs n hn hn0)).eq_of_tgt _ _
  have hcompat : CochainPresentationCompatSquare hX act hGX hT desc
      ((cochainDoubleFunctor (DifferentialStackModules X.X) (-1)).obj
        (Arrow.mk Apres.differential))
      (twoTermDoubleLinearization hX Lterm)
      (twoTermDoubleLinearization_diff_eq hX Lterm) ewit :=
    cochainPresentationCompatSquare_of_quasiIso_backward hX act hGX hT desc
      (twoTermDoubleLinearization hX Lterm)
      (twoTermDoubleLinearization_diff_eq hX Lterm)
      B.lin B.diff_equivariant g he_equiv ewit B.iso hiso hf B.compatible
  exact (presentationSquare_iff_cochainPresentationCompatSquare_double hX Lterm
    (smallEtaleHasDerivedCategory _) desc).mpr hcompat

end HodgeAtoms
