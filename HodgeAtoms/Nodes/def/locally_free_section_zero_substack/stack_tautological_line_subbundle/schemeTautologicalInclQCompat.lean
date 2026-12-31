module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation3 (prettyPrint := false) "δ[" A ", " B "] " f:max =>
  (ObjectProperty.homMk ((MonoidalClosed.pre
      (InducedCategory.Hom.hom (show A ⟶ B from f))).app (𝟙_ _)) :
    FiniteLocallyFreeSheaf.dual B ⟶ FiniteLocallyFreeSheaf.dual A)

/-- Compatibility of the finite locally free degree-one quotients under base change of scheme
projective bundles. -/
theorem schemeTautologicalInclQCompat {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    let eD := dualPullbackIsoOfIso g E E' e
    let F := @Scheme.Modules.projectiveBundleMap.{u} T T' g
      (dualQuasicoherent E).obj (dualQuasicoherent E').obj
      (dualQuasicoherent E).property (dualQuasicoherent E').property
      eD.hom (IsIso.epi_of_iso eD.hom)
    let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T'.Modules)
    ∀ (hsq : F ≫ π = π' ≫ g),
    let O1 := schemeTautologicalO1 (dualQuasicoherent E)
    let O1' := schemeTautologicalO1 (dualQuasicoherent E')
    ∀ (φ : (InvertibleSheaf.pullback F).obj O1 ≅ O1'),
      (Scheme.Modules.pullbackComp π' g).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hsq.symm).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackComp F π).inv.app E.dual.obj ≫
          (Scheme.Modules.pullback F).map (schemeDegreeOneQuotient E) ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj F O1).symm ≫ φ.hom.hom =
        (Scheme.Modules.pullback π').map eD.hom ≫ schemeDegreeOneQuotient E' →
    ∀ (h₃ : (FiniteLocallyFreeSheaf.pullback F).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) =
        (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback F).obj O1)),
      let Q : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶
          (InvertibleSheaf.toFiniteLocallyFree _).obj O1 :=
        ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
          schemeDegreeOneQuotient E)
      let Q' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶
          (InvertibleSheaf.toFiniteLocallyFree _).obj O1' :=
        ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual) ≫
          schemeDegreeOneQuotient E')
      let ψ : (FiniteLocallyFreeSheaf.pullback F).obj
            ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) ≅
          (InvertibleSheaf.toFiniteLocallyFree _).obj O1' :=
        eqToIso h₃ ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso φ
      let edh : (FiniteLocallyFreeSheaf.pullback g).obj E.dual ⟶ E'.dual :=
        (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
          δ[E', (FiniteLocallyFreeSheaf.pullback g).obj E] e.inv
      let qd := eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E.dual) hsq)
      (FiniteLocallyFreeSheaf.pullback F).map Q ≫ ψ.hom =
        (FiniteLocallyFreeSheaf.pullbackComp F π).hom.app E.dual ≫ qd.hom ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app E.dual ≫
          (FiniteLocallyFreeSheaf.pullback π').map edh ≫ Q' := by
  intro eD F π π' hsq O1 O1' φ hφ h₃ Q Q' ψ edh qd
  have hQh : Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
      schemeDegreeOneQuotient E := rfl
  have hQh' : Q'.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual) ≫
      schemeDegreeOneQuotient E' := rfl
  have ehom : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (h : A = B),
      (eqToHom h).hom = eqToHom (congrArg (fun W : FiniteLocallyFreeSheaf Z => W.obj) h) := by
    intro Z A B h
    subst h
    rfl
  have hed : eD.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≫
      edh.hom := by
    rw [dualPullbackIsoOfIso_hom]
    rfl
  have pc : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (A : FiniteLocallyFreeSheaf Z),
      ((FiniteLocallyFreeSheaf.pullbackComp f g).hom.app A).hom =
        eqToHom (show ((FiniteLocallyFreeSheaf.pullback f).obj
              ((FiniteLocallyFreeSheaf.pullback g).obj A)).obj =
            (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj A.obj) by
          simp only [FiniteLocallyFreeSheaf.pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackComp f g).hom.app A.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g) A).symm := by
    intro X Y Z f g A
    rw [← cancel_epi ((FiniteLocallyFreeSheaf.pullbackComp f g).inv.app A).hom,
      ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app]
    simp only [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_app_assoc,
      eqToHom_trans]
    rfl
  have hφ' : (Scheme.Modules.pullback π').map edh.hom ≫ schemeDegreeOneQuotient E' =
      eqToHom (by simp only [FiniteLocallyFreeSheaf.pullback_obj_obj, Functor.comp_obj]) ≫
        (Scheme.Modules.pullbackComp π' g).hom.app E.dual.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app E.dual.obj ≫
        (Scheme.Modules.pullbackComp F π).inv.app E.dual.obj ≫
        (Scheme.Modules.pullback F).map (schemeDegreeOneQuotient E) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj F O1).symm ≫ φ.hom.hom := by
    rw [hφ, hed, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    pc, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, qd, eqToIso.hom, ehom, hQh, hQh', ψ,
    Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [hφ']
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_app_assoc,
    Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, Iso.hom_inv_id_app_assoc]
  rfl

local notation3 (prettyPrint := false) "FFt[" g ", " E ", " E' ", " e "]" =>
  @Scheme.Modules.projectiveBundleMap _ _ g (dualQuasicoherent E).obj (dualQuasicoherent E').obj
    (dualQuasicoherent E).property (dualQuasicoherent E').property
    (dualPullbackIsoOfIso g E E' e).hom (IsIso.epi_of_iso (dualPullbackIsoOfIso g E E' e).hom)

/-- The same compatibility without `let`s: the quotient morphisms `Q`, `Q'` and the comparison `ψ`
are variables with their defining equations, and the square proof `hsq` is a variable. -/
theorem schemeTautologicalInclQCompat' {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (hsq : FFt[g, E, E', e] ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj =
      Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj ≫ g)
    (φ : (InvertibleSheaf.pullback FFt[g, E, E', e]).obj
        (schemeTautologicalO1 (dualQuasicoherent E)) ≅
      schemeTautologicalO1 (dualQuasicoherent E'))
    (hφ : (Scheme.Modules.pullbackComp (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj)
            g).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hsq.symm).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackComp FFt[g, E, E', e]
            (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).inv.app E.dual.obj ≫
          (Scheme.Modules.pullback FFt[g, E, E', e]).map (schemeDegreeOneQuotient E) ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj FFt[g, E, E', e]
            (schemeTautologicalO1 (dualQuasicoherent E))).symm ≫ φ.hom.hom =
        (Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj)).map
          (dualPullbackIsoOfIso g E E' e).hom ≫ schemeDegreeOneQuotient E')
    (h₃ : (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalO1 (dualQuasicoherent E))) =
        (InvertibleSheaf.toFiniteLocallyFree _).obj
          ((InvertibleSheaf.pullback FFt[g, E, E', e]).obj
            (schemeTautologicalO1 (dualQuasicoherent E))))
    (Q : (FiniteLocallyFreeSheaf.pullback
        (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).obj E.dual ⟶
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E)))
    (hQ : Q = ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj) E.dual) ≫
          schemeDegreeOneQuotient E))
    (Q' : (FiniteLocallyFreeSheaf.pullback
        (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj)).obj E'.dual ⟶
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E')))
    (hQ' : Q' = ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj) E'.dual) ≫
          schemeDegreeOneQuotient E'))
    (ψ : (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E))) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E')))
    (hψ : ψ = eqToIso h₃ ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso φ) :
    (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).map Q ≫ ψ.hom =
      (FiniteLocallyFreeSheaf.pullbackComp FFt[g, E, E', e]
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).hom.app E.dual ≫
        (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E.dual) hsq)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj) g).inv.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullback
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj)).map
          ((FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            δ[E', (FiniteLocallyFreeSheaf.pullback g).obj E] e.inv) ≫ Q' := by
  subst hQ hQ' hψ
  exact schemeTautologicalInclQCompat g E E' e hsq φ hφ h₃

end HodgeAtoms.Stack
