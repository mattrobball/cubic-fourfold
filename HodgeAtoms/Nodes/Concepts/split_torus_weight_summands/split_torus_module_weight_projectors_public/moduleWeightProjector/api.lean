module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear

import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

@[blueprint "torus_weight_projector_products"]
theorem torusWeight_projectorProducts {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hc : ModuleWeightChartCompat r Y hY) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    (∀ (H : DifferentialStackModules YOver.X)
        (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
        (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        moduleWeightProjector r Y hY H hH lin χ ≫
          moduleWeightProjector r Y hY H hH lin χ =
          moduleWeightProjector r Y hY H hH lin χ) ∧
    (∀ (H : DifferentialStackModules YOver.X)
        (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
        (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
        (χ χ' : TauCeti.SplitTorus.characterGroup (Fin r)), χ ≠ χ' →
        moduleWeightProjector r Y hY H hH lin χ ≫
          moduleWeightProjector r Y hY H hH lin χ' = 0) := by
  constructor
  · intro H hH lin χ
    obtain ⟨coact, _, proj, _, _⟩ := hc H hH lin
    apply affineEtale_moduleHom_ext hY
    intro U s
    let := Module.compHom (H.val.obj (op U.object)) U.ringHom
    let := coact U
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
      proj U χ, proj U χ, TauCeti.Comodule.weightProj_weightProj_self]
  · intro H hH lin χ ψ ne
    obtain ⟨coact, _, proj, _, _⟩ := hc H hH lin
    apply affineEtale_moduleHom_ext hY
    intro U s
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
      proj U ψ, proj U χ]
    exact @TauCeti.Comodule.weightProj_weightProj_of_ne U.A
      (TauCeti.SplitTorus.characterGroup (Fin r)) (H.val.obj (op U.object)) _ _
      (Module.compHom (H.val.obj (op U.object)) U.ringHom) (coact U) ψ χ ne.symm s

/-- Unfolding equation for `groupAlgebraCoordApply`. -/
theorem groupAlgebraCoordApply_def {X : StackInGroupoids.{u}} (r : ℕ)
    (H : DifferentialStackModules X) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    groupAlgebraCoordApply r H χ =
      (groupAlgebraCoordProj X r χ ▷ H) ≫ (λ_ H).hom := by
  rfl

/-- Unfolding equation for `dmModuleCoaction`. -/
theorem dmModuleCoaction_def {Z X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (H : DifferentialStackModules X)
    (α : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H) :
    dmModuleCoaction p hX hZ H α =
      (dmModulePullbackAdj p hX hZ).homEquiv H ((dmModulePullback p hX hZ).obj H) α := by
  rfl

/-- Unfolding equation for `dmModuleCoactionOfProjFormula`. -/
theorem dmModuleCoactionOfProjFormula_def {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (α : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H) :
    dmModuleCoactionOfProjFormula r p hX hZ pf H hH α =
      dmModuleCoaction p hX hZ H α ≫ (pf.moduleProjectionIso H hH).hom := by
  rfl

/-- Unfolding equation for `dmModuleWeightProjectorOfProjFormula`. -/
theorem dmModuleWeightProjectorOfProjFormula_def {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (α : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH α χ =
      dmModuleCoactionOfProjFormula r p hX hZ pf H hH α ≫
        groupAlgebraCoordApply r H χ := by
  rfl

/-- Unfolding equation for `moduleWeightProjector`. -/
theorem moduleWeightProjector_def {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    let hTY' := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y').X YOver.X :=
      groupSchemeActionProjectionPseudofunctor T.X Y'
    ∀ (H : DifferentialStackModules YOver.X)
      (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
      (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
      (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
      let αH : (dmModulePullback p hY hTY').obj H ⟶ (dmModulePullback p hY hTY').obj H :=
        lin.lin.hom ≫
          (dmModulePullbackCongr hY hTY' (trivialDmStackGroupAction_smul_eq_proj T Y)).hom.app H
      moduleWeightProjector r Y hY H hH lin χ =
        dmModuleWeightProjectorOfProjFormula r p hY hTY'
          (splitTorusProjectionFormula r Y' hY) H hH αH χ := by
  intro T YOver Y' hTY hTTY RY act hTY' p H hH lin χ αH
  rfl

/-- Characterization of `IsEquivariantModuleHom` as the equivariance square for `p^*` and `a^*`. -/
theorem isEquivariantModuleHom_iff {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let act := trivialDmStackGroupAction T Y
    let hTY' := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let p := groupSchemeActionProjectionPseudofunctor T.X Y'
    ∀ {H₁ H₂ : DifferentialStackModules YOver.X}
      (lin₁ : DmStackModuleLinearization S T.X hY act hTY hTTY H₁)
      (lin₂ : DmStackModuleLinearization S T.X hY act hTY hTTY H₂)
      (f : H₁ ⟶ H₂),
      IsEquivariantModuleHom r Y hY lin₁ lin₂ f ↔
        (dmModulePullback p hY hTY').map f ≫ lin₂.lin.hom =
          lin₁.lin.hom ≫ (dmModulePullback act.smul hY hTY').map f := by
  intro T YOver Y' hTY hTTY act hTY' p H₁ H₂ lin₁ lin₂ f
  rfl

/-- Extracting the chartwise comodule structures and weight-projector identifications from
`ModuleWeightChartCompat`. -/
theorem moduleWeightChartCompat_exists_comodule {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hc : ModuleWeightChartCompat r Y hY) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ∀ (H : DifferentialStackModules YOver.X)
      (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
      (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H),
      let modA := fun U : AffineEtaleChart YOver.X =>
        Module.compHom (H.val.obj (op U.object)) U.ringHom
      ∃ coact : ∀ (U : AffineEtaleChart YOver.X),
          letI := modA U
          TauCeti.Comodule U.A
            (MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r)))
            (H.val.obj (op U.object)),
        ∀ (U : AffineEtaleChart YOver.X) (χ : TauCeti.SplitTorus.characterGroup (Fin r))
            (s : H.val.obj (op U.object)),
          letI := modA U
          letI := coact U
          ((moduleWeightProjector r Y hY H hH lin χ).val.app (op U.object)) s =
            TauCeti.Comodule.weightProj U.A
              (TauCeti.SplitTorus.characterGroup (Fin r))
              (H.val.obj (op U.object)) (Multiplicative.ofAdd χ) s := by
  intro T YOver hTY hTTY RY act H hH lin modA
  obtain ⟨coact, _, hproj, _, _⟩ := hc H hH lin
  exact ⟨coact, hproj⟩

/-- Characterization of `AffineEtaleChart.IsMonomialCoaction` via the additive tensor comparison
sending basis monomials to global basis inclusions and intertwining coactions. -/
theorem isMonomialCoaction_iff {X : StackInGroupoids.{u}} (r : ℕ)
    (U : AffineEtaleChart X) (H : DifferentialStackModules X)
    (δ : H ⟶ groupAlgebraSheaf X r ⊗ H)
    (coact : letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      TauCeti.Comodule U.A (MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r)))
        (H.val.obj (op U.object))) :
    AffineEtaleChart.IsMonomialCoaction r U H δ coact ↔
      letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      letI := coact
      let B := MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r))
      let M := H.val.obj (op U.object)
      ∃ e : TensorProduct U.A M B ≃+ (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object),
        (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (h : M),
          e (TensorProduct.tmul U.A h (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1)) =
            (((λ_ H).inv ≫ (groupAlgebraCoordIncl X r χ ▷ H)).val.app (op U.object)) h) ∧
        ∀ s : M, e ((TauCeti.Comodule.coact (R := U.A) (C := B) (M := M)) s) =
          (δ.val.app (op U.object)) s := by
  rfl

/-- Unfolding characterization of `ModuleWeightChartCompat`. -/
theorem moduleWeightChartCompat_iff {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ModuleWeightChartCompat r Y hY ↔
      ∀ (H : DifferentialStackModules YOver.X)
          (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
          (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H),
          let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X YOver).X YOver.X :=
            groupSchemeActionProjectionPseudofunctor T.X YOver
          let α := lin.lin.hom ≫
            (dmModulePullbackCongr hY hTY (trivialDmStackGroupAction_smul_eq_proj T Y)).hom.app H
          let δ := dmModuleCoactionOfProjFormula r p hY hTY
            (splitTorusProjectionFormula r YOver hY) H hH α
          let modA := fun U : AffineEtaleChart YOver.X =>
            Module.compHom (H.val.obj (op U.object)) U.ringHom
          ∃ coact : ∀ (U : AffineEtaleChart YOver.X),
              letI := modA U
              TauCeti.Comodule U.A
                (MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r)))
                (H.val.obj (op U.object)),
            (∀ U, AffineEtaleChart.IsMonomialCoaction r U H δ (coact U)) ∧
            (∀ (U : AffineEtaleChart YOver.X) (χ : TauCeti.SplitTorus.characterGroup (Fin r))
                (s : H.val.obj (op U.object)),
              letI := modA U
              letI := coact U
              ((moduleWeightProjector r Y hY H hH lin χ).val.app (op U.object)) s =
                TauCeti.Comodule.weightProj U.A
                  (TauCeti.SplitTorus.characterGroup (Fin r))
                  (H.val.obj (op U.object)) (Multiplicative.ofAdd χ) s) ∧
            (∀ (U : AffineEtaleChart YOver.X) (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
              letI := modA U
              letI := coact U
              Set.range ((Limits.image.ι
                (moduleWeightProjector r Y hY H hH lin χ)).val.app (op U.object)) =
                (TauCeti.DiagonalizableGroup.weightSpace (H.val.obj (op U.object))
                  (CoalgHom.id U.A (MonoidAlgebra U.A
                    (TauCeti.SplitTorus.characterGroup (Fin r))))
                  (Multiplicative.ofAdd χ) : Set (H.val.obj (op U.object)))) ∧
            (∀ (U V : AffineEtaleChart YOver.X) (f : V.object ⟶ U.object)
                (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (s : H.val.obj (op U.object)),
              letI := modA U
              letI := coact U
              letI := modA V
              letI := coact V
              (H.val.map f.op)
                (TauCeti.Comodule.weightProj U.A
                  (TauCeti.SplitTorus.characterGroup (Fin r))
                  (H.val.obj (op U.object)) (Multiplicative.ofAdd χ) s) =
                TauCeti.Comodule.weightProj V.A
                  (TauCeti.SplitTorus.characterGroup (Fin r))
                  (H.val.obj (op V.object)) (Multiplicative.ofAdd χ)
                  ((H.val.map f.op) s)) := by
  rfl

end HodgeAtoms
