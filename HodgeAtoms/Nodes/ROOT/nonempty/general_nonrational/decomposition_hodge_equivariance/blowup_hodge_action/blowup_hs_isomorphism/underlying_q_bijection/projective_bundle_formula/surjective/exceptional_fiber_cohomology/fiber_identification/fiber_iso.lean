module


public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.fiber_iso_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.fiber_iso_o1_compat
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_cartesian_map_of_iso.api
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.CommRingCat

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed

universe u

namespace HodgeAtoms

/-- For a scheme `Z` over `Spec ℂ`, a finite locally free `𝒪_Z`-module `E` of constant rank
`r ≥ 1`, and a `ℂ`-point `z : Spec ℂ → Z` over `Spec ℂ`, the fiber `E(z) = z^* E` has constant
rank `r` and there is a `ℂ`-scheme isomorphism `θ_z : ℙ(E(z)) ≅ ℙ(E)_z` from the projective
space of lines in `E(z)` to the scheme-theoretic fiber `ℙ(E)_z = ℙ(E) ×_Z Spec ℂ`, obtained on
affine charts from the base change of relative `Proj` along `z` together with the canonical
dual-pullback comparison `z^* (E^∨) ≅ E(z)^∨` inducing `z^* Sym_{𝒪_Z}(E^∨) ≅ Sym_ℂ(E(z)^∨)`,
such that `θ_z^* i_z^* 𝒪_{ℙ(E)}(1) ≅ 𝒪_{ℙ(E(z))}(1)` as invertible sheaves on `ℙ(E(z))`. -/
@[blueprint
  "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.fiber_iso"]
theorem fiber_iso
    (T : Over (Spec (CommRingCat.of ℂ)))
    (E : T.left.Modules) (hE : Scheme.Modules.isFiniteLocallyFree T.left E)
    (r : ℕ) (hr : 1 ≤ r)
    (hrank :
      ∀ x : T.left,
        ∃ U : T.left.Opens,
          x ∈ U ∧
            Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E ≅ SheafOfModules.free (Fin r)))
    (z : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T) :
    let Tz : Over (Spec (CommRingCat.of ℂ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
    let F : T.left.Modules := (ihom E).obj (𝟙_ T.left.Modules)
    letI : F.IsQuasicoherent :=
      (HodgeAtoms.Stack.dualQuasicoherent (⟨E, hE⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T.left)).property
    let Ez : (Spec (CommRingCat.of ℂ)).Modules := (Scheme.Modules.pullback z.left).obj E
    haveI : E.IsLocallyFree := hE.1
    haveI : E.IsFinitePresentation := hE.2
    let hEz : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ)) Ez :=
      ⟨Scheme.Modules.isLocallyFree_pullback z.left E,
        Scheme.Modules.isFinitePresentation_pullback z.left E⟩
    let Fz : (Spec (CommRingCat.of ℂ)).Modules := (ihom Ez).obj (𝟙_ (Spec (CommRingCat.of ℂ)).Modules)
    letI : Fz.IsQuasicoherent :=
      (HodgeAtoms.Stack.dualQuasicoherent (⟨Ez, hEz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property
    let E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T.left := ⟨E, hE⟩
    let φ : Fz ≅ (Scheme.Modules.pullback z.left).obj F :=
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso E₀ z.left).app
          (𝟙_ T.left.Modules) ≪≫
        (ihom Ez).mapIso
          (Scheme.Modules.pullbackObjUnitIso z.left)).symm
    let relativeO1 := HodgeAtoms.Stack.schemeTautologicalO1
      (HodgeAtoms.Stack.dualQuasicoherent E₀)
    ∃ hrankz :
        ∀ x : Spec (CommRingCat.of ℂ),
          ∃ U : (Spec (CommRingCat.of ℂ)).Opens,
            x ∈ U ∧
              Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj Ez ≅ SheafOfModules.free (Fin r)),
      let fiberO1 := HodgeAtoms.Stack.schemeTautologicalO1
        (HodgeAtoms.Stack.dualQuasicoherent
          (⟨Ez, hEz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Tz.left))
      ∃ θ : Fz.projectiveBundle ≅ pullback F.projectiveBundleπ z.left,
        θ.hom ≫ pullback.snd F.projectiveBundleπ z.left = Fz.projectiveBundleπ ∧
        (∀ (U : T.left.affineOpens) (V : (Spec (CommRingCat.of ℂ)).affineOpens)
            (hVU : (V : (Spec (CommRingCat.of ℂ)).Opens) ≤ z.left ⁻¹ᵁ (U : T.left.Opens)),
          ∃ sectionMap :
              Γ(F, (U : T.left.Opens)) →ₛₗ[
                ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE hVU).op).hom.comp
                  (z.left.app (U : T.left.Opens)).hom]
                Γ(Fz, (V : (Spec (CommRingCat.of ℂ)).Opens)),
            (∀ s,
              sectionMap s =
                (φ.inv.app (V : (Spec (CommRingCat.of ℂ)).Opens)).hom
                  (((Scheme.Modules.pullback z.left).obj F).presheaf.map
                    (homOfLE hVU).op
                    ((((Scheme.Modules.pullbackPushforwardAdjunction z.left).unit.app F).app
                      (U : T.left.Opens)).hom s))) ∧
            ∃ hspan :
                Submodule.span Γ(Spec (CommRingCat.of ℂ), (V : (Spec (CommRingCat.of ℂ)).Opens))
                  (Set.range sectionMap) = ⊤,
              colimit.ι (projectiveBundleGluingData Fz).functor V ≫
                  θ.hom ≫ pullback.fst F.projectiveBundleπ z.left =
                affineProjectiveBundle.mapHom
                  (CommRingCat.ofHom
                    (((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE hVU).op).hom.comp
                      (z.left.app (U : T.left.Opens)).hom))
                  sectionMap hspan ≫
                colimit.ι (projectiveBundleGluingData F).functor U) ∧
        Nonempty
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (θ.hom ≫ pullback.fst F.projectiveBundleπ z.left)).obj
            relativeO1 ≅ fiberO1) := by
  have h_rank := fiber_iso_rank z.left E r hrank
  refine ⟨h_rank, ?_⟩
  let Tz : Over (Spec (CommRingCat.of ℂ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
  let F : T.left.Modules := (ihom E).obj (𝟙_ T.left.Modules)
  letI : F.IsQuasicoherent :=
    (HodgeAtoms.Stack.dualQuasicoherent
      (⟨E, hE⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T.left)).property
  haveI : E.IsLocallyFree := hE.1
  haveI : E.IsFinitePresentation := hE.2
  let Ez : (Spec (CommRingCat.of ℂ)).Modules := (Scheme.Modules.pullback z.left).obj E
  let hEz : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ)) Ez :=
    ⟨Scheme.Modules.isLocallyFree_pullback z.left E,
      Scheme.Modules.isFinitePresentation_pullback z.left E⟩
  let Fz : (Spec (CommRingCat.of ℂ)).Modules :=
    (ihom Ez).obj (𝟙_ (Spec (CommRingCat.of ℂ)).Modules)
  letI : Fz.IsQuasicoherent :=
    (HodgeAtoms.Stack.dualQuasicoherent
      (⟨Ez, hEz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
        (Spec (CommRingCat.of ℂ)))).property
  let E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T.left := ⟨E, hE⟩
  let φ : Fz ≅ (Scheme.Modules.pullback z.left).obj F :=
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso E₀ z.left).app
        (𝟙_ T.left.Modules) ≪≫
      (ihom Ez).mapIso (Scheme.Modules.pullbackObjUnitIso z.left)).symm
  let relativeO1 := HodgeAtoms.Stack.schemeTautologicalO1
    (HodgeAtoms.Stack.dualQuasicoherent E₀)
  let fiberO1 := HodgeAtoms.Stack.schemeTautologicalO1
    (HodgeAtoms.Stack.dualQuasicoherent
      (⟨Ez, hEz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Tz.left))
  obtain ⟨k, ⟨hk, h_agrees⟩, _h_unique⟩ :=
    HodgeAtoms.Stack.projectiveBundleMapOfIso_existsUnique z.left F Fz φ.symm
  let θ : Fz.projectiveBundle ≅ pullback F.projectiveBundleπ z.left := hk.isoPullback
  have hθ_fst : θ.hom ≫ pullback.fst F.projectiveBundleπ z.left = k := by
    dsimp [θ]
    exact hk.isoPullback_hom_fst
  have hθ_snd : θ.hom ≫ pullback.snd F.projectiveBundleπ z.left = Fz.projectiveBundleπ := by
    dsimp [θ]
    exact hk.isoPullback_hom_snd
  refine ⟨θ, hθ_snd, ?_⟩
  refine ⟨?_, ?_⟩
  · intro U V hVU
    obtain ⟨sectionMap, hsectionMap, hchart⟩ := h_agrees U V hVU
    obtain ⟨hspan, hchartEq⟩ := hchart
    refine ⟨sectionMap, hsectionMap, hspan, ?_⟩
    change (colimit.ι (projectiveBundleGluingData Fz).functor V ≫
      (θ.hom ≫ pullback.fst F.projectiveBundleπ z.left)) =
        affineProjectiveBundle.mapHom
          (CommRingCat.ofHom
            (((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE hVU).op).hom.comp
              (z.left.app (U : T.left.Opens)).hom))
          sectionMap hspan ≫ colimit.ι (projectiveBundleGluingData F).functor U
    exact (congrArg (fun q => colimit.ι (projectiveBundleGluingData Fz).functor V ≫ q)
      hθ_fst).trans hchartEq
  · let g : Spec (CommRingCat.of ℂ) ⟶ T.left := z.left
    have hE' : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj E₀ =
        (⟨Ez, hEz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ))) :=
      ObjectProperty.FullSubcategory.ext
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E₀)
    have hdual_eq :
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (eqToIso hE').op).symm.hom).hom =
          eqToHom (congrArg
            (fun M : (Spec (CommRingCat.of ℂ)).Modules ↦
              (ihom M).obj (𝟙_ (Spec (CommRingCat.of ℂ)).Modules))
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E₀)) := by
      have hgen :
          ∀ (A B : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))
            (h : A = B),
            ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (eqToIso h).op).symm.hom).hom =
              eqToHom (congrArg
                (fun X : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)) ↦
                  (X.dual.obj : (Spec (CommRingCat.of ℂ)).Modules)) h) := by
        intro A B h
        subst h
        simp
        rfl
      exact hgen _ _ hE'
    have hφ_eq :
        HodgeAtoms.Stack.dualPullbackIsoOfIso g E₀
            (⟨Ez, hEz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))
            (eqToIso hE') = φ.symm := by
      ext1
      change eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E₀.dual).symm ≫
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso g E₀).hom.hom ≫
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (eqToIso hE').op).symm.hom).hom =
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso E₀ g).hom.app
            (𝟙_ T.left.Modules) ≫
          (ihom Ez).map (Scheme.Modules.pullbackObjUnitIso g).hom
      rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom, hdual_eq,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso_hom]
      have hLHS :
          eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E₀.dual).symm ≫
              ((eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E₀.dual) ≫
                ((Scheme.Modules.pullback g).ihomComparison E₀.obj).app (𝟙_ T.left.Modules) ≫
                  (ihom ((Scheme.Modules.pullback g).obj E₀.obj)).map
                    (Scheme.Modules.pullbackObjUnitIso g).hom ≫
                  eqToHom (congrArg (fun M : (Spec (CommRingCat.of ℂ)).Modules ↦
                      (ihom M).obj (𝟙_ (Spec (CommRingCat.of ℂ)).Modules))
                    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E₀).symm)) ≫
                eqToHom (congrArg (fun M : (Spec (CommRingCat.of ℂ)).Modules ↦
                    (ihom M).obj (𝟙_ (Spec (CommRingCat.of ℂ)).Modules))
                  (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E₀))) =
            ((Scheme.Modules.pullback g).ihomComparison E₀.obj).app (𝟙_ T.left.Modules) ≫
              (ihom Ez).map (Scheme.Modules.pullbackObjUnitIso g).hom := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
        rfl
      exact hLHS
    have hStep :
        ∀ (E₁ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))
          (hE₁ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj E₀ = E₁),
          let D₁ := HodgeAtoms.Stack.dualQuasicoherent E₁
          let F₁ : (Spec (CommRingCat.of ℂ)).Modules := D₁.obj
          letI : F₁.IsQuasicoherent := D₁.property
          ∀ (θ₁ : F₁.projectiveBundle ≅ pullback F.projectiveBundleπ g)
            (k₁ : F₁.projectiveBundle ⟶ F.projectiveBundle),
            θ₁.hom ≫ pullback.fst F.projectiveBundleπ g = k₁ →
            HodgeAtoms.Stack.ProjectiveBundleMapAgreesOnAffines g F F₁
              (HodgeAtoms.Stack.dualPullbackIsoOfIso g E₀ E₁ (eqToIso hE₁)) k₁ →
            Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback k₁).obj relativeO1 ≅
              HodgeAtoms.Stack.schemeTautologicalO1 D₁) := by
      intro E₁ hE₁
      subst hE₁
      exact fiber_iso_o1_compat g E hE
    have hO1 := hStep ⟨Ez, hEz⟩ hE' θ k hθ_fst (hφ_eq ▸ h_agrees)
    rw [← hθ_fst] at hO1
    exact hO1

end HodgeAtoms
