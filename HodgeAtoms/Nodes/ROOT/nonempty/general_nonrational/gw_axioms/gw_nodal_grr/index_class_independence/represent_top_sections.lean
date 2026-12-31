module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_transpose
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_base_change_top_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift.api
import StacksFrontier.CategoryTheory.Adjunction.MateSheafSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction

set_option cleanup.letToHave false in
/-- Lift global sections naturally and compatibly with scalars. -/
private theorem exists_topSectionsLift :
    ∃ e : ∀ (T : Scheme.{u}) (M : T.Modules), Γ(M, ⊤) ≃+ ((nativeZariskiModuleLift T).obj M).val.obj (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))),
      (∀ (T : Scheme.{u}) (M : T.Modules) (ρ : Γ(T, ⊤)) (s : Γ(M, ⊤)), e T M (ρ • s) =
        (show (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} T).1).obj.obj (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))) from ULift.up ρ) • e T M s) ∧
      (∀ {S T : Scheme.{u}} (g : S ⟶ T) (M : T.Modules) (N : S.Modules)
        (c : (Scheme.Modules.pullback g).obj M ⟶ N) (s : Γ(M, ⊤)),
        (((Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u,u+1} g)).homEquiv _ _
            ((nativeZariskiLift_pullback g).app M ≫ (nativeZariskiModuleLift S).map c)).val.app (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens)))) (e T M s) =
          e S N (c.app ⊤ (g.pullbackSections M ⊤ s))) :=
  nativeZariskiLift_topSections.{u}

section TopSections

variable {X : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X)
  (L0 : SheafOfModules (structureSheaf X.toSchPseudofunctor))
  (M0 : SheafOfModules.{u+1} (ringCatSheaf
    (structureSheafCommRing X.toSchPseudofunctor)))
  (hM0 : SheafOfModules.isFiniteLocallyFree
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M0)
  (θ : M0 ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0)
  (R : RepresentModels hX M0 hM0)

set_option quotPrecheck false in
local notation "sectionK(" T ")" =>
  (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
    ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
    ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj ⊤
/-- Fix the adjoint used to express the naturality formula before changing
the local instance for the underlying quiver. -/
def nativeSectionPair_adjBridge {S T : Scheme.{u}} (g : S ⟶ T)
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))}
    (α : modulePullback.{u+1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)) ⊣
        moduleDirectImage.{u+1} (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)))
    (φ₀ : (modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).obj M ⟶ N)
    : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).obj N :=
  α.homEquiv M N φ₀

/-- A native transition on a scheme arrow is given by evaluating its
étale transpose at a single section pair for all sections. -/
def nativeSectionPair {S T : Scheme.{u}} (g : S ⟶ T)
    (A : T.Modules) (B : S.Modules) (c : (Scheme.Modules.pullback g).obj A ⟶ B)
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)))
    (d : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).obj N)
    (b : Γ(A, ⊤) ≃+ M.val.obj (op (sectionK(T))))
    (b' : Γ(B, ⊤) ≃+ N.val.obj (op (sectionK(S)))) : Prop :=
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    ∃ t : (P.obj (K T)).obj.obj (op (K S)), ∀ s : Γ(A, ⊤),
        let w : P.obj (K T) ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj N :=
          d.val.app (op (K T)) (b s)
        b' (c.app ⊤ (g.pullbackSections A ⊤ s)) =
          w.hom.app (op (K S)) t

/-- Evaluate the identity for native sections at the common section pair. -/
theorem nativeSectionPair_eval {S T : Scheme.{u}} {g : S ⟶ T}
    {A : T.Modules} {B : S.Modules} {c : (Scheme.Modules.pullback g).obj A ⟶ B}
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))}
    {d : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).obj N}
    {b : Γ(A, ⊤) ≃+ M.val.obj (op (sectionK(T)))}
    {b' : Γ(B, ⊤) ≃+ N.val.obj (op (sectionK(S)))}
    (h : nativeSectionPair g A B c M N d b b') :
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    ∃ t : (P.obj (K T)).obj.obj (op (K S)), ∀ s : Γ(A, ⊤),
        let w : P.obj (K T) ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj N :=
          d.val.app (op (K T)) (b s)
        b' (c.app ⊤ (g.pullbackSections A ⊤ s)) =
          w.hom.app (op (K S)) t := h

section
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
/-- The two choices of underlying quiver give the same adjoint morphism. -/
theorem nativeSectionPair_adjEq {S T : Scheme.{u}} (g : S ⟶ T)
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))}
    (α : modulePullback.{u+1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)) ⊣
        moduleDirectImage.{u+1} (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)))
    (φ₀ : (modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).obj M ⟶ N)
    : nativeSectionPair_adjBridge g α φ₀ = α.homEquiv M N φ₀ := by rfl

end

set_option cleanup.letToHave false in
/-- Pass a section-pair identity on the lifted site to native sections. -/
private theorem represent_schemeTopSections {S T : Scheme.{u}} (g : S ⟶ T)
    (A : T.Modules) (B : S.Modules) (c : (Scheme.Modules.pullback g).obj A ⟶ B)
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)))
    (i : (nativeZariskiModuleLift T).obj A ≅
      (moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj M)
    (j : (nativeZariskiModuleLift S).obj B ≅
      (moduleDirectImage (etaleZariskiRingedToposMorphism S)).obj N) :
    let V := fun T : Scheme.{u} => op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} g
    let e := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    let A' := (nativeZariskiModuleLift T).obj A
    let B' := (nativeZariskiModuleLift S).obj B
    ∀ (D : A' ⟶ (moduleDirectImage z).obj B') (d : M ⟶ (moduleDirectImage e).obj N)
      (α : modulePullback.{u+1} _ _ e ⊣ moduleDirectImage.{u+1} e)
      (φ : (modulePullback _ _ e).obj M ⟶ N) (_ : d = α.homEquiv M N φ)
      (l : Γ(A, ⊤) ≃+ A'.val.obj (V T)) (l' : Γ(B, ⊤) ≃+ B'.val.obj (V S))
      (b : Γ(A, ⊤) ≃+ M.val.obj (op (K T)))
      (b' : Γ(B, ⊤) ≃+ N.val.obj (op (K S))),
      (∀ s, b s = i.hom.val.app (V T) (l s)) →
      (∀ s, b' s = j.hom.val.app (V S) (l' s)) →
      (∀ s, D.val.app (V T) (l s) = l' (c.app ⊤ (g.pullbackSections A ⊤ s))) →
      (∃ t : (P.obj (K T)).obj.obj (op (K S)), ∀ s : A'.val.obj (V T),
        j.hom.val.app (V S) (D.val.app (V T) s) =
          (d.val.app (op (K T)) (i.hom.val.app (V T) s)).hom.app (op (K S)) t) →
      nativeSectionPair g A B c M N (nativeSectionPair_adjBridge g α φ) b b' := by
  intro V K z e P A' B' D d α φ hd l l' b b' hi hj hl ht
  have eq : nativeSectionPair_adjBridge g α φ = d := hd.symm
  rw [eq]
  refine ht.imp fun t h s => ?_
  let eval := fun x : M.val.obj (op (K T)) =>
    (d.val.app (op (K T)) x).hom.app (op (K S)) t
  exact (hj _).trans ((congrArg (fun y => j.hom.val.app (V S) y) (hl s).symm).trans
    ((h (l s)).trans (congrArg eval (hi s)).symm))

include θ

set_option quotPrecheck false in
local notation "sectionM(" y ")" => projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y)

set_option cleanup.letToHave false in
/-- An additive bijection from the global sections of a native model to the sections of its lift gives one to
the sections of the ordinary étale test pullback. -/
private def topSectionsEquiv (y : X.toSchPseudofunctor.CoGrothendieck)
    (l : Γ(R.F0 y, ⊤) ≃+ ((nativeZariskiModuleLift y.base).obj (R.F0 y)).val.obj (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens)))) :
    Γ(R.F0 y, ⊤) ≃+ sectionM(y).val.obj (op (sectionK(y.base))) :=
  AddEquiv.mk' (l.toEquiv.trans (Equiv.ofBijective _
    (Stacks.SheafOfModules.bijective_val_app_of_isIso (representEtaP hX L0 M0 hM0 θ R y).hom (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens)))))) (by
      intro s t
      let f := (representEtaP hX L0 M0 hM0 θ R y).hom.val.app (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens)))
      exact (congrArg (fun v => f v) (l.map_add s t)).trans
        ((f.hom.map_add (l s) (l t)).trans
          (etaleZariskiDirectImage_add y.base sectionM(y) (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens))) (f (l s)) (f (l t)))))

set_option cleanup.letToHave false in
/-- The value of `topSectionsEquiv`. -/
private theorem topSectionsEquiv_apply (y : X.toSchPseudofunctor.CoGrothendieck)
    (l : Γ(R.F0 y, ⊤) ≃+ ((nativeZariskiModuleLift y.base).obj (R.F0 y)).val.obj (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens)))) (s : Γ(R.F0 y, ⊤)) :
    topSectionsEquiv hX L0 M0 hM0 θ R y l s =
      (Iso.hom (X := (nativeZariskiModuleLift y.base).obj (R.F0 y))
        (Y := (moduleDirectImage (etaleZariskiRingedToposMorphism y.base)).obj sectionM(y))
        (representEtaP hX L0 M0 hM0 θ R y)).val.app (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens))) (l s) := Eq.refl _

set_option cleanup.letToHave false in
/-- `topSectionsEquiv` commutes with multiplication by global functions. -/
private theorem topSectionsEquiv_smul (y : X.toSchPseudofunctor.CoGrothendieck)
    (l : Γ(R.F0 y, ⊤) ≃+ ((nativeZariskiModuleLift y.base).obj (R.F0 y)).val.obj (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens))))
    (hl : ∀ (ρ : Γ(y.base, ⊤)) (s : Γ(R.F0 y, ⊤)), l (ρ • s) =
      (show (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} y.base).1).obj.obj (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens))) from
        ULift.up ρ) • l s) (ρ : Γ(y.base, ⊤)) (s : Γ(R.F0 y, ⊤)) :
    let X' := (schemeStack y.base).toSchPseudofunctor
    let σ : (ringCatSheaf (structureSheafCommRing X')).obj.obj (op (sectionK(y.base))) :=
      (toSheafify (etaleTopology X') (structurePresheaf X')).app (op (sectionK(y.base)))
        ((representedGlobalSectionsEvaluation (⊤ : y.base.Opens).toScheme).symm
          (y.base.restrictFunctorΓ.inv.app (op ⊤) ρ))
    topSectionsEquiv hX L0 M0 hM0 θ R y l (ρ • s) = σ • topSectionsEquiv hX L0 M0 hM0 θ R y l s := by
  intro X' σ
  let f := (representEtaP hX L0 M0 hM0 θ R y).hom.val.app (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens)))
  have h1 := congrArg (fun v => f v) (hl ρ s)
  have h2 := f.hom.map_smul (ULift.up ρ) (l s)
  have h3 := etaleZariskiDirectImage_smul y.base sectionM(y) (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : y.base.Opens))) (ULift.up ρ) (f (l s))
  have h4 := h1.trans h2
  have h5 := h4.trans h3
  exact h5

set_option cleanup.letToHave false in
/-- Under `topSectionsEquiv` the transition along an arrow is the étale transpose at a section pair. -/
private theorem topSectionsEquiv_natural {x' x : X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (l : Γ(R.F0 x, ⊤) ≃+ ((nativeZariskiModuleLift x.base).obj (R.F0 x)).val.obj (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : x.base.Opens))))
    (l' : Γ(R.F0 x', ⊤) ≃+ ((nativeZariskiModuleLift x'.base).obj (R.F0 x')).val.obj (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : x'.base.Opens))))
    (hl : ∀ s : Γ(R.F0 x, ⊤),
      (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u,u+1} a.base)).homEquiv _ _
          ((nativeZariskiLift_pullback a.base).app (R.F0 x) ≫
            (nativeZariskiModuleLift x'.base).map (R.phi a))).val.app (op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : x.base.Opens)))) (l s) =
        l' ((R.phi a).app ⊤ (a.base.pullbackSections (R.F0 x) ⊤ s))) :
    let M := fun y : X.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y)
    let A := fun y : X.toSchPseudofunctor.CoGrothendieck => R.F0 y
    let c : (Scheme.Modules.pullback a.base).obj (A x) ⟶ A x' := R.phi a
    let d := (modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
        (schemeStack_isDeligneMumford x.base)
        (schemeStack_isDeligneMumford x'.base))).homEquiv
          (M x) (M x') (projectiveBundleEtaleBaseChange hX L0 a).inv
    nativeSectionPair a.base (A x) (A x') c (M x) (M x')
      (nativeSectionPair_adjBridge a.base (M := M x) (N := M x')
        (modulePullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
            (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))
        (projectiveBundleEtaleBaseChange hX L0 a).inv)
      (topSectionsEquiv hX L0 M0 hM0 θ R x l)
      (topSectionsEquiv hX L0 M0 hM0 θ R x' l') := by
  intro M A c d
  let η : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      (nativeZariskiModuleLift y.base).obj (A y) ≅
        (moduleDirectImage (etaleZariskiRingedToposMorphism y.base)).obj (M y) :=
    fun y => representEtaP hX L0 M0 hM0 θ R y
  let d₀ := (nativeZariskiLift_pullback a.base).app (A x) ≫
    (nativeZariskiModuleLift x'.base).map c
  let D := (modulePullbackDirectImageAdjunction _ _
    (zariskiLiftedRingedToposMorphism.{u,u+1} a.base)).homEquiv
      ((nativeZariskiModuleLift x.base).obj (A x))
      ((nativeZariskiModuleLift x'.base).obj (A x')) d₀
  let adj := modulePullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
      (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base))
  let φ := (projectiveBundleEtaleBaseChange hX L0 a).inv
  refine represent_schemeTopSections a.base (A x) (A x') c (M x) (M x')
    (η x) (η x') D d adj φ (Eq.refl d) l l'
    (topSectionsEquiv hX L0 M0 hM0 θ R x l)
    (topSectionsEquiv hX L0 M0 hM0 θ R x' l')
    (topSectionsEquiv_apply hX L0 M0 hM0 θ R x l)
    (topSectionsEquiv_apply hX L0 M0 hM0 θ R x' l') hl
    ?_
  apply Exists.elim (represent_schemeSquare a.base)
  intro sq h
  apply Exists.elim h
  intro t ht
  refine ⟨t, ?_⟩
  let i := asIso (nativeZariskiLift_pullback a.base)
  exact ht (A := (nativeZariskiModuleLift x.base).obj (A x))
    (B := (nativeZariskiModuleLift x'.base).obj (A x'))
    (modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u+1} a.base))
    (modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
      (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))
    (projectiveBundleZariskiBaseChange a.base sq) (zariskiBaseChange_secondMate a.base sq)
    (M x) (M x') (projectiveBundleEtaleBaseChange hX L0 a).inv
    ((nativeZariskiLift_pullback a.base).app (A x)) (i.inv.app (A x))
    (i.hom_inv_id_app (A x)) (i.inv_hom_id_app (A x)) (η x) (η x')
    ((nativeZariskiModuleLift x'.base).map c)
    (represent_transpose_of_representModels hX L0 M0 hM0 θ R a sq) d₀ (Eq.refl _)

set_option cleanup.letToHave false in
/-- Global sections of the native models in terms of the ordinary étale test pullback.
A native transition corresponds to evaluating the étale transpose at a section pair. -/
theorem represent_topSections_of_representModels :
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let M := fun y : X.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y)
    let A := fun y : X.toSchPseudofunctor.CoGrothendieck => R.F0 y
    ∃ b : ∀ y : X.toSchPseudofunctor.CoGrothendieck, Γ(A y, ⊤) ≃+
        (M y).val.obj (op (K y.base)),
      (∀ (y : X.toSchPseudofunctor.CoGrothendieck) (ρ : Γ(y.base, ⊤)) (s : Γ(A y, ⊤)),
        let X' := (schemeStack y.base).toSchPseudofunctor
        let σ : (ringCatSheaf (structureSheafCommRing X')).obj.obj (op (K y.base)) :=
          (toSheafify (etaleTopology X') (structurePresheaf X')).app (op (K y.base))
            ((representedGlobalSectionsEvaluation (⊤ : y.base.Opens).toScheme).symm
              (y.base.restrictFunctorΓ.inv.app (op ⊤) ρ))
        b y (ρ • s) = σ • b y s) ∧
      (∀ {x' x : X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
        let c : (Scheme.Modules.pullback a.base).obj (A x) ⟶ A x' := R.phi a
        let hS := schemeStack_isDeligneMumford x'.base
        let hT := schemeStack_isDeligneMumford x.base
        let g := inducedEtaleRingedToposMorphism (schemeStackMap a.base) hT hS
        let d := nativeSectionPair_adjBridge a.base (M := M x) (N := M x')
          (modulePullbackDirectImageAdjunction _ _ g)
          (projectiveBundleEtaleBaseChange hX L0 a).inv
        nativeSectionPair a.base (A x) (A x') c (M x) (M x') d (b x) (b x')) := by
  refine (exists_topSectionsLift.{u}).elim fun lift hl => ?_
  exact ⟨fun y => topSectionsEquiv hX L0 M0 hM0 θ R y (lift y.base (R.F0 y)),
    fun y => topSectionsEquiv_smul hX L0 M0 hM0 θ R y _ (hl.1 y.base (R.F0 y)),
    fun {x' x} a => topSectionsEquiv_natural hX L0 M0 hM0 θ R a (lift x.base (R.F0 x))
      (lift x'.base (R.F0 x')) (hl.2 a.base (R.F0 x) (R.F0 x') (R.phi a))⟩

end TopSections

end HodgeAtoms.Stack
