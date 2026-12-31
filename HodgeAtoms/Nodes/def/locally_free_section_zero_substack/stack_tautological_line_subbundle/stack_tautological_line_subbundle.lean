module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalInclAtPoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_stalk_kernel
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square

import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclPullbackMono
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclBaseChange
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.nativeInclBaseChangeSquare
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeDegreeOneQuotient_universalQuotient
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation3 (prettyPrint := false) "δ[" A ", " B "] " f:max =>
  (ObjectProperty.homMk ((MonoidalClosed.pre
      (InducedCategory.Hom.hom (show A ⟶ B from f))).app (𝟙_ _)) :
    FiniteLocallyFreeSheaf.dual B ⟶ FiniteLocallyFreeSheaf.dual A)

local notation3 (prettyPrint := false) "FFt[" g ", " E ", " E' ", " e "]" =>
  @Scheme.Modules.projectiveBundleMap _ _ g (dualQuasicoherent E).obj (dualQuasicoherent E').obj
    (dualQuasicoherent E).property (dualQuasicoherent E').property
    (dualPullbackIsoOfIso g E E' e).hom (IsIso.epi_of_iso (dualPullbackIsoOfIso g E E' e).hom)

local notation3 (prettyPrint := false) "PIE[" E "]" =>
  Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj

attribute [local instance] CategoryTheory.uliftCategory
section SchemeTautological

variable {T : Scheme.{u}}

/-- Existence and uniqueness of the canonical base-change isomorphism
`f^* 𝒪_{P(D)}(1) ≅ 𝒪_{P(D')}(1)` for arbitrary quasi-coherent sheaves `D` on `T` and `D'` on
`T'` equipped with an isomorphism `e : g^* D ≅ D'`, intertwining the canonical degree-one
quotients. -/
@[blueprint "HodgeAtoms.Stack.schemeTautologicalO1_quasicoherentBaseChange_exists"]
theorem schemeTautologicalO1_quasicoherentBaseChange_exists {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g :=
      (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
    ∃! φ : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
        schemeTautologicalO1 D',
      (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
        (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm ≫
        φ.hom.hom =
      (Scheme.Modules.pullback π').map e.hom ≫ schemeQuasicoherentDegreeOneQuotient D' := by
  intro f π π' hsq
  classical
  let q := (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
    (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
    (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
    (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
    eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
  let q' := (Scheme.Modules.pullback π').map e.hom ≫
    schemeQuasicoherentDegreeOneQuotient D'
  change ∃! φ : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
    schemeTautologicalO1 D', q ≫ φ.hom.hom = q'
  have := schemeTautologicalQuotient_epi D
  have := schemeTautologicalQuotient_epi D'
  have : (Scheme.Modules.pullback f).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction f)
  have : Epi ((Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D)) :=
    Functor.map_epi _ _
  have := Iso.isIso_hom e
  have : IsIso ((Scheme.Modules.pullback π').map e.hom) := Functor.map_isIso _ _
  have : Epi q := by
    dsimp only [q]
    have h₁ : Epi ((Scheme.Modules.pullbackComp π' g).hom.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackComp π' g).app D.obj))
    have h₂ : Epi ((Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackCongr hsq.symm).app D.obj))
    have h₃ : Epi ((Scheme.Modules.pullbackComp f π).inv.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackComp f π).app D.obj))
    exact epi_comp' h₁ (epi_comp' h₂ (epi_comp' h₃
      (epi_comp' inferInstance (IsIso.epi_of_iso _))))
  have : Epi q' := by
    dsimp only [q']
    exact epi_comp' (IsIso.epi_of_iso _) (schemeTautologicalQuotient_epi D')
  have hker : kernel.ι q ≫ q' = 0 := by
    have h (x : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules)) (v) :
        (kernel.ι q ≫ q').stalkₗ x v = 0 := by
      rw [Scheme.Modules.Hom.stalkₗ_comp, LinearMap.comp_apply]
      apply schemeTautologicalQuotient_stalk_kernel g D D' e x
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp,
        kernel.condition, Scheme.Modules.Hom.stalkₗ_zero, LinearMap.zero_apply]
    apply Scheme.Modules.hom_ext
    intro U
    ext v
    apply TopCat.Presheaf.section_ext
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf _).obj (schemeTautologicalO1 D').obj)
    intro x hx
    let N := (schemeTautologicalO1 D').obj
    change N.presheaf.germ U x hx ((kernel.ι q ≫ q').app U v) =
      N.presheaf.germ U x hx ((0 : kernel q ⟶ N).app U v)
    rw [← Scheme.Modules.Hom.stalkₗ_germ, ← Scheme.Modules.Hom.stalkₗ_germ,
      Scheme.Modules.Hom.stalkₗ_zero, LinearMap.zero_apply]
    exact h x _
  let m := Abelian.epiDesc q q' hker
  have hm : q ≫ m = q' := Abelian.comp_epiDesc q q' hker
  have : Epi m := epi_of_epi_fac hm
  have := ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)).property
  have := (schemeTautologicalO1 D').property
  have : IsIso m := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible m
  let φ : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
      schemeTautologicalO1 D' := ObjectProperty.isoMk _ (asIso m)
  have hφ : q ≫ φ.hom.hom = q' := hm
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  apply Iso.ext
  apply (ObjectProperty.ι _).map_injective
  exact (cancel_epi q).mp (hψ.trans hφ.symm)

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

/-- The canonical base-change isomorphism `f^* 𝒪_{P(D)}(1) ≅ 𝒪_{P(D')}(1)` for arbitrary
quasi-coherent sheaves `D` on `T` and `D'` on `T'` equipped with `e : g^* D ≅ D'`, uniquely
characterized by intertwining the canonical degree-one quotients. -/
def schemeTautologicalO1BaseChange {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    (InvertibleSheaf.pullback
      (@Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)))).obj
        (schemeTautologicalO1 D) ≅
      schemeTautologicalO1 D' :=
  (schemeTautologicalO1_quasicoherentBaseChange_exists g D D' e).choose

/-- The canonical twisting-sheaf base-change isomorphism intertwines the canonical
quasicoherent degree-one quotients. -/
private theorem schemeTautologicalO1BaseChange_quotient {T' T : Scheme.{u}}
    (g : T' ⟶ T) (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g :=
      (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
    (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
        (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm ≫
        (schemeTautologicalO1BaseChange g D D' e).hom.hom =
      (Scheme.Modules.pullback π').map e.hom ≫ schemeQuasicoherentDegreeOneQuotient D' := by
  exact (schemeTautologicalO1_quasicoherentBaseChange_exists g D D' e).choose_spec.1

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

/-- The canonical base-change isomorphism `f^* 𝒪_{P(D)}(-1) ≅ 𝒪_{P(D')}(-1)` of finite locally
free sheaves on `P(D') = Proj_{T'}(Sym(D'))`, for arbitrary quasi-coherent sheaves `D` on `T` and
`D'` on `T'` equipped with an isomorphism `e : g^* D ≅ D'`, where `f : P(D') ⟶ P(D)` is the
canonical morphism of projective bundles over `g` induced by `e`. Obtained by dualizing
`schemeTautologicalO1BaseChange`. -/
def schemeTautologicalLineBaseChange {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    (FiniteLocallyFreeSheaf.pullback
      (@Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)))).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D') :=
  let f := @Scheme.Modules.projectiveBundleMap.{u} T T' g
    D.obj D'.obj D.property D'.property
    e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
  let O1D : FiniteLocallyFreeSheaf _ :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)
  let O1D' : FiniteLocallyFreeSheaf _ :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')
  have h1 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D) = O1D.dual := by
    apply ObjectProperty.FullSubcategory.ext
    exact InvertibleSheaf.dual_obj (schemeTautologicalO1 D)
  have h2 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D') = O1D'.dual := by
    apply ObjectProperty.FullSubcategory.ext
    exact InvertibleSheaf.dual_obj (schemeTautologicalO1 D')
  have h3 : (FiniteLocallyFreeSheaf.pullback f).obj O1D =
      (InvertibleSheaf.toFiniteLocallyFree _).obj
        ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)) := by
    apply ObjectProperty.FullSubcategory.ext
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
  (FiniteLocallyFreeSheaf.pullback f).mapIso (eqToIso h1) ≪≫
    FiniteLocallyFreeSheaf.pullbackDualIso f O1D ≪≫
    (FiniteLocallyFreeSheaf.dualFunctor.mapIso
      ((eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso
        (schemeTautologicalO1BaseChange g D D' e)).op)).symm ≪≫
    (eqToIso h2).symm

/-- Under the canonical identifications of the twisting sheaves with duals, the hom of the
tautological-line base-change isomorphism is the pullback-dual of the inverse twisting-sheaf
comparison. -/
private theorem schemeTautologicalLineBaseChange_hom {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let O1D : FiniteLocallyFreeSheaf _ :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)
    let O1D' : FiniteLocallyFreeSheaf _ :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')
    ∀ (h₁ : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D) = O1D.dual)
      (h₂ : (InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine D') = O1D'.dual)
      (h₃ : (FiniteLocallyFreeSheaf.pullback f).obj O1D =
        (InvertibleSheaf.toFiniteLocallyFree _).obj
          ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D))),
      (schemeTautologicalLineBaseChange g D D' e).hom =
        (FiniteLocallyFreeSheaf.pullback f).map (eqToHom h₁) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f O1D).hom ≫
          δ[O1D', (FiniteLocallyFreeSheaf.pullback f).obj O1D]
            ((InvertibleSheaf.toFiniteLocallyFree _).map
              (schemeTautologicalO1BaseChange g D D' e).inv ≫ eqToHom h₃.symm) ≫
          eqToHom h₂.symm := by
  intro f O1D O1D' h₁ h₂ h₃
  have dconv : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (m : A ⟶ B),
      FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op B) (Y := Opposite.op A) m.op =
        δ[A, B] m := by
    intro Z A B m
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    rfl
  rw [← dconv]
  rfl

end SchemeTautological

section SchemeTautological

/-- The scheme tautological inclusions commute with base change along `g` and `e : g^* E ≅ E'`,
with the line base change `schemeTautologicalLineBaseChange` on the left. -/
theorem schemeInclSquare {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (hsq : FFt[g, E, E', e] ≫ PIE[E] = PIE[E'] ≫ g)
    (iE : (InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent E)) ⟶
      (FiniteLocallyFreeSheaf.pullback PIE[E]).obj E)
    (hiE : iE.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj PIE[E] E) =
      schemeTautologicalIncl E)
    (iE' : (InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent E')) ⟶
      (FiniteLocallyFreeSheaf.pullback PIE[E']).obj E')
    (hiE' : iE'.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj PIE[E'] E') =
      schemeTautologicalIncl E') :
    (schemeTautologicalLineBaseChange g (dualQuasicoherent E) (dualQuasicoherent E')
        (dualPullbackIsoOfIso g E E' e)).hom ≫ iE' =
      (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).map iE ≫
        (FiniteLocallyFreeSheaf.pullbackComp FFt[g, E, E', e] PIE[E]).hom.app E ≫
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hsq) ≫
        (FiniteLocallyFreeSheaf.pullbackComp PIE[E'] g).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback PIE[E']).map e.hom := by
  have hφ :
      (Scheme.Modules.pullbackComp PIE[E'] g).hom.app E.dual.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app E.dual.obj ≫
        (Scheme.Modules.pullbackComp FFt[g, E, E', e] PIE[E]).inv.app E.dual.obj ≫
        (Scheme.Modules.pullback FFt[g, E, E', e]).map (schemeDegreeOneQuotient E) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj FFt[g, E, E', e]
          (schemeTautologicalO1 (dualQuasicoherent E))).symm ≫
        (schemeTautologicalO1BaseChange g (dualQuasicoherent E) (dualQuasicoherent E')
          (dualPullbackIsoOfIso g E E' e)).hom.hom =
      (Scheme.Modules.pullback PIE[E']).map (dualPullbackIsoOfIso g E E' e).hom ≫
        schemeDegreeOneQuotient E' := by
    rw [schemeDegreeOneQuotient_eq_quasicoherent E, schemeDegreeOneQuotient_eq_quasicoherent E']
    exact schemeTautologicalO1BaseChange_quotient g (dualQuasicoherent E) (dualQuasicoherent E')
      (dualPullbackIsoOfIso g E E' e)
  have h₁ : (InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent E)) =
      FiniteLocallyFreeSheaf.dual ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalO1 (dualQuasicoherent E))) := by
    apply ObjectProperty.FullSubcategory.ext
    exact InvertibleSheaf.dual_obj _
  have h₂ : (InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent E')) =
      FiniteLocallyFreeSheaf.dual ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalO1 (dualQuasicoherent E'))) := by
    apply ObjectProperty.FullSubcategory.ext
    exact InvertibleSheaf.dual_obj _
  have h₃ : (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E))) =
      (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback FFt[g, E, E', e]).obj
        (schemeTautologicalO1 (dualQuasicoherent E))) := by
    apply ObjectProperty.FullSubcategory.ext
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (InvertibleSheaf.pullback_obj_obj _ _).symm
  -- `convert` matches the two equations piece by piece; passing them directly spends
  -- minutes in unification.
  have k₁ := schemeTautologicalIncl_baseChange g E E' e hsq iE hiE iE' hiE'
    (schemeTautologicalO1BaseChange g (dualQuasicoherent E) (dualQuasicoherent E')
      (dualPullbackIsoOfIso g E E' e)) (by convert hφ using 6) h₁ h₂ h₃
  have k₂ := k₁ (schemeTautologicalLineBaseChange g (dualQuasicoherent E) (dualQuasicoherent E')
      (dualPullbackIsoOfIso g E E' e)).hom
  have k₃ := schemeTautologicalLineBaseChange_hom g (dualQuasicoherent E) (dualQuasicoherent E')
      (dualPullbackIsoOfIso g E E' e) h₁ h₂ h₃
  exact k₂ (by convert k₃ using 6)

end SchemeTautological

section StackTautologicalEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)

lemma stackProjTestSection_naturality
    {y' y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    let p := (stackProjectiveBundleProj Y hY F_et hF_et).left
    let a : stackProjTestPoint Y hY F_et hF_et y' ⟶ stackProjTestPoint Y hY F_et hF_et y :=
      (Pseudofunctor.CoGrothendieck.map p).map f
    let E := projectiveBundleTestModule hY F_et hF_et
      (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
    let E' := projectiveBundleTestModule hY F_et hF_et
      (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y'))
    let eD := dualPullbackIsoOfIso a.base E E' (stackProjNativeComparison Y.X hY F_et hF_et a)
    (stackProjTestSection Y hY F_et hF_et y').1 ≫
        @Scheme.Modules.projectiveBundleMap.{u} _ _ a.base
          (dualQuasicoherent E).obj (dualQuasicoherent E').obj
          (dualQuasicoherent E).property (dualQuasicoherent E').property
          eD.hom (IsIso.epi_of_iso eD.hom) =
      f.base ≫ (stackProjTestSection Y hY F_et hF_et y).1 := by
  intro p a E E' eD
  let Sec := stackProjectiveBundleSections hY F_et hF_et
  have hsec_eq : stackProjTestSection Y hY F_et hF_et y' =
      Sec.map a.op (stackProjTestSection Y hY F_et hF_et y) :=
    stackProjectiveBundleSection_map Y hY F_et hF_et f
  rw [hsec_eq]
  change (Sec.map a.op (stackProjTestSection Y hY F_et hF_et y)).1 ≫
      projectiveBundleTestMap hY F_et hF_et a =
    a.base ≫ (stackProjTestSection Y hY F_et hF_et y).1
  exact (projectiveBundleTestMap_isPullback hY F_et hF_et a).lift_fst _ _ _

end StackTautologicalEtale

section StackTautologicalEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)

/-- The pullback congruence isomorphism on `FiniteLocallyFreeSheaf` along equal scheme maps. -/
def finiteLocallyFreePullbackCongr {T' T : Scheme.{u}} {f g : T' ⟶ T} (h : f = g)
    (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullback f).obj E ≅ (FiniteLocallyFreeSheaf.pullback g).obj E :=
  ObjectProperty.isoMk _
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≪≫
      (Scheme.Modules.pullbackCongr h).app E.obj ≪≫
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E)).symm)

/-- The underlying module map of `finiteLocallyFreePullbackCongr` is the scheme-module
congruence map transported across the canonical pullback-object identifications. -/
private theorem finiteLocallyFreePullbackCongr_hom {T' T : Scheme.{u}} {f g : T' ⟶ T}
    (h : f = g) (E : FiniteLocallyFreeSheaf T) :
    (finiteLocallyFreePullbackCongr h E).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≫
        (Scheme.Modules.pullbackCongr h).hom.app E.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm := by
  rfl

end StackTautologicalEtale

section StackTautologicalEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)

/-- The coherent base-change transition isomorphism for `L = 𝒪(-1)` along an arrow `f : y' ⟶ y`
in the big site of `P_Y(F_et)`. -/
def tautologicalLineTrans
    {y' y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    (FiniteLocallyFreeSheaf.pullback f.base).obj (tautologicalLineObj Y hY F_et hF_et y) ≅
      tautologicalLineObj Y hY F_et hF_et y' :=
  let p := (stackProjectiveBundleProj Y hY F_et hF_et).left
  let a : stackProjTestPoint Y hY F_et hF_et y' ⟶ stackProjTestPoint Y hY F_et hF_et y :=
    (Pseudofunctor.CoGrothendieck.map p).map f
  let E := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
  let E' := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y'))
  let e_a := stackProjNativeComparison Y.X hY F_et hF_et a
  let eD := dualPullbackIsoOfIso a.base E E' e_a
  let pbMap := @Scheme.Modules.projectiveBundleMap.{u} _ _ a.base
    (dualQuasicoherent E).obj (dualQuasicoherent E').obj
    (dualQuasicoherent E).property (dualQuasicoherent E').property
    eD.hom (IsIso.epi_of_iso eD.hom)
  let s := (stackProjTestSection Y hY F_et hF_et y).1
  let s' := (stackProjTestSection Y hY F_et hF_et y').1
  let hsec := stackProjTestSection_naturality Y hY F_et hF_et f
  let L := (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent E))
  (FiniteLocallyFreeSheaf.pullbackComp f.base s).app L ≪≫
    finiteLocallyFreePullbackCongr hsec.symm L ≪≫
    (FiniteLocallyFreeSheaf.pullbackComp s' pbMap).symm.app L ≪≫
    (FiniteLocallyFreeSheaf.pullback s').mapIso
      (schemeTautologicalLineBaseChange a.base (dualQuasicoherent E) (dualQuasicoherent E') eD)

/-- The hom of the tautological-line transition is the composite of the pullback comparison,
the section-map congruence, and the scheme tautological-line base-change map. -/
private theorem tautologicalLineTrans_hom {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)
    {y' y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    let p := (stackProjectiveBundleProj Y hY F_et hF_et).left
    let a : stackProjTestPoint Y hY F_et hF_et y' ⟶ stackProjTestPoint Y hY F_et hF_et y :=
      (Pseudofunctor.CoGrothendieck.map p).map f
    let E := projectiveBundleTestModule hY F_et hF_et
      (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
    let E' := projectiveBundleTestModule hY F_et hF_et
      (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y'))
    let eD := dualPullbackIsoOfIso a.base E E'
      (stackProjNativeComparison Y.X hY F_et hF_et a)
    let pbMap := @Scheme.Modules.projectiveBundleMap.{u} _ _ a.base
      (dualQuasicoherent E).obj (dualQuasicoherent E').obj
      (dualQuasicoherent E).property (dualQuasicoherent E').property
      eD.hom (IsIso.epi_of_iso eD.hom)
    let s := (stackProjTestSection Y hY F_et hF_et y).1
    let s' := (stackProjTestSection Y hY F_et hF_et y').1
    let hsec := stackProjTestSection_naturality Y hY F_et hF_et f
    let L := (InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent E))
    (tautologicalLineTrans Y hY F_et hF_et f).hom =
      (FiniteLocallyFreeSheaf.pullbackComp f.base s).hom.app L ≫
        (finiteLocallyFreePullbackCongr hsec.symm L).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp s' pbMap).inv.app L ≫
        (FiniteLocallyFreeSheaf.pullback s').map
          (schemeTautologicalLineBaseChange a.base (dualQuasicoherent E)
            (dualQuasicoherent E') eD).hom := by
  rfl

end StackTautologicalEtale

section StackTautologicalEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)

/-- The hom of the native test-module comparison along an identity arrow is the
identity-pullback comparison. Here `F_et` admits rank-`ρ` frames on a cover of the
terminal sheaf (`hF_et`), and `x` is an object of the contravariant Grothendieck
construction of `Y`'s scheme pseudofunctor. -/
private theorem nativeComparisonHom_id_aux
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (projectiveBundleNativeComparison hY F_et hF_et (𝟙 x)).hom =
      (Scheme.Modules.pullbackId x.base).hom.app
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint x)).obj :=
  projectiveBundleNativeComparison_id hY F_et hF_et x

/-- The native test module transition along an identity is the pullback unit. -/
@[blueprint "native_test_module_transition_id"]
private theorem stackProjNativeComparison_proj_id
    (y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck) :
    let P : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck ⥤
        Y.X.toSchPseudofunctor.CoGrothendieck :=
      Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F_et hF_et).left
    (stackProjNativeComparison Y.X hY F_et hF_et (P.map (𝟙 y))).hom =
      (FiniteLocallyFreeSheaf.pullbackId y.base).hom.app
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint (P.obj y))) := by
  let P : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck ⥤
      Y.X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F_et hF_et).left
  have hcmp (a b : P.obj y ⟶ P.obj y) (hab : a = b) :
      HEq (stackProjNativeComparison Y.X hY F_et hF_et a).hom
        (stackProjNativeComparison Y.X hY F_et hF_et b).hom := by
    subst b
    rfl
  have he : (stackProjNativeComparison Y.X hY F_et hF_et (P.map (𝟙 y))).hom =
      (stackProjNativeComparison Y.X hY F_et hF_et (𝟙 (P.obj y))).hom :=
    eq_of_heq (hcmp _ _ (P.map_id y))
  have hnat : (projectiveBundleNativeComparison hY F_et hF_et (𝟙 (P.obj y))).hom =
      (Scheme.Modules.pullbackId (P.obj y).base).hom.app
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint (P.obj y))).obj :=
    nativeComparisonHom_id_aux Y hY F_et hF_et (P.obj y)
  show (stackProjNativeComparison Y.X hY F_et hF_et (P.map (𝟙 y))).hom = _
  rw [he]
  apply ObjectProperty.hom_ext
  simp only [stackProjNativeComparison_hom_hom, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom,
    hnat]
  rfl

/-- The pullback of the scheme tautological inclusion to a test scheme, with its
target identified with the native test module by the section equation. -/
@[blueprint "tautological_native_inclusion"]
private def nativeTautologicalInclAtPoint (y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck) :
    tautologicalLineObj Y hY F_et hF_et y ⟶
      projectiveBundleTestModule hY F_et hF_et
        (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y)) := by
  let E := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
  let s := stackProjTestSection Y hY F_et hF_et y
  let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : y.base.Modules)
  exact ObjectProperty.homMk
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s.1 _) ≫
      (Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp s.1 π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr s.2).hom.app E.obj ≫
      (Scheme.Modules.pullbackId y.base).hom.app E.obj)

/-- The tautological inclusion into the native test module is a monomorphism. -/
@[blueprint "tautological_native_inclusion_mono"]
private theorem nativeTautologicalInclAtPoint_mono (y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck) :
    Mono (nativeTautologicalInclAtPoint Y hY F_et hF_et y) := by
  let E := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
  let s := stackProjTestSection Y hY F_et hF_et y
  let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : y.base.Modules)
  have h1 : Mono ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E)) :=
    schemeTautologicalIncl_pullback_mono E s.1
  have h2 : IsIso ((Scheme.Modules.pullbackComp s.1 π).hom.app E.obj) :=
    inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp s.1 π).app E.obj).hom))
  have h3 : IsIso ((Scheme.Modules.pullbackCongr s.2).hom.app E.obj) :=
    inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr s.2).app E.obj).hom))
  have h4 : IsIso ((Scheme.Modules.pullbackId y.base).hom.app E.obj) :=
    inferInstanceAs (IsIso (((Scheme.Modules.pullbackId y.base).app E.obj).hom))
  let L : FiniteLocallyFreeSheaf _ :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent E))
  have hcomp : Mono (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s.1 L) ≫
      (Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp s.1 π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr s.2).hom.app E.obj ≫
      (Scheme.Modules.pullbackId y.base).hom.app E.obj) := by
    refine mono_comp' (IsIso.mono_of_iso _) (mono_comp' ?_ (mono_comp' ?_ (mono_comp' ?_ ?_)))
    · exact h1
    · exact @IsIso.mono_of_iso _ _ _ _ _ h2
    · exact @IsIso.mono_of_iso _ _ _ _ _ h3
    · exact @IsIso.mono_of_iso _ _ _ _ _ h4
  have heq : (nativeTautologicalInclAtPoint Y hY F_et hF_et y).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s.1 L) ≫
        (Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp s.1 π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr s.2).hom.app E.obj ≫
        (Scheme.Modules.pullbackId y.base).hom.app E.obj := by
    unfold nativeTautologicalInclAtPoint
    exact ObjectProperty.homMk_hom _
  have hmono : Mono (nativeTautologicalInclAtPoint Y hY F_et hF_et y).hom := by
    rw [heq]
    exact hcomp
  exact Functor.mono_of_mono_map (ObjectProperty.ι _) hmono

/-- The native inclusions commute with the transition along each test-point arrow. -/
@[blueprint "tautological_native_inclusion_base_change"]
private theorem nativeTautologicalInclAtPoint_baseChange
    {y' y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    let P := Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F_et hF_et).left
    (tautologicalLineTrans Y hY F_et hF_et f).hom ≫
        nativeTautologicalInclAtPoint Y hY F_et hF_et y' =
      (FiniteLocallyFreeSheaf.pullback f.base).map
          (nativeTautologicalInclAtPoint Y hY F_et hF_et y) ≫
        (stackProjNativeComparison Y.X hY F_et hF_et (P.map f)).hom := by
  intro P
  let p := (stackProjectiveBundleProj Y hY F_et hF_et).left
  let a : stackProjTestPoint Y hY F_et hF_et y' ⟶ stackProjTestPoint Y hY F_et hF_et y :=
    (Pseudofunctor.CoGrothendieck.map p).map f
  let E := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
  let E' := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y'))
  let e := stackProjNativeComparison Y.X hY F_et hF_et a
  let eD := dualPullbackIsoOfIso a.base E E' e
  let F := @Scheme.Modules.projectiveBundleMap.{u} _ _ a.base
    (dualQuasicoherent E).obj (dualQuasicoherent E').obj
    (dualQuasicoherent E).property (dualQuasicoherent E').property
    eD.hom (IsIso.epi_of_iso eD.hom)
  let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : y.base.Modules)
  let π' := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : y'.base.Modules)
  have hsq : F ≫ π = π' ≫ a.base :=
    (projectiveBundleMap_ofIso_isPullback a.base (dualQuasicoherent E).obj
      (dualQuasicoherent E').obj eD).w
  let s := stackProjTestSection Y hY F_et hF_et y
  let s' := stackProjTestSection Y hY F_et hF_et y'
  have hsec : s'.1 ≫ F = f.base ≫ s.1 :=
    stackProjTestSection_naturality Y hY F_et hF_et f
  obtain ⟨iE, -, -, hiE, -, -⟩ := schemeTautologicalIncl_flf E
  obtain ⟨iE', -, -, hiE', -, -⟩ := schemeTautologicalIncl_flf E'
  have hκ : ∀ {X Z : Scheme.{u}} {k k' : X ⟶ Z} (h : k = k') (A : FiniteLocallyFreeSheaf Z),
      (finiteLocallyFreePullbackCongr h A).hom =
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj A) h) := by
    intro X Z k k' h A
    subst h
    apply ObjectProperty.hom_ext
    simp [finiteLocallyFreePullbackCongr_hom, Scheme.Modules.pullbackCongr]
  let L := (InvertibleSheaf.toFiniteLocallyFree _).obj
    (schemeTautologicalLine (dualQuasicoherent E))
  let L' := (InvertibleSheaf.toFiniteLocallyFree _).obj
    (schemeTautologicalLine (dualQuasicoherent E'))
  have hn : nativeTautologicalInclAtPoint Y hY F_et hF_et y =
      (FiniteLocallyFreeSheaf.pullback s.1).map iE ≫
        (FiniteLocallyFreeSheaf.pullbackComp s.1 π).hom.app E ≫
        (finiteLocallyFreePullbackCongr s.2 E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackId y.base).hom.app E := by
    unfold nativeTautologicalInclAtPoint
    exact nativeIncl_homMk_eq π s.1 s.2 E L (schemeTautologicalIncl E) iE hiE _ (hκ s.2 E)
  have hn' : nativeTautologicalInclAtPoint Y hY F_et hF_et y' =
      (FiniteLocallyFreeSheaf.pullback s'.1).map iE' ≫
        (FiniteLocallyFreeSheaf.pullbackComp s'.1 π').hom.app E' ≫
        (finiteLocallyFreePullbackCongr s'.2 E').hom ≫
        (FiniteLocallyFreeSheaf.pullbackId y'.base).hom.app E' := by
    unfold nativeTautologicalInclAtPoint
    exact nativeIncl_homMk_eq π' s'.1 s'.2 E' L' (schemeTautologicalIncl E') iE' hiE' _
      (hκ s'.2 E')
  exact nativeInclBaseChangeSquare f.base π π' F s.1 s'.1 s.2 s'.2 hsq hsec e.hom iE iE' _
    (schemeInclSquare a.base E E' e hsq iE hiE iE' hiE')
    _ (hκ s.2 E) _ (hκ s'.2 E') _ (hκ hsec.symm L) _ hn _ hn'
    _ (tautologicalLineTrans_hom Y hY F_et hF_et f)

/-- For a test-scheme point `y` of the projective bundle stack, the identity transition of
`tautologicalLineObj Y hY F_et hF_et y` is the canonical identity-pullback isomorphism. Here
`hY` says that `Y` is Deligne–Mumford and `hF_et` says that `F_et` has constant rank. -/
theorem tautologicalLineTrans_id
    (y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck) :
    tautologicalLineTrans Y hY F_et hF_et (𝟙 y) =
      (FiniteLocallyFreeSheaf.pullbackId y.base).app (tautologicalLineObj Y hY F_et hF_et y) := by
  let i := nativeTautologicalInclAtPoint Y hY F_et hF_et y
  have : Mono i := nativeTautologicalInclAtPoint_mono Y hY F_et hF_et y
  apply Iso.ext
  apply (cancel_mono i).mp
  refine Eq.trans (nativeTautologicalInclAtPoint_baseChange Y hY F_et hF_et (𝟙 y)) ?_
  let J := FiniteLocallyFreeSheaf.pullback (𝟙 y.base)
  have h := congrArg (fun m => J.map i ≫ m)
    (stackProjNativeComparison_proj_id Y hY F_et hF_et y)
  exact h.trans ((FiniteLocallyFreeSheaf.pullbackId y.base).hom.naturality i)

theorem tautologicalLineTrans_comp
    {y'' y' y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck}
    (f : y'' ⟶ y') (g : y' ⟶ y) :
    tautologicalLineTrans Y hY F_et hF_et (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app
          (tautologicalLineObj Y hY F_et hF_et y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          (tautologicalLineTrans Y hY F_et hF_et g)) ≪≫
      tautologicalLineTrans Y hY F_et hF_et f := by
  let P : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck ⥤
      Y.X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F_et hF_et).left
  let E := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
  let i (z : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck) :=
    nativeTautologicalInclAtPoint Y hY F_et hF_et z
  have : Mono (i y'') := nativeTautologicalInclAtPoint_mono Y hY F_et hF_et y''
  let H := FiniteLocallyFreeSheaf.pullback f.base
  let K := FiniteLocallyFreeSheaf.pullback g.base
  let μ := (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv
  let L := tautologicalLineObj Y hY F_et hF_et y
  let c_f := (stackProjNativeComparison Y.X hY F_et hF_et (P.map f)).hom
  let c_g := (stackProjNativeComparison Y.X hY F_et hF_et (P.map g)).hom
  have h_f : (tautologicalLineTrans Y hY F_et hF_et f).hom ≫ i y'' =
      H.map (i y') ≫ c_f :=
    nativeTautologicalInclAtPoint_baseChange Y hY F_et hF_et f
  have h_g : (tautologicalLineTrans Y hY F_et hF_et g).hom ≫ i y' =
      K.map (i y) ≫ c_g :=
    nativeTautologicalInclAtPoint_baseChange Y hY F_et hF_et g
  have h_c : (stackProjNativeComparison Y.X hY F_et hF_et
      (P.map (f ≫ g))).hom = μ.app E ≫ H.map c_g ≫ c_f := by
    have hcmp (a b : P.obj y'' ⟶ P.obj y) (hab : a = b) :
        HEq (stackProjNativeComparison Y.X hY F_et hF_et a).hom
          (stackProjNativeComparison Y.X hY F_et hF_et b).hom := by
      subst b
      rfl
    have he : (stackProjNativeComparison Y.X hY F_et hF_et (P.map (f ≫ g))).hom =
        (stackProjNativeComparison Y.X hY F_et hF_et (P.map f ≫ P.map g)).hom :=
      eq_of_heq (hcmp _ _ (P.map_comp f g))
    exact he.trans (stackProjNativeComparison_comp_hom hY F_et hF_et (P.map f) (P.map g))
  let U := FiniteLocallyFreeSheaf.pullback (f.base ≫ g.base)
  let t := (tautologicalLineTrans Y hY F_et hF_et g).hom
  have hn : U.map (i y) ≫ μ.app E = μ.app L ≫ H.map (K.map (i y)) :=
    μ.naturality (i y)
  apply Iso.ext
  apply (cancel_mono (i y'')).mp
  refine Eq.trans (nativeTautologicalInclAtPoint_baseChange Y hY F_et hF_et (f ≫ g)) ?_
  refine Eq.trans (congrArg (fun m => U.map (i y) ≫ m) h_c) ?_
  have h₁ : U.map (i y) ≫ μ.app E ≫ H.map c_g ≫ c_f =
      μ.app L ≫ H.map (K.map (i y)) ≫ H.map c_g ≫ c_f := by
    let d := H.map c_g ≫ c_f
    exact (Category.assoc (U.map (i y)) (μ.app E) d).symm.trans
      ((congrArg (fun m => m ≫ d) hn).trans
        (Category.assoc (μ.app L) (H.map (K.map (i y))) d))
  refine h₁.trans ?_
  have h₂ : H.map (t ≫ i y') = H.map (K.map (i y)) ≫ H.map c_g :=
    (congrArg H.map h_g).trans (H.map_comp (K.map (i y)) c_g)
  refine Eq.trans (((congrArg (fun m => μ.app L ≫ m ≫ c_f) h₂).trans
    (congrArg (fun m => μ.app L ≫ m)
      (Category.assoc (H.map (K.map (i y))) (H.map c_g) c_f))).symm) ?_
  let r := (tautologicalLineTrans Y hY F_et hF_et f).hom
  change μ.app L ≫ H.map (t ≫ i y') ≫ c_f = ((μ.app L ≫ H.map t) ≫ r) ≫ i y''
  refine Eq.trans ?_ (Category.assoc (μ.app L ≫ H.map t) r (i y'')).symm
  refine Eq.trans ?_ (Category.assoc (μ.app L) (H.map t) (r ≫ i y'')).symm
  exact ((congrArg (fun m => μ.app L ≫ m ≫ c_f) (H.map_comp t (i y'))).trans
    (congrArg (fun m => μ.app L ≫ m)
      (Category.assoc (H.map t) (H.map (i y')) c_f))).trans
    (congrArg (fun m => μ.app L ≫ H.map t ≫ m) h_f.symm)

end StackTautologicalEtale

section StackTautologicalEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)

/-- The tautological line subbundle `L = 𝒪(-1)` on `P_Y(F_et)` as a Cartesian finite locally
free module: at each test point `(T → Y, s : T → P_T)`, its scheme pullback is `s^* 𝒪_{P_T}(-1)`,
with transition isomorphisms induced by `schemeTautologicalLineBaseChange`. -/
def tautologicalLineModule :
    StackFiniteLocallyFreeModule (stackProjectiveBundleStack Y hY F_et hF_et).X :=
  stackFiniteLocallyFree_ofTrans
    (tautologicalLineObj Y hY F_et hF_et)
    (fun f => tautologicalLineTrans Y hY F_et hF_et f)
    (tautologicalLineTrans_id Y hY F_et hF_et)
    (fun f g => tautologicalLineTrans_comp Y hY F_et hF_et f g)

end StackTautologicalEtale

section StackTautologicalEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)

theorem tautologicalLineDual_rank_eq
    (y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck)
    (t : y.base) :
    (tautologicalLineObj Y hY F_et hF_et y).dual.rank t = 1 := by
  let E := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
  let s := (stackProjTestSection Y hY F_et hF_et y).1
  let L_inv : InvertibleSheaf y.base :=
    ((InvertibleSheaf.pullback s).obj (schemeTautologicalLine (dualQuasicoherent E))).dual
  have hEq : (tautologicalLineObj Y hY F_et hF_et y).dual =
      (InvertibleSheaf.toFiniteLocallyFree _).obj L_inv := by
    apply ObjectProperty.FullSubcategory.ext
    rw [FiniteLocallyFreeSheaf.dual_obj]
    change SheafOfModules.dual (tautologicalLineObj Y hY F_et hF_et y).obj = L_inv.obj
    rw [InvertibleSheaf.dual_obj]
    congr 1
    change ((FiniteLocallyFreeSheaf.pullback s).obj _).obj = _
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]
    rfl
  rw [hEq]
  exact InvertibleSheaf.rank_toFiniteLocallyFree_apply L_inv t

end StackTautologicalEtale

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- The component of the tautological inclusion `𝒪(-1) ⟶ p^* F` on global sections over a
test-scheme point `y`. -/
def stackTautologicalInclusionApp
    (y : ((stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ) :
    ((tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).carrier.val.obj y) ⟶
      ((stackFiniteLocallyFree_pullback
        (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F).carrier.val.obj y) :=
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
  let x := stackProjTestPoint Y hY F_et hF_et y.unop
  let toPullback : (tautologicalLineObj Y hY F_et hF_et y.unop).obj.val.obj (op ⊤) ⟶
      (F.pullback x).obj.val.obj (op ⊤) :=
    (tautologicalInclAtPoint Y hY F hF y.unop).val.app (op ⊤)
  let toBig : (F.pullback x).obj.val.obj (op ⊤) ⟶
      ((Scheme.Modules.pullback (𝟙 x.base)).obj (F.pullback x).obj).val.obj (op ⊤) :=
    ((Scheme.Modules.pullbackId x.base).inv.app (F.pullback x).obj).val.app (op ⊤)
  let toCarrier : ((Scheme.Modules.pullback (𝟙 x.base)).obj (F.pullback x).obj).val.obj (op ⊤) ⟶
      F.carrier.val.obj (op x) :=
    (F.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
  toPullback ≫ toBig ≫ toCarrier

end StackTautological

section CartesianTestSections
variable {Z Yb : StackInGroupoids.{u}} {p : StackInGroupoids.Hom Z Yb}
  {Fmod : StackFiniteLocallyFreeModule Yb}
  {obj : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf z.base}
  {trans : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z' ⟶ z),
    (FiniteLocallyFreeSheaf.pullback a.base).obj (obj z) ≅ obj z'}

/-- The component on global sections of a test-scheme inclusion into a Cartesian
module, transported through the identity-pullback and slice comparisons. -/
private def stackTestSectionApp
    (incl : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (obj z).obj ⟶ (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj)
    (z : Z.toSchPseudofunctor.CoGrothendieck) :
    ((obj z).obj.val.obj (op ⊤)) ⟶
      Fmod.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj z)) :=
  (incl z).val.app (op ⊤) ≫
    ((Scheme.Modules.pullbackId (((Pseudofunctor.CoGrothendieck.map p).obj z).base)).inv.app
      (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj).val.app (op ⊤) ≫
    (Fmod.pullbackIso ((Pseudofunctor.CoGrothendieck.map p).obj z)).inv.app
      (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map p).obj z))))

private theorem stackTestSectionApp_naturality_of_square
    {incl : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (obj z).obj ⟶ (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z)).obj}
    {trans_id : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 z) = (FiniteLocallyFreeSheaf.pullbackId z.base).app (obj z)}
    {trans_comp : ∀ {z'' z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z'' ⟶ z') (b : z' ⟶ z),
      trans (a ≫ b) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj z) ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (trans b)) ≪≫ trans a}
    {z' z : Z.toSchPseudofunctor.CoGrothendieck} (a : z' ⟶ z)
    (hsquare :
      (trans a).hom.hom ≫ incl z' =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z)) ≫
        (Scheme.Modules.pullback a.base).map (incl z) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (Fmod.pullback ((Pseudofunctor.CoGrothendieck.map p).obj z))).symm ≫
        (stackFiniteLocallyFree_trans Fmod ((Pseudofunctor.CoGrothendieck.map p).map a)).hom.hom) :
    (stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp).carrier.val.map a.op ≫
        (ModuleCat.restrictScalars _).map (stackTestSectionApp incl z') =
      stackTestSectionApp incl z ≫
        (stackFiniteLocallyFree_pullback p Fmod).carrier.val.map a.op := by
  apply ModuleCat.hom_ext
  ext s
  show (stackTestSectionApp incl z').hom ((stackFiniteLocallyFree_restrictOfTrans obj trans a) s) =
    ((stackFiniteLocallyFree_pullback p Fmod).carrier.val.map a.op).hom
      ((stackTestSectionApp incl z).hom s)
  set X := (Pseudofunctor.CoGrothendieck.map p).obj z with hX
  set X' := (Pseudofunctor.CoGrothendieck.map p).obj z' with hX'
  set aY := (Pseudofunctor.CoGrothendieck.map p).map a with haYdef
  have haYbase : aY.base = a.base := rfl
  have hLHS : (stackTestSectionApp incl z').hom ((stackFiniteLocallyFree_restrictOfTrans obj trans a) s) =
      ((Fmod.pullbackIso X').inv.app (op (Over.mk (𝟙 X')))).hom
        ((((Scheme.Modules.pullbackId X'.base).inv.app (Fmod.pullback X').obj).val.app (op ⊤)).hom
          (((incl z').val.app (op ⊤)).hom ((stackFiniteLocallyFree_restrictOfTrans obj trans a) s))) := rfl
  have hRHS : ((stackFiniteLocallyFree_pullback p Fmod).carrier.val.map a.op).hom
        ((stackTestSectionApp incl z).hom s) =
      (Fmod.carrier.val.map aY.op).hom
        (((Fmod.pullbackIso X).inv.app (op (Over.mk (𝟙 X)))).hom
          ((((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj).val.app (op ⊤)).hom
            (((incl z).val.app (op ⊤)).hom s))) := rfl
  have hsq_app : ((incl z').val.app (op ⊤)).hom
        ((stackFiniteLocallyFree_restrictOfTrans obj trans a) s) =
      ((stackFiniteLocallyFree_trans Fmod aY).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X)).symm).val.app
          (op ⊤)).hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤
            (((incl z).val.app (op ⊤)).hom s))) := by
    have hcancelL : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z))).val.app
          (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z)).symm).val.app
          (op ⊤)).hom (a.base.pullbackSections (obj z).obj ⊤ s)) =
        a.base.pullbackSections (obj z).obj ⊤ s := by
      have h := congrArg (fun φ => φ.val.app (op ⊤))
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z))).inv_hom_id
      exact congrArg (fun φ => φ.hom (a.base.pullbackSections (obj z).obj ⊤ s)) h
    have hnatsec : (((Scheme.Modules.pullback a.base).map (incl z)).val.app (op ⊤)).hom
          (a.base.pullbackSections (obj z).obj ⊤ s) =
        a.base.pullbackSections (Fmod.pullback X).obj ⊤ (((incl z).val.app (op ⊤)).hom s) := by
      exact AlgebraicGeometry.Scheme.Hom.pullbackSections_naturality a.base (obj z).obj ⊤ (incl z) s
    have h1 := congrArg (fun φ => φ.val.app (op ⊤)) hsquare
    have h2 := congrArg (fun φ => φ.hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj z)).symm).val.app (op ⊤)).hom
        (a.base.pullbackSections (obj z).obj ⊤ s))) h1
    refine Eq.trans h2 ?_
    exact congrArg (fun t => ((stackFiniteLocallyFree_trans Fmod aY).hom.hom.val.app (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X)).symm).val.app
        (op ⊤)).hom t))
      ((congrArg (fun t => (((Scheme.Modules.pullback a.base).map (incl z)).val.app (op ⊤)).hom t)
        hcancelL).trans hnatsec)
  have htrans_app : ((stackFiniteLocallyFree_trans Fmod aY).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X)).symm).val.app
          (op ⊤)).hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤
            (((incl z).val.app (op ⊤)).hom s))) =
      (((Scheme.Modules.pullbackId X'.base).hom.app (Fmod.pullback X').obj).val.app (op ⊤)).hom
        (((Fmod.pullbackIso X').hom.app (op (Over.mk (𝟙 X')))).hom
          (((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom
            (a.base.pullbackSections (Fmod.pullback X).obj ⊤
              (((incl z).val.app (op ⊤)).hom s)))) := by
    have hcancelF : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base
          (Fmod.pullback X))).val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X)).symm).val.app
          (op ⊤)).hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤
            (((incl z).val.app (op ⊤)).hom s))) =
        a.base.pullbackSections (Fmod.pullback X).obj ⊤
          (((incl z).val.app (op ⊤)).hom s) := by
      have h := congrArg (fun φ => φ.val.app (op ⊤))
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (Fmod.pullback X))).inv_hom_id
      exact congrArg (fun φ => φ.hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤
        (((incl z).val.app (op ⊤)).hom s))) h
    have h := stackFiniteLocallyFree_transApp_top_slice Fmod aY
    refine Eq.trans (congrArg (fun φ => φ.hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (Fmod.pullback X)).symm).val.app
        (op ⊤)).hom (a.base.pullbackSections (Fmod.pullback X).obj ⊤
          (((incl z).val.app (op ⊤)).hom s)))) h) ?_
    exact congrArg (fun t => (((Scheme.Modules.pullbackId X'.base).hom.app
        (Fmod.pullback X').obj).val.app (op ⊤)).hom
      (((Fmod.pullbackIso X').hom.app (op (Over.mk (𝟙 X')))).hom
        (((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom t))) hcancelF
  have hnat_app : ((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom
        (a.base.pullbackSections (Fmod.pullback X).obj ⊤
          (((incl z).val.app (op ⊤)).hom s)) =
      (Fmod.carrier.val.map aY.op).hom
        (((Fmod.pullbackIso X).inv.app (op (Over.mk (𝟙 X)))).hom
          ((((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj).val.app (op ⊤)).hom
            (((incl z).val.app (op ⊤)).hom s))) := by
    set u0 := ((incl z).val.app (op ⊤)).hom s with hu0
    set tApp := ((Fmod.pullbackIso X).inv.app (op (Over.mk (𝟙 X)))).hom
      ((((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj).val.app (op ⊤)).hom u0)
      with htApp
    have hhomt : ((Fmod.pullbackIso X).hom.app (op (Over.mk (𝟙 X)))).hom tApp =
        (((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj).val.app (op ⊤)).hom u0 := by
      have h := congrArg (fun φ => φ.app (op (Over.mk (𝟙 X)))) (Fmod.pullbackIso X).inv_hom_id
      exact congrArg (fun φ => φ.hom
        ((((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj).val.app (op ⊤)).hom u0)) h
    have hnatEl : ((Fmod.pullbackIso X).hom.app (op (Over.mk aY))).hom
          ((Fmod.carrier.val.map aY.op).hom tApp) =
        aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0 := by
      set g : Over.mk aY ⟶ Over.mk (𝟙 X) := Over.homMk aY (Category.comp_id aY) with hg
      have hnat := (Fmod.pullbackIso X).hom.naturality g.op
      have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ tApp) hnat
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      refine Eq.trans h2 ?_
      refine Eq.trans (congrArg (fun t => ((Fmod.pullback X).obj.bigPresheaf.map
        ((Over.post (forget Yb.toSchPseudofunctor) (X := X)).map g).op).hom t) hhomt) ?_
      refine Eq.trans (AlgebraicGeometry.Scheme.Modules.bigPresheaf_map_apply
        (Fmod.pullback X).obj ((Over.post (forget Yb.toSchPseudofunctor) (X := X)).map g) _) ?_
      refine Eq.trans (AlgebraicGeometry.Scheme.Modules.bigSectionsRestrict_apply
        (Fmod.pullback X).obj ((Over.post (forget Yb.toSchPseudofunctor) (X := X)).map g) _) ?_
      have hsec : aY.base.pullbackSections ((Scheme.Modules.pullback (𝟙 X.base)).obj
            (Fmod.pullback X).obj) ⊤
          ((((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj).val.app (op ⊤)).hom u0) =
          (((Scheme.Modules.pullback aY.base).map
            ((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj)).app (aY.base ⁻¹ᵁ ⊤))
            (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0) :=
        (AlgebraicGeometry.Scheme.Hom.pullbackSections_naturality aY.base (Fmod.pullback X).obj ⊤
          ((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj) u0).symm
      refine Eq.trans (congrArg (fun t => (((Scheme.Modules.pullbackComp aY.base (𝟙 X.base)).hom.app
            (Fmod.pullback X).obj ≫ (Scheme.Modules.pullbackCongr (Category.comp_id aY.base)).hom.app
            (Fmod.pullback X).obj).app ⊤ t)) hsec) ?_
      refine Eq.trans (congrArg (fun φ => φ.app ⊤
        ((((Scheme.Modules.pullback aY.base).map
          ((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj)).app (aY.base ⁻¹ᵁ ⊤))
          (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)))
        (AlgebraicGeometry.Scheme.Modules.pullbackComp_id_hom aY.base (Fmod.pullback X).obj)) ?_
      have hcancelId := congrArg (fun φ => φ.app (Fmod.pullback X).obj)
        (Scheme.Modules.pullbackId X.base).inv_hom_id
      simp only [NatTrans.comp_app] at hcancelId
      show (((Scheme.Modules.pullback aY.base).map
            ((Scheme.Modules.pullbackId X.base).inv.app (Fmod.pullback X).obj) ≫
          (Scheme.Modules.pullback aY.base).map
            ((Scheme.Modules.pullbackId X.base).hom.app (Fmod.pullback X).obj)).app ⊤
          (aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0)) =
        aY.base.pullbackSections (Fmod.pullback X).obj ⊤ u0
      rw [← (Scheme.Modules.pullback aY.base).map_comp, hcancelId]
      simp
    have hcancel : ((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom
          (((Fmod.pullbackIso X).hom.app (op (Over.mk aY))).hom
            ((Fmod.carrier.val.map aY.op).hom tApp)) =
        (Fmod.carrier.val.map aY.op).hom tApp := by
      have h := congrArg (fun φ => φ.app (op (Over.mk aY))) (Fmod.pullbackIso X).hom_inv_id
      exact congrArg (fun φ => φ.hom ((Fmod.carrier.val.map aY.op).hom tApp)) h
    exact (congrArg (fun t => ((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom t)
      hnatEl).symm.trans hcancel
  rw [hLHS, hRHS]
  refine Eq.trans (congrArg (fun t => ((Fmod.pullbackIso X').inv.app (op (Over.mk (𝟙 X')))).hom
    ((((Scheme.Modules.pullbackId X'.base).inv.app (Fmod.pullback X').obj).val.app (op ⊤)).hom t))
    hsq_app) ?_
  refine Eq.trans (congrArg (fun t => ((Fmod.pullbackIso X').inv.app (op (Over.mk (𝟙 X')))).hom
    ((((Scheme.Modules.pullbackId X'.base).inv.app (Fmod.pullback X').obj).val.app (op ⊤)).hom t))
    htrans_app) ?_
  refine Eq.trans (congrArg (fun t => ((Fmod.pullbackIso X').inv.app (op (Over.mk (𝟙 X')))).hom t)
    (congrArg (fun φ => φ.app ⊤ (((Fmod.pullbackIso X').hom.app (op (Over.mk (𝟙 X')))).hom
      (((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom
        (a.base.pullbackSections (Fmod.pullback X).obj ⊤ (((incl z).val.app (op ⊤)).hom s)))))
      (congrArg (fun φ => φ.app (Fmod.pullback X').obj) (Scheme.Modules.pullbackId X'.base).hom_inv_id))) ?_
  refine Eq.trans ?_ hnat_app
  exact congrArg (fun φ => φ.hom (((Fmod.pullbackIso X).inv.app (op (Over.mk aY))).hom
      (a.base.pullbackSections (Fmod.pullback X).obj ⊤ (((incl z).val.app (op ⊤)).hom s))))
    (congrArg (fun φ => φ.app (op (Over.mk (𝟙 X')))) (Fmod.pullbackIso X').hom_inv_id)

end CartesianTestSections

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- The tautological inclusion into the scheme pullback of the original Cartesian
module commutes with the test-point comparison isomorphisms. -/
@[blueprint "tautological_inclusion_at_point_base_change"]
theorem tautologicalInclAtPoint_baseChange
    {y' y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    let G := stackFiniteLocallyFree_toEtale F
    let hG := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
    let P := Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY G hG).left
    (tautologicalLineTrans Y hY G hG f).hom.hom ≫ tautologicalInclAtPoint Y hY F hF y' =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        (tautologicalLineObj Y hY G hG y)) ≫
      (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint Y hY F hF y) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback (P.obj y))).symm ≫
      (stackFiniteLocallyFree_trans F (P.map f)).hom.hom := by
  dsimp only []
  have hnat := nativeTautologicalInclAtPoint_baseChange Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) f
  have hnat' : (tautologicalLineTrans Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) f).hom.hom ≫
        (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y').hom =
      ((FiniteLocallyFreeSheaf.pullback f.base).map
        (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)).hom ≫
        (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom :=
    congrArg (fun φ => φ.hom) hnat
  have hincl : ∀ z : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck,
      tautologicalInclAtPoint Y hY F hF z =
        (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z).hom ≫
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF
            ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj z)).hom.hom := fun z => rfl
  have htrans : (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom ≫
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y')).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))) ≫
        (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫
        (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom := by
    have h := congrArg (fun e => e.hom.hom)
      (stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f))
    simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc] at h
    exact h
  have hcancel : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))) = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have s1 : (tautologicalLineTrans Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) f).hom.hom ≫ tautologicalInclAtPoint Y hY F hF y' = ((tautologicalLineTrans Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) f).hom.hom ≫ (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y').hom) ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y')).hom.hom := by
    rw [hincl y']
    exact (Category.assoc _ _ _).symm
  have s2 : ((tautologicalLineTrans Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) f).hom.hom ≫ (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y').hom) ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y')).hom.hom = (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom) ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y')).hom.hom := by
    erw [hnat', FiniteLocallyFreeSheaf.pullback_map_hom]
    exact congrArg (· ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y')).hom.hom)
      ((Category.assoc _ _ _).trans (congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ ·) (Category.assoc _ _ _)))
  have s3 : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom) ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y')).hom.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ ((stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y')).hom.hom) :=
    (Category.assoc _ _ _).trans
      (congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (fun m => (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ m) (Category.assoc _ _ _))))
  have s4 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ ((stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y')).hom.hom) = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))) ≫ (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom) := by
    erw [htrans]
    rfl
  have s5 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))) ≫ (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom) = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))))) ≫ (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom) :=
    congrArg (fun m => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ m) (Category.assoc _ _ _).symm
  have s6 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)))).symm ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))))) ≫ (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom) = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom := by
    erw [hcancel]
    exact congrArg (fun m => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ m) (Category.id_comp _)
  have s7 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ ((Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom :=
    congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ ·) (Category.assoc _ _ _).symm
  have s8 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ ((Scheme.Modules.pullback f.base).map (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom ≫ (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base).map (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f).base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint Y hY F hF y) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom :=
    congrArg (fun m => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)) ≫ m ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).map f)).hom.hom)
      ((Functor.map_comp (Scheme.Modules.pullback f.base) (nativeTautologicalInclAtPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).hom (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left).obj y)).hom.hom).symm.trans
        (congrArg (Scheme.Modules.pullback f.base).map (hincl y).symm))
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))


/-- A square on the test-scheme sheaves gives the corresponding square on sections
after the canonical slice comparisons to the Cartesian carrier. -/
@[blueprint "cartesian_module_map_on_test_sections"]
private theorem stackTautologicalInclusionApp_naturality_of_square
    {y y' : ((stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ}
    (f : y ⟶ y')
    (hsquare :
      let G := stackFiniteLocallyFree_toEtale F
      let hG := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
      let P := Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY G hG).left
      (tautologicalLineTrans Y hY G hG f.unop).hom.hom ≫ tautologicalInclAtPoint Y hY F hF y'.unop =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (tautologicalLineObj Y hY G hG y.unop)) ≫
        (Scheme.Modules.pullback f.unop.base).map (tautologicalInclAtPoint Y hY F hF y.unop) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base (F.pullback (P.obj y.unop))).symm ≫
        (stackFiniteLocallyFree_trans F (P.map f.unop)).hom.hom)
    :
    (tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).carrier.val.map f ≫
        (ModuleCat.restrictScalars _).map (stackTautologicalInclusionApp Y hY F hF y') =
      stackTautologicalInclusionApp Y hY F hF y ≫
        (stackFiniteLocallyFree_pullback
          (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F).carrier.val.map f := by
  exact stackTestSectionApp_naturality_of_square f.unop hsquare

theorem stackTautologicalInclusion_naturality
    {y y' : ((stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ}
    (f : y ⟶ y') :
    (tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).carrier.val.map f ≫
        (ModuleCat.restrictScalars _).map (stackTautologicalInclusionApp Y hY F hF y') =
      stackTautologicalInclusionApp Y hY F hF y ≫
        (stackFiniteLocallyFree_pullback
          (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F).carrier.val.map f := by
  exact stackTautologicalInclusionApp_naturality_of_square Y hY F hF f
    (tautologicalInclAtPoint_baseChange Y hY F hF f.unop)

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- The tautological inclusion `𝒪(-1) ⟶ p^* F` of sheaves of modules on the big fppf site
of `P_Y(F)`. -/
def stackTautologicalInclusion :
    (tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).carrier ⟶
      (stackFiniteLocallyFree_pullback
        (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F).carrier where
  val :=
    { app := stackTautologicalInclusionApp Y hY F hF
      naturality := fun {_ _} f => stackTautologicalInclusion_naturality Y hY F hF f }

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- The tautological line subbundle package on `P_Y(F)`: the Cartesian line subbundle
`L = 𝒪(-1)`, its dual `𝒪(1) = L^∨`, and the tautological inclusion `L ⟶ p^* F` on the
big fppf site of `P_Y(F)`. -/
structure StackTautologicalLineSubbundle {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) where
  /-- The tautological line subbundle `L = 𝒪(-1)` on `P_Y(F)`. -/
  line : StackFiniteLocallyFreeModule
    (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X
  /-- The twisting line bundle `𝒪(1) = L^∨` on `P_Y(F)`. -/
  twisting : StackFiniteLocallyFreeModule
    (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X
  /-- The tautological inclusion `L ⟶ p^* F` on `P_Y(F)`. -/
  inclusion : line.carrier ⟶
    (stackFiniteLocallyFree_pullback
      (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left F).carrier
  /-- `line` is the canonical tautological line subbundle `𝒪(-1)`. -/
  line_eq :
    line = tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
  /-- `twisting` is the canonical dual `𝒪(1) = 𝒪(-1)^∨`. -/
  twisting_eq :
    twisting = stackFiniteLocallyFree_dual
      (tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
  /-- `inclusion` agrees with the canonical tautological inclusion `𝒪(-1) ⟶ p^* F`. -/
  inclusion_eq :
    inclusion = eqToHom (congrArg StackFiniteLocallyFreeModule.carrier line_eq) ≫
      stackTautologicalInclusion Y hY F hF
  /-- At every test-scheme point, `𝒪(1)` is the dual of `L = 𝒪(-1)`. -/
  twisting_pullback_eq :
    ∀ y, twisting.pullback y = (line.pullback y).dual
  /-- `L = 𝒪(-1)` has constant rank `1` (vacuously true in rank `0` on the empty stack). -/
  line_rank_eq :
    ∀ (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)
      (t : y.base), (line.pullback y).rank t = 1
  /-- `𝒪(1)` has constant rank `1` (vacuously true in rank `0` on the empty stack). -/
  twisting_rank_eq :
    ∀ (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)
      (t : y.base), (twisting.pullback y).rank t = 1

/-- The tautological line subbundle `L = 𝒪(-1) ⊂ p^* F` and its dual `𝒪(1) = L^∨` on the
stack projective bundle `p : P_Y(F) → Y`. On every scheme chart `T → Y`, the relative `Proj`
of `Sym(F_T^∨)` carries the canonical degree-one quotient `π^* F_T^∨ ⟶ 𝒪(1)` whose dual gives
`𝒪(-1) ⊂ π^* F_T`; pulling back along the section component of each test-scheme point `(T → Y, s)`
of `P_Y(F)` with its coherent base-change comparisons defines the Cartesian modules and inclusion.
In rank zero this specializes uniformly to the unique module and inclusion on the empty stack. -/
@[blueprint "def.locally_free_section_zero_substack.stack_tautological_line_subbundle"]
def stackTautologicalLineSubbundle {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    StackTautologicalLineSubbundle Y hY F hF where
  line := tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
  twisting := stackFiniteLocallyFree_dual (tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
  inclusion := stackTautologicalInclusion Y hY F hF
  line_eq := rfl
  twisting_eq := rfl
  inclusion_eq := (Category.id_comp _).symm
  twisting_pullback_eq _ := rfl
  line_rank_eq y t := by
    change ((FiniteLocallyFreeSheaf.pullback (stackProjTestSection Y hY
      (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).1).obj
      ((InvertibleSheaf.toFiniteLocallyFree _).obj _)).rank t = 1
    rw [FiniteLocallyFreeSheaf.rank_pullback]
    exact InvertibleSheaf.rank_toFiniteLocallyFree_apply _ _
  twisting_rank_eq y t := tautologicalLineDual_rank_eq Y hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y t

end StackTautological

end HodgeAtoms.Stack
