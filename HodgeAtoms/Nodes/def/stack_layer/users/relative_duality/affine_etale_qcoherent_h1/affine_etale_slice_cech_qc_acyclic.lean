module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.slice_w_equals_locally_bijective
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingOnCofinalCoverings
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyAtTheTerminalObject
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.CategoryTheory.Sites.FunctorialInjectiveEmbeddings
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.points_lift_of_jointly_surjective
import StacksFrontier.AlgebraicGeometry.Topologies.AmbientTensorPresheaf
import StacksFrontier.AlgebraicGeometry.Topologies.AmbientTensorPresheafCechVanishing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ComplexAlongAFunctor
import StacksFrontier.CategoryTheory.Sites.Continuous.CoveringPullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_finite_refine
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_presentation_over_of_hom
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverTerminal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_cech_qc_acyclic_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_cech_qc_acyclic_tensor
import Mathlib.Algebra.Category.Grp.Zero

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory IsMulCommutative

attribute [local instance] HasExt.standard

namespace HodgeAtoms.Stack

universe u


local notation "Charts(" W ")" =>
  ObjectProperty.FullSubcategory (fun Z : Over W => IsAffineEtaleObject Z.left.left)

/-- A finite affine étale covering remains a standard covering in the chosen
scheme coordinates, so the tensor presheaf has zero positive Čech cohomology. -/
private theorem chartCoverVanishing {X : SchPseudofunctor.{u}}
    {V : AlgebraicSpaceEtaleObject X} {B : Scheme.{u}} [IsAffine B]
    (d : V.V ≅ AlgSpace.ofScheme.obj B) {T : Over B} (hT : T = Over.mk (𝟙 B))
    (E : PreZeroHypercover.{u + 1} T) (hfin : Finite E.I₀)
    (hAff : ∀ i, IsAffine (E.X i).left)
    (Y : E.I₀ → AlgebraicSpaceEtaleObject X) (f : ∀ i, Y i ⟶ V)
    (e : ∀ i, (Y i).V ≅ AlgSpace.ofScheme.obj (E.X i).left)
    (he : ∀ i, (f i).φ ≫ d.hom = (e i).hom ≫ AlgSpace.ofScheme.map (E.X i).hom)
    (hcov : Sieve.ofArrows Y f ∈ etaleTopology X V)
    (M : Type (u + 1)) [AddCommGroup M] [Module (Scheme.Γ.obj (op B)) M]
    (p : ℕ) (hp : 0 < p) :
    IsZero (Stacks.CechSite.cechCohomology E
      (Stacks.AlgebraicGeometry.overTensorPresheaf B M) p) := by
  subst T
  refine Stacks.AlgebraicGeometry.isZero_cechCohomology_succ_overTensorPresheaf
    B M rfl .etale E ?_ p hp
  have hleft (i : E.I₀) : (E.f i).left = (E.X i).hom :=
    (Category.comp_id _).symm.trans (E.f i).w
  refine ⟨hfin, hAff, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro s
    obtain ⟨i, y, hy⟩ := jointly_surjective_of_points_lift (fun i => (E.X i).hom) (by
      intro x
      obtain ⟨Z, g, hg, z, hz⟩ := etaleTopology_pointSurj_gen hcov (Points.map d.inv.hom x)
      obtain ⟨i, k, rfl⟩ := Sieve.ofArrows.exists hg
      let y := Points.map k.φ.hom z
      have hy : Points.map (f i).φ.hom y = Points.map d.inv.hom x :=
        (pointsMap_comp k.φ.hom (f i).φ.hom z).symm.trans hz
      refine ⟨i, Points.map (e i).hom.hom y, ?_⟩
      have hmap : (e i).hom.hom ≫ yoneda.map (E.X i).hom = (f i).φ.hom ≫ d.hom.hom :=
        congrArg InducedCategory.Hom.hom (he i).symm
      have hid : d.inv.hom ≫ d.hom.hom = 𝟙 (yoneda.obj B) :=
        congrArg InducedCategory.Hom.hom d.inv_hom_id
      exact (pointsMap_comp (e i).hom.hom (yoneda.map (E.X i).hom) y).symm.trans <|
        (congrArg (fun a => Points.map a y) hmap).trans <|
        (pointsMap_comp (f i).φ.hom d.hom.hom y).trans <|
        (congrArg (Points.map d.hom.hom) hy).trans <|
        (pointsMap_comp d.inv.hom d.hom.hom x).symm.trans <|
        (congrArg (fun a => Points.map a x) hid).trans (pointsMap_id _ _)) s
    refine Set.mem_iUnion.mpr ⟨i, y, ?_⟩
    rw [hleft]
    exact hy
  · intro i
    change Etale (E.f i).left
    rw [hleft, ← affineChartMap_eq (e i) d (f i) _ (he i)]
    exact affineEtaleObject_hom_etale X (e i) d (f i)

/-- Compute Čech cohomology on the category of affine charts, where both
projection to the slice and passage to scheme models preserve the intersections. -/
private theorem affineEtaleSliceCechVanishingAux {X : SchPseudofunctor.{u}}
    {U : AlgebraicSpaceEtaleObject X}
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    {W : Over U} (hW : IsAffineEtaleObject W.left) (hF : Nonempty (F.over W).Presentation)
    (E : PreZeroHypercover.{u + 1} W) (hcov : E.sieve₀ ∈ ((etaleTopology X).over U) W)
    (hfin : Finite E.I₀) (hXaff : ∀ i, IsAffineEtaleObject (E.X i).left)
    [hProd : ∀ (q : ℕ) (i : Fin (q + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    (p : ℕ) (hp : 0 < p) :
    IsZero (Stacks.CechSite.cechCohomology E ((SheafOfModules.toSheaf _).obj F).obj p) := by
  obtain ⟨B, Φ, e, d, hB, hAff, hT, hd, he⟩ := exists_affineChartFunctor hW
  let XC : Charts(W) := ⟨Over.mk (𝟙 W), hW⟩
  let EC : PreZeroHypercover XC :=
    ⟨E.I₀, fun i => ObjectProperty.FullSubcategory.mk (Over.mk (E.f i)) (hXaff i),
      fun i => InducedCategory.homMk (Over.homMk (E.f i) (Category.comp_id _))⟩
  let inclW : Charts(W) ⥤ Over U :=
    ObjectProperty.ι (fun Z : Over W => IsAffineEtaleObject Z.left.left) ⋙ Over.forget W
  have hPB : ∀ j : EC.I₀, ∀ ⦃Q : Charts(W)⦄ (g : Q ⟶ XC), HasPullback (EC.f j) g :=
    fun j _ g => (affineChartPullbacks Φ e he (EC.f j) g).1
  have : ∀ (q : ℕ) (i : Fin (q + 1) → EC.I₀), HasProduct (fun a ↦ Over.mk (EC.f (i a))) :=
    Stacks.Sites.hasProduct_fibreProducts EC hPB
  have : ∀ (q : ℕ) (i : Fin (q + 1) → (EC.map inclW).I₀),
      HasProduct (fun a ↦ Over.mk ((EC.map inclW).f (i a))) := hProd
  have hΦprod : ∀ (q : ℕ) (i : Fin (q + 1) → EC.I₀),
      IsIso (Stacks.CechSite.cechProductMapOfFunctor Φ EC q i) := by
    intro q i
    have : PreservesLimit (Discrete.functor (fun a ↦ Over.mk (EC.f (i a))))
        (Over.post (X := XC) Φ) :=
      Stacks.Sites.preservesLimit_fibreProducts_overPost Φ EC hPB
        (fun j _ g => (affineChartPullbacks Φ e he (EC.f j) g).2.1) q i
    exact Stacks.CechSite.isIso_cechProductMapOfFunctor Φ EC q i
  have hprodι : ∀ (q : ℕ) (i : Fin (q + 1) → EC.I₀),
      IsIso (Stacks.CechSite.cechProductMapOfFunctor inclW EC q i) := by
    intro q i
    have : PreservesLimit (Discrete.functor (fun a ↦ Over.mk (EC.f (i a))))
        (Over.post (X := XC) inclW) :=
      Stacks.Sites.preservesLimit_fibreProducts_overPost inclW EC hPB
        (fun j _ g => (affineChartPullbacks Φ e he (EC.f j) g).2.2) q i
    exact Stacks.CechSite.isIso_cechProductMapOfFunctor inclW EC q i
  obtain ⟨inst, ⟨τ⟩⟩ := affineChartTensorIso F hW hF Φ e d hd he
  have hcov' := ((etaleTopology X).mem_over_iff (Sieve.ofArrows E.X E.f)).mp hcov
  rw [Sieve.overEquiv_ofArrows] at hcov'
  have hdown := chartCoverVanishing d hT (EC.map Φ) hfin (fun i => hAff (EC.X i))
    (fun i => (E.X i).left) (fun i => (E.f i).left) (fun i => e (EC.X i))
    (fun i => hd (EC.X i)) hcov' (F.val.obj (op W)) p hp
  have h1 := Stacks.CechSite.cechCohomology_isZero_of_isZero_of_functor Φ EC _ hΦprod p hdown
  have h2 := h1.of_iso ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1}
    (ComplexShape.up ℕ) p).mapIso ((Stacks.CechSite.cechComplexFunctor EC).mapIso τ.symm))
  exact h2.of_iso (Stacks.CechSite.cechCohomologyIsoOfFunctor inclW EC
    ((SheafOfModules.toSheaf _).obj F).obj hprodι p)

/-- **Stacks Tags 03F9 and 03FJ on the slice, in degrees above one.** The degree-`n` sheaf
cohomology of a quasi-coherent module on `X_et / U` is a subsingleton for every `n > 1`, when
`U` is affine. (Degree one is handled separately by the sections-lift criterion.) -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_cech_qc_acyclic"]
theorem affineEtaleSliceCechQCAcyclic (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (M : SheafOfModules.{u + 1} (structureSheaf X))
    (A : Scheme.{u}) (_hA : IsAffine A)
    (_e : U.V ≅ AlgSpace.ofScheme.obj A)
    (_hM : (M.over U).IsQuasicoherent) (n : ℕ) (hn : 1 < n) :
    Subsingleton (Sheaf.H ((SheafOfModules.toSheaf _).obj (M.over U)) n) := by
  let J := (etaleTopology X).over U
  let R := (structureSheaf X).over U
  let F : Sheaf J AddCommGrpCat.{u + 1} := (SheafOfModules.toSheaf R).obj (M.over U)
  have hSF : HasSheafify J AddCommGrpCat.{u + 1} :=
    @Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
      (Over U) _ J inferInstance
  have hW : J.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    slice_w_equals_locally_bijective X U
  have hInj : EnoughInjectives (Sheaf J AddCommGrpCat.{u + 1}) :=
    Stacks.CategoryTheory.Sheaf.enoughInjectives_addCommGrpCat J
  let B : Set (Over U) := {W | IsAffineEtaleObject W.left}
  let Cov : ∀ W : Over U,
      Set { E : PreZeroHypercover.{u + 1} W // E.sieve₀ ∈ J W } :=
    fun W => {E | IsAffineEtaleObject W.left ∧ Finite E.val.I₀ ∧
      ∀ i, IsAffineEtaleObject (E.val.X i).left}
  have hProd : ∀ {W : Over U}
      (E : { E : PreZeroHypercover.{u + 1} W // E.sieve₀ ∈ J W }), E ∈ Cov W →
      ∀ (p : ℕ) (i : Fin (p + 1) → E.val.I₀),
        HasProduct (fun a ↦ Over.mk (E.val.f (i a))) := by
    intro W E hE p i
    obtain ⟨hWaff, -, hXaff⟩ := hE
    obtain ⟨P, proj, -, ⟨hlim⟩⟩ := exists_finFan_affine hWaff p
      (fun a => E.val.X (i a)) (fun a => E.val.f (i a)) (fun a => hXaff _)
    exact ⟨⟨Fan.mk P proj, hlim⟩⟩
  have hCovObj : ∀ {W : Over U}
      (E : { E : PreZeroHypercover.{u + 1} W // E.sieve₀ ∈ J W }) (hE : E ∈ Cov W),
      W ∈ B ∧ (∀ i, E.val.X i ∈ B) ∧
        ∀ (p : ℕ) (i : Fin (p + 1) → E.val.I₀),
          letI : ∀ (q : ℕ) (j : Fin (q + 1) → E.val.I₀),
            HasProduct (fun a ↦ Over.mk (E.val.f (j a))) := hProd E hE
          (∏ᶜ (fun a ↦ Over.mk (E.val.f (i a)))).left ∈ B := by
    intro W E hE
    have hE0 := hE
    obtain ⟨hWaff, -, hXaff⟩ := hE0
    refine ⟨hWaff, hXaff, fun p i => ?_⟩
    have : ∀ (q : ℕ) (j : Fin (q + 1) → E.val.I₀),
        HasProduct (fun a ↦ Over.mk (E.val.f (j a))) := hProd E hE
    obtain ⟨P, proj, hPaff, ⟨hlim⟩⟩ := exists_finFan_affine hWaff p
      (fun a => E.val.X (i a)) (fun a => E.val.f (i a)) (fun a => hXaff _)
    have hiso : (∏ᶜ (fun a ↦ Over.mk (E.val.f (i a)))) ≅ P :=
      (limit.isLimit (Discrete.functor (fun a ↦ Over.mk (E.val.f (i a))))).conePointUniqueUpToIso hlim
    have hisoL : ((∏ᶜ (fun a ↦ Over.mk (E.val.f (i a)))).left) ≅ P.left :=
      (Over.forget W).mapIso hiso
    have hisoX : (((∏ᶜ (fun a ↦ Over.mk (E.val.f (i a)))).left).left) ≅ P.left.left :=
      (Over.forget U).mapIso hisoL
    have hisoV : (((∏ᶜ (fun a ↦ Over.mk (E.val.f (i a)))).left).left).V ≅
        (P.left.left).V :=
      ⟨hisoX.hom.φ, hisoX.inv.φ, by
        rw [← EtaleSiteHom.comp_φ, hisoX.hom_inv_id]; rfl, by
        rw [← EtaleSiteHom.comp_φ, hisoX.inv_hom_id]; rfl⟩
    obtain ⟨A, hA, ⟨θP⟩⟩ := (isAffineEtaleObject_iff _).mp hPaff
    exact (isAffineEtaleObject_iff _).mpr ⟨A, hA, ⟨hisoV ≪≫ θP⟩⟩
  have hCof : ∀ W ∈ B, ∀ R ∈ J W,
      ∃ E : { E : PreZeroHypercover.{u + 1} W // E.sieve₀ ∈ J W },
        E ∈ Cov W ∧ E.val.sieve₀ ≤ R := by
    intro W hWB R hR
    have : ∀ V : Over U, IsMulCommutative (((structureSheaf X).over U).obj.obj (op V)) :=
      fun V => assocSec_sectionsCommutative X V
    obtain ⟨m, Y, f, hcov, ha, hR', -⟩ := assocSecS_finiteAffineSubcover_gen X U W hWB R hR
    let E : PreZeroHypercover.{u + 1} W :=
      ⟨ULift.{u + 1} (Fin m), fun i => Y i.down, fun i => f i.down⟩
    refine ⟨⟨E, J.superset_covering ?_ hcov⟩, ⟨hWB,
      (inferInstance : Finite (ULift.{u + 1} (Fin m))), fun i => ha i.down⟩, ?_⟩
    · exact Sieve.ofArrows_le_iff.mpr fun i => Sieve.ofArrows_mk E.X E.f (ULift.up i)
    · exact Sieve.ofArrows_le_iff.mpr fun i => hR' i.down
  have : ∀ (Z : Over U), HasSheafify (((etaleTopology X).over U).over Z)
      AddCommGrpCat.{u + 1} :=
    fun Z => Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _
  have : ∀ (Z : Over U),
      (((etaleTopology X).over U).over Z).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    fun Z => Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _
  have hpresTerm : Nonempty ((M.over U).over (Over.mk (𝟙 U))).Presentation := by
    obtain ⟨P⟩ := affineEtaleQcohPresentation X U A _hA _e (M.over U) _hM
    exact ⟨P.map (Stacks.SheafOfModules.overTerminalEquivalence
      ((structureSheaf X).over U) Over.mkIdTerminal).functor (Iso.refl _)⟩
  have hpresW (W : Over U) : Nonempty ((M.over U).over W).Presentation :=
    affineEtalePresentationOverOfHom (M.over U)
      (Over.homMk W.hom (Category.comp_id _)) hpresTerm.some
  have hCech : ∀ {W : Over U}
      (E : { E : PreZeroHypercover.{u + 1} W // E.sieve₀ ∈ J W }) (hE : E ∈ Cov W)
      (p : ℕ), 0 < p →
        letI : ∀ (q : ℕ) (i : Fin (q + 1) → E.val.I₀),
          HasProduct (fun a ↦ Over.mk (E.val.f (i a))) := hProd E hE
        IsZero (Stacks.CechSite.cechCohomology E.val F.obj p) :=
    fun {W} E hE p hp => by
      have : ∀ (q : ℕ) (i : Fin (q + 1) → E.val.I₀),
          HasProduct (fun a ↦ Over.mk (E.val.f (i a))) := hProd E hE
      exact affineEtaleSliceCechVanishingAux (M.over U) hE.1 (hpresW W)
        E.val E.property hE.2.1 hE.2.2 p hp
  have hzero : IsZero (Sheaf.H' F n (Over.mk (𝟙 U))) :=
    Stacks.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives.{
      u + 2, u + 1, u + 1, u + 1}
      J B Cov hProd hCovObj hCof F hCech (Over.mk (𝟙 U)) ((isAffineEtaleObject_iff U).mpr ⟨A, _hA, ⟨_e⟩⟩) n (by omega)
  exact (Stacks.Cohomology.TerminalCohomology.subsingleton_H_iff_subsingleton_H'
    J F n (Over.mk (𝟙 U)) Over.mkIdTerminal).mpr (AddCommGrpCat.subsingleton_of_isZero hzero)

end HodgeAtoms.Stack
