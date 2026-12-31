module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
import StacksFrontier.RingTheory.GradedAlgebra.HomogeneousAnnihilator
import StacksFrontier.AlgebraicGeometry.Topologies.ZariskiQuasicoherentSheaf
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.proj_basicOpen_and_chartHomEquiv_of_twistIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.relativeProj_chart_twistIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.pullbackCompIsoId_section_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_section_unique

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.ProjectiveBundles

section Factor
variable {T : Scheme.{u}} {M N K : T.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]

local notation "𝔽" => (ObjectProperty.FullSubcategory.mk M inferInstance : QuasicoherentSheaf T)
local notation "𝔾" => (ObjectProperty.FullSubcategory.mk N inferInstance : QuasicoherentSheaf T)

private theorem epi_pullback_map {P : Scheme.{u}} (s : T ⟶ P) {A B : P.Modules} (f : A ⟶ B)
    (hf : Epi f) : Epi ((Scheme.Modules.pullback s).map f) := by
  have : (Scheme.Modules.pullback s).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction s)
  exact Functor.map_epi (Scheme.Modules.pullback s) f

/-- The invertible quotient cut out by a section of `P(M)`. -/
private theorem exists_quotient_of_section (F : QuasicoherentSheaf T)
    (s : T ⟶ projectiveBundle T F.obj) (hs : s ≫ projectiveBundle.projection T F.obj = 𝟙 T) :
    ∃ (L : InvertibleSheaf T) (q : F.obj ⟶ L.obj) (_ : Epi q)
      (α : (Scheme.Modules.pullback s).obj (projectiveBundle.twistingSheaf T F.obj 1).obj ≅ L.obj),
      (Scheme.Modules.pullbackCompIsoId hs).inv.app F.obj ≫
        (Scheme.Modules.pullback s).map (projectiveBundle.universalQuotient T F.obj) ≫ α.hom = q ∧
      s = projectiveBundle.sectionOfQuotient (F := F) L q := by
  let L : InvertibleSheaf T :=
    ⟨(Scheme.Modules.pullback s).obj (projectiveBundle.twistingSheaf T F.obj 1).obj,
      SheafOfModules.isInvertible_pullback s _⟩
  let α : (Scheme.Modules.pullback s).obj (projectiveBundle.twistingSheaf T F.obj 1).obj ≅ L.obj :=
    Iso.refl _
  let q : F.obj ⟶ L.obj := (Scheme.Modules.pullbackCompIsoId hs).inv.app F.obj ≫
    (Scheme.Modules.pullback s).map (projectiveBundle.universalQuotient T F.obj) ≫ α.hom
  have hq : Epi q :=
    epi_comp' (IsIso.epi_of_iso ((Scheme.Modules.pullbackCompIsoId hs).app F.obj).inv)
      (epi_comp' (epi_pullback_map s _ (projectiveBundle.epi_universalQuotient T F.obj))
        (IsIso.epi_of_iso α.hom))
  exact ⟨L, q, hq, α, rfl,
    projectiveBundle_section_eq_of_epi F L q s _ hs
      (projectiveBundle.sectionOfQuotient_projection (F := F) L q) α
      (projectiveBundle.sectionOfQuotientTwistIso (F := F) L q) rfl
      (projectiveBundle.pullback_universalQuotient_sectionOfQuotient (F := F) L q)⟩

/-- Taking sections of quotients turns composition with `u` into the closed immersion of `u`. -/
private theorem sectionOfQuotient_comp_mapOfEpi {F G : QuasicoherentSheaf T} (u : F.obj ⟶ G.obj)
    [Epi u] (L : InvertibleSheaf T) (q' : G.obj ⟶ L.obj) [Epi q'] (r : F.obj ⟶ L.obj) [Epi r]
    (hr : u ≫ q' = r) :
    projectiveBundle.sectionOfQuotient L q' ≫ projectiveBundle.mapOfEpi u =
      projectiveBundle.sectionOfQuotient L r := by
  subst hr
  rw [projectiveBundle.sectionOfQuotient_def, projectiveBundle.sectionOfQuotient_def,
    Category.assoc]
  exact congrArg (_ ≫ ·) (projectiveBundle.mapOfEpi_comp (H := ⟨L.obj, inferInstance⟩) u q').symm

/-- `s` kills `K` iff the quotient of `s` does. -/
private theorem pullback_section_quotient_eq_zero_iff {M K : T.Modules}
    {P : Scheme.{u}} (π : P ⟶ T) (s : T ⟶ P) (hs : s ≫ π = 𝟙 T) {O : P.Modules}
    (U : (Scheme.Modules.pullback π).obj M ⟶ O) {L : T.Modules}
    (α : (Scheme.Modules.pullback s).obj O ≅ L) (k : K ⟶ M) :
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π).map k ≫ U) = 0 ↔
      k ≫ (Scheme.Modules.pullbackCompIsoId hs).inv.app M ≫
        (Scheme.Modules.pullback s).map U ≫ α.hom = 0 := by
  have hn := (Scheme.Modules.pullbackCompIsoId hs).inv.naturality k
  have hK : Epi ((Scheme.Modules.pullbackCompIsoId hs).inv.app K) :=
    IsIso.epi_of_iso ((Scheme.Modules.pullbackCompIsoId hs).app K).inv
  have h : k ≫ (Scheme.Modules.pullbackCompIsoId hs).inv.app M ≫
        (Scheme.Modules.pullback s).map U ≫ α.hom =
      (Scheme.Modules.pullbackCompIsoId hs).inv.app K ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π).map k ≫ U) ≫ α.hom := by
    rw [Functor.map_comp, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))
  rw [h]
  constructor
  · intro h0; rw [h0, Limits.zero_comp, Limits.comp_zero]
  · intro h0
    exact (cancel_mono α.hom).mp (((cancel_epi _).mp (h0.trans Limits.comp_zero.symm)).trans
      Limits.zero_comp.symm)

/-- The section of a quotient killing `K` kills `K`. -/
private theorem sectionOfQuotient_kills (L : InvertibleSheaf T) (r : (𝔽).obj ⟶ L.obj) [Epi r]
    (k : K ⟶ M) (hk : CategoryStruct.comp (obj := T.Modules) k r = 0)
    (s : T ⟶ projectiveBundle T M) (hs : s = projectiveBundle.sectionOfQuotient (F := 𝔽) L r) :
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback
      (projectiveBundle.projection T M)).map k ≫ projectiveBundle.universalQuotient T M) = 0 := by
  subst hs
  exact (pullback_section_quotient_eq_zero_iff (projectiveBundle.projection T M)
    (projectiveBundle.sectionOfQuotient (F := 𝔽) L r)
    (projectiveBundle.sectionOfQuotient_projection (F := 𝔽) L r)
    (projectiveBundle.universalQuotient T M)
    (projectiveBundle.sectionOfQuotientTwistIso (F := 𝔽) L r) k).mpr
    ((congrArg (fun m => CategoryStruct.comp (obj := T.Modules) k m)
      (projectiveBundle.pullback_universalQuotient_sectionOfQuotient (F := 𝔽) L r)).trans hk)

/-- A section of `P(M)` factors through `P(N)` iff it kills `K`. -/
private theorem section_factors_mapOfEpi_iff (k : K ⟶ M) (u : M ⟶ N)
    (hu : Epi (X := (𝔽).obj) (Y := (𝔾).obj) u) (hku : k ≫ u = 0)
    (hex : (ShortComplex.mk k u hku).ShortExact)
    (s : T ⟶ projectiveBundle T M) (hs : s ≫ projectiveBundle.projection T M = 𝟙 T) :
    (∃ s' : T ⟶ projectiveBundle T N, s' ≫ projectiveBundle.projection T N = 𝟙 T ∧
      s' ≫ projectiveBundle.mapOfEpi (F := 𝔽) (G := 𝔾) u = s) ↔
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback
      (projectiveBundle.projection T M)).map k ≫ projectiveBundle.universalQuotient T M) = 0 := by
  constructor
  · rintro ⟨s', hs', hfac⟩
    obtain ⟨L, q', hq', -, -, hs'q⟩ := exists_quotient_of_section 𝔾 s' hs'
    obtain ⟨r, hr⟩ : ∃ r : (𝔽).obj ⟶ L.obj,
        CategoryStruct.comp (Y := (𝔾).obj) u q' = r := ⟨_, rfl⟩
    have hrE : Epi r := hr ▸ epi_comp' hu hq'
    have hkr : CategoryStruct.comp (obj := T.Modules) k r = 0 := by
      rw [← hr]
      exact (Category.assoc (obj := T.Modules) k u q').symm.trans
        ((congrArg (fun m => CategoryStruct.comp (obj := T.Modules) m q') hku).trans
          Limits.zero_comp)
    refine sectionOfQuotient_kills L r k hkr s (hfac.symm.trans ?_)
    exact (congrArg (· ≫ projectiveBundle.mapOfEpi (F := 𝔽) (G := 𝔾) u) hs'q).trans
      (sectionOfQuotient_comp_mapOfEpi (F := 𝔽) (G := 𝔾) u L q' r hr)
  · intro hkill
    obtain ⟨L, q, hq, α, hα, hsq⟩ := exists_quotient_of_section 𝔽 s hs
    have hkq : CategoryStruct.comp (obj := T.Modules) k q = 0 :=
      (congrArg (fun m => CategoryStruct.comp (obj := T.Modules) k m) hα).symm.trans
        ((pullback_section_quotient_eq_zero_iff _ s hs _ α k).mp hkill)
    have hg : Epi (ShortComplex.mk k u hku).g := hex.epi_g
    obtain ⟨q', huq⟩ : ∃ q' : N ⟶ L.obj, CategoryStruct.comp (obj := T.Modules) u q' = q :=
      ⟨hex.exact.desc q hkq, hex.exact.g_desc q hkq⟩
    have hq' : Epi (X := (𝔾).obj) (Y := L.obj) q' := by
      have h : Epi (CategoryStruct.comp (X := (𝔽).obj) (Y := (𝔾).obj) (Z := L.obj) u q') :=
        huq.symm ▸ hq
      exact epi_of_epi (X := (𝔽).obj) (Y := (𝔾).obj) (Z := L.obj) u q'
    exact ⟨projectiveBundle.sectionOfQuotient (F := 𝔾) L q',
      projectiveBundle.sectionOfQuotient_projection (F := 𝔾) L q',
      (sectionOfQuotient_comp_mapOfEpi (F := 𝔽) (G := 𝔾) u L q' q huq).trans hsq.symm⟩

end Factor

/-- For a short exact sequence `0 → K -k→ F -u→ G → 0` of finite locally free sheaves on a scheme
`T`, a section `s : T ⟶ projectiveBundle T F.obj` of `projection T F.obj` factors (uniquely)
through the closed immersion `mapOfEpi u : projectiveBundle T G.obj ⟶ projectiveBundle T F.obj`
if and only if `s^* (π^* k ≫ universalQuotient) = 0`. -/
theorem projectiveBundle_section_factors_mapOfEpi_iff
    {T : Scheme.{u}} {K F G : FiniteLocallyFreeSheaf T}
    (k : K.obj ⟶ F.obj) (u : F.obj ⟶ G.obj) (hku : k ≫ u = 0)
    (hex : (ShortComplex.mk k u hku).ShortExact)
    (s : T ⟶ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle T F.obj)
    (hs : s ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T F.obj = 𝟙 T) :
    haveI : Epi (X := (⟨F.obj, inferInstance⟩ : QuasicoherentSheaf T).obj) (Y := (⟨G.obj, inferInstance⟩ : QuasicoherentSheaf T).obj) u := hex.epi_g
    let i := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi
      (F := ⟨F.obj, inferInstance⟩) (G := ⟨G.obj, inferInstance⟩) u
    (∃ s' : T ⟶ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle T G.obj,
      s' ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T G.obj = 𝟙 T ∧
      s' ≫ i = s) ↔
    (Scheme.Modules.pullback s).map
      ((Scheme.Modules.pullback
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T F.obj)).map k ≫
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T F.obj) = 0 := by
  have : Epi (X := (⟨F.obj, inferInstance⟩ : QuasicoherentSheaf T).obj)
      (Y := (⟨G.obj, inferInstance⟩ : QuasicoherentSheaf T).obj) u := hex.epi_g
  exact section_factors_mapOfEpi_iff (M := F.obj) (N := G.obj) k u hex.epi_g hku hex s hs

end HodgeAtoms.Stack
