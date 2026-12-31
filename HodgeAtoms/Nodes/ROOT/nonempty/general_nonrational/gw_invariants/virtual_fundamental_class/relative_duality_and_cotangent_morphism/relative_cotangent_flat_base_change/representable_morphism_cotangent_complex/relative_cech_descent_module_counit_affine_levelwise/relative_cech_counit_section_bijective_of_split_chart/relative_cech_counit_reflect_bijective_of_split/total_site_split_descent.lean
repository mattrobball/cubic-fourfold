module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_split_descent_core

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u w'

set_option quotPrecheck false in
local notation "Sec" M:arg T:arg q:arg =>
  chartSections ((spModPb (A := T) q).obj M)

/-- The map on identity-chart sections induced by a map of modules. -/
private noncomputable abbrev totalSiteSplit_secMap {A : AlgSpace.{u}}
    {X Y : SheafOfModules.{u + 1} (ringCatSheaf (spRing A))} (β : X ⟶ Y) (z : chartSections X) :
    chartSections Y :=
  β.val.app (op (identityChart A)) z

/-- Restriction of chart sections commutes with maps of modules. -/
private theorem totalSiteSplit_spPull_map {W A B : AlgSpace.{u}}
    {M M' : SheafOfModules.{u + 1} (ringCatSheaf (spRing W))} (α : M ⟶ M')
    (q : A ⟶ B) {r : B ⟶ W} {s : A ⟶ W} (h : q ≫ r = s) (z : chartSections ((spModPb r).obj M)) :
    spPull (A := A) (B := B) M' q h (totalSiteSplit_secMap ((spModPb r).map α) z) =
      totalSiteSplit_secMap ((spModPb s).map α) (spPull (A := A) (B := B) M q h z) := by
  unfold totalSiteSplit_secMap
  rw [spPull_eq, spPull_eq, spSectionPullback_naturality]
  exact ConcreteCategory.congr_hom (congrArg (fun m => m.val.app (op (identityChart A)))
    (((spCompIso q r).symm ≪≫ spCongr h).hom.naturality α)) (spSectionPullback q z)

/-- Bijectivity of the value of a compatible family at the split chart, pulled back along the
section, from transitions between the chart sections of a family of degree modules. -/
private theorem totalSiteSplit_bijective {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {W : AlgSpace.{u}}
    (N : ∀ n : SemiSimplexCategoryᵒᵖ, SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj n))))
    (Ko : SimplicialSpaceEtaleSite D → Type (u + 1))
    (res : ∀ {E C : SimplicialSpaceEtaleSite D}, (E ⟶ C) → Ko C → Ko E)
    (θ : ∀ C : SimplicialSpaceEtaleSite D,
      Ko C ≃ Sec (N C.obj.right) C.obj.left C.obj.hom)
    (tr : ∀ {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ D.obj m)
      (q' : T ⟶ D.obj n), q ≫ D.map φ = q' → Sec (N n) T q' → Sec (N m) T q)
    (hθr : ∀ {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) (x : Ko C),
      θ E (res r x) = tr r.hom.right (T := E.obj.left) E.obj.hom
        (@CategoryStruct.comp AlgSpace.{u} _ E.obj.left C.obj.left (D.obj C.obj.right)
          r.hom.left C.obj.hom) r.hom.w.symm
        (spPull (A := E.obj.left) (B := C.obj.left) (N C.obj.right) r.hom.left rfl (θ C x)))
    (htrT : ∀ {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T T' : AlgSpace.{u}} (t : T' ⟶ T)
      (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q')
      (s : T' ⟶ D.obj m) (s' : T' ⟶ D.obj n) (h₁ : t ≫ q = s) (h₂ : t ≫ q' = s')
      (h' : s ≫ D.map φ = s') (z : Sec (N n) T q'),
      tr φ s s' h' (spPull (A := T') (B := T) (N n) t h₂ z) =
        spPull (A := T') (B := T) (N m) t h₁ (tr φ q q' h z))
    (htrc : ∀ {m n k : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) (ψ : n ⟶ k) (χ : m ⟶ k)
      (_ : φ ≫ ψ = χ) {T : AlgSpace.{u}} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n)
      (q'' : T ⟶ D.obj k) (h : q ≫ D.map φ = q') (h' : q' ≫ D.map ψ = q'')
      (h'' : q ≫ D.map χ = q'') (z : Sec (N k) T q''),
      tr χ q q'' h'' z = tr φ q q' h (tr ψ q' q'' h' z))
    (htrb : ∀ {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ D.obj m)
      (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q'), Function.Bijective (tr φ q q' h))
    (Po : SimplicialSpaceEtaleSite D → Type w')
    (Pm : ∀ {E C : SimplicialSpaceEtaleSite D}, (E ⟶ C) → Po C → Po E)
    (lm : ∀ {C : SimplicialSpaceEtaleSite D}, Po C → (C.obj.left ⟶ W))
    (lm_map : ∀ {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) (l : Po C),
      r.hom.left ≫ lm l = lm (Pm r l))
    (U E : SimplicialSpaceEtaleSite D) (p : Po U) (d₀ d₁ : E ⟶ U) (σ : W ⟶ U.obj.left)
    (hfac : ∀ (C : SimplicialSpaceEtaleSite D) (l : Po C), ∃ k : C ⟶ U, Pm k p = l)
    (hedge : Pm d₀ p = Pm d₁ p)
    (g : U.obj.left ⟶ E.obj.left) (hg0 : g ≫ d₀.hom.left = 𝟙 _) (hg1 : g ≫ d₁.hom.left = lm p ≫ σ)
    (hσ : σ ≫ lm p = 𝟙 W)
    (J : SemiSimplexCategoryᵒᵖ → SemiSimplexCategoryᵒᵖ) (ι : ∀ n, J n ⟶ n)
    (v : ∀ n, J n ⟶ U.obj.right)
    (Jm : ∀ {m n : SemiSimplexCategoryᵒᵖ}, (m ⟶ n) → (J m ⟶ J n))
    (q : ∀ C : SimplicialSpaceEtaleSite D, Po C → (C.obj.left ⟶ D.obj (J C.obj.right)))
    (hJι : ∀ {m n : SemiSimplexCategoryᵒᵖ} (r : m ⟶ n), Jm r ≫ ι n = ι m ≫ r)
    (hJv : ∀ {m n : SemiSimplexCategoryᵒᵖ} (r : m ⟶ n), Jm r ≫ v n = v m)
    (hqι : ∀ C l, q C l ≫ D.map (ι C.obj.right) = C.obj.hom)
    (hqv : ∀ C l, q C l ≫ D.map (v C.obj.right) = lm l ≫ σ ≫ U.obj.hom)
    (hqr : ∀ {C C' : SimplicialSpaceEtaleSite D} (r : C ⟶ C') (l' : Po C'),
      q C (Pm r l') ≫ D.map (Jm r.hom.right) = r.hom.left ≫ q C' l')
    :
    Function.Bijective (fun s : { fam : ∀ C, Po C → Ko C //
        ∀ {C C'} (r : C ⟶ C') (l' : Po C'), res r (fam C' l') = fam C (Pm r l') } =>
      spPull (A := W) (B := U.obj.left) (N U.obj.right) σ
        (rfl : σ ≫ U.obj.hom = σ ≫ U.obj.hom) (θ U (s.1 U p))) :=
  splitDescent_bijective (Q := SimplicialSpaceEtaleSite D) D (fun C => C.obj.left)
    (fun {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) => r.hom.left) (fun C => C.obj.right)
    (fun {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) => r.hom.right) (fun C => C.obj.hom)
    (fun {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) => r.hom.w.symm)
    Ko res Po Pm lm lm_map
    (fun n T q => Sec (N n) T q)
    (fun n T T' t _ _ h z => spPull (A := T') (B := T) (N n) t h z)
    (fun n _ q h z => spPull_id (N n) q h z)
    (fun n _ _ _ t t' _ _ _ _ h h' e h'' z => spPull_comp (N n) t t' h h' e h'' z)
    θ tr hθr htrT htrc htrb U E p d₀ d₁ σ hfac hedge g hg0 hg1 hσ J ι v Jm q hJι hJv hqι hqv hqr

/-- Chart sections along a section of a total chart, for the degree restriction and for the
chart restriction, agree naturally in the module. -/
private theorem totalSiteSplit_chartTargetEquiv {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (U : SimplicialSpaceEtaleSite D) {W : AlgSpace.{u}} (σ : W ⟶ U.obj.left)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) ⥤ SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj U.obj.right))))
    (hF : F = SimplicialSpaceEtaleSite.degreeModuleRestriction D U.obj.right) :
    ∃ e : ∀ K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        Sec (F.obj K) W (σ ≫ U.obj.hom) ≃
          chartSections ((spaceModulePullback σ).obj
            ((SimplicialSpaceEtaleSite.chartModuleRestriction U).obj K)),
      ∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
        (φ : K ⟶ K') (z : Sec (F.obj K) W (σ ≫ U.obj.hom)),
        e K' (totalSiteSplit_secMap ((spModPb (σ ≫ U.obj.hom)).map (F.map φ)) z) =
          ((spaceModulePullback σ).map ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ)).val.app
            (op (identityChart W)) (e K z) := by
  subst hF
  have c : SimplicialSpaceEtaleSite.chartModuleRestriction U ≅
      SimplicialSpaceEtaleSite.degreeModuleRestriction D U.obj.right ⋙ spModPb U.obj.hom :=
    eqToIso (SimplicialSpaceEtaleSite.chartModuleRestriction_eq U) ≪≫
      Functor.isoWhiskerLeft (SimplicialSpaceEtaleSite.degreeModuleRestriction D U.obj.right)
        (eqToIso (restrictChartFunctor_eq (algebraicSpace_isDeligneMumford (D.obj U.obj.right))
          ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
            (isEtaleSpaceHom_iff _).1 U.property⟩))
  let i : SimplicialSpaceEtaleSite.degreeModuleRestriction D U.obj.right ⋙ spModPb (σ ≫ U.obj.hom) ≅
      SimplicialSpaceEtaleSite.chartModuleRestriction U ⋙ spaceModulePullback σ :=
    Functor.isoWhiskerLeft _ (spCompIso σ U.obj.hom) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight c.symm (spModPb σ) ≪≫
      Functor.isoWhiskerLeft _ (eqToIso (spaceModulePullback_eq σ).symm)
  refine ⟨fun K => sectionEquivOfIso (op (identityChart W)) (i.app K), ?_⟩
  intro K K' φ z
  exact sectionEquivOfIso_map
    (F := SimplicialSpaceEtaleSite.degreeModuleRestriction D U.obj.right ⋙ spModPb (σ ≫ U.obj.hom))
    (F' := SimplicialSpaceEtaleSite.chartModuleRestriction U ⋙ spaceModulePullback σ)
    (M := K) (N₁ := K') i φ (op (identityChart W)) z

/-- The assembly of split descent from any family of degree restrictions with transitions. -/
private theorem totalSiteSplit_assemble {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {W : AlgSpace.{u}}
    (M : ∀ n : SemiSimplexCategoryᵒᵖ,
      SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) ⥤ SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj n))))
    (hM : ∀ n, M n = SimplicialSpaceEtaleSite.degreeModuleRestriction D n)
    (θ : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          (C : SimplicialSpaceEtaleSite D), ↥(K.val.obj (op C)) ≃ 
            Sec ((M C.obj.right).obj K) C.obj.left C.obj.hom)
    (tr : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ D.obj m)
          (q' : T ⟶ D.obj n), q ≫ D.map φ = q' → Sec ((M n).obj K) T q' → Sec ((M m).obj K) T q)
    (hθmap : ∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
          (α : K ⟶ K') (C : SimplicialSpaceEtaleSite D) (x : ↥(K.val.obj (op C))),
        θ K' C (α.val.app (op C) x) = ((spModPb (A := C.obj.left) C.obj.hom).map
          ((M C.obj.right).map α)).val.app
            (op (identityChart C.obj.left)) (θ K C x))
    (hθres : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) (x : ↥(K.val.obj (op C))),
        θ K E (K.val.map r.op x) = tr K r.hom.right (T := E.obj.left) E.obj.hom (@CategoryStruct.comp AlgSpace.{u} _ E.obj.left C.obj.left (D.obj C.obj.right)
            r.hom.left C.obj.hom) r.hom.w.symm
          (spPull (A := E.obj.left) (B := C.obj.left) _ r.hom.left rfl (θ K C x)))
    (htrpl : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T T' : AlgSpace.{u}} (t : T' ⟶ T)
          (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q')
          (s : T' ⟶ D.obj m) (s' : T' ⟶ D.obj n) (h₁ : t ≫ q = s) (h₂ : t ≫ q' = s')
          (h' : s ≫ D.map φ = s') (z : Sec ((M n).obj K) T q'),
        tr K φ s s' h' (spPull _ t h₂ z) = spPull _ t h₁ (tr K φ q q' h z))
    (htrcomp : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n k : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) (ψ : n ⟶ k) (χ : m ⟶ k) (_ : φ ≫ ψ = χ)
          {T : AlgSpace.{u}} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (q'' : T ⟶ D.obj k)
          (h : q ≫ D.map φ = q') (h' : q' ≫ D.map ψ = q'') (h'' : q ≫ D.map χ = q'')
          (z : Sec ((M k).obj K) T q''),
        tr K χ q q'' h'' z = tr K φ q q' h (tr K ψ q' q'' h' z))
    (htrbij : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n), simplicialFaceCartesian φ K →
          ∀ {T : AlgSpace.{u}} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q'),
            Function.Bijective (tr K φ q q' h))
    (Po : SimplicialSpaceEtaleSite D → Type w')
    (Pm : ∀ {E C : SimplicialSpaceEtaleSite D}, (E ⟶ C) → Po C → Po E)
    (lm : ∀ {C : SimplicialSpaceEtaleSite D}, Po C → (C.obj.left ⟶ W))
    (lm_map : ∀ {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) (l : Po C),
      r.hom.left ≫ lm l = lm (Pm r l))
    (U E : SimplicialSpaceEtaleSite D) (p : Po U) (d₀ d₁ : E ⟶ U) (σ : W ⟶ U.obj.left)
    (hfac : ∀ (C : SimplicialSpaceEtaleSite D) (l : Po C), ∃ k : C ⟶ U, Pm k p = l)
    (hedge : Pm d₀ p = Pm d₁ p)
    (g : U.obj.left ⟶ E.obj.left) (hg0 : g ≫ d₀.hom.left = 𝟙 _) (hg1 : g ≫ d₁.hom.left = lm p ≫ σ)
    (hσ : σ ≫ lm p = 𝟙 W)
    (J : SemiSimplexCategoryᵒᵖ → SemiSimplexCategoryᵒᵖ) (ι : ∀ n, J n ⟶ n)
    (v : ∀ n, J n ⟶ U.obj.right)
    (Jm : ∀ {m n : SemiSimplexCategoryᵒᵖ}, (m ⟶ n) → (J m ⟶ J n))
    (q : ∀ C : SimplicialSpaceEtaleSite D, Po C → (C.obj.left ⟶ D.obj (J C.obj.right)))
    (hJι : ∀ {m n : SemiSimplexCategoryᵒᵖ} (r : m ⟶ n), Jm r ≫ ι n = ι m ≫ r)
    (hJv : ∀ {m n : SemiSimplexCategoryᵒᵖ} (r : m ⟶ n), Jm r ≫ v n = v m)
    (hqι : ∀ C l, q C l ≫ D.map (ι C.obj.right) = C.obj.hom)
    (hqv : ∀ C l, q C l ≫ D.map (v C.obj.right) = lm l ≫ σ ≫ U.obj.hom)
    (hqr : ∀ {C C' : SimplicialSpaceEtaleSite D} (r : C ⟶ C') (l' : Po C'),
      q C (Pm r l') ≫ D.map (Jm r.hom.right) = r.hom.left ≫ q C' l')
    :
    ∃ ρ : ∀ K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        { fam : ∀ C, Po C → ↥(K.val.obj (op C)) // ∀ {C C'} (r : C ⟶ C') (l' : Po C'),
          K.val.map r.op (fam C' l') = fam C (Pm r l') } →
        chartSections ((spaceModulePullback σ).obj
          ((SimplicialSpaceEtaleSite.chartModuleRestriction U).obj K)),
      (∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
        (φ : K ⟶ K') s s', s'.1 U p = φ.val.app (op U) (s.1 U p) →
        ρ K' s' = ((spaceModulePullback σ).map
          ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ)).val.app
            (op (identityChart W)) (ρ K s)) ∧
      ∀ K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        (∀ {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n), simplicialFaceCartesian φ K) →
          Function.Bijective (ρ K) := by
  obtain ⟨e, he⟩ := totalSiteSplit_chartTargetEquiv U σ (M U.obj.right) (hM _)
  refine ⟨fun K s => e K (spPull (A := W) (B := U.obj.left) ((M U.obj.right).obj K) σ
    (rfl : σ ≫ U.obj.hom = σ ≫ U.obj.hom) (θ K U (s.1 U p))), ?_, ?_⟩
  · intro K K' φ s s' hs
    exact (congrArg (e K') ((congrArg (spPull (A := W) (B := U.obj.left) ((M U.obj.right).obj K') σ
      (rfl : σ ≫ U.obj.hom = σ ≫ U.obj.hom))
        ((congrArg (θ K' U) hs).trans (hθmap φ U (s.1 U p)))).trans
      (totalSiteSplit_spPull_map ((M U.obj.right).map φ) σ rfl (θ K U (s.1 U p))))).trans
        (he φ _)
  · intro K hK
    exact (e K).bijective.comp (totalSiteSplit_bijective (fun n => (M n).obj K)
      (fun C => ↥(K.val.obj (op C))) (fun r x => K.val.map r.op x) (θ K) (tr K)
      (fun r x => hθres K r x)
      (fun φ _ _ t q₁ q₂ e₀ s s' h₁ h₂ h' z => htrpl K φ t q₁ q₂ e₀ s s' h₁ h₂ h' z)
      (fun φ ψ χ hc _ q₁ q₂ q₃ e₀ h' h'' z => htrcomp K φ ψ χ hc q₁ q₂ q₃ e₀ h' h'' z)
      (fun φ => htrbij K φ (hK φ)) Po Pm lm lm_map U E p d₀ d₁ σ hfac hedge g hg0 hg1
      hσ J ι v Jm q hJι hJv hqι hqv hqr)

/-- Split descent on the total site: if a chart `U` with lift `p` receives every lift, has a
kernel pair `E` and a split section `σ`, and every chart is joined to `σ` of its lifted point,
then there are maps from compatible families of sections over all lifts to sections over `W` of
the pullback along `σ` of the chart restriction at `U`, natural in the module, and bijective for
modules cartesian along every face. -/
@[blueprint "total_site_split_descent"]
theorem totalSiteSplitDescent {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {W : AlgSpace.{u}}
    (Po : SimplicialSpaceEtaleSite D → Type w')
    (Pm : ∀ {E C : SimplicialSpaceEtaleSite D}, (E ⟶ C) → Po C → Po E)
    (lm : ∀ {C : SimplicialSpaceEtaleSite D}, Po C → (C.obj.left ⟶ W))
    (lm_map : ∀ {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) (l : Po C),
      r.hom.left ≫ lm l = lm (Pm r l))
    (U E : SimplicialSpaceEtaleSite D) (p : Po U) (d₀ d₁ : E ⟶ U) (σ : W ⟶ U.obj.left)
    (hfac : ∀ (C : SimplicialSpaceEtaleSite D) (l : Po C), ∃ k : C ⟶ U, Pm k p = l)
    (hedge : Pm d₀ p = Pm d₁ p)
    (g : U.obj.left ⟶ E.obj.left) (hg0 : g ≫ d₀.hom.left = 𝟙 _) (hg1 : g ≫ d₁.hom.left = lm p ≫ σ)
    (hσ : σ ≫ lm p = 𝟙 W)
    (hjoin : ∃ (J : SemiSimplexCategoryᵒᵖ → SemiSimplexCategoryᵒᵖ) (ι : ∀ n, J n ⟶ n)
      (v : ∀ n, J n ⟶ U.obj.right)
      (Jm : ∀ {m n : SemiSimplexCategoryᵒᵖ}, (m ⟶ n) → (J m ⟶ J n))
      (q : ∀ C : SimplicialSpaceEtaleSite D, Po C → (C.obj.left ⟶ D.obj (J C.obj.right))),
      (∀ {m n : SemiSimplexCategoryᵒᵖ} (r : m ⟶ n), Jm r ≫ ι n = ι m ≫ r) ∧
      (∀ {m n : SemiSimplexCategoryᵒᵖ} (r : m ⟶ n), Jm r ≫ v n = v m) ∧
      (∀ C l, q C l ≫ D.map (ι C.obj.right) = C.obj.hom) ∧
      (∀ C l, q C l ≫ D.map (v C.obj.right) = lm l ≫ σ ≫ U.obj.hom) ∧
      (∀ {C C' : SimplicialSpaceEtaleSite D} (r : C ⟶ C') (l' : Po C'),
        q C (Pm r l') ≫ D.map (Jm r.hom.right) = r.hom.left ≫ q C' l')) :
    ∃ ρ : ∀ K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        { fam : ∀ C, Po C → ↥(K.val.obj (op C)) // ∀ {C C'} (r : C ⟶ C') (l' : Po C'),
          K.val.map r.op (fam C' l') = fam C (Pm r l') } →
        chartSections ((spaceModulePullback σ).obj
          ((SimplicialSpaceEtaleSite.chartModuleRestriction U).obj K)),
      (∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
        (φ : K ⟶ K') s s', s'.1 U p = φ.val.app (op U) (s.1 U p) →
        ρ K' s' = ((spaceModulePullback σ).map
          ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ)).val.app
            (op (identityChart W)) (ρ K s)) ∧
      ∀ K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        (∀ {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n), simplicialFaceCartesian φ K) →
          Function.Bijective (ρ K) := by
  obtain ⟨J, ι, v, Jm, q, hJι, hJv, hqι, hqv, hqr⟩ := hjoin
  obtain ⟨M, hM, θ, tr, h₁, h₂, h₃, h₄, h₅⟩ := total_site_chart_section_transitions (D := D)
  exact totalSiteSplit_assemble M hM θ tr h₁ h₂ h₃ h₄ h₅ Po Pm lm lm_map U E p d₀ d₁ σ hfac hedge g hg0 hg1 hσ J ι v Jm q hJι hJv
    hqι hqv hqr

end HodgeAtoms.Stack
