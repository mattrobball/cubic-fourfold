module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_sections_glue_square
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

set_option autoImplicit false

universe u

/-- Thin sealed wrapper around `spModPb` so theorem statements referencing
relative Čech augmentations do not unfold `inducedEtaleRingedToposMorphism`. -/
@[blueprint "relative_cech_identity_chart_comparison_modpb"]
noncomputable def spModPbDef {A B : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (q : A ⟶ B) :
    SheafOfModules.{u + 1} (ringCatSheaf (spRing B)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (spRing A)) :=
  spModPb q

theorem spModPbDef_eq {A B : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (q : A ⟶ B) :
    spModPbDef q = spModPb q := by
  rw [spModPbDef]

/-- Thin sealed wrapper around `spSectionPullback`. -/
@[blueprint "relative_cech_identity_chart_comparison_secpb"]
noncomputable def spSectionPullbackDef {A B : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (q : A ⟶ B) {M : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (x : chartSections M) : chartSections ((spModPbDef q).obj M) :=
  ((eqToIso (Functor.congr_obj (spModPbDef_eq q) M)).inv).val.app (op (identityChart A))
    (spSectionPullback q x)

/-- Apply chart section pullback along `q : A ⟶ B` to a section of `r* MW` and
transport the result to `qr* MW` along `hd : q ≫ r = qr`. -/
@[blueprint "relative_cech_identity_chart_comparison_pull"]
noncomputable def spCompApp {W A B : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (hd : q ≫ r = qr)
    (u : chartSections ((spModPbDef r).obj MW)) :
    chartSections ((spModPbDef qr).obj MW) :=
  let u' : chartSections ((spModPb r).obj MW) :=
    ((eqToIso (Functor.congr_obj (spModPbDef_eq r) MW)).hom).val.app (op (identityChart B)) u
  let res : chartSections ((spModPb qr).obj MW) :=
    ((spCongr hd).hom.app MW).val.app (op (identityChart A))
      (((spCompIso q r).inv.app MW).val.app (op (identityChart A)) (spSectionPullback q u'))
  ((eqToIso (Functor.congr_obj (spModPbDef_eq qr) MW)).inv).val.app (op (identityChart A)) res

theorem spSectionPullbackDef_hom {A B : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (q : A ⟶ B) {M : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (x : chartSections M) :
    ((eqToIso (Functor.congr_obj (spModPbDef_eq q) M)).hom).val.app (op (identityChart A))
      (spSectionPullbackDef q x) = spSectionPullback q x := by
  rw [spSectionPullbackDef]
  have h := sheafMod_hom_apply (eqToIso (Functor.congr_obj (spModPbDef_eq q) M)).inv_hom_id
    (op (identityChart A)) (spSectionPullback q x)
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply,
    Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply] at h
  exact h

theorem spCompApp_hom {W A B : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (hd : q ≫ r = qr)
    (u : chartSections ((spModPbDef r).obj MW)) :
    ((eqToIso (Functor.congr_obj (spModPbDef_eq qr) MW)).hom).val.app (op (identityChart A))
      (spCompApp MW q hd u) =
      ((spCongr hd).hom.app MW).val.app (op (identityChart A))
        (((spCompIso q r).inv.app MW).val.app (op (identityChart A))
          (spSectionPullback q
            (((eqToIso (Functor.congr_obj (spModPbDef_eq r) MW)).hom).val.app
              (op (identityChart B)) u))) := by
  rw [spCompApp]
  let u' : chartSections ((spModPb r).obj MW) :=
    ((eqToIso (Functor.congr_obj (spModPbDef_eq r) MW)).hom).val.app (op (identityChart B)) u
  let res : chartSections ((spModPb qr).obj MW) :=
    ((spCongr hd).hom.app MW).val.app (op (identityChart A))
      (((spCompIso q r).inv.app MW).val.app (op (identityChart A)) (spSectionPullback q u'))
  have h := sheafMod_hom_apply (eqToIso (Functor.congr_obj (spModPbDef_eq qr) MW)).inv_hom_id
    (op (identityChart A)) res
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply,
    Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply] at h
  exact h

/-- Assemble the comparison from vertical comparisons on a system of covering squares. -/
@[blueprint "chart_sections_of_vertical"]
theorem chartSections_of_vertical
    {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (B : Sheaf (SimplicialSpaceEtaleSite.topology D) (Type (u + 1)))
    {W : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (P : (SimplicialSpaceEtaleSite D)ᵒᵖ ⥤ Type (u + 1))
    (r : ∀ U : SimplicialSpaceEtaleSite D, P.obj (op U) → (U.obj.left ⟶ W))
    (hd : ∀ {U E : SimplicialSpaceEtaleSite D} (p : P.obj (op U)) (d : E ⟶ U),
      d.hom.left ≫ r U p = r E (P.map d.op p))
    (e : ∀ (i : SemiSimplexCategoryᵒᵖ) (U : SimplicialSpaceEtaleSite D), U.obj.right = i →
      ∀ p : P.obj (op U), B.obj.obj (op U) ≃ chartSections ((spModPbDef (r U p)).obj MW))
    {S : Type (u + 1)} (eW : S ≃ chartSections MW)
    (pb : ∀ U : SimplicialSpaceEtaleSite D, P.obj (op U) → S → B.obj.obj (op U))
    (unit : ∀ (U : SimplicialSpaceEtaleSite D) p x, e U.obj.right U rfl p (pb U p x) = spSectionPullbackDef (r U p) (eW x))
    (vertical : ∀ (i : SemiSimplexCategoryᵒᵖ) (U E : SimplicialSpaceEtaleSite D)
      (hu : U.obj.right = i) (he : E.obj.right = i)
      (p : P.obj (op U)) (d : E ⟶ U) (y : B.obj.obj (op U)),
      e i E he (P.map d.op p) (B.obj.map d.op y) =
        spCompApp MW d.hom.left (hd p d) (e i U hu p y))
    (loc : ∀ (U E : SimplicialSpaceEtaleSite D) (p : P.obj (op U))
      (d : E ⟶ U) (y : B.obj.obj (op U)),
      ∃ T : Presieve E, Sieve.generate T ∈ SimplicialSpaceEtaleSite.topology D (@IsEtaleSpaceHom) E ∧
      ∀ ⦃L : SimplicialSpaceEtaleSite D⦄ (b : L ⟶ E), T b →
        L.obj.right = E.obj.right ∧
          ∃ (G : SimplicialSpaceEtaleSite D) (j : G ⟶ U) (c : L ⟶ G),
            G.obj.right = U.obj.right ∧ b ≫ d = c ≫ j ∧
            ∃ (v : G.obj.left ⟶ W) (z : chartSections ((spModPbDef v).obj MW)),
              v = r G (P.map j.op p) ∧
              (∀ hj : 𝟙 G.obj.left ≫ v = r G (P.map j.op p),
                e G.obj.right G rfl (P.map j.op p) (B.obj.map j.op y) = spCompApp MW (𝟙 G.obj.left) hj z) ∧
              (∀ hc : c.hom.left ≫ v = r L (P.map b.op (P.map d.op p)),
                e L.obj.right L rfl (P.map b.op (P.map d.op p)) (B.obj.map b.op (B.obj.map d.op y)) =
                  spCompApp MW c.hom.left hc z)) :
    ∃ eU : ∀ (U : SimplicialSpaceEtaleSite D) (p : P.obj (op U)),
        B.obj.obj (op U) ≃ chartSections ((spModPbDef (r U p)).obj MW),
      (∀ U p x, eU U p (pb U p x) = spSectionPullbackDef (r U p) (eW x)) ∧
      (∀ (U E : SimplicialSpaceEtaleSite D) (p : P.obj (op U)) (d : E ⟶ U),
        ∃ h : d.hom.left ≫ r U p = r E (P.map d.op p),
          ∀ y : B.obj.obj (op U), eU E (P.map d.op p) (B.obj.map d.op y) =
            spCompApp MW d.hom.left h (eU U p y)) := by
  let cmp := fun U : SimplicialSpaceEtaleSite D => e U.obj.right U rfl
  have natural : ∀ (U E : SimplicialSpaceEtaleSite D), E.obj.right = U.obj.right →
      ∀ (p : P.obj (op U)) (d : E ⟶ U) (y : B.obj.obj (op U)),
      cmp E (P.map d.op p) (B.obj.map d.op y) = spPull MW d.hom.left (hd p d) (cmp U p y) := by
    intro U E hn p d y
    have he : ∀ (i : SemiSimplexCategoryᵒᵖ) (hi : E.obj.right = i), e i E hi = cmp E := by
      intro i hi
      subst i
      rfl
    exact (Equiv.congr_fun (congrFun (he _ hn).symm (P.map d.op p)) (B.obj.map d.op y)).trans
      ((vertical _ U E rfl hn p d y).trans (spPull_eq MW d.hom.left (hd p d) (cmp U p y)).symm)
  refine ⟨cmp, ?_, ?_⟩
  · intro U p x
    exact unit U p x
  · intro U E p d
    refine ⟨hd p d, ?_⟩
    intro y
    obtain ⟨T, hT, hloc⟩ := loc U E p d y
    refine Eq.trans ?_ (spPull_eq MW d.hom.left (hd p d) (cmp U p y))
    refine chartSections_glue_square B MW P r hd cmp natural U E p d y T hT ?_
    intro L b hb
    obtain ⟨hbdeg, G, j, c, hjdeg, sq, v, z, hv, hj, hc⟩ := hloc b hb
    refine ⟨hbdeg, G, j, c, hjdeg, sq, v, z, hv, ?_, ?_⟩
    · intro htj
      exact (hj htj).trans (spPull_eq MW (𝟙 G.obj.left) htj z).symm
    · intro htc
      exact (hc htc).trans (spPull_eq MW c.hom.left htc z).symm

end HodgeAtoms.Stack
