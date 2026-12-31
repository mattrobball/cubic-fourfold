module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleLine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => schemeStack_isDeligneMumford T
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

private def cellOfEq {X Y : StackInGroupoids.{u}} {g₁ g₂ : StackInGroupoids.Hom X Y}
    (h : g₁ = g₂) : Cell(X, Y; g₁, g₂) :=
  @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
    (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) g₁ g₂ h

private theorem schemeStackMap_vcomp_eq {A B C : Scheme.{u}} {g : A ⟶ B} {h : B ⟶ C} {k : A ⟶ C}
    (hw : g ≫ h = k) :
    (schemeStackMap g).vcomp (schemeStackMap h) = schemeStackMap k :=
  (schemeStackMap_comp_eq g h).symm.trans (congrArg schemeStackMap hw)

/-- Data of a common prestable curve over a test scheme `T` presenting both `U` and `V`
along `k_U : T ⟶ U.curve`, `k_V : T ⟶ V.curve` with section `σ : T ⟶ C`. -/
structure NodalCommonPullbackData {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U V : NodalSchemeChart f)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve) where
  curve : Scheme.{u}
  proj : curve ⟶ T
  toU : curve ⟶ U.curve
  toV : curve ⟶ V.curve
  sqU : IsPullback toU proj U.family (k_U ≫ U.family)
  sqV : IsPullback toV proj V.family (k_V ≫ V.family)
  sect : T ⟶ curve
  sect_toU : sect ≫ toU = k_U
  sect_toV : sect ≫ toV = k_V
  sect_proj : sect ≫ proj = 𝟙 T

/-- Base-change isomorphism for `schemeNodalEtaleLine`, typed with `etalePullback`. -/
private def baseChangeEtaleIso {S C S' C' : Scheme.{u}}
    {p : C ⟶ S} (hp : PrestableFamily p) {p' : C' ⟶ S'}
    {g : S' ⟶ S} {k : C' ⟶ C} (sq : IsPullback k p' p g) :
    letI := hp
    letI := @PrestableFamily.of_isPullback _ _ _ _ _ _ _ _ sq hp
    (etalePullback DM[C] DM[C'] (schemeStackMap k)).obj (schemeNodalEtaleLine p) ≅
      schemeNodalEtaleLine p' :=
  schemeNodalEtaleLineBaseChangeIso hp sq

/-- The middle comparison isomorphism on the common curve `D.curve`, typed with `etalePullback`. -/
private def commonPullbackMid {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve}
    (D : NodalCommonPullbackData U V T k_U k_V) :
    (etalePullback DM[U.curve] DM[D.curve] (schemeStackMap D.toU)).obj U.etaleLine ≅
      (etalePullback DM[V.curve] DM[D.curve] (schemeStackMap D.toV)).obj V.etaleLine :=
  baseChangeEtaleIso U.prestable D.sqU ≪≫ (baseChangeEtaleIso V.prestable D.sqV).symm

/-- Transition isomorphism `P(k_U) U.etaleLine ≅ P(k_V) V.etaleLine` extracted from
a common pullback datum over `T`. -/
def transitionOfCommonPullback {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve}
    (D : NodalCommonPullbackData U V T k_U k_V) :
    (P(E[schemeStackMap k_U, DM[U.curve], DM[T]])).obj U.etaleLine ≅
      (P(E[schemeStackMap k_V, DM[V.curve], DM[T]])).obj V.etaleLine :=
  let cU : Cell(schemeStack T, schemeStack U.curve;
      schemeStackMap k_U, (schemeStackMap D.sect).vcomp (schemeStackMap D.toU)) :=
    cellOfEq (schemeStackMap_vcomp_eq D.sect_toU).symm
  let cV : Cell(schemeStack T, schemeStack V.curve;
      schemeStackMap k_V, (schemeStackMap D.sect).vcomp (schemeStackMap D.toV)) :=
    cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm
  (etalePullbackCell DM[U.curve] DM[D.curve] DM[T]
      (schemeStackMap D.toU) (schemeStackMap D.sect) cU).app U.etaleLine ≪≫
    (etalePullback DM[D.curve] DM[T] (schemeStackMap D.sect)).mapIso (commonPullbackMid D) ≪≫
    ((etalePullbackCell DM[V.curve] DM[D.curve] DM[T]
      (schemeStackMap D.toV) (schemeStackMap D.sect) cV).app V.etaleLine).symm

/-- Explicit morphism form of `(transitionOfCommonPullback D).hom`. -/
private theorem transitionOfCommonPullback_hom {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve}
    (D : NodalCommonPullbackData U V T k_U k_V) :
    (transitionOfCommonPullback D).hom =
      (etalePullbackCell DM[U.curve] DM[D.curve] DM[T] (schemeStackMap D.toU)
          (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toU).symm)).hom.app U.etaleLine ≫
        (etalePullback DM[D.curve] DM[T] (schemeStackMap D.sect)).map (commonPullbackMid D).hom ≫
        (etalePullbackCell DM[V.curve] DM[D.curve] DM[T] (schemeStackMap D.toV)
          (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm)).inv.app V.etaleLine := by
  dsimp only [transitionOfCommonPullback, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv]

/-- Reindexing `schemeNodalEtaleLineBaseChangeIso` along an equality of curve maps. -/
private theorem baseChange_reindex {S C S' C' : Scheme.{u}}
    {p : C ⟶ S} (hp : PrestableFamily p) {p' : C' ⟶ S'}
    {g₁ g₂ : S' ⟶ S} (hg : g₁ = g₂) {k₁ k₂ : C' ⟶ C} (hk : k₁ = k₂)
    (sq₁ : IsPullback k₁ p' p g₁) (sq₂ : IsPullback k₂ p' p g₂) :
    (etaleModuleTwoIso
        (cellOfEq (congrArg schemeStackMap hk.symm)) DM[C] DM[C']).hom.app
        (@schemeNodalEtaleLine C S p hp) ≫
      (schemeNodalEtaleLineBaseChangeIso hp sq₁).hom =
      (schemeNodalEtaleLineBaseChangeIso hp sq₂).hom := by
  subst hk
  subst hg
  have hsq : sq₁ = sq₂ := Subsingleton.elim sq₁ sq₂
  subst hsq
  have hrefl : cellOfEq (congrArg schemeStackMap (rfl : k₁ = k₁)) = Iso.refl _ :=
    Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)
  rw [hrefl, etaleModuleTwoIso_refl]
  exact Category.id_comp _

/-- Pulling back `schemeNodalEtaleLineBaseChangeIso` along a further Cartesian square, reindexed
along `m ≫ toC = toC'` and `h ≫ g = g'`. -/
private theorem baseChange_pullback_leg {S C T T' D D' : Scheme.{u}}
    {p : C ⟶ S} (hp : PrestableFamily p)
    {proj : D ⟶ T} {proj' : D' ⟶ T'}
    {g : T ⟶ S} {g' : T' ⟶ S} {h : T' ⟶ T} (hg : h ≫ g = g')
    {toC : D ⟶ C} {toC' : D' ⟶ C} {m : D' ⟶ D} (hm : m ≫ toC = toC')
    (sq : IsPullback toC proj p g) (sq' : IsPullback toC' proj' p g')
    (sqm : IsPullback m proj' proj h)
    (hpre : PrestableFamily proj) :
    (etalePullbackCell DM[C] DM[D] DM[D'] (schemeStackMap toC)
        (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hm).symm)).hom.app
        (@schemeNodalEtaleLine C S p hp) ≫
      (P(E[schemeStackMap m, DM[D], DM[D']])).map
        (schemeNodalEtaleLineBaseChangeIso hp sq).hom ≫
      (schemeNodalEtaleLineBaseChangeIso hpre sqm).hom =
    (schemeNodalEtaleLineBaseChangeIso hp sq').hom := by
  have hpre_eq : hpre = @PrestableFamily.of_isPullback _ _ _ _ _ _ _ _ sq hp :=
    Subsingleton.elim _ _
  subst hpre_eq
  have hcell_eq :
      (etalePullbackCell DM[C] DM[D] DM[D'] (schemeStackMap toC)
          (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hm).symm)).hom.app
          (@schemeNodalEtaleLine C S p hp) =
        (etaleModuleTwoIso (cellOfEq (congrArg schemeStackMap hm.symm)) DM[C] DM[D']).hom.app
            (@schemeNodalEtaleLine C S p hp) ≫
          (etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq m toC)) DM[C] DM[D']).hom.app
            (@schemeNodalEtaleLine C S p hp) ≫
          (etaleModuleCompIso (schemeStackMap toC) (schemeStackMap m) DM[C] DM[D] DM[D']).hom.app
            (@schemeNodalEtaleLine C S p hp) := by
    have hcell : cellOfEq (schemeStackMap_vcomp_eq hm).symm =
        cellOfEq (congrArg schemeStackMap hm.symm) ≪≫
          cellOfEq (schemeStackMap_comp_eq m toC) :=
      Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)
    have htwo1 : etalePullbackTwoIso DM[C] DM[D']
          (cellOfEq (congrArg schemeStackMap hm.symm)) =
        etaleModuleTwoIso (cellOfEq (congrArg schemeStackMap hm.symm)) DM[C] DM[D'] :=
      (etalePullbackTwoIso_eq DM[C] DM[D'] _).trans (etaleModuleTwoIso_eq _ DM[C] DM[D']).symm
    have htwo2 : etalePullbackTwoIso DM[C] DM[D']
          (cellOfEq (schemeStackMap_comp_eq m toC)) =
        etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq m toC)) DM[C] DM[D'] :=
      (etalePullbackTwoIso_eq DM[C] DM[D'] _).trans (etaleModuleTwoIso_eq _ DM[C] DM[D']).symm
    rw [hcell, etalePullbackCell_trans, etalePullbackCell_hom_app, htwo1, htwo2]
  rw [hcell_eq, Category.assoc, Category.assoc]
  rw [schemeNodalEtaleLineBaseChangeIso_comp hp sq sqm]
  exact baseChange_reindex hp hg hm (sqm.paste_horiz sq) sq'

/-- Pulling back `baseChangeEtaleIso` along a further Cartesian square, typed with `etalePullback`. -/
private theorem baseChange_pullback_leg_etale {S C T T' D D' : Scheme.{u}}
    {p : C ⟶ S} (hp : PrestableFamily p)
    {proj : D ⟶ T} {proj' : D' ⟶ T'}
    {g : T ⟶ S} {g' : T' ⟶ S} {h : T' ⟶ T} (hg : h ≫ g = g')
    {toC : D ⟶ C} {toC' : D' ⟶ C} {m : D' ⟶ D} (hm : m ≫ toC = toC')
    (sq : IsPullback toC proj p g) (sq' : IsPullback toC' proj' p g')
    (sqm : IsPullback m proj' proj h)
    (hpre : PrestableFamily proj) :
    (etalePullbackCell DM[C] DM[D] DM[D'] (schemeStackMap toC)
        (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hm).symm)).hom.app
        (@schemeNodalEtaleLine C S p hp) ≫
      (etalePullback DM[D] DM[D'] (schemeStackMap m)).map
        (baseChangeEtaleIso hp sq).hom ≫
      (baseChangeEtaleIso hpre sqm).hom =
    (baseChangeEtaleIso hp sq').hom :=
  baseChange_pullback_leg hp hg hm sq sq' sqm hpre

/-- Abstract cancellation lemma for naturality of a composite of base-change isomorphisms. -/
private theorem mid_natural_abstract {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (F : 𝒞 ⥤ 𝒟) {A B X : 𝒞} {A' B' Y : 𝒟}
    (u : A ≅ X) (v : B ≅ X) (u' : A' ≅ Y) (v' : B' ≅ Y) (s : F.obj X ≅ Y)
    (cU : A' ⟶ F.obj A) (cV : B' ⟶ F.obj B)
    (hU : cU ≫ F.map u.hom ≫ s.hom = u'.hom)
    (hV : cV ≫ F.map v.hom ≫ s.hom = v'.hom) :
    cU ≫ F.map (u.hom ≫ v.inv) = (u'.hom ≫ v'.inv) ≫ cV := by
  have hV_inv : s.inv ≫ F.map v.inv = v'.inv ≫ cV := by
    rw [Iso.eq_inv_comp, ← hV]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have h1 : cU ≫ F.map u.hom ≫ F.map v.inv =
      (cU ≫ F.map u.hom ≫ s.hom) ≫ s.inv ≫ F.map v.inv := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [Functor.map_comp, Category.assoc, h1, hU, hV_inv]

/-- Converting a conjugation equation from `etalePullback` to `Sheaf.modulePullback` over general
Deligne–Mumford stacks. -/
private theorem pullback_conj_of_dmModulePullback {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X)
    {A B : Mod[X]} {A' B' : Mod[Y]}
    (eU : A' ⟶ (etalePullback hX hY g).obj A)
    (eV : (etalePullback hX hY g).obj B ⟶ B')
    (t : A ⟶ B) (t' : A' ⟶ B')
    (hp : t' = eU ≫ (etalePullback hX hY g).map t ≫ eV) :
    t' = eU ≫ (Sheaf.modulePullback (Oet[X]) (Oet[Y]) E[g, hX, hY]).map t ≫ eV :=
  hp

/-- Canceling a right isomorphism and moving an isomorphism to the right-hand side as its inverse. -/
private theorem cancel_right_and_inv {𝒞 : Type*} [Category 𝒞]
    {A B C D E : 𝒞} (t' : A ⟶ B) (eU : A ⟶ C) (Ft : C ⟶ D) (eV : B ≅ D)
    (r : D ⟶ E) [IsIso r]
    (h : t' ≫ eV.hom ≫ r = eU ≫ Ft ≫ r) :
    t' = eU ≫ Ft ≫ eV.inv := by
  have h' : (t' ≫ eV.hom) ≫ r = (eU ≫ Ft) ≫ r := by
    simpa only [Category.assoc] using h
  have h'' := (cancel_mono r).mp h'
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact h''

/-- Naturality of the middle base-change composite `commonPullbackMid D` under a Cartesian
morphism `m`. -/
private theorem transitionOfCommonPullback_mid_natural {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T T' : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve}
    {k'_U : T' ⟶ U.curve} {k'_V : T' ⟶ V.curve}
    (h : T' ⟶ T) (hkU : h ≫ k_U = k'_U) (hkV : h ≫ k_V = k'_V)
    (D : NodalCommonPullbackData U V T k_U k_V)
    (D' : NodalCommonPullbackData U V T' k'_U k'_V)
    (m : D'.curve ⟶ D.curve) (hmU : m ≫ D.toU = D'.toU) (hmV : m ≫ D.toV = D'.toV)
    (sqm : IsPullback m D'.proj D.proj h) :
    (etalePullbackCell DM[U.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toU)
        (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmU).symm)).hom.app U.etaleLine ≫
      (etalePullback DM[D.curve] DM[D'.curve] (schemeStackMap m)).map (commonPullbackMid D).hom =
    (commonPullbackMid D').hom ≫
      (etalePullbackCell DM[V.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toV)
        (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmV).symm)).hom.app V.etaleLine := by
  have hpre : PrestableFamily D.proj :=
    @PrestableFamily.of_isPullback _ _ _ _ _ _ _ _ D.sqU U.prestable
  have hU' := baseChange_pullback_leg_etale U.prestable (by rw [← Category.assoc, hkU]) hmU
    D.sqU D'.sqU sqm hpre
  have hV' := baseChange_pullback_leg_etale V.prestable (by rw [← Category.assoc, hkV]) hmV
    D.sqV D'.sqV sqm hpre
  dsimp only [commonPullbackMid, Iso.trans_hom, Iso.symm_hom]
  exact mid_natural_abstract
    (etalePullback DM[D.curve] DM[D'.curve] (schemeStackMap m))
    (baseChangeEtaleIso U.prestable D.sqU)
    (baseChangeEtaleIso V.prestable D.sqV)
    (baseChangeEtaleIso U.prestable D'.sqU)
    (baseChangeEtaleIso V.prestable D'.sqV)
    (baseChangeEtaleIso hpre sqm)
    ((etalePullbackCell DM[U.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toU)
        (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmU).symm)).hom.app U.etaleLine)
    ((etalePullbackCell DM[V.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toV)
        (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmV).symm)).hom.app V.etaleLine)
    hU' hV'

/-- Right-hand side simplification for `transitionOfCommonPullback_of_map`. -/
private theorem transitionOfCommonPullback_rhs {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T T' : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve}
    {k'_U : T' ⟶ U.curve} {k'_V : T' ⟶ V.curve}
    (h : T' ⟶ T) (hkU : h ≫ k_U = k'_U)
    (D : NodalCommonPullbackData U V T k_U k_V)
    (D' : NodalCommonPullbackData U V T' k'_U k'_V)
    (m : D'.curve ⟶ D.curve) (hmU : m ≫ D.toU = D'.toU)
    (hsect : D'.sect ≫ m = h ≫ D.sect)
    (midD : (etalePullback DM[U.curve] DM[D.curve] (schemeStackMap D.toU)).obj U.etaleLine ⟶
      (etalePullback DM[V.curve] DM[D.curve] (schemeStackMap D.toV)).obj V.etaleLine) :
    (etalePullbackCell DM[U.curve] DM[T] DM[T'] (schemeStackMap k_U) (schemeStackMap h)
        (cellOfEq (schemeStackMap_vcomp_eq hkU).symm)).hom.app U.etaleLine ≫
      (etalePullback DM[T] DM[T'] (schemeStackMap h)).map
        ((etalePullbackCell DM[U.curve] DM[D.curve] DM[T] (schemeStackMap D.toU)
            (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toU).symm)).hom.app U.etaleLine ≫
          (etalePullback DM[D.curve] DM[T] (schemeStackMap D.sect)).map midD ≫
          (etalePullbackCell DM[V.curve] DM[D.curve] DM[T] (schemeStackMap D.toV)
            (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm)).inv.app V.etaleLine) ≫
      (etalePullback DM[T] DM[T'] (schemeStackMap h)).map
        ((etalePullbackCell DM[V.curve] DM[D.curve] DM[T] (schemeStackMap D.toV)
            (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm)).hom.app V.etaleLine) =
    (etalePullbackCell DM[U.curve] DM[D.curve] DM[T'] (schemeStackMap D.toU)
        (schemeStackMap (D'.sect ≫ m))
        (cellOfEq (schemeStackMap_vcomp_eq (by rw [Category.assoc, hmU, D'.sect_toU])).symm)).hom.app U.etaleLine ≫
      (etalePullback DM[D.curve] DM[T'] (schemeStackMap (D'.sect ≫ m))).map midD ≫
      (etalePullbackCell DM[D.curve] DM[T] DM[T'] (schemeStackMap D.sect)
        (schemeStackMap h)
        (cellOfEq ((congrArg schemeStackMap hsect).trans (schemeStackMap_comp_eq h D.sect)))).hom.app _ := by
  let hcellU : Cell(schemeStack T', schemeStack U.curve;
      schemeStackMap k'_U, (schemeStackMap h).vcomp (schemeStackMap k_U)) :=
    cellOfEq (schemeStackMap_vcomp_eq hkU).symm
  let μ_h : Cell(schemeStack T', schemeStack D.curve;
      schemeStackMap (D'.sect ≫ m), (schemeStackMap h).vcomp (schemeStackMap D.sect)) :=
    cellOfEq ((congrArg schemeStackMap hsect).trans (schemeStackMap_comp_eq h D.sect))
  have hpasteU2 := etalePullbackCell_paste DM[U.curve] DM[D.curve] DM[T] DM[T']
    (schemeStackMap D.toU) (schemeStackMap D.sect)
    (cellOfEq (schemeStackMap_vcomp_eq D.sect_toU).symm)
    (schemeStackMap h) μ_h hcellU
    (cellOfEq (schemeStackMap_vcomp_eq (by rw [Category.assoc, hmU, D'.sect_toU])).symm)
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) U.etaleLine
  have hnat_h :=
    (etalePullbackCell DM[D.curve] DM[T] DM[T'] (schemeStackMap D.sect)
      (schemeStackMap h) μ_h).hom.naturality midD
  dsimp only [Functor.comp_map] at hnat_h
  have hcancel :
      (etalePullback DM[T] DM[T'] (schemeStackMap h)).map
          ((etalePullbackCell DM[V.curve] DM[D.curve] DM[T] (schemeStackMap D.toV)
            (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm)).inv.app V.etaleLine) ≫
        (etalePullback DM[T] DM[T'] (schemeStackMap h)).map
          ((etalePullbackCell DM[V.curve] DM[D.curve] DM[T] (schemeStackMap D.toV)
            (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm)).hom.app V.etaleLine) =
      𝟙 ((etalePullback DM[T] DM[T'] (schemeStackMap h)).obj
          ((etalePullback DM[D.curve] DM[T] (schemeStackMap D.sect)).obj
            ((etalePullback DM[V.curve] DM[D.curve] (schemeStackMap D.toV)).obj V.etaleLine))) := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    rfl
  simp only [Functor.map_comp, Category.assoc]
  rw [hcancel, Category.comp_id,
    ← Category.assoc ((etalePullbackCell DM[U.curve] DM[T] DM[T'] _ _ _).hom.app _),
    ← hpasteU2, Category.assoc, ← hnat_h]

/-- Left-hand side simplification for `transitionOfCommonPullback_of_map`. -/
private theorem transitionOfCommonPullback_lhs {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T T' : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve}
    {k'_U : T' ⟶ U.curve} {k'_V : T' ⟶ V.curve}
    (h : T' ⟶ T) (hkV : h ≫ k_V = k'_V)
    (D : NodalCommonPullbackData U V T k_U k_V)
    (D' : NodalCommonPullbackData U V T' k'_U k'_V)
    (m : D'.curve ⟶ D.curve) (hmU : m ≫ D.toU = D'.toU) (hmV : m ≫ D.toV = D'.toV)
    (hsect : D'.sect ≫ m = h ≫ D.sect)
    (midD : (etalePullback DM[U.curve] DM[D.curve] (schemeStackMap D.toU)).obj U.etaleLine ⟶
      (etalePullback DM[V.curve] DM[D.curve] (schemeStackMap D.toV)).obj V.etaleLine)
    (midD' : (etalePullback DM[U.curve] DM[D'.curve] (schemeStackMap D'.toU)).obj U.etaleLine ⟶
      (etalePullback DM[V.curve] DM[D'.curve] (schemeStackMap D'.toV)).obj V.etaleLine)
    (hmid :
      (etalePullbackCell DM[U.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toU)
          (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmU).symm)).hom.app U.etaleLine ≫
        (etalePullback DM[D.curve] DM[D'.curve] (schemeStackMap m)).map midD =
      midD' ≫
        (etalePullbackCell DM[V.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toV)
          (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmV).symm)).hom.app V.etaleLine) :
    ((etalePullbackCell DM[U.curve] DM[D'.curve] DM[T'] (schemeStackMap D'.toU)
          (schemeStackMap D'.sect) (cellOfEq (schemeStackMap_vcomp_eq D'.sect_toU).symm)).hom.app U.etaleLine ≫
        (etalePullback DM[D'.curve] DM[T'] (schemeStackMap D'.sect)).map midD' ≫
        (etalePullbackCell DM[V.curve] DM[D'.curve] DM[T'] (schemeStackMap D'.toV)
          (schemeStackMap D'.sect) (cellOfEq (schemeStackMap_vcomp_eq D'.sect_toV).symm)).inv.app V.etaleLine) ≫
      (etalePullbackCell DM[V.curve] DM[T] DM[T'] (schemeStackMap k_V) (schemeStackMap h)
          (cellOfEq (schemeStackMap_vcomp_eq hkV).symm)).hom.app V.etaleLine ≫
      (etalePullback DM[T] DM[T'] (schemeStackMap h)).map
        ((etalePullbackCell DM[V.curve] DM[D.curve] DM[T] (schemeStackMap D.toV)
            (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm)).hom.app V.etaleLine) =
    (etalePullbackCell DM[U.curve] DM[D.curve] DM[T'] (schemeStackMap D.toU)
        (schemeStackMap (D'.sect ≫ m))
        (cellOfEq (schemeStackMap_vcomp_eq (by rw [Category.assoc, hmU, D'.sect_toU])).symm)).hom.app U.etaleLine ≫
      (etalePullback DM[D.curve] DM[T'] (schemeStackMap (D'.sect ≫ m))).map midD ≫
      (etalePullbackCell DM[D.curve] DM[T] DM[T'] (schemeStackMap D.sect)
        (schemeStackMap h)
        (cellOfEq ((congrArg schemeStackMap hsect).trans (schemeStackMap_comp_eq h D.sect)))).hom.app _ := by
  let hcellV : Cell(schemeStack T', schemeStack V.curve;
      schemeStackMap k'_V, (schemeStackMap h).vcomp (schemeStackMap k_V)) :=
    cellOfEq (schemeStackMap_vcomp_eq hkV).symm
  let μ_h : Cell(schemeStack T', schemeStack D.curve;
      schemeStackMap (D'.sect ≫ m), (schemeStackMap h).vcomp (schemeStackMap D.sect)) :=
    cellOfEq ((congrArg schemeStackMap hsect).trans (schemeStackMap_comp_eq h D.sect))
  let μ_sect : Cell(schemeStack T', schemeStack D.curve;
      schemeStackMap (D'.sect ≫ m), (schemeStackMap D'.sect).vcomp (schemeStackMap m)) :=
    cellOfEq (schemeStackMap_comp_eq D'.sect m)
  have hpasteU1 := etalePullbackCell_paste DM[U.curve] DM[D.curve] DM[D'.curve] DM[T']
    (schemeStackMap D.toU) (schemeStackMap m)
    (cellOfEq (schemeStackMap_vcomp_eq hmU).symm)
    (schemeStackMap D'.sect) μ_sect
    (cellOfEq (schemeStackMap_vcomp_eq D'.sect_toU).symm)
    (cellOfEq (schemeStackMap_vcomp_eq (by rw [Category.assoc, hmU, D'.sect_toU])).symm)
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) U.etaleLine
  have hpasteV1 := etalePullbackCell_paste DM[V.curve] DM[D.curve] DM[D'.curve] DM[T']
    (schemeStackMap D.toV) (schemeStackMap m)
    (cellOfEq (schemeStackMap_vcomp_eq hmV).symm)
    (schemeStackMap D'.sect) μ_sect
    (cellOfEq (schemeStackMap_vcomp_eq D'.sect_toV).symm)
    (cellOfEq (schemeStackMap_vcomp_eq (by rw [Category.assoc, hmV, D'.sect_toV])).symm)
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) V.etaleLine
  have hpasteV2 := etalePullbackCell_paste DM[V.curve] DM[D.curve] DM[T] DM[T']
    (schemeStackMap D.toV) (schemeStackMap D.sect)
    (cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm)
    (schemeStackMap h) μ_h hcellV
    (cellOfEq (schemeStackMap_vcomp_eq (by rw [Category.assoc, hmV, D'.sect_toV])).symm)
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) V.etaleLine
  have hnat_sect :=
    (etalePullbackCell DM[D.curve] DM[D'.curve] DM[T'] (schemeStackMap m)
      (schemeStackMap D'.sect) μ_sect).hom.naturality midD
  dsimp only [Functor.comp_map] at hnat_sect
  rw [← hpasteV2]
  have hVcancel :
      (etalePullbackCell DM[V.curve] DM[D'.curve] DM[T'] (schemeStackMap D'.toV)
          (schemeStackMap D'.sect) (cellOfEq (schemeStackMap_vcomp_eq D'.sect_toV).symm)).inv.app V.etaleLine ≫
        (etalePullbackCell DM[V.curve] DM[D.curve] DM[T'] (schemeStackMap D.toV)
          (schemeStackMap (D'.sect ≫ m))
          (cellOfEq (schemeStackMap_vcomp_eq (by rw [Category.assoc, hmV, D'.sect_toV])).symm)).hom.app V.etaleLine ≫
        (etalePullbackCell DM[D.curve] DM[T] DM[T'] (schemeStackMap D.sect)
          (schemeStackMap h) μ_h).hom.app _ =
      (etalePullback DM[D'.curve] DM[T'] (schemeStackMap D'.sect)).map
          ((etalePullbackCell DM[V.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toV)
            (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmV).symm)).hom.app V.etaleLine) ≫
        (etalePullbackCell DM[D.curve] DM[D'.curve] DM[T'] (schemeStackMap m)
          (schemeStackMap D'.sect) μ_sect).inv.app _ ≫
        (etalePullbackCell DM[D.curve] DM[T] DM[T'] (schemeStackMap D.sect)
          (schemeStackMap h) μ_h).hom.app _ := by
    have h1 := congrArg (fun x =>
      (etalePullbackCell DM[V.curve] DM[D'.curve] DM[T'] (schemeStackMap D'.toV)
          (schemeStackMap D'.sect) (cellOfEq (schemeStackMap_vcomp_eq D'.sect_toV).symm)).inv.app V.etaleLine ≫
        x ≫
        (etalePullbackCell DM[D.curve] DM[D'.curve] DM[T'] (schemeStackMap m)
          (schemeStackMap D'.sect) μ_sect).inv.app _ ≫
        (etalePullbackCell DM[D.curve] DM[T] DM[T'] (schemeStackMap D.sect)
          (schemeStackMap h) μ_h).hom.app _) hpasteV1
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc] using h1
  simp only [Category.assoc]
  rw [hVcancel]
  have hmid' :
      (etalePullback DM[D'.curve] DM[T'] (schemeStackMap D'.sect)).map
          ((etalePullbackCell DM[U.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toU)
            (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmU).symm)).hom.app U.etaleLine) ≫
        (etalePullback DM[D'.curve] DM[T'] (schemeStackMap D'.sect)).map
          ((etalePullback DM[D.curve] DM[D'.curve] (schemeStackMap m)).map midD) =
      (etalePullback DM[D'.curve] DM[T'] (schemeStackMap D'.sect)).map midD' ≫
        (etalePullback DM[D'.curve] DM[T'] (schemeStackMap D'.sect)).map
          ((etalePullbackCell DM[V.curve] DM[D.curve] DM[D'.curve] (schemeStackMap D.toV)
            (schemeStackMap m) (cellOfEq (schemeStackMap_vcomp_eq hmV).symm)).hom.app V.etaleLine) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hmid]
  rw [← Category.assoc ((etalePullback DM[D'.curve] DM[T'] (schemeStackMap D'.sect)).map midD'),
    ← hmid', Category.assoc,
    ← Category.assoc ((etalePullbackCell DM[U.curve] DM[D'.curve] DM[T'] _ _ _).hom.app _),
    ← hpasteU1, Category.assoc]
  rw [← Category.assoc ((etalePullbackCell DM[D.curve] DM[D'.curve] DM[T'] _ _ _).hom.app _),
    ← hnat_sect]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rfl

/-- Pullback of `transitionOfCommonPullback` along a Cartesian morphism of common pullback data
over `h : T' ⟶ T`. -/
theorem transitionOfCommonPullback_of_map {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T T' : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve}
    {k'_U : T' ⟶ U.curve} {k'_V : T' ⟶ V.curve}
    (h : T' ⟶ T) (hkU : h ≫ k_U = k'_U) (hkV : h ≫ k_V = k'_V)
    (D : NodalCommonPullbackData U V T k_U k_V)
    (D' : NodalCommonPullbackData U V T' k'_U k'_V)
    (m : D'.curve ⟶ D.curve) (hmU : m ≫ D.toU = D'.toU) (hmV : m ≫ D.toV = D'.toV)
    (hsect : D'.sect ≫ m = h ≫ D.sect)
    (sqm : IsPullback m D'.proj D.proj h) :
    let hcellU : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap k'_U, (schemeStackMap h).vcomp (schemeStackMap k_U)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack U.curve).toSchPseudofunctor))
        _ _ ((schemeStackMap_comp_eq h k_U).symm.trans (congrArg schemeStackMap hkU)).symm
    let hcellV : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap k'_V, (schemeStackMap h).vcomp (schemeStackMap k_V)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor))
        _ _ ((schemeStackMap_comp_eq h k_V).symm.trans (congrArg schemeStackMap hkV)).symm
    (transitionOfCommonPullback D').hom =
      (etalePullbackCell DM[U.curve] DM[T] DM[T']
          (schemeStackMap k_U) (schemeStackMap h) hcellU).hom.app U.etaleLine ≫
        (P(E[schemeStackMap h, DM[T], DM[T']])).map
          (transitionOfCommonPullback D).hom ≫
        ((etalePullbackCell DM[V.curve] DM[T] DM[T']
          (schemeStackMap k_V) (schemeStackMap h) hcellV).inv.app V.etaleLine) := by
  intro hcellU hcellV
  have hmid := transitionOfCommonPullback_mid_natural h hkU hkV D D' m hmU hmV sqm
  have hRHS := transitionOfCommonPullback_rhs h hkU D D' m hmU hsect (commonPullbackMid D).hom
  have hLHS := transitionOfCommonPullback_lhs h hkV D D' m hmU hmV hsect
    (commonPullbackMid D).hom (commonPullbackMid D').hom hmid
  let hcancel_right :=
    (etalePullback DM[T] DM[T'] (schemeStackMap h)).map
      ((etalePullbackCell DM[V.curve] DM[D.curve] DM[T] (schemeStackMap D.toV)
          (schemeStackMap D.sect) (cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm)).hom.app V.etaleLine)
  have : IsIso hcancel_right := inferInstance
  have hcomb :
      (transitionOfCommonPullback D').hom ≫
        (etalePullbackCell DM[V.curve] DM[T] DM[T'] (schemeStackMap k_V) (schemeStackMap h)
          hcellV).hom.app V.etaleLine ≫ hcancel_right =
      (etalePullbackCell DM[U.curve] DM[T] DM[T'] (schemeStackMap k_U) (schemeStackMap h)
          hcellU).hom.app U.etaleLine ≫
        (etalePullback DM[T] DM[T'] (schemeStackMap h)).map (transitionOfCommonPullback D).hom ≫
        hcancel_right := by
    rw [transitionOfCommonPullback_hom D, transitionOfCommonPullback_hom D']
    exact hLHS.trans hRHS.symm
  have hres := cancel_right_and_inv
    (transitionOfCommonPullback D').hom
    ((etalePullbackCell DM[U.curve] DM[T] DM[T'] (schemeStackMap k_U) (schemeStackMap h) hcellU).hom.app U.etaleLine)
    ((etalePullback DM[T] DM[T'] (schemeStackMap h)).map (transitionOfCommonPullback D).hom)
    ((etalePullbackCell DM[V.curve] DM[T] DM[T'] (schemeStackMap k_V) (schemeStackMap h) hcellV).app V.etaleLine)
    hcancel_right hcomb
  exact pullback_conj_of_dmModulePullback DM[T] DM[T'] (schemeStackMap h)
    ((etalePullbackCell DM[U.curve] DM[T] DM[T'] (schemeStackMap k_U) (schemeStackMap h) hcellU).hom.app U.etaleLine)
    ((etalePullbackCell DM[V.curve] DM[T] DM[T'] (schemeStackMap k_V) (schemeStackMap h) hcellV).inv.app V.etaleLine)
    (transitionOfCommonPullback D).hom (transitionOfCommonPullback D').hom hres

end HodgeAtoms
