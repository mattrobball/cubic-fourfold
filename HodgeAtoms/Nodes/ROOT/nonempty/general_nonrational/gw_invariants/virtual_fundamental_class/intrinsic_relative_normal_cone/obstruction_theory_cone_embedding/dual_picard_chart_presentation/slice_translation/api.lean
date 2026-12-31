module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport.api
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits CategoryTheory.MonoidalCategory QuotientStack

private noncomputable def trivialQuotientPullSection {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom] {T : Over U} (p : T ⟶ P) :
    T ⟶ (pullbackObj p (trivialQuotientStackObj G P)).E :=
  TauCeti.freeModι G T ≫ (trivialQuotientStackObjAtIsoPullback G P T p).hom.u

private theorem trivialQuotientPullSection_fst {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom] {T : Over U} (p : T ⟶ P) :
    let M := trivialQuotientStackObj G P
    trivialQuotientPullSection G P p ≫ pullback.fst M.π p =
      p ≫ lift (toUnit P ≫ η[G]) (𝟙 P) := by
  intro M
  unfold trivialQuotientPullSection
  dsimp only [trivialQuotientStackObjAtIsoPullback]
  erw [quotientStackObjIsoOfSections_hom_u_section, pullback.lift_fst]

private theorem trivialQuotientPullSection_snd {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom] {T : Over U} (p : T ⟶ P) :
    trivialQuotientPullSection G P p ≫ pullback.snd (trivialQuotientStackObj G P).π p =
      𝟙 T := by
  unfold trivialQuotientPullSection
  dsimp only [trivialQuotientStackObjAtIsoPullback]
  erw [quotientStackObjIsoOfSections_hom_u_section, pullback.lift_snd]

private theorem trivialQuotientPullSection_translate {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom] {T : Over U} (p q : T ⟶ P)
    (g : T ⟶ G) (h : p = lift g q ≫ γ[G,P]) :
    let M := trivialQuotientStackObj G P
    let a : pullbackObj p M ⟶ pullbackObj q M :=
      (trivialQuotientStackObjAtIsoPullback G P T p).inv ≫
      (trivialQuotientStackObjAtTranslationIso G P T g p q h).hom ≫
      (trivialQuotientStackObjAtIsoPullback G P T q).hom
    let := M.act
    (trivialQuotientPullSection G P p ≫ a.u) ≫ pullback.fst M.π q =
      g • (q ≫ lift (toUnit P ≫ η[G]) (𝟙 P) : T ⟶ M.E) := by
  intro M a
  let := M.act
  let := (pullbackObj q M).act
  let : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
  let L := trivialQuotientStackObjAtIsoPullback G P T p
  let R := trivialQuotientStackObjAtIsoPullback G P T q
  let τ := trivialQuotientStackObjAtTranslationIso G P T g p q h
  have hL : L.hom.u ≫ L.inv.u = 𝟙 _ :=
    congrArg (fun t : trivialQuotientStackObjAt G P T p ⟶ trivialQuotientStackObjAt G P T p =>
      t.u) L.hom_inv_id
  have hR : γ[G, G ⊗ T] ≫ R.hom.u = (G ◁ R.hom.u) ≫ (pullbackObj q M).act.smul :=
    IsModHom.smul_hom (A := G) (f := R.hom.u)
  have hs : trivialQuotientPullSection G P p ≫ a.u =
      lift g (trivialQuotientPullSection G P q) ≫ (pullbackObj q M).act.smul := by
    change (TauCeti.freeModι G T ≫ L.hom.u) ≫ L.inv.u ≫ τ.hom.u ≫ R.hom.u = _
    have ht := trivialQuotientStackObjAtTranslationIso_hom_u_section G P T g p q h
    erw [Category.assoc, reassoc_of% hL, ← Category.assoc, ht,
      Category.assoc, hR, lift_whiskerLeft_assoc]
    rfl
  have hf : (pullbackObj q M).act.smul ≫ pullback.fst M.π q =
      (G ◁ pullback.fst M.π q) ≫ γ[G,M.E] := pullback.lift_fst _ _ _
  erw [hs, Category.assoc, hf, lift_whiskerLeft_assoc]
  exact congrArg (fun w => lift g w ≫ γ[G,M.E]) (trivialQuotientPullSection_fst G P q)

private theorem trivialQuotientPullSection_baseChange {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom] {T R : Over U} (f : R ⟶ T) (p : T ⟶ P) :
    let M := trivialQuotientStackObj G P
    trivialQuotientPullSection G P (f ≫ p) ≫
      pullback.map M.π (f ≫ p) M.π p (𝟙 M.E) f (𝟙 P) (by simp) (by simp) =
    f ≫ trivialQuotientPullSection G P p := by
  intro M
  let m := pullback.map M.π (f ≫ p) M.π p (𝟙 M.E) f (𝟙 P) (by simp) (by simp)
  let s : R ⟶ pullback M.π (f ≫ p) := trivialQuotientPullSection G P (f ≫ p)
  let t : T ⟶ pullback M.π p := trivialQuotientPullSection G P p
  change s ≫ m = f ≫ t
  apply pullback.hom_ext
  · have hmf : m ≫ pullback.fst M.π p = pullback.fst M.π (f ≫ p) ≫ 𝟙 _ :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, hmf, Category.comp_id, Category.assoc f]
    exact (trivialQuotientPullSection_fst G P (f ≫ p)).trans
      ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (trivialQuotientPullSection_fst G P p).symm))
  · have hms : m ≫ pullback.snd M.π p = pullback.snd M.π (f ≫ p) ≫ f :=
      pullback.lift_snd _ _ _
    have hs : s ≫ pullback.snd M.π (f ≫ p) = 𝟙 _ := trivialQuotientPullSection_snd G P _
    have ht : t ≫ pullback.snd M.π p = 𝟙 _ := trivialQuotientPullSection_snd G P _
    rw [Category.assoc, hms, ← Category.assoc, hs, Category.id_comp, Category.assoc, ht,
      Category.comp_id]

/-- In direct pullback coordinates the forward translation on trivial torsors
restricts to translation by the restricted group parameter. -/
theorem trivialQuotientSliceTranslation_pull {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    (T R : Over U) (f : R ⟶ T) (p q : T ⟶ P)
    (g : T ⟶ G) (h : p = lift g q ≫ γ[G, P])
    (h' : f ≫ p = lift (f ≫ g) (f ≫ q) ≫ γ[G, P]) :
    let Q := quotientSlice G P
    let M := trivialQuotientStackObj G P
    pullHom (F := Q) (M₁ := M) (M₂ := M) (f₁ := p) (f₂ := q)
      ((trivialQuotientStackObjAtIsoPullback G P T p).inv ≫
        (trivialQuotientStackObjAtTranslationIso G P T g p q h).hom ≫
        (trivialQuotientStackObjAtIsoPullback G P T q).hom) f (f ≫ p) (f ≫ q) rfl rfl =
      (trivialQuotientStackObjAtIsoPullback G P R (f ≫ p)).inv ≫
        (trivialQuotientStackObjAtTranslationIso G P R (f ≫ g) (f ≫ p) (f ≫ q) h').hom ≫
        (trivialQuotientStackObjAtIsoPullback G P R (f ≫ q)).hom := by
  intro Q M
  let a : pullbackObj p M ⟶ pullbackObj q M :=
    (trivialQuotientStackObjAtIsoPullback G P T p).inv ≫
    (trivialQuotientStackObjAtTranslationIso G P T g p q h).hom ≫
    (trivialQuotientStackObjAtIsoPullback G P T q).hom
  let b : pullbackObj (f ≫ p) M ⟶ pullbackObj (f ≫ q) M :=
    (trivialQuotientStackObjAtIsoPullback G P R (f ≫ p)).inv ≫
    (trivialQuotientStackObjAtTranslationIso G P R (f ≫ g) (f ≫ p) (f ≫ q) h').hom ≫
    (trivialQuotientStackObjAtIsoPullback G P R (f ≫ q)).hom
  let c : pullbackObj (f ≫ p) M ⟶ pullbackObj (f ≫ q) M :=
    pullHom (F := Q) (M₁ := M) (M₂ := M) (f₁ := p) (f₂ := q) a f (f ≫ p) (f ≫ q) rfl rfl
  let m := pullback.map M.π (f ≫ p) M.π p (𝟙 M.E) f (𝟙 P) (by simp) (by simp)
  let s := trivialQuotientPullSection G P (f ≫ p)
  let t := trivialQuotientPullSection G P p
  have hm : s ≫ m = f ≫ t := trivialQuotientPullSection_baseChange G P f p
  change c = b
  apply quotientStackHom_ext_of_section s (trivialQuotientPullSection_snd G P (f ≫ p))
  apply pullback.hom_ext
  · let := M.act
    have hc : c.u ≫ pullback.fst M.π (f ≫ q) = m ≫ a.u ≫ pullback.fst M.π q :=
      quotientSlice_pullHom_u_fst M M f a
    have ha := trivialQuotientPullSection_translate G P p q g h
    have hb := trivialQuotientPullSection_translate G P (f ≫ p) (f ≫ q) (f ≫ g) h'
    refine Eq.trans ?_ hb.symm
    erw [Category.assoc, hc, ← Category.assoc, hm, Category.assoc, ← Category.assoc t]
    erw [ha, ModObj.comp_smul, Category.assoc]
  · exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (c.overT.trans b.overT.symm)).trans
      (Category.assoc _ _ _).symm)


end HodgeAtoms.Stack
