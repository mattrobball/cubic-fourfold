module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.value_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))
local notation "evC(" F "," s "," hY "," hU "," hM "," e ")" =>
  (dmDerivedPullbackCompIso F s hY hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM e

/-- Evaluation at a section is natural in a morphism between complexes on the
curve that are pulled back from two different targets. -/
theorem bigJFixed_mapValue_change {M U W Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hW : IsDeligneMumford W)
    (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (G : StackInGroupoids.Hom U W) (F : StackInGroupoids.Hom U Y)
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    {t : StackInGroupoids.Hom M Y} {x : StackInGroupoids.Hom M W}
    (η : Cell(M, Y; s.vcomp F, t)) (θ : Cell(M, W; s.vcomp G, x))
    (Z : D[Y]) (N : D[W])
    (χ : (dmStackDerivedPullback G hW hU).obj N ⟶ (dmStackDerivedPullback F hY hU).obj Z) :
    (R*(π,hM,hU)).map χ ≫ mapValue hM hU hY π F s c η Z =
      mapValue hM hU hW π G s c θ N ≫ (evC(G,s,hW,hU,hM,θ)).inv.app N ≫
        (dmStackDerivedPullback s hU hM).map χ ≫ (evC(F,s,hY,hU,hM,η)).hom.app Z := by
  let d := dmDerivedPullbackIdentityIso M hM
  let e := dmEtaleDerivedTwoMorphism hM hM c ≪≫ dmDerivedPullbackCompIso π s hM hU hM
  let H := dmStackDerivedPullback s hU hM
  let R := R*(π,hM,hU)
  let A := adj(π,hM,hU)
  rw [mapValue_eq, mapValue_eq, mapEvaluation_eq, mapEvaluation_eq]
  have h := A.counit.naturality χ
  change (dmStackDerivedPullback π hM hU).map (R.map χ) ≫ A.counit.app _ = A.counit.app _ ≫ χ at h
  have hn := d.inv.naturality (R.map χ)
  rw [Functor.id_map] at hn
  rw [← Category.assoc (R.map χ), hn, Category.assoc, e.hom.naturality_assoc]
  simp only [Functor.comp_map, Category.assoc, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc (H.map _), ← H.map_comp, h, H.map_comp, Category.assoc]
  simp only [e, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rfl

/-- A value that factors through a retraction: cancel the comparison and the
section of the retraction. -/
theorem bigJFixed_centre_chain {C : Type*} [Category* C] {A B P P' TN TK T' : C}
    {a : A ⟶ B} {v : B ⟶ TK} {m : A ⟶ TN} {Einv : TN ⟶ P} {E cN : P ⟶ TN} {X : P ⟶ P'}
    {E' c' : P' ⟶ TK} {I : TN ⟶ T'} {kM : T' ⟶ TK} {Ch : TK ⟶ T'} {Rr : T' ⟶ TN}
    (h₁ : a ≫ v = m ≫ Einv ≫ X ≫ E') (h₂ : X ≫ c' = cN ≫ I ≫ kM) (hc : c' = E') (hN : cN = E)
    (hE : Einv ≫ E = 𝟙 TN) (hk : kM ≫ Ch = 𝟙 T') (h₃ : I ≫ Rr = 𝟙 TN) :
    m = a ≫ v ≫ Ch ≫ Rr := by
  subst hc hN
  rw [← Category.assoc a, h₁]
  simp only [Category.assoc]
  rw [← Category.assoc X, h₂]
  simp only [Category.assoc]
  rw [← Category.assoc Einv, hE, Category.id_comp, ← Category.assoc kM, hk, Category.id_comp, h₃,
    Category.comp_id]

/-- The value of a section of the fixed target through the ambient target. Let
`p` map the fixed target `W` to a scheme `S`, and let `N` on `W` be a retract of
the pullback of `K` along `p`. Then the sections of `N` on the curve are a
retract of the sections of `K`, and the value of a section of `N` at a marked
section is the inclusion, the value of the section of `K`, and the retraction
at the mark. -/
theorem bigJFixed_centre_value {S : Scheme.{0}} {M U W : StackInGroupoids.{0}}
    (hY : IsDeligneMumford (schemeStack S)) (hW : IsDeligneMumford W)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (p : StackInGroupoids.Hom W (schemeStack S)) (π : StackInGroupoids.Hom U M)
    (F : StackInGroupoids.Hom U W) (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    {t : StackInGroupoids.Hom M W} (θ : Cell(M, W; s.vcomp F, t))
    (η : Cell(M, schemeStack S; s.vcomp (F.vcomp p), t.vcomp p))
    (K : D[schemeStack S]) {N : D[W]}
    (R₀ : Retract N ((dmStackDerivedPullback p hY hW).obj K)) :
    let Rs := ((R₀.map (dmStackDerivedPullback F hW hU)).trans
      ((dmDerivedPullbackCompIso p F hY hW hU).app K).symm.retract).map (R*(π,hM,hU))
    mapValue hM hU hW π F s c θ N =
      Rs.i ≫ mapValue hM hU hY π (F.vcomp p) s c η K ≫
        (dmDerivedPullbackCompIso p t hY hW hM).hom.app K ≫
        (dmStackDerivedPullback t hW hM).map R₀.r := by
  intro Rs
  have hrU : (dmEtaleDerivedTwoMorphism hY hU (Iso.refl _ : Cell(U, schemeStack S; F.vcomp p, F.vcomp p))).hom.app K = 𝟙 _ :=
    dmEtaleDerivedTwoMorphism_refl_app hY hU _ K
  have hrM : (dmEtaleDerivedTwoMorphism hY hM (Iso.refl _ : Cell(M, schemeStack S; t.vcomp p, t.vcomp p))).hom.app K = 𝟙 _ :=
    dmEtaleDerivedTwoMorphism_refl_app hY hM _ K
  let χ : (dmStackDerivedPullback F hW hU).obj N ⟶
      (dmStackDerivedPullback (F.vcomp p) hY hU).obj K :=
    (dmStackDerivedPullback F hW hU).map R₀.i ≫
      ((dmDerivedPullbackCompIso p F hY hW hU).symm ≪≫
        dmEtaleDerivedTwoMorphism hY hU (Iso.refl _ : Cell(U, schemeStack S; F.vcomp p, F.vcomp p))).hom.app K
  have hχ : Rs.i = (R*(π,hM,hU)).map χ := by
    refine congrArg (fun z => (R*(π,hM,hU)).map ((dmStackDerivedPullback F hW hU).map R₀.i ≫ z)) ?_
    rw [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, hrU, Category.comp_id]
    rfl
  have h₁ := bigJFixed_mapValue_change hM hU hW hY π F (F.vcomp p) s c η θ K N χ
  have h₂ := bigJFixed_value_paste hY hW hU hM p F s t (F.vcomp p) (t.vcomp p) θ (Iso.refl _) η
    (Iso.refl _) K R₀.i
  have hK : (dmEtaleDerivedTriangleComparison (F.vcomp p) s (t.vcomp p) η hU hY hM).hom.app K =
      (evC((F.vcomp p),s,hY,hU,hM,η)).hom.app K := by
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2]
  have hN : (dmEtaleDerivedTriangleComparison F s t θ hU hW hM).hom.app N =
      (evC(F,s,hW,hU,hM,θ)).hom.app N := by
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2]
  have hE : (evC(F,s,hW,hU,hM,θ)).inv.app N ≫ (evC(F,s,hW,hU,hM,θ)).hom.app N = 𝟙 _ :=
    Iso.inv_hom_id_app _ _
  have hk : ((dmDerivedPullbackCompIso p t hY hW hM).symm ≪≫
        dmEtaleDerivedTwoMorphism hY hM (Iso.refl _ : Cell(M, schemeStack S; t.vcomp p, t.vcomp p))).hom.app K ≫
      (dmDerivedPullbackCompIso p t hY hW hM).hom.app K = 𝟙 _ := by
    rw [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, hrM, Category.comp_id]
    exact Iso.inv_hom_id_app _ _
  have h₃ : (dmStackDerivedPullback t hW hM).map R₀.i ≫ (dmStackDerivedPullback t hW hM).map R₀.r =
      𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, R₀.retract, CategoryTheory.Functor.map_id]
  rw [hχ]
  exact bigJFixed_centre_chain h₁ h₂ hK hN hE hk h₃

end HodgeAtoms.Stack
