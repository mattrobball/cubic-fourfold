module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotangent_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square

public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
universe u

theorem seidelMarkedComparison
    {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ C} (u : F ≅ 𝟭 C) (G : D ⥤ C)
    {W W' X Z P : C} {Y N : D}
    (a : W ≅ F.obj X) (r : W ≅ W') (z : W' ≅ G.obj Y)
    (f : X ⟶ Z) (q : F.obj Z ⟶ P) (g : Y ⟶ N) (s : G.obj N ⟶ P)
    (eq : a.hom ≫ F.map f ≫ q = r.hom ≫ z.hom ≫ G.map g ≫ s) :
    f ≫ u.inv.app Z ≫ q =
      (u.symm.app X ≪≫ a.symm ≪≫ r ≪≫ z).hom ≫ G.map g ≫ s := by
  have h : f ≫ u.inv.app Z = u.inv.app X ≫ F.map f := u.inv.naturality f
  dsimp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom]
  rw [← Category.assoc, h, Category.assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    ← eq]

local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option hygiene false in
set_option quotPrecheck false in
local notation "Mod" X:arg => SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (St X)))

set_option backward.isDefEq.respectTransparency false in
/-- Compare the evaluation differential followed by projection to the prestable
base with the differential on the universal curve evaluated on the section. -/
theorem seidelMarkedDescent
    {S Y M U B C : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hS : IsAlgebraicStack S) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {y : St Y ⟶ St S} {f : St M ⟶ St S}
    {ρ : St U ⟶ St C} {p : St M ⟶ St B}
    {ev : St M ⟶ St Y} {F : St U ⟶ St Y} {σ : St M ⟶ St U}
    {h : St C ⟶ St S} {t : St B ⟶ St C} {b : St B ⟶ St S}
    (uniq : ∀ {a b : St M ⟶ St S} (x y : a ≅ b), x = y)
    (e : ev ≫ y ≅ f ≫ 𝟙 _) (eF : F ≫ y ≅ ρ ≫ h)
    (v : σ ≫ ρ ≅ p ≫ t) (w : 𝟙 _ ≫ f ≅ p ≫ b)
    (θ : ev ≅ σ ≫ F) (β : b ≅ t ≫ h)
    (K : RelativeDmCotangentPresentation y) (L : RelativeDmCotangentPresentation f)
    (N : RelativeDmCotangentPresentation ρ) (P : RelativeDmCotangentPresentation p)
    (Q : RelativeDmCotangentPresentationMap (X := M) (S := S) (X' := M) (S' := B) L P (𝟙 _) b w)
    [HasDerivedCategory.{u + 1} (Mod Y)] [HasDerivedCategory.{u + 1} (Mod M)]
    [HasDerivedCategory.{u + 1} (Mod U)]
    :
    let Z := K.cotangentObject hY hS
    let j := (dmDerivedPullbackIdentityIso M hM).symm.app
        ((dmStackDerivedPullback ev hY hM).obj Z) ≪≫
      ((dmDerivedPullbackCompIso ev (Pseudofunctor.StrongTrans.id (St M)) hY hM hM).app Z).symm ≪≫
      (dmEtaleDerivedTwoMorphism hY hM (Bicategory.leftUnitor ev ≪≫ θ)).app Z ≪≫
      (dmDerivedPullbackCompIso F σ hY hU hM).app Z
    (RelativeDmCotangentDescent hY hM hS hS y f ev (𝟙 _) e K L).val ≫
      relativeDmCotangentChangeBaseMap b w Q hM hB hS =
    j.hom ≫ (dmStackDerivedPullback σ hU hM).map
      (RelativeDmCotangentDescent hY hU hS hC y ρ F h eF K N).val ≫
      (RelativeDmCotangentDescent hU hM hC hB ρ p σ t v N P).val := by
  intro Z j
  rw [relativeDmCotangentChangeBaseMap_eq_descent b w Q hM hB hS]
  let α := Bicategory.leftUnitor ev ≪≫ θ
  let γ := Bicategory.rightUnitor b ≪≫ β
  have paste := relativeDmCotangentDescent_comp_eq_comp hY hM hU hM hS hS hC hB
    (f := y) (f₁ := f) (f₂ := ρ) (f₃ := p)
    (g₁ := ev) (h₁ := 𝟙 _) (k₁ := 𝟙 _) (l₁ := b)
    (g₂ := F) (h₂ := h) (k₂ := σ) (l₂ := t)
    (e₁ := e) (e₁' := w) (e₂ := eF) (e₂' := v) α γ
    (by apply uniq) K L N P
  exact seidelMarkedComparison
    (C := DerivedCategory (Mod M)) (D := DerivedCategory (Mod U))
    (F := dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St M)) hM hM)
    (W := (dmStackDerivedPullback ((Pseudofunctor.StrongTrans.id (St M)).vcomp ev) hY hM).obj Z)
    (W' := (dmStackDerivedPullback (σ.vcomp F) hY hM).obj Z)
    (X := (dmStackDerivedPullback ev hY hM).obj Z)
    (Z := L.cotangentObject hM hS) (P := P.cotangentObject hM hB)
    (Y := (dmStackDerivedPullback F hY hU).obj Z) (N := N.cotangentObject hU hC)
    (dmDerivedPullbackIdentityIso M hM)
    (dmStackDerivedPullback σ hU hM) ((dmDerivedPullbackCompIso ev (Pseudofunctor.StrongTrans.id (St M)) hY hM hM).app Z)
    ((dmEtaleDerivedTwoMorphism hY hM α).app Z) ((dmDerivedPullbackCompIso F σ hY hU hM).app Z)
    (RelativeDmCotangentDescent hY hM hS hS y f ev (𝟙 _) e K L).val
    (RelativeDmCotangentDescent hM hM hS hB f p (𝟙 _) b w L P).val
    (RelativeDmCotangentDescent hY hU hS hC y ρ F h eF K N).val
    (RelativeDmCotangentDescent hU hM hC hB ρ p σ t v N P).val
    paste

end HodgeAtoms

namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry.Spaces
set_option quotPrecheck false
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
local notation "SDM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a marked universal square over a smooth target, an evaluated kernel
lifts the evaluation cotangent map after projection to the curve base. -/
theorem seidelMarkedFactor
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (aS : SmoothAtlas (St (schemeStack S)))
    {M U B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {p : St M ⟶ St B} {q : St C ⟶ St B} {π : St U ⟶ St M} {ρ : St U ⟶ St C}
    (sq : π ≫ p ≅ ρ ≫ q) (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (a' : SmoothAtlas (St C)) {F : St U ⟶ St (schemeStack Y)}
    {h : St C ⟶ St (schemeStack S)} (eF : F ≫ schemeStackMap y ≅ ρ ≫ h)
    {σ : St M ⟶ St U} {t : St B ⟶ St C}
    (v : σ ≫ ρ ≅ p ≫ t) (r : σ ≫ π ≅ 𝟙 _) (l : t ≫ q ≅ 𝟙 _)
    (coh : whiskerRightIso r p ≪≫ (leftUnitor p ≪≫ (rightUnitor p).symm) =
      (associator σ π p ≪≫ whiskerLeftIso σ sq ≪≫ (associator σ ρ q).symm ≪≫
        whiskerRightIso v q ≪≫ associator p t q) ≪≫ whiskerLeftIso p l)
    {ev : St M ⟶ St (schemeStack Y)} {b : St B ⟶ St (schemeStack S)}
    {f : St M ⟶ St (schemeStack S)}
    (e : ev ≫ schemeStackMap y ≅ f ≫ 𝟙 _) (w : 𝟙 _ ≫ f ≅ p ≫ b)
    (θ : ev ≅ σ ≫ F) (β : b ≅ t ≫ h)
    (L : RelativeDmCotangentPresentation f) (I : RelativeDmCotangentPresentation p)
    (P : RelativeDmCotangentPresentation p)
    (Q : RelativeDmCotangentPresentationMap L P (𝟙 _) b w)
    {E : DerivedCategory (DifferentialStackModules M)}
    (φ : E ⟶ P.cotangentObject hM hB) :
    let N := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
    let K := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap y)
      (SDM Y) (SDM S).isAlgebraicStack aS
    let Z := K.cotangentObject (SDM Y) (SDM S).isAlgebraicStack
    let A := (dmStackDerivedPullback F (SDM Y) hU).obj Z
    let j := (dmDerivedPullbackIdentityIso M hM).symm.app
        ((dmStackDerivedPullback ev (SDM Y) hM).obj Z) ≪≫
      ((dmDerivedPullbackCompIso ev (Pseudofunctor.StrongTrans.id (M.toSchPseudofunctor)) (SDM Y) hM hM).app Z).symm ≪≫
      (dmEtaleDerivedTwoMorphism (SDM Y) hM (Bicategory.leftUnitor ev ≪≫ θ)).app Z ≪≫
      (dmDerivedPullbackCompIso F σ (SDM Y) hU hM).app Z
    let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q sq I N).val
    let d := (RelativeDmCotangentDescent (SDM Y) hU (SDM S).isAlgebraicStack hC
      (schemeStackMap y) ρ F h eF K N).val
    let G := dmStackDerivedPullback σ hU hM
    let u := (dmDerivedPullbackCompIso π σ hM hU hM).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hM r ≪≫ dmDerivedPullbackIdentityIso M hM
    ∀ (a : P = I) (_ : IsIso c)
      (k : A ⟶ (dmStackDerivedPullback π hM hU).obj E),
      k ≫ (dmStackDerivedPullback π hM hU).map
        (φ ≫ eqToHom (congrArg (fun R => R.cotangentObject hM hB) a)) ≫ c = d →
    (j.hom ≫ G.map k ≫ u.hom.app E) ≫ φ = (RelativeDmCotangentDescent (SDM Y) hM (SDM S).isAlgebraicStack
        (SDM S).isAlgebraicStack (schemeStackMap y) f ev (𝟙 _) e K L).val ≫
        relativeDmCotangentChangeBaseMap b w Q hM hB (SDM S).isAlgebraicStack := by
  intro N K Z A j c d G u a hc k hk
  have : IsIso c := hc
  subst P
  change k ≫ (dmStackDerivedPullback π hM hU).map (φ ≫ 𝟙 _) ≫ c = d at hk
  rw [Category.comp_id] at hk
  have nat : G.map ((dmStackDerivedPullback π hM hU).map φ) ≫ u.hom.app _ =
      u.hom.app E ≫ φ := u.hom.naturality φ
  have lift : (G.map k ≫ u.hom.app E) ≫ φ =
      G.map (d ≫ inv c) ≫ u.hom.app (I.cotangentObject hM hB) := by
    rw [← hk, Category.assoc, Category.assoc, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, G.map_comp, Category.assoc, nat]
  have hj := seidelMarkedDescent (SDM Y) hM hU (SDM S).isAlgebraicStack
    hB hC (fun x y => iso_to_schemeStack_eq (S := M) (T := S) x y)
    e eF v w θ β K L N I Q
  have hsec : G.map (inv c) ≫ u.hom.app (I.cotangentObject hM hB) =
      (RelativeDmCotangentDescent hU hM hC hB ρ p σ t v N I).val :=
    bigJFixed_cotangent_section hM hU hB hC sq v r l coh I N hc

  rw [G.map_comp, Category.assoc (G.map d), hsec] at lift
  rw [Category.assoc, lift]
  exact hj.symm

local notation "S₀" => Spec (.of ℂ)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Evaluation at a marked section lifts through the supplied stable map
obstruction morphism after projecting to the prestable base. -/
theorem seidelMarkedSection
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {B C : StackInGroupoids.{0}}
    (p : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (T : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
    (σ : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ (twoFibreProductStack p q).toSchPseudofunctor)
    (r : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
      (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
      (σ.vcomp (TauCeti.Stack.twoFiberProduct.fst p q))
      (Pseudofunctor.StrongTrans.id (stableMapDMRealization Y n β).X.toSchPseudofunctor))
    (t : B.toSchPseudofunctor ⟶ C.toSchPseudofunctor) (l : t ≫ q ≅ 𝟙 _)
    (ev : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ (schemeStack Y.scheme).toSchPseudofunctor)
    (θ : ev ≅ σ ≫ T.F)
    (e : ev ≫ schemeStackMap Y.structureMap ≅ p.vcomp T.b ≫ 𝟙 _)
    (L : RelativeDmCotangentPresentation (p.vcomp T.b))
    (trans : StackCotangentTransitivityForComposite p T.b T.hM T.hB
      (SDM S₀).isAlgebraicStack T.pot.presentation L) :
    let π : (twoFibreProductStack p q).toSchPseudofunctor ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : (twoFibreProductStack p q).toSchPseudofunctor ⟶ C.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd p q
    let K := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y.structureMap)
      (SDM Y.scheme) (SDM S₀).isAlgebraicStack T.aS
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) T.hM T.hB T.a
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) T.hU T.hC T.a'
    let Z := K.cotangentObject (SDM Y.scheme) (SDM S₀).isAlgebraicStack
    let A := (dmStackDerivedPullback T.F (SDM Y.scheme) T.hU).obj Z
    let j := (dmDerivedPullbackIdentityIso (stableMapDMRealization Y n β).X T.hM).symm.app
        ((dmStackDerivedPullback ev (SDM Y.scheme) T.hM).obj Z) ≪≫
      ((dmDerivedPullbackCompIso ev (Pseudofunctor.StrongTrans.id ((stableMapDMRealization Y n β).X.toSchPseudofunctor)) (SDM Y.scheme) T.hM T.hM).app Z).symm ≪≫
      (dmEtaleDerivedTwoMorphism (SDM Y.scheme) T.hM (Bicategory.leftUnitor ev ≪≫ θ)).app Z ≪≫
      (dmDerivedPullbackCompIso T.F σ (SDM Y.scheme) T.hU T.hM).app Z
    let Lπ := dmStackDerivedPullback π T.hM T.hU
    let c := (RelativeDmCotangentDescent T.hM T.hU T.hB T.hC p ρ π q
      (twoFibreProductComm p q) I I').val
    let d := (RelativeDmCotangentDescent (SDM Y.scheme) T.hU (SDM S₀).isAlgebraicStack T.hC
      (schemeStackMap Y.structureMap) ρ T.F T.h T.eF K I').val
    let G := dmStackDerivedPullback σ T.hU T.hM
    let u := (dmDerivedPullbackCompIso π σ T.hM T.hU T.hM).symm ≪≫
      dmEtaleDerivedTwoMorphism T.hM T.hM r ≪≫ dmDerivedPullbackIdentityIso _ T.hM
    ∀ (a : T.pot.presentation = I) (_ : IsIso c)
      (k : A ⟶ Lπ.obj (DerivedCategory.Q.obj T.pot.resolution)),
      k ≫ Lπ.map (T.pot.morphism ≫ eqToHom
        (congrArg (fun R => R.cotangentObject T.hM T.hB) a)) ≫ c = d →
    ∀ (v : σ ≫ ρ ≅ p ≫ t),
      whiskerRightIso (B := SchPseudofunctor.{0}) r p ≪≫ (leftUnitor p ≪≫ (rightUnitor p).symm) =
        (associator σ π p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) σ (twoFibreProductComm p q) ≪≫
          (associator σ ρ q).symm ≪≫ whiskerRightIso v q ≪≫ associator p t q) ≪≫
          whiskerLeftIso p l →
      (j.hom ≫ G.map k ≫ u.hom.app (DerivedCategory.Q.obj T.pot.resolution)) ≫ T.pot.morphism =
          (RelativeDmCotangentDescent (SDM Y.scheme) T.hM (SDM S₀).isAlgebraicStack
            (SDM S₀).isAlgebraicStack (schemeStackMap Y.structureMap) (p.vcomp T.b)
            ev (𝟙 _) e K L).val ≫
          relativeDmCotangentChangeBaseMap T.b _ trans.chartComparison T.hM T.hB
            (SDM S₀).isAlgebraicStack := by
  intro π ρ K I I' Z A j Lπ c d G u a hc k hk v coh
  obtain ⟨hb⟩ := T.valid.2.1
  let γ := (leftUnitor T.b).symm ≪≫ whiskerRightIso l.symm T.b ≪≫
    associator t q T.b ≪≫ whiskerLeftIso t hb
  exact seidelMarkedFactor Y.structureMap T.aS T.hM T.hU T.hB T.hC
    (π := π) (ρ := ρ) (p := p) (q := q) (twoFibreProductComm p q) T.hρ T.a'
    (F := T.F) (h := T.h) T.eF v r l coh (ev := ev) (b := T.b) (f := p.vcomp T.b) e (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p.vcomp T.b)) θ γ L
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) T.hM T.hB T.a)
    T.pot.presentation trans.chartComparison T.pot.morphism a hc k hk

end HodgeAtoms
