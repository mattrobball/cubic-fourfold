module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public noncomputable section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- The canonical commutativity 2-cell of the étale comparison square restricted along `j'`,
obtained from the left unitors, whiskering `e'` by `j'`, and the inverse associator. -/
def pieceEtaleCell
    {M' P' C B' : StackInGroupoids.{u}}
    (p' : M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
    (d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (i : C.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
    (e' : ((𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) ≫ p' :
      M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ d ≫ i) :
    ((𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor) ≫ (j' ≫ p') :
      P'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ (j' ≫ d) ≫ i :=
  λ_ (j' ≫ p') ≪≫
    Bicategory.whiskerLeftIso j' ((λ_ p').symm ≪≫ e') ≪≫
    (α_ j' d i).symm

/-- Bicategorical coherence for the restricted étale comparison cell `pieceEtaleCell`. -/
theorem pieceEtaleCell_coherence
    {M' P' C B' : StackInGroupoids.{u}}
    (p' : M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
    (d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (i : C.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
    (e' : ((𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) ≫ p' :
      M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ d ≫ i) :
    let f := p'
    let f₁ := d
    let f₂ := j' ≫ p'
    let f₃ := j' ≫ d
    let g₁ := (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    let g₂ := j'
    let k₁ := j'
    let k₂ := (𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor)
    let h₁ := i
    let h₂ := (𝟙 B'.toSchPseudofunctor : B'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
    let l₁ := (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    let l₂ := i
    let e₁ := e'
    let e₁' := (ρ_ (j' ≫ d)).symm
    let e₂ := (ρ_ (j' ≫ p')).symm
    let e₂' := pieceEtaleCell p' d j' i e'
    let θ := ρ_ j' ≪≫ (λ_ j').symm
    let β := λ_ i ≪≫ (ρ_ i).symm
    Bicategory.whiskerRightIso θ f ≪≫
      ((α_ k₂ g₂ f) ≪≫ Bicategory.whiskerLeftIso k₂ e₂ ≪≫
        (α_ k₂ f₂ h₂).symm ≪≫ Bicategory.whiskerRightIso e₂' h₂ ≪≫
        α_ f₃ l₂ h₂) =
      ((α_ k₁ g₁ f) ≪≫ Bicategory.whiskerLeftIso k₁ e₁ ≪≫
        (α_ k₁ f₁ h₁).symm ≪≫ Bicategory.whiskerRightIso e₁' h₁ ≪≫
        α_ f₃ l₁ h₁) ≪≫ Bicategory.whiskerLeftIso f₃ β := by
  dsimp only
  apply Iso.ext
  simp only [pieceEtaleCell, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  have htri : (ρ_ j').hom ▷ p' ≫ j' ◁ (λ_ p').inv =
      (α_ j' (𝟙 M'.toSchPseudofunctor) p').hom := by
    rw [← Bicategory.triangle j' p', Category.assoc, ← Bicategory.whiskerLeft_comp,
      Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]
  simp
  rw [reassoc_of% htri]

/-- Unit coherence relating the composition comparisons for `j' ≫ 𝟙 M'` and `𝟙 P' ≫ j'` through
the unitor 2-cell `ρ_ j' ≪≫ (λ_ j')⁻¹` to the two identity-pullback comparisons. -/
theorem dmDerivedPullback_rightLeftUnit_app
    {M' P' : StackInGroupoids.{u}}
    (hM' : IsDeligneMumford M') (hP' : IsDeligneMumford P')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))]
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M'.toSchPseudofunctor)))) :
    (dmDerivedPullbackCompIso (𝟙 M'.toSchPseudofunctor) j' hM' hM' hP').inv.app K ≫
        (dmEtaleDerivedTwoMorphism hM' hP' (ρ_ j' ≪≫ (λ_ j').symm)).hom.app K ≫
        (dmDerivedPullbackCompIso j' (𝟙 P'.toSchPseudofunctor) hM' hP' hP').hom.app K =
      (dmStackDerivedPullback j' hM' hP').map
          ((dmDerivedPullbackIdentityIso M' hM').hom.app K) ≫
        (dmDerivedPullbackIdentityIso P' hP').inv.app
          ((dmStackDerivedPullback j' hM' hP').obj K) := by
  let Lj' := dmStackDerivedPullback j' hM' hP'
  let c1 := dmDerivedPullbackCompIso (𝟙 M'.toSchPseudofunctor) j' hM' hM' hP'
  let c2 := dmDerivedPullbackCompIso j' (𝟙 P'.toSchPseudofunctor) hM' hP' hP'
  let idM' := dmDerivedPullbackIdentityIso M' hM'
  let idP' := dmDerivedPullbackIdentityIso P' hP'
  have hR : (dmEtaleDerivedTwoMorphism hM' hP' (ρ_ j')).hom.app K =
      c1.hom.app K ≫ Lj'.map (idM'.hom.app K) := by
    have h := congrArg (fun e => e.hom.app K) (dmEtaleDerivedPullbackRightUnit hM' hP' j')
    simp only [Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app] at h
    exact h.trans (congrArg (c1.hom.app K ≫ ·) (Category.comp_id (Lj'.map (idM'.hom.app K))))
  have hL : (dmEtaleDerivedTwoMorphism hM' hP' (λ_ j')).hom.app K =
      c2.hom.app K ≫ idP'.hom.app (Lj'.obj K) := by
    have h := congrArg (fun e => e.hom.app K) (dmEtaleDerivedPullbackLeftUnit hM' hP' j')
    simp only [Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.rightUnitor_hom_app] at h
    exact h.trans (congrArg (c2.hom.app K ≫ ·) (Category.comp_id (idP'.hom.app (Lj'.obj K))))
  have hθ : (dmEtaleDerivedTwoMorphism hM' hP' (ρ_ j' ≪≫ (λ_ j').symm)).hom.app K ≫
      (dmEtaleDerivedTwoMorphism hM' hP' (λ_ j')).hom.app K =
      (dmEtaleDerivedTwoMorphism hM' hP' (ρ_ j')).hom.app K := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [hL, hR] at hθ
  have h1 : c1.inv.app K ≫
      ((dmEtaleDerivedTwoMorphism hM' hP' (ρ_ j' ≪≫ (λ_ j').symm)).hom.app K ≫
        c2.hom.app K ≫ idP'.hom.app (Lj'.obj K)) =
      Lj'.map (idM'.hom.app K) := by
    rw [hθ, Iso.inv_hom_id_app_assoc]
  have hid : c2.hom.app K ≫ (idP'.hom.app (Lj'.obj K) ≫ idP'.inv.app (Lj'.obj K)) =
      c2.hom.app K := by
    rw [idP'.hom_inv_id_app (Lj'.obj K)]
    exact Category.comp_id (c2.hom.app K)
  calc
    c1.inv.app K ≫ (dmEtaleDerivedTwoMorphism hM' hP' (ρ_ j' ≪≫ (λ_ j').symm)).hom.app K ≫
        c2.hom.app K
        = (c1.inv.app K ≫
            ((dmEtaleDerivedTwoMorphism hM' hP' (ρ_ j' ≪≫ (λ_ j').symm)).hom.app K ≫
              c2.hom.app K ≫ idP'.hom.app (Lj'.obj K))) ≫
            idP'.inv.app (Lj'.obj K) := by
          simp only [Category.assoc]
          exact (congrArg (c1.inv.app K ≫ ·)
            (congrArg ((dmEtaleDerivedTwoMorphism hM' hP' (ρ_ j' ≪≫ (λ_ j').symm)).hom.app K ≫ ·)
              hid)).symm
    _ = Lj'.map (idM'.hom.app K) ≫ idP'.inv.app (Lj'.obj K) := by
          rw [h1]

/-- Commutativity of the explicit identity-pullback comparison between the étale-restricted
theories `N` and `P` sharing the same resolution `R`. -/
theorem RelativePerfectObstructionTheory.isBaseChangeCompatible_etaleRestriction_etale_commutes
    {M' P' C B' : StackInGroupoids.{u}}
    {hM' : IsDeligneMumford M'} {hP' : IsDeligneMumford P'}
    {hC : IsAlgebraicStack C} {hB' : IsAlgebraicStack B'}
    {p' : M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor}
    {d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    (N_glob : RelativePerfectObstructionTheory p' hM' hB')
    (E : RelativePerfectObstructionTheory d hM' hC)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (i : C.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
    (e' : ((𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) ≫ p' :
      M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ d ≫ i)
    (P : RelativePerfectObstructionTheory (j' ≫ d) hP' hC)
    (N : RelativePerfectObstructionTheory (j' ≫ p') hP' hB')
    (R : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor))) ℤ)
    (hPR : P.resolution = R)
    (hNR : N.resolution = R)
    (z : (dmStackDerivedPullback
      (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) hM' hM').obj
        (DerivedCategory.Q.obj N_glob.resolution) ≅
      DerivedCategory.Q.obj E.resolution)
    (hz : z.hom ≫ E.morphism =
      (dmStackDerivedPullback
        (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) hM' hM').map
          N_glob.morphism ≫
        (RelativeDmCotangentDescent hM' hM' hB' hC p' d
          (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) i e'
          N_glob.presentation E.presentation).val)
    (m : (dmStackDerivedPullback j' hM' hP').obj (DerivedCategory.Q.obj E.resolution) ≅
      DerivedCategory.Q.obj R)
    (l : (dmStackDerivedPullback j' hM' hP').obj (DerivedCategory.Q.obj N_glob.resolution) ≅
      DerivedCategory.Q.obj R)
    (hl_hom : l.hom =
      (dmStackDerivedPullback j' hM' hP').map
          ((dmDerivedPullbackIdentityIso M' hM').symm.app
            (DerivedCategory.Q.obj N_glob.resolution)).hom ≫
        (dmStackDerivedPullback j' hM' hP').map z.hom ≫
        m.hom)
    (pullE : E.Pullback P j' (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      (ρ_ (j' ≫ d)).symm)
    (hcompE : HEq pullE.comparison m)
    (pullN : N_glob.Pullback N j'
      (𝟙 B'.toSchPseudofunctor : B'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
      (ρ_ (j' ≫ p')).symm)
    (hcompN : HEq pullN.comparison l) :
    ((dmDerivedPullbackIdentityIso P' hP').app (DerivedCategory.Q.obj N.resolution) ≪≫
        eqToIso (congrArg (fun K => (DerivedCategory.Q.obj K :
          DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))))
          (hNR.trans hPR.symm))).hom ≫ P.morphism =
      (dmStackDerivedPullback
        (𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor) hP' hP').map
          N.morphism ≫
        (RelativeDmCotangentDescent hP' hP' hB' hC (j' ≫ p') (j' ≫ d)
          (𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor) i
          (pieceEtaleCell p' d j' i e') N.presentation P.presentation).val := by
  subst hPR
  let Lj' := dmStackDerivedPullback j' hM' hP'
  let LidM' := dmStackDerivedPullback (Pseudofunctor.StrongTrans.id M'.toSchPseudofunctor) hM' hM'
  let LidP' := dmStackDerivedPullback (Pseudofunctor.StrongTrans.id P'.toSchPseudofunctor) hP' hP'
  let idM' := dmDerivedPullbackIdentityIso M' hM'
  let idP' := dmDerivedPullbackIdentityIso P' hP'
  let c1 := dmDerivedPullbackCompIso (𝟙 M'.toSchPseudofunctor) j' hM' hM' hP'
  let c2 := dmDerivedPullbackCompIso j' (𝟙 P'.toSchPseudofunctor) hM' hP' hP'
  let θ := ρ_ j' ≪≫ (λ_ j').symm
  let θtwo := dmEtaleDerivedTwoMorphism hM' hP' θ
  let QN := DerivedCategory.Q.obj N_glob.resolution
  let QE := DerivedCategory.Q.obj E.resolution
  let QN' := DerivedCategory.Q.obj N.resolution
  let QP := DerivedCategory.Q.obj P.resolution
  let LN := N_glob.presentation.cotangentObject hM' hB'
  let NtoE :=
    (RelativeDmCotangentDescent hM' hM' hB' hC p' d
      (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) i e'
      N_glob.presentation E.presentation).val
  let EtoP :=
    (RelativeDmCotangentDescent hM' hP' hC hC d (j' ≫ d) j'
      (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      (ρ_ (j' ≫ d)).symm E.presentation P.presentation).val
  let NtoN' :=
    (RelativeDmCotangentDescent hM' hP' hB' hB' p' (j' ≫ p') j'
      (𝟙 B'.toSchPseudofunctor : B'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
      (ρ_ (j' ≫ p')).symm N_glob.presentation N.presentation).val
  let N'toP :=
    (RelativeDmCotangentDescent hP' hP' hB' hC (j' ≫ p') (j' ≫ d)
      (𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor) i
      (pieceEtaleCell p' d j' i e') N.presentation P.presentation).val
  let eNR : QN' ≅ QP := eqToIso (congrArg DerivedCategory.Q.obj hNR)
  have hmEq : pullE.comparison = m := eq_of_heq hcompE
  have hmComm : m.hom ≫ P.morphism = Lj'.map E.morphism ≫ EtoP := by
    have h := pullE.commutes
    rw [hmEq] at h
    simpa only [Lj', EtoP] using h
  have hlEq : pullN.comparison.hom ≫ eNR.hom = l.hom := by
    have hgen : ∀ {B₁ B₂ : DerivedCategory (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))}
        (hB : B₁ = B₂) (f : Lj'.obj QN ≅ B₁) (g : Lj'.obj QN ≅ B₂),
        HEq f g → f.hom ≫ (eqToIso hB).hom = g.hom := by
      intro B₁ B₂ hB f g hfg
      subst hB
      rw [eq_of_heq hfg, eqToIso_refl, Iso.refl_hom, Category.comp_id]
    exact hgen (congrArg DerivedCategory.Q.obj hNR) pullN.comparison l hcompN
  have hcompEq := relativeDmCotangentDescent_comp_eq_comp
    (hX := hM') (hX₁ := hM') (hX₂ := hP') (hX₃ := hP')
    (hS := hB') (hS₁ := hC) (hS₂ := hB') (hS₃ := hC)
    (f := p') (f₁ := d) (f₂ := j' ≫ p') (f₃ := j' ≫ d)
    (g₁ := (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor))
    (h₁ := i) (k₁ := j')
    (l₁ := (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor))
    (g₂ := j')
    (h₂ := (𝟙 B'.toSchPseudofunctor : B'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor))
    (k₂ := (𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor))
    (l₂ := i)
    (e₁ := e') (e₁' := (ρ_ (j' ≫ d)).symm)
    (e₂ := (ρ_ (j' ≫ p')).symm)
    (e₂' := pieceEtaleCell p' d j' i e')
    (θ := θ) (β := λ_ i ≪≫ (ρ_ i).symm)
    (hθ := pieceEtaleCell_coherence p' d j' i e')
    (A := N_glob.presentation) (A₁ := E.presentation)
    (A₂ := N.presentation) (A₃ := P.presentation)
  have hEcore :
      idP'.inv.app (Lj'.obj LN) ≫ LidP'.map NtoN' ≫ N'toP =
        Lj'.map (idM'.inv.app LN) ≫ Lj'.map NtoE ≫ EtoP := by
    have hcompEq' :
        c1.hom.app LN ≫ Lj'.map NtoE ≫ EtoP =
          θtwo.hom.app LN ≫ c2.hom.app LN ≫ LidP'.map NtoN' ≫ N'toP := hcompEq
    have hunit : c1.inv.app LN ≫ θtwo.hom.app LN ≫ c2.hom.app LN =
        Lj'.map (idM'.hom.app LN) ≫ idP'.inv.app (Lj'.obj LN) :=
      dmDerivedPullback_rightLeftUnit_app hM' hP' j' LN
    have hstep : Lj'.map NtoE ≫ EtoP =
        Lj'.map (idM'.hom.app LN) ≫ idP'.inv.app (Lj'.obj LN) ≫ LidP'.map NtoN' ≫ N'toP := by
      calc
        Lj'.map NtoE ≫ EtoP
            = c1.inv.app LN ≫ (c1.hom.app LN ≫ Lj'.map NtoE ≫ EtoP) :=
              (Iso.inv_hom_id_app_assoc c1 LN (Lj'.map NtoE ≫ EtoP)).symm
        _ = c1.inv.app LN ≫ (θtwo.hom.app LN ≫ c2.hom.app LN ≫ LidP'.map NtoN' ≫ N'toP) := by
              rw [hcompEq']
        _ = (c1.inv.app LN ≫ θtwo.hom.app LN ≫ c2.hom.app LN) ≫ LidP'.map NtoN' ≫ N'toP := by
              simp only [Category.assoc]
        _ = Lj'.map (idM'.hom.app LN) ≫ idP'.inv.app (Lj'.obj LN) ≫ LidP'.map NtoN' ≫ N'toP := by
              rw [hunit]; simp only [Category.assoc]
    calc
      idP'.inv.app (Lj'.obj LN) ≫ LidP'.map NtoN' ≫ N'toP
          = (Lj'.map (idM'.inv.app LN) ≫ Lj'.map (idM'.hom.app LN)) ≫
              idP'.inv.app (Lj'.obj LN) ≫ LidP'.map NtoN' ≫ N'toP := by
            rw [← CategoryTheory.Functor.map_comp, idM'.inv_hom_id_app LN]
            change _ = Lj'.map (𝟙 LN) ≫ _
            rw [CategoryTheory.Functor.map_id, Category.id_comp]
      _ = Lj'.map (idM'.inv.app LN) ≫
            (Lj'.map (idM'.hom.app LN) ≫ idP'.inv.app (Lj'.obj LN) ≫ LidP'.map NtoN' ≫ N'toP) := by
            simp only [Category.assoc]
      _ = Lj'.map (idM'.inv.app LN) ≫ Lj'.map NtoE ≫ EtoP := by
            rw [← hstep]
  have hLHS :
      idP'.inv.app (Lj'.obj QN) ≫ LidP'.map (pullN.comparison.hom ≫ N.morphism) ≫ N'toP =
        pullN.comparison.hom ≫ idP'.inv.app QN' ≫ LidP'.map N.morphism ≫ N'toP := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
    have hnat : idP'.inv.app (Lj'.obj QN) ≫ LidP'.map pullN.comparison.hom =
        pullN.comparison.hom ≫ idP'.inv.app QN' :=
      (idP'.inv.naturality pullN.comparison.hom).symm
    rw [← Category.assoc, ← Category.assoc, hnat]
    simp only [Category.assoc]
  have hRHS :
      idP'.inv.app (Lj'.obj QN) ≫ LidP'.map (pullN.comparison.hom ≫ N.morphism) ≫ N'toP =
        pullN.comparison.hom ≫ eNR.hom ≫ P.morphism := by
    have hnatP : idP'.inv.app (Lj'.obj QN) ≫ LidP'.map (Lj'.map N_glob.morphism) =
        Lj'.map N_glob.morphism ≫ idP'.inv.app (Lj'.obj LN) :=
      (idP'.inv.naturality (Lj'.map N_glob.morphism)).symm
    have hnatM : N_glob.morphism ≫ idM'.inv.app LN =
        idM'.inv.app QN ≫ LidM'.map N_glob.morphism :=
      idM'.inv.naturality N_glob.morphism
    have hz' : z.hom ≫ E.morphism = LidM'.map N_glob.morphism ≫ NtoE := hz
    have hl_hom' : l.hom = Lj'.map (idM'.inv.app QN) ≫ Lj'.map z.hom ≫ m.hom := hl_hom
    calc
      idP'.inv.app (Lj'.obj QN) ≫ LidP'.map (pullN.comparison.hom ≫ N.morphism) ≫ N'toP
          = idP'.inv.app (Lj'.obj QN) ≫ LidP'.map (Lj'.map N_glob.morphism ≫ NtoN') ≫ N'toP := by
            rw [pullN.commutes]
      _ = (idP'.inv.app (Lj'.obj QN) ≫ LidP'.map (Lj'.map N_glob.morphism)) ≫
            LidP'.map NtoN' ≫ N'toP := by
            rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
      _ = Lj'.map N_glob.morphism ≫ (idP'.inv.app (Lj'.obj LN) ≫ LidP'.map NtoN' ≫ N'toP) := by
            rw [hnatP, Category.assoc]
      _ = Lj'.map N_glob.morphism ≫ (Lj'.map (idM'.inv.app LN) ≫ Lj'.map NtoE ≫ EtoP) := by
            rw [hEcore]
      _ = Lj'.map (N_glob.morphism ≫ idM'.inv.app LN) ≫ Lj'.map NtoE ≫ EtoP := by
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
      _ = Lj'.map (idM'.inv.app QN ≫ LidM'.map N_glob.morphism) ≫ Lj'.map NtoE ≫ EtoP := by
            rw [hnatM]
      _ = Lj'.map (idM'.inv.app QN) ≫ Lj'.map (LidM'.map N_glob.morphism ≫ NtoE) ≫ EtoP := by
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
            simp only [Category.assoc]
      _ = Lj'.map (idM'.inv.app QN) ≫ Lj'.map (z.hom ≫ E.morphism) ≫ EtoP := by
            rw [← hz']
      _ = Lj'.map (idM'.inv.app QN) ≫ Lj'.map z.hom ≫ (Lj'.map E.morphism ≫ EtoP) := by
            rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
      _ = (Lj'.map (idM'.inv.app QN) ≫ Lj'.map z.hom ≫ m.hom) ≫ P.morphism := by
            rw [← hmComm]; simp only [Category.assoc]
      _ = l.hom ≫ P.morphism := by rw [← hl_hom']
      _ = pullN.comparison.hom ≫ eNR.hom ≫ P.morphism := by
            rw [← hlEq, Category.assoc]
  have hcancel : idP'.inv.app QN' ≫ LidP'.map N.morphism ≫ N'toP = eNR.hom ≫ P.morphism :=
    (cancel_epi pullN.comparison.hom).mp (hLHS.symm.trans hRHS)
  change (idP'.hom.app QN' ≫ eNR.hom) ≫ P.morphism = LidP'.map N.morphism ≫ N'toP
  calc
    (idP'.hom.app QN' ≫ eNR.hom) ≫ P.morphism
        = idP'.hom.app QN' ≫ (eNR.hom ≫ P.morphism) := Category.assoc _ _ _
    _ = idP'.hom.app QN' ≫ (idP'.inv.app QN' ≫ LidP'.map N.morphism ≫ N'toP) := by
          rw [← hcancel]
    _ = LidP'.map N.morphism ≫ N'toP := by
          rw [Iso.hom_inv_id_app_assoc]

/-- Étale base-change compatibility between the restricted obstruction theories `N` (over `B'`)
and `P` (over `C`) obtained by étale restriction along `j'` with a common resolution `R`. -/
@[blueprint "relative_obstruction_etale_compatibility"]
theorem RelativePerfectObstructionTheory.isBaseChangeCompatible_etaleRestriction_etale
    {M' P' C B' : StackInGroupoids.{u}}
    {hM' : IsDeligneMumford M'} {hP' : IsDeligneMumford P'}
    {hC : IsAlgebraicStack C} {hB' : IsAlgebraicStack B'}
    {p' : M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor}
    {d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    (N_glob : RelativePerfectObstructionTheory p' hM' hB')
    (E : RelativePerfectObstructionTheory d hM' hC)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (i : C.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
    (e' : ((𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) ≫ p' :
      M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ d ≫ i)
    (P : RelativePerfectObstructionTheory (j' ≫ d) hP' hC)
    (N : RelativePerfectObstructionTheory (j' ≫ p') hP' hB')
    (R : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor))) ℤ)
    (hPR : P.resolution = R)
    (hNR : N.resolution = R)
    (z : (dmStackDerivedPullback
      (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) hM' hM').obj
        (DerivedCategory.Q.obj N_glob.resolution) ≅
      DerivedCategory.Q.obj E.resolution)
    (hz : z.hom ≫ E.morphism =
      (dmStackDerivedPullback
        (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) hM' hM').map
          N_glob.morphism ≫
        (RelativeDmCotangentDescent hM' hM' hB' hC p' d
          (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) i e'
          N_glob.presentation E.presentation).val)
    (m : (dmStackDerivedPullback j' hM' hP').obj (DerivedCategory.Q.obj E.resolution) ≅
      DerivedCategory.Q.obj R)
    (l : (dmStackDerivedPullback j' hM' hP').obj (DerivedCategory.Q.obj N_glob.resolution) ≅
      DerivedCategory.Q.obj R)
    (hl_hom : l.hom =
      (dmStackDerivedPullback j' hM' hP').map
          ((dmDerivedPullbackIdentityIso M' hM').symm.app
            (DerivedCategory.Q.obj N_glob.resolution)).hom ≫
        (dmStackDerivedPullback j' hM' hP').map z.hom ≫
        m.hom)
    (pullE : E.Pullback P j' (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      (ρ_ (j' ≫ d)).symm)
    (hcompE : HEq pullE.comparison m)
    (pullN : N_glob.Pullback N j'
      (𝟙 B'.toSchPseudofunctor : B'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
      (ρ_ (j' ≫ p')).symm)
    (hcompN : HEq pullN.comparison l) :
    N.IsBaseChangeCompatible P
      (𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor) i
      (pieceEtaleCell p' d j' i e') :=
  ⟨(dmDerivedPullbackIdentityIso P' hP').app (DerivedCategory.Q.obj N.resolution) ≪≫
      eqToIso (congrArg (fun K => (DerivedCategory.Q.obj K :
        DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor)))))
        (hNR.trans hPR.symm)),
    isBaseChangeCompatible_etaleRestriction_etale_commutes N_glob E j' i e' P N R hPR hNR
      z hz m l hl_hom pullE hcompE pullN hcompN⟩

end HodgeAtoms.Stack
