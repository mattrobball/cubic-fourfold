module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_square_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public noncomputable section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- The canonical commutativity 2-cell of the square obtained by restricting the global
comparison square to a piece, pasted from `δ` and the global cell `e` with all associators
retained. -/
def pieceSquareCell
    {M M' P P' B C : StackInGroupoids.{u}}
    (p : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (g : M'.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (u : P'.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (π : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (e : (g ≫ p : M'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d ≫ π)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g) :
    (u ≫ j ≫ p : P'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ (j' ≫ d) ≫ π :=
  (α_ u j p).symm ≪≫
    Bicategory.whiskerRightIso δ p ≪≫
    α_ j' g p ≪≫
    Bicategory.whiskerLeftIso j' e ≪≫
    (α_ j' d π).symm

/-- Bicategorical coherence for the pasted piece square cell. -/
theorem pieceSquareCell_coherence
    {M M' P P' B C : StackInGroupoids.{u}}
    (p : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (g : M'.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (u : P'.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (π : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (e : (g ≫ p : M'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d ≫ π)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g) :
    let f := p
    let f₁ := d
    let f₂ := j ≫ p
    let f₃ := j' ≫ d
    let g₁ := g
    let g₂ := j
    let k₁ := j'
    let k₂ := u
    let h₁ := π
    let h₂ := (𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    let l₁ := (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    let l₂ := π
    let e₁ := e
    let e₁' := (ρ_ (j' ≫ d)).symm
    let e₂ := (ρ_ (j ≫ p)).symm
    let e₂' := pieceSquareCell p d g j j' u π e δ
    let θ := δ.symm
    let β := (λ_ π) ≪≫ (ρ_ π).symm
    Bicategory.whiskerRightIso θ f ≪≫
      ((α_ k₂ g₂ f) ≪≫ Bicategory.whiskerLeftIso k₂ e₂ ≪≫
        (α_ k₂ f₂ h₂).symm ≪≫ Bicategory.whiskerRightIso e₂' h₂ ≪≫
        α_ f₃ l₂ h₂) =
      ((α_ k₁ g₁ f) ≪≫ Bicategory.whiskerLeftIso k₁ e₁ ≪≫
        (α_ k₁ f₁ h₁).symm ≪≫ Bicategory.whiskerRightIso e₁' h₁ ≪≫
        α_ f₃ l₁ h₁) ≪≫ Bicategory.whiskerLeftIso f₃ β := by
  dsimp only
  apply Iso.ext
  simp only [pieceSquareCell, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  simp

/-- Flat base-change compatibility of the piece obstruction theory `pot_i` with the obstruction
theory `P` obtained by restriction of a globally presented theory along an étale morphism, using
the comparison isomorphism assembled from the square comparison. -/
@[blueprint "relative_obstruction_flat_compatibility"]
theorem RelativePerfectObstructionTheory.isBaseChangeCompatible_etaleRestriction
    {M M' P P' B C : StackInGroupoids.{u}}
    {hM : IsDeligneMumford M} {hM' : IsDeligneMumford M'}
    {hP : IsDeligneMumford P} {hP' : IsDeligneMumford P'}
    {hB : IsAlgebraicStack B} {hC : IsAlgebraicStack C}
    {p : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    (O : RelativePerfectObstructionTheory p hM hB)
    (E : RelativePerfectObstructionTheory d hM' hC)
    (g : M'.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (u : P'.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (π : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (e : (g ≫ p : M'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d ≫ π)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g)
    (PI : RelativePerfectObstructionTheory (j ≫ p) hP hB)
    (P : RelativePerfectObstructionTheory (j' ≫ d) hP' hC)
    (R : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P'.toSchPseudofunctor))) ℤ)
    (hPR : P.resolution = R)
    (b : (dmStackDerivedPullback g hM hM').obj (DerivedCategory.Q.obj O.resolution) ≅
      DerivedCategory.Q.obj E.resolution)
    (hb : b.hom ≫ E.morphism =
      (dmStackDerivedPullback g hM hM').map O.morphism ≫
        (RelativeDmCotangentDescent hM hM' hB hC p d g π e
          O.presentation E.presentation).val)
    (o : (dmStackDerivedPullback j hM hP).obj (DerivedCategory.Q.obj O.resolution) ≅
      DerivedCategory.Q.obj PI.resolution)
    (ho : o.hom ≫ PI.morphism =
      (dmStackDerivedPullback j hM hP).map O.morphism ≫
        (RelativeDmCotangentDescent hM hP hB hB p (j ≫ p) j
          (𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
          (ρ_ (j ≫ p)).symm O.presentation PI.presentation).val)
    (c : (dmStackDerivedPullback u hP hP').obj (DerivedCategory.Q.obj PI.resolution) ≅
      DerivedCategory.Q.obj R)
    (pull : E.Pullback P j' (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      (ρ_ (j' ≫ d)).symm)
    (hcomp : HEq pull.comparison
      (dmDerivedPullbackSquareComparison hM hM' hP hP' g j j' u δ b o c)) :
    PI.IsBaseChangeCompatible P u π (pieceSquareCell p d g j j' u π e δ) := by
  subst hPR
  let OldOE :=
    (RelativeDmCotangentDescent hM hM' hB hC p d g π e
      O.presentation E.presentation).val
  let OldPI :=
    (RelativeDmCotangentDescent hM hP hB hB p (j ≫ p) j
      (𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      (ρ_ (j ≫ p)).symm O.presentation PI.presentation).val
  let EtoP :=
    (RelativeDmCotangentDescent hM' hP' hC hC d (j' ≫ d) j'
      (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      (ρ_ (j' ≫ d)).symm E.presentation P.presentation).val
  let PItoP :=
    (RelativeDmCotangentDescent hP hP' hB hC (j ≫ p) (j' ≫ d) u π
      (pieceSquareCell p d g j j' u π e δ) PI.presentation P.presentation).val
  let QO := DerivedCategory.Q.obj O.resolution
  let QE := DerivedCategory.Q.obj E.resolution
  let QPI := DerivedCategory.Q.obj PI.resolution
  let QP := DerivedCategory.Q.obj P.resolution
  let LO := O.presentation.cotangentObject hM hB
  let Lu := dmStackDerivedPullback u hP hP'
  let Lj := dmStackDerivedPullback j hM hP
  let Lg := dmStackDerivedPullback g hM hM'
  let Lj' := dmStackDerivedPullback j' hM' hP'
  let Luj := dmStackDerivedPullback (Pseudofunctor.StrongTrans.vcomp u j) hM hP'
  let Lj'g := dmStackDerivedPullback (Pseudofunctor.StrongTrans.vcomp j' g) hM hP'
  let cGJ := dmDerivedPullbackCompIso g j' hM hM' hP'
  let cJU := dmDerivedPullbackCompIso j u hM hP hP'
  let δtwo := dmEtaleDerivedTwoMorphism hM hP' δ.symm
  let m := dmDerivedPullbackSquareComparison hM hM' hP hP' g j j' u δ b o c
  let W : Lj'.obj QE ≅ Lu.obj QPI :=
    (Lj'.mapIso b.symm) ≪≫
      ((cGJ).app QO).symm ≪≫
      (δtwo).app QO ≪≫
      (cJU).app QO ≪≫
      (Lu).mapIso o
  refine ⟨c, ?_⟩
  change c.hom ≫ P.morphism = Lu.map PI.morphism ≫ PItoP
  have hW_hom : W.hom =
      Lj'.map b.inv ≫ cGJ.inv.app QO ≫ δtwo.hom.app QO ≫ cJU.hom.app QO ≫
        Lu.map o.hom := by
    dsimp only [W]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
      Iso.symm_hom]
  have hmW : m.hom = W.hom ≫ c.hom := by
    dsimp only [m]
    rw [dmDerivedPullbackSquareComparison_hom]
    rw [hW_hom]
    simp only [Category.assoc]
    rfl
  have hmEq : pull.comparison = m := eq_of_heq hcomp
  have hmComm : m.hom ≫ P.morphism = Lj'.map E.morphism ≫ EtoP := by
    have hcomm := pull.commutes
    rw [hmEq] at hcomm
    simpa only [Lj', EtoP] using hcomm
  have hbmap : Lj'.map E.morphism =
      Lj'.map b.inv ≫ Lj'.map (Lg.map O.morphism) ≫ Lj'.map OldOE := by
    have hb' : E.morphism = b.inv ≫ Lg.map O.morphism ≫ OldOE := by
      have h := congrArg (fun f => b.inv ≫ f) hb
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
      exact h
    rw [hb']
    simp only [Functor.map_comp]
  have hnatJU : cJU.hom.app QO ≫ Lu.map (Lj.map O.morphism) =
      Luj.map O.morphism ≫ cJU.hom.app LO := by
    have h := (cJU.hom.naturality O.morphism).symm
    simpa only [Luj, Lj, Lu, Functor.comp_map, Functor.comp_obj, QO, LO] using h
  have hnatδ : δtwo.hom.app QO ≫ Luj.map O.morphism =
      Lj'g.map O.morphism ≫ δtwo.hom.app LO := by
    exact (δtwo.hom.naturality O.morphism).symm
  have hnatGJ : cGJ.inv.app QO ≫ Lj'g.map O.morphism =
      Lj'.map (Lg.map O.morphism) ≫ cGJ.inv.app LO := by
    have h := (cGJ.inv.naturality O.morphism).symm
    simpa only [Lj'g, Lg, Lj', Functor.comp_map, Functor.comp_obj, QO, LO] using h
  have hEcore : Lj'.map OldOE ≫ EtoP =
      cGJ.inv.app LO ≫ δtwo.hom.app LO ≫ cJU.hom.app LO ≫
        Lu.map OldPI ≫ PItoP := by
    have hcompEq := relativeDmCotangentDescent_comp_eq_comp
      (hX := hM) (hX₁ := hM') (hX₂ := hP) (hX₃ := hP')
      (hS := hB) (hS₁ := hC) (hS₂ := hB) (hS₃ := hC)
      (f := p) (f₁ := d) (f₂ := j ≫ p) (f₃ := j' ≫ d)
      (g₁ := g) (h₁ := π) (k₁ := j')
      (l₁ := (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor))
      (g₂ := j) (h₂ := (𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor))
      (k₂ := u) (l₂ := π)
      (e₁ := e) (e₁' := (ρ_ (j' ≫ d)).symm)
      (e₂ := (ρ_ (j ≫ p)).symm)
      (e₂' := pieceSquareCell p d g j j' u π e δ)
      (θ := δ.symm) (β := (λ_ π) ≪≫ (ρ_ π).symm)
      (hθ := pieceSquareCell_coherence p d g j j' u π e δ)
      (A := O.presentation) (A₁ := E.presentation)
      (A₂ := PI.presentation) (A₃ := P.presentation)
    have hcompEq' :
        cGJ.hom.app LO ≫ Lj'.map OldOE ≫ EtoP =
          δtwo.hom.app LO ≫ cJU.hom.app LO ≫ Lu.map OldPI ≫ PItoP := by
      simpa only [LO, OldOE, OldPI, EtoP, PItoP, Lj', Lu, cGJ, δtwo, cJU]
        using hcompEq
    calc
      Lj'.map OldOE ≫ EtoP
          = cGJ.inv.app LO ≫ (cGJ.hom.app LO ≫ (Lj'.map OldOE ≫ EtoP)) :=
            (Iso.inv_hom_id_app_assoc cGJ LO (Lj'.map OldOE ≫ EtoP)).symm
      _ = cGJ.inv.app LO ≫
            (δtwo.hom.app LO ≫ cJU.hom.app LO ≫ Lu.map OldPI ≫ PItoP) := by
            rw [hcompEq']
      _ = cGJ.inv.app LO ≫ δtwo.hom.app LO ≫ cJU.hom.app LO ≫
            Lu.map OldPI ≫ PItoP := by
            rfl
  have hho : Lu.map o.hom ≫ (Lu.map PI.morphism ≫ PItoP) =
      Lu.map (Lj.map O.morphism) ≫ (Lu.map OldPI ≫ PItoP) := by
    rw [← Category.assoc, ← Functor.map_comp, ho, Functor.map_comp, Category.assoc]
  have htail1 :
      cJU.hom.app QO ≫ (Lu.map (Lj.map O.morphism) ≫ (Lu.map OldPI ≫ PItoP)) =
        Luj.map O.morphism ≫ (cJU.hom.app LO ≫ (Lu.map OldPI ≫ PItoP)) := by
    rw [← Category.assoc, hnatJU, Category.assoc]
  have htail2 :
      δtwo.hom.app QO ≫ (Luj.map O.morphism ≫
          (cJU.hom.app LO ≫ (Lu.map OldPI ≫ PItoP))) =
        Lj'g.map O.morphism ≫
          (δtwo.hom.app LO ≫ (cJU.hom.app LO ≫ (Lu.map OldPI ≫ PItoP))) := by
    rw [← Category.assoc, hnatδ, Category.assoc]
  have htail3 :
      cGJ.inv.app QO ≫ (Lj'g.map O.morphism ≫
          (δtwo.hom.app LO ≫ (cJU.hom.app LO ≫ (Lu.map OldPI ≫ PItoP)))) =
        Lj'.map (Lg.map O.morphism) ≫
          (cGJ.inv.app LO ≫ (δtwo.hom.app LO ≫
            (cJU.hom.app LO ≫ (Lu.map OldPI ≫ PItoP)))) := by
    rw [← Category.assoc, hnatGJ, Category.assoc]
  have hR : W.hom ≫ (Lu.map PI.morphism ≫ PItoP) =
      (Lj'.map b.inv ≫ Lj'.map (Lg.map O.morphism)) ≫
        (cGJ.inv.app LO ≫ δtwo.hom.app LO ≫ cJU.hom.app LO ≫
          Lu.map OldPI ≫ PItoP) := by
    calc
      W.hom ≫ (Lu.map PI.morphism ≫ PItoP)
          = (Lj'.map b.inv ≫ cGJ.inv.app QO ≫ δtwo.hom.app QO ≫ cJU.hom.app QO ≫
              Lu.map o.hom) ≫ (Lu.map PI.morphism ≫ PItoP) := by
              rw [hW_hom]
      _ = Lj'.map b.inv ≫ cGJ.inv.app QO ≫ δtwo.hom.app QO ≫
            (cJU.hom.app QO ≫ (Lu.map o.hom ≫
              (Lu.map PI.morphism ≫ PItoP))) := by
              simp only [Category.assoc]
      _ = Lj'.map b.inv ≫ cGJ.inv.app QO ≫ δtwo.hom.app QO ≫
            (cJU.hom.app QO ≫
              (Lu.map (Lj.map O.morphism) ≫ (Lu.map OldPI ≫ PItoP))) := by
              rw [hho]
      _ = Lj'.map b.inv ≫ cGJ.inv.app QO ≫
            (δtwo.hom.app QO ≫
              (Luj.map O.morphism ≫
                (cJU.hom.app LO ≫ (Lu.map OldPI ≫ PItoP)))) := by
              rw [htail1]
      _ = Lj'.map b.inv ≫
            (cGJ.inv.app QO ≫
              (Lj'g.map O.morphism ≫
                (δtwo.hom.app LO ≫
                  (cJU.hom.app LO ≫ (Lu.map OldPI ≫ PItoP))))) := by
              rw [htail2]
      _ = Lj'.map b.inv ≫
            (Lj'.map (Lg.map O.morphism) ≫
              (cGJ.inv.app LO ≫
                (δtwo.hom.app LO ≫
                  (cJU.hom.app LO ≫ (Lu.map OldPI ≫ PItoP))))) := by
              rw [htail3]
      _ = (Lj'.map b.inv ≫ Lj'.map (Lg.map O.morphism)) ≫
            (cGJ.inv.app LO ≫ δtwo.hom.app LO ≫ cJU.hom.app LO ≫
              Lu.map OldPI ≫ PItoP) := by
              simp only [Category.assoc]
  have hCore : Lj'.map E.morphism ≫ EtoP =
      W.hom ≫ (Lu.map PI.morphism ≫ PItoP) := by
    calc
      Lj'.map E.morphism ≫ EtoP
          = (Lj'.map b.inv ≫ Lj'.map (Lg.map O.morphism)) ≫
              (Lj'.map OldOE ≫ EtoP) := by
            rw [hbmap]; simp only [Category.assoc]
      _ = (Lj'.map b.inv ≫ Lj'.map (Lg.map O.morphism)) ≫
              (cGJ.inv.app LO ≫ δtwo.hom.app LO ≫ cJU.hom.app LO ≫
                Lu.map OldPI ≫ PItoP) := by
            rw [hEcore]
      _ = W.hom ≫ (Lu.map PI.morphism ≫ PItoP) := hR.symm
  have hpre : W.hom ≫ (c.hom ≫ P.morphism) =
      W.hom ≫ (Lu.map PI.morphism ≫ PItoP) := by
    calc
      W.hom ≫ (c.hom ≫ P.morphism)
          = (W.hom ≫ c.hom) ≫ P.morphism := (Category.assoc _ _ _).symm
      _ = m.hom ≫ P.morphism := by rw [← hmW]
      _ = Lj'.map E.morphism ≫ EtoP := hmComm
      _ = W.hom ≫ (Lu.map PI.morphism ≫ PItoP) := hCore
  calc
    c.hom ≫ P.morphism
        = (W.inv ≫ W.hom) ≫ (c.hom ≫ P.morphism) := by
          rw [Iso.inv_hom_id, Category.id_comp]
    _ = W.inv ≫ (W.hom ≫ (c.hom ≫ P.morphism)) := Category.assoc _ _ _
    _ = W.inv ≫ (W.hom ≫ (Lu.map PI.morphism ≫ PItoP)) := by rw [hpre]
    _ = (W.inv ≫ W.hom) ≫ (Lu.map PI.morphism ≫ PItoP) :=
      (Category.assoc _ _ _).symm
    _ = Lu.map PI.morphism ≫ PItoP := by
      rw [Iso.inv_hom_id, Category.id_comp]

end HodgeAtoms.Stack
