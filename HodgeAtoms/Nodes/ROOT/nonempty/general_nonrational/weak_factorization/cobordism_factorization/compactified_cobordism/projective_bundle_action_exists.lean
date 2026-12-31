module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.induced_projective_bundle_action_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_associativity

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- A coherent linearization induces a `ModObj` action on the projective
bundle of its module: the action morphism is the pullback lift followed by
the induced projective-bundle action, and the unit and associativity laws
are `projectiveActionUnit` and `projectiveActionAssociativity`. -/
@[blueprint "projective_bundle_action_exists"]
theorem projectiveBundle_modObj_exists
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (F : X.Modules) (LF : CoherentLinearizationGeneral (G := G) p F) :
    letI : F.IsQuasicoherent :=
      (by
      letI : SheafOfModules.IsCoherent F := LF.isCoherent
      exact SheafOfModules.IsCoherent.isQuasicoherent F)
    ∃ act : ModObj G (Over.mk (F.projectiveBundleπ ≫ p)),
      let P : Over S := Over.mk (F.projectiveBundleπ ≫ p)
      letI : ModObj G P := act
      let πP : P ⟶ Over.mk p := Over.homMk F.projectiveBundleπ rfl
      have hpb : (Over.forget S).map (snd G P) ≫ F.projectiveBundleπ =
          (Over.forget S).map (G ◁ πP) ≫
            (Over.forget S).map (snd G (Over.mk p)) := by
        change (snd G P ≫ πP).left = (((G) ◁ πP) ≫ snd G (Over.mk p)).left
        rw [whiskerLeft_snd]
      (Over.forget S).map (ModObj.smul (M := G) (X := P)) =
        Limits.pullback.lift ((Over.forget S).map (snd G P))
            ((Over.forget S).map (G ◁ πP)) hpb ≫
          inducedProjectiveBundleActionGeneral p F LF := by
  haveI : SheafOfModules.IsCoherent F := LF.isCoherent
  letI : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
  obtain ⟨_, _, _, _, _, hover, _⟩ :=
    inducedProjectiveBundleActionSpec p F LF.isCoherent LF
  let P : Over S := Over.mk (F.projectiveBundleπ ≫ p)
  let πP : P ⟶ Over.mk p := Over.homMk F.projectiveBundleπ rfl
  have hpb : (Over.forget S).map (snd G P) ≫ F.projectiveBundleπ =
      (Over.forget S).map (G ◁ πP) ≫ (Over.forget S).map (snd G (Over.mk p)) := by
    change (snd G P ≫ πP).left = ((G ◁ πP) ≫ snd G (Over.mk p)).left
    rw [whiskerLeft_snd]
  let act1 : pullback F.projectiveBundleπ
        ((Over.forget S).map (snd G (Over.mk p))) ⟶ F.projectiveBundle :=
    inducedProjectiveBundleActionGeneral p F LF
  let actF : (Over.forget S).obj (G ⊗ P) ⟶ F.projectiveBundle :=
    pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb ≫ act1
  have hact_over : actF ≫ (F.projectiveBundleπ ≫ p) = (G ⊗ P).hom := by
    calc
      actF ≫ (F.projectiveBundleπ ≫ p)
          = pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb ≫
              (act1 ≫ F.projectiveBundleπ) ≫ p := by
            simp only [actF, Category.assoc]
      _ = (pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb ≫
              pullback.snd F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))) ≫
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) ≫ p) := by
            rw [hover]
            simp only [Category.assoc]
      _ = (Over.forget S).map (G ◁ πP) ≫ (G ⊗ Over.mk p).hom := by
            rw [pullback.lift_snd]
            congr 1
            exact Over.w (ModObj.smul (M := G) (X := Over.mk p))
      _ = (G ⊗ P).hom := Over.w (G ◁ πP)
  let smulF : G ⊗ P ⟶ P := Over.homMk actF hact_over
  let uOver : P ⟶ G ⊗ P := (λ_ P).inv ≫ (η[G] ▷ P)
  let uX : X ⟶ (Over.forget S).obj (G ⊗ Over.mk p) :=
    (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p))
  have huqX : uX ≫ (Over.forget S).map (snd G (Over.mk p)) = 𝟙 X := by
    change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
        snd G (Over.mk p)).left) = 𝟙 X
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have hu_fst : uOver.left ≫ (snd G P).left = 𝟙 F.projectiveBundle := by
    change ((((λ_ P).inv ≫ (η[G] ▷ P)) ≫ snd G P).left) = 𝟙 F.projectiveBundle
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have hu_snd : uOver.left ≫ (G ◁ πP).left = F.projectiveBundleπ ≫ uX := by
    have hOver : uOver ≫ (G ◁ πP) =
        πP ≫ ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) := by
      calc
        uOver ≫ (G ◁ πP)
            = (λ_ P).inv ≫ ((η[G] ▷ P) ≫ (G ◁ πP)) := by
              change ((λ_ P).inv ≫ (η[G] ▷ P)) ≫ (G ◁ πP) = _
              rw [Category.assoc]
        _ = (λ_ P).inv ≫ ((𝟙_ (Over S) ◁ πP) ≫ (η[G] ▷ Over.mk p)) := by
              rw [whisker_exchange]
        _ = ((λ_ P).inv ≫ ((𝟙_ (Over S) ◁ πP))) ≫ (η[G] ▷ Over.mk p) := by
              rw [Category.assoc]
        _ = (πP ≫ (λ_ (Over.mk p)).inv) ≫ (η[G] ▷ Over.mk p) := by
              rw [leftUnitor_inv_naturality]
        _ = πP ≫ ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) := by
              rw [Category.assoc]
    exact congrArg (fun f => f.left) hOver
  have hkey : uOver.left ≫
        pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb =
      pullback.lift (𝟙 F.projectiveBundle) (F.projectiveBundleπ ≫ uX)
        (by rw [Category.id_comp, Category.assoc, huqX, Category.comp_id]) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact hu_fst
    · simp only [Category.assoc, pullback.lift_snd]
      exact hu_snd
  have hone : (λ_ P).inv ≫ (η[G] ▷ P) ≫ smulF = 𝟙 P := by
    apply (Over.forget S).map_injective
    change uOver.left ≫ actF = 𝟙 F.projectiveBundle
    calc
      uOver.left ≫ actF
          = (uOver.left ≫ pullback.lift ((Over.forget S).map (snd G P))
                ((Over.forget S).map (G ◁ πP)) hpb) ≫ act1 := by
            rw [Category.assoc]
      _ = pullback.lift (𝟙 F.projectiveBundle) (F.projectiveBundleπ ≫ uX)
              (by rw [Category.id_comp, Category.assoc, huqX, Category.comp_id]) ≫ act1 := by
            rw [hkey]
      _ = 𝟙 F.projectiveBundle :=
            projectiveActionUnit p F LF.isCoherent LF LF.unit
  let act : ModObj G P :=
    { smul := smulF
      one_smul := by
        show (η[G] ▷ P) ≫ smulF = (λ_ P).hom
        apply (cancel_epi (λ_ P).inv).mp
        rw [Iso.inv_hom_id]
        exact hone
      mul_smul := projectiveActionAssociativity p F LF.isCoherent LF }
  letI : ModObj G P := act
  have hlin : (Over.forget S).map (ModObj.smul (M := G) (X := P)) =
      pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb ≫
        inducedProjectiveBundleActionGeneral p F LF := rfl
  exact ⟨act, hlin⟩

end HodgeAtoms
