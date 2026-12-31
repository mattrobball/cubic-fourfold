module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
  (P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{v, u})

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_total_stack_comparison_equivalence"]
theorem totalStackComparison_isEquivalence : (totalStackComparison P).IsEquivalence := by
  refine { faithful := ?_, full := ?_, essSurj := ?_ }
  · constructor
    intro a b f g h
    cases f with
    | mk fbase ffiber =>
      cases g with
      | mk gbase gfiber =>
        have hbase : fbase = gbase := by
          simpa [totalStackComparison, totalStackComparisonHom] using
            congrArg (fun m => m.base.base) h
        cases hbase
        cases ffiber with
        | mk ffbase ffdata =>
          cases gfiber with
          | mk gfbase gfdata =>
            rcases (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h with
              ⟨hcmp, hfiber⟩
            have hcmp' :
                (ι X a.base).map ffbase ≫ cartesianLift b.fiber.base fbase =
                  (ι X a.base).map gfbase ≫ cartesianLift b.fiber.base fbase := by
              simpa [totalStackComparison, totalStackComparisonHom] using hcmp
            have hffcomp :
                (ι X a.base).map ffbase ≫ cartesianLift b.fiber.base fbase =
                  Pseudofunctor.CoGrothendieck.Hom.mk
                    (X := ⟨a.base, a.fiber.base⟩) (Y := ⟨b.base, b.fiber.base⟩)
                    fbase ffbase := by
              fapply Pseudofunctor.CoGrothendieck.Hom.ext
              · exact Category.id_comp fbase
              · change (ffbase ≫ (X.mapId _).inv.toNatTrans.app _) ≫
                    (X.map (𝟙 a.base).op.toLoc).toFunctor.map (𝟙 _) ≫
                    (X.mapComp fbase.op.toLoc (𝟙 a.base).op.toLoc).inv.toNatTrans.app
                      b.fiber.base = _
                simp [X.mapComp_id_right_inv_app, Strict.rightUnitor_eqToIso,
                  PrelaxFunctor.map₂_eqToHom]
            have hgfcomp :
                (ι X a.base).map gfbase ≫ cartesianLift b.fiber.base fbase =
                  Pseudofunctor.CoGrothendieck.Hom.mk
                    (X := ⟨a.base, a.fiber.base⟩) (Y := ⟨b.base, b.fiber.base⟩)
                    fbase gfbase := by
              fapply Pseudofunctor.CoGrothendieck.Hom.ext
              · exact Category.id_comp fbase
              · change (gfbase ≫ (X.mapId _).inv.toNatTrans.app _) ≫
                    (X.map (𝟙 a.base).op.toLoc).toFunctor.map (𝟙 _) ≫
                    (X.mapComp fbase.op.toLoc (𝟙 a.base).op.toLoc).inv.toNatTrans.app
                      b.fiber.base = _
                simp [X.mapComp_id_right_inv_app, Strict.rightUnitor_eqToIso,
                  PrelaxFunctor.map₂_eqToHom]
            have hinnerBase : ffbase = gfbase := by
              rw [hffcomp, hgfcomp] at hcmp'
              rcases (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hcmp' with
                ⟨hbb, hff⟩
              cases hbb
              simpa using hff
            subst gfbase
            simp [totalStackComparison, totalStackComparisonHom] at hfiber
            have hdata : ffdata = gfdata := by
              simpa only [cancel_mono] using hfiber
            cases hdata
            rfl
  · constructor
    intro a b k
    dsimp [totalStackComparison, totalStackComparisonObj] at k
    have hbase : k.base =
        (ι X a.base).map k.base.fiber ≫ cartesianLift b.fiber.base k.base.base := by
      have h :
          (ι X a.base).map k.base.fiber ≫ cartesianLift b.fiber.base k.base.base =
            Pseudofunctor.CoGrothendieck.Hom.mk
              (X := ⟨a.base, a.fiber.base⟩) (Y := ⟨b.base, b.fiber.base⟩)
              k.base.base k.base.fiber := by
        fapply Pseudofunctor.CoGrothendieck.Hom.ext
        · exact Category.id_comp k.base.base
        · change (k.base.fiber ≫ (X.mapId _).inv.toNatTrans.app _) ≫
              (X.map (𝟙 a.base).op.toLoc).toFunctor.map (𝟙 _) ≫
              (X.mapComp k.base.base.op.toLoc (𝟙 a.base).op.toLoc).inv.toNatTrans.app
                b.fiber.base = _
          simp [X.mapComp_id_right_inv_app, Strict.rightUnitor_eqToIso,
            PrelaxFunctor.map₂_eqToHom]
      rw [h]
      ext <;> simp
    refine ⟨{
      base := k.base.base
      fiber := {
        base := k.base.fiber
        fiber := k.fiber ≫ pbEq hbase b.fiber.fiber ≫
          (pbComp ((ι X a.base).map k.base.fiber)
            (cartesianLift b.fiber.base k.base.base) b.fiber.fiber).hom
      }
    }, ?_⟩
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase.symm ?_
    simp only [totalStackComparison, totalStackComparisonHom]
    simp [pbEq, Category.assoc, Category.comp_id]
  · constructor
    intro y
    exact ⟨⟨y.base.base, ⟨y.base.fiber, y.fiber⟩⟩, ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
