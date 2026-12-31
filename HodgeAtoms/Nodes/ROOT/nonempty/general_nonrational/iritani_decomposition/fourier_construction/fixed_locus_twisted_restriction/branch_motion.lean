module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_avoid.api
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.const_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.const_lift
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] CategoryTheory.uliftCategory

/-- The moving conormal test remains valid for each branch action
independently of the isogeny selected by localization. -/
theorem bigJFixed_branch_motion (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∃ t : 𝟙_ (Over S) ⟶ (T).X,
      let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
      ∃ (ca : i.left ≫ a = 𝟙 _ ≫ i.left)
        (cb : i.left ≫ 𝟙 Y.scheme = 𝟙 _ ≫ i.left),
        let M : F.scheme.Modules := i.left.conormal.obj
        let A : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap ca
        let B : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap cb
        Epi (A - B) := by
  intro b
  obtain ⟨t,ht⟩ := bigJFixed_normal_motion Y F i hw V hV
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  let τ : T ⟶ T₀ :=
    TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
        (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
          (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  let φ : (T).X ⟶ (T₀).X := (b.val ≫ τ).hom.hom
  obtain ⟨s, hs0⟩ := bigJFixed_const_lift b t
  have hs : s ≫ φ = t := hs0
  refine ⟨s,?_⟩
  have h : ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ s) • (𝟙 Y.over)) =
      ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)) := by
    rw [← hs,← Category.assoc]
    have hγ : (liftedTorusModObj Y.over).smul =
          MonoidalLeftActionStruct.actionHomLeft τ.hom.hom Y.over ≫
            @ModObj.smul _ _ _ _ _ _ (T₀).X _ Y.over inferInstance := by
        rw [liftedTorusModObj_def]
        exact Mod.scalarRestriction_smul τ.hom.hom Y.over
    simp only [Hom.smul_def, Mod.scalarRestriction_smul]
    rw [hγ]
    simp only [← Category.assoc,
        MonoidalCategory.selfLeftAction_actionHomLeft, lift_whiskerRight]
    congr 1
  rw [h]
  exact ht
end HodgeAtoms
