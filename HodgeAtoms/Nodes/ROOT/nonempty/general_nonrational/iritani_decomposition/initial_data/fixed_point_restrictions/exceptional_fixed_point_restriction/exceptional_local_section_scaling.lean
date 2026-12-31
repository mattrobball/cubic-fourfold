module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.chart_character_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_chart0_generator
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bundle
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Bundle

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Wbl[" X "," I "]" => Bl[X ⊗ Pline, C[X,I]]
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- Local section of the exceptional ideal line on the deformation blowup,
nonvanishing at the point over the fixed section, whose image under the ideal
inclusion scales by the first torus character under the lifted action. -/
@[blueprint "exceptional_local_section_scaling"]
theorem exceptionalLocalSectionScaling
    {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (σ : Z[X,I] ⟶ D̂[X,I])
    (hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent) :
    let actW : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI := actW
    let aW := (ModObj.smul (M := (T).X) (X := Wbl[X,I])).left
    let qW := (snd (T).X Wbl[X,I]).left
    let jOver : D̂[X,I] ⟶ Wbl[X,I] := Over.homMk (E[X,I]).subschemeι rfl
    let L := g.deformationCartier.toInvertibleSheaf.obj
    let iW : L ⟶ 𝟙_ (Wbl[X,I]).left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ (E[X,I]).sheafι
    letI : SheafOfModules.isInvertible (Wbl[X,I]).left L :=
      inferInstanceAs (SheafOfModules.isInvertible (Wbl[X,I]).left
        g.deformationCartier.toInvertibleSheaf.obj)
    ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      let y : ComplexPoint D̂[X,I] := Point.continuousMap σ z
      let x : ComplexPoint Wbl[X,I] := Point.continuousMap jOver y
      let tPoint : ComplexPoint (T).X :=
        toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
      let pW : ComplexPoint ((T).X ⊗ Wbl[X,I]) := CartesianMonoidalCategory.lift tPoint x
      ∃ (V : (Wbl[X,I]).left.Opens) (s : Γ(L, V))
        (b : Γ(((T).X ⊗ Wbl[X,I]).left, qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V)),
        x.underlying ∈ L.nonvanishingLocus s ∧
        (Scheme.Modules.pullbackObjUnitIso aW).hom.app (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V)
            (aW.pullbackSectionsLE (𝟙_ (Wbl[X,I]).left.Modules) V
              (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) inf_le_right (iW.app V s)) =
          b • (Scheme.Modules.pullbackObjUnitIso qW).hom.app (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V)
            (qW.pullbackSectionsLE (𝟙_ (Wbl[X,I]).left.Modules) V
              (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) inf_le_left (iW.app V s)) ∧
        ∀ hz : (⊤ : (S).Opens) ≤ pW.left ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V),
          (Scheme.Modules.pullbackObjUnitIso pW.left).hom.app ⊤
              (pW.left.pullbackSectionsLE (𝟙_ ((T).X ⊗ Wbl[X,I]).left.Modules)
                (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) ⊤ hz b) =
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ) := by
  intro _ _ _ _ _ _ t z _ _ _ _
  obtain ⟨V, s, hV, -, hnonv, hs_eq⟩ := exceptionalChart0Generator g σ hσ z
  letI := g.action
  let actW : ModObj (Grp.X T) Wbl[X,I] :=
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
  let blowdownOver : Wbl[X,I] ⟶ X ⊗ Pline := Over.homMk (C[X,I]).blowUpπ rfl
  let F_over : Wbl[X,I] ⟶ Pline := blowdownOver ≫ snd X Pline
  have hF : actW.smul ≫ F_over =
      ((T).X ◁ F_over) ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul := by
    have hbd := g.blowdown_equivariant.smul_hom
    have hsmul : actW.smul = ((T).X ◁ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
        (masterBlowupIso X I).hom := by
      simp [actW, ModObj.ofIso_smul]
    have hcomp : ((T).X ◁ (masterBlowupIso X I).inv) ≫
        ((T).X ◁ masterBlowupBlowdown X I) = (T).X ◁ blowdownOver := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← masterBlowupIso_hom_comp_blowdown]
      simp [blowdownOver]
    have hlift : ((T).X ◁ blowdownOver) ≫ CartesianMonoidalCategory.lift
        (fst (T).X (X ⊗ Pline)) (snd (T).X (X ⊗ Pline) ≫ snd X Pline) =
        (T).X ◁ F_over := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
      · simp [F_over, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
    calc actW.smul ≫ F_over
        = ((T).X ◁ (masterBlowupIso X I).inv) ≫
            (g.action.smul ≫ masterBlowupBlowdown X I) ≫ snd X Pline := by
          rw [hsmul]
          simp only [F_over, blowdownOver, Category.assoc,
            ← masterBlowupIso_hom_comp_blowdown]
      _ = ((T).X ◁ blowdownOver) ≫ (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
            snd X Pline := by
          rw [hbd, MonoidalCategory.selfLeftAction_actionHomRight]
          simp only [Category.assoc]
          rw [← Category.assoc ((T).X ◁ (masterBlowupIso X I).inv)
            ((T).X ◁ masterBlowupBlowdown X I)
            ((projectiveLineScalingProductAction X
              (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
              snd X Pline), hcomp]
      _ = ((T).X ◁ F_over) ≫
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul := by
          rw [projectiveLineScalingProductAction_smul,
            projectiveLineScalingProductMorphism_def,
            CartesianMonoidalCategory.lift_snd, ← Category.assoc, hlift]
  obtain ⟨b, hb_id, hb_eval⟩ := chartCharacterScaling actW F_over hF V hV
  refine ⟨V, s, b, hnonv, ?_, ?_⟩
  · rw [hs_eq]
    exact hb_id
  · intro hz
    exact hb_eval t _ hz

end HodgeAtoms
