module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_fixed_point_classification
import HodgeAtoms.Nodes.«def».iritani.master_fixed_components_disjoint

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable {X : Over S} {I : X.left.IdealSheafData}
  (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The center and special components are disjoint even over the exceptional divisor. -/
theorem masterCenter_ne_special_all
    (z : ComplexPoint (Over.mk (I.subschemeι ≫ X.hom)))
    (b : ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))) :
    z ≫ g.centerComponent ≠ b ≫ g.special := by
  let B := Over.mk (I.blowUpπ ≫ X.hom)
  let Z := Over.mk (I.subschemeι ≫ X.hom)
  let π : B ⟶ X := Over.homMk I.blowUpπ rfl
  let j : (X ⨿ B) ⨿ Z ⟶ masterBlowup X I :=
    coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  haveI : IsClosedImmersion j.left := g.fixed_closed
  haveI : Mono j := Over.mono_of_mono_left j
  intro h
  have he : z ≫ (coprod.inr : Z ⟶ (X ⨿ B) ⨿ Z) =
      b ≫ (coprod.inr : B ⟶ X ⨿ B) ≫ coprod.inl := by
    apply (cancel_mono j).mp
    unfold j
    rw [Category.assoc, Category.assoc, Category.assoc,
      coprod.inr_desc, coprod.inl_desc, coprod.inr_desc]
    exact h
  let l : (X ⨿ B) ⨿ Z ⟶ masterBlowup X I :=
    coprod.desc (coprod.desc g.infinityComponent (π ≫ g.infinityComponent)) g.centerComponent
  have hl := congrArg (fun f => f ≫ l) he
  change (z ≫ (coprod.inr : Z ⟶ (X ⨿ B) ⨿ Z)) ≫ l =
    (b ≫ (coprod.inr : B ⟶ X ⨿ B) ≫ coprod.inl) ≫ l at hl
  unfold l at hl
  rw [Category.assoc, Category.assoc, Category.assoc,
    coprod.inr_desc, coprod.inl_desc, coprod.inr_desc] at hl
  apply masterInfinity_ne_center g (b ≫ π) z
  rw [Category.assoc]
  exact hl.symm

/-- Each torus fixed point has a unique label among the three proper
components and a unique preimage there. -/
theorem seidelMasterFixedPoint_unique [AlgebraicGeometry.IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] :
    letI : ModObj (Grp.X T) (masterBlowup X I) := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ w : ComplexPoint (masterBlowup X I), (∀ u : ℂˣ, u • w = w) →
      ∃! F : MasterFixedComponent, ∃! _h : F ≠ .whole,
        ∃! p : ComplexPoint (seidelMasterComponent g F).1,
          Point.map (seidelMasterComponent g F).2 p = w := by
  intro w hw
  have hex : ∃ F : MasterFixedComponent, F ≠ .whole ∧
      ∃ p : ComplexPoint (seidelMasterComponent g F).1,
        p ≫ (seidelMasterComponent g F).2 = w := by
    rcases masterFixedPointClassification X I g w hw with ⟨x,h⟩ | ⟨b,h⟩ | ⟨z,h⟩
    · refine ⟨.X, (by intro he; cases he), ?_⟩
      rw [seidelMasterComponent_eq]
      exact ⟨x, h⟩
    · refine ⟨.Xt, (by intro he; cases he), ?_⟩
      rw [seidelMasterComponent_eq]
      exact ⟨b, h⟩
    · refine ⟨.Z, (by intro he; cases he), ?_⟩
      rw [seidelMasterComponent_eq]
      exact ⟨z, h⟩
  obtain ⟨F, hF, p, hp⟩ := hex
  haveI : IsClosedImmersion (seidelMasterComponent g F).2.left :=
    (seidelMasterComponent_properties g F hF).1
  haveI : Mono (seidelMasterComponent g F).2 :=
    Over.mono_of_mono_left (seidelMasterComponent g F).2
  refine ⟨F, ⟨hF, ⟨p, hp, ?_⟩, fun _ _ => Subsingleton.elim _ _⟩, ?_⟩
  · intro q hq
    exact (cancel_mono (seidelMasterComponent g F).2).mp (Eq.trans hq hp.symm)
  · rintro G ⟨hG, ⟨q, hq, -⟩, -⟩
    have he : q ≫ (seidelMasterComponent g G).2 = p ≫ (seidelMasterComponent g F).2 :=
      Eq.trans hq hp.symm
    have label : ∀ G F : MasterFixedComponent, G ≠ .whole → F ≠ .whole →
        ∀ (x : ComplexPoint (seidelMasterComponent g G).1)
          (y : ComplexPoint (seidelMasterComponent g F).1),
          x ≫ (seidelMasterComponent g G).2 = y ≫ (seidelMasterComponent g F).2 → G = F := by
      intro G' F' hG' hF'
      rw [seidelMasterComponent_eq, seidelMasterComponent_eq]
      cases G' <;> cases F' <;> intro x y hxy <;> first
        | rfl
        | exact (hG' rfl).elim
        | exact (hF' rfl).elim
        | exact (masterInfinity_ne_center g x y hxy).elim
        | exact (masterInfinity_ne_center g y x hxy.symm).elim
        | exact (masterInfinity_ne_special g x y hxy).elim
        | exact (masterInfinity_ne_special g y x hxy.symm).elim
        | exact (masterCenter_ne_special_all g x y hxy).elim
        | exact (masterCenter_ne_special_all g y x hxy.symm).elim
    exact label G F hG hF q p he

end HodgeAtoms
