module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.degree_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.frame_section

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.degree_one"]
theorem gradedFrameDegreeOne (U : Opens Y) (s : LocalFrame d Y E U) :
    (gradedFrameDegreeMap d Y E).hom.app (op U) (gradedFrameSection d Y E U s) =
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map (Limits.terminal.from U).op
          (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat
            Limits.terminalIsTerminal).unit.app (AddCommGrpCat.of (ULift.{0} ℤ)))
              (ULift.up 1)) := by
  dsimp only [gradedFrameDegreeMap, gradedFrameSection]
  let J := Opens.grothendieckTopology Y
  let P := framePresentationPresheaf d Y E
  let D := Proposed.framePresentationData d Y E
  let A := AddCommGrpCat.of (ULift.{0} ℤ)
  let Q := (Functor.const (Opens Y)ᵒᵖ).obj A
  let η := (sheafificationAdjunction J AddCommGrpCat).unit
  let ε : P ⟶ Q := {
    app := fun V => AddCommGrpCat.ofHom (D.2.2.1 V.unop)
    naturality := by
      intro V W f
      ext z
      exact Proposed.framePresentationDegreeNaturality d Y E f z }
  have hdeg : (ε.app (op U)).hom (D.2.2.2 U s) = ULift.up (1 : ℤ) := by
    change D.2.2.1 U (D.2.2.2 U s) = ULift.up (1 : ℤ)
    rfl
  have hnat := toSheafify_naturality J ε
  have hnat_app := congrArg (fun τ => τ.app (op U)) hnat
  have hnat_val := congrArg (fun f => f (D.2.2.2 U s)) hnat_app
  have hleft :
      ((presheafToSheaf J AddCommGrpCat).map ε).hom.app (op U)
          ((toSheafify J P).app (op U) (D.2.2.2 U s)) =
        (toSheafify J Q).app (op U) ((ε.app (op U)).hom (D.2.2.2 U s)) := by
    change ((sheafifyMap J ε).app (op U))
        ((toSheafify J P).app (op U) (D.2.2.2 U s)) =
      (toSheafify J Q).app (op U) ((ε.app (op U)).hom (D.2.2.2 U s))
    exact hnat_val.symm
  have hconst :
      ((constantSheaf J AddCommGrpCat).obj A).obj.map
          (Limits.terminal.from U).op
          (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app A)
            (ULift.up (1 : ℤ))) =
        (η.app Q).app (op U) (ULift.up (1 : ℤ)) := by
    dsimp [constantSheafAdj, constantSheaf]
    rw [Adjunction.comp_unit_app]
    simp only [constantPresheafAdj_unit_app]
    have hnat := NatTrans.naturality_apply (η.app Q)
      (Limits.terminal.from U).op (ULift.up (1 : ℤ))
    exact hnat.symm
  have hright : (η.app Q).app (op U) (ULift.up (1 : ℤ)) =
      ((constantSheaf J AddCommGrpCat).obj A).obj.map
        (Limits.terminal.from U).op
        (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app A)
          (ULift.up (1 : ℤ))) := hconst.symm
  have hright' : (toSheafify J Q).app (op U) (ULift.up (1 : ℤ)) =
      ((constantSheaf J AddCommGrpCat).obj A).obj.map
        (Limits.terminal.from U).op
        (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app A)
          (ULift.up (1 : ℤ))) := by
    simpa only [η, sheafificationAdjunction_unit_app] using hright
  have hdegSheaf :
      (toSheafify J Q).app (op U) ((ε.app (op U)).hom (D.2.2.2 U s)) =
        (toSheafify J Q).app (op U) (ULift.up (1 : ℤ)) :=
    congrArg ((toSheafify J Q).app (op U)) hdeg
  have hmain := hleft.trans (hdegSheaf.trans hright')
  exact hmain

end HodgeAtoms

end
