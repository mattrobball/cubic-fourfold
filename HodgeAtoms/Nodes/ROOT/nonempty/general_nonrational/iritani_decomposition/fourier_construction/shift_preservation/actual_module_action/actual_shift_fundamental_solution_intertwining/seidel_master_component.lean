module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineInvolutionNotSeparated

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The actual component and its actual inclusion in the master blowup. -/
@[blueprint "seidel_master_component"]
def seidelMasterComponent {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (F : MasterFixedComponent) : Σ Y : Over S, Y ⟶ masterBlowup X I :=
  match F with
  | .X => ⟨X, g.infinityComponent⟩
  | .Z => ⟨Over.mk (I.subschemeι ≫ X.hom), g.centerComponent⟩
  | .Xt => ⟨Over.mk (I.blowUpπ ≫ X.hom), g.special⟩
  | .whole => ⟨masterBlowup X I, 𝟙 _⟩

/-- Each of the three components is a closed subscheme fixed on every test scheme. -/
theorem seidelMasterComponent_properties {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (F : MasterFixedComponent) (hF : F ≠ .whole) :
    IsClosedImmersion (seidelMasterComponent g F).2.left ∧
      letI := g.action
      ∀ (U : Over S) (w : U ⟶ (seidelMasterComponent g F).1)
        (t : U ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X),
        t • (w ≫ (seidelMasterComponent g F).2) = w ≫ (seidelMasterComponent g F).2 := by
  let G := (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X
  let W := masterBlowup X I
  let Bl := Over.mk (I.blowUpπ ≫ X.hom)
  let Zc := Over.mk (I.subschemeι ≫ X.hom)
  let components :=
    coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  have : IsClosedImmersion components.left := g.fixed_closed
  have : Mono components := Over.mono_of_mono_left components
  let : ModObj G W := g.action
  have over_inr {P Q : Over S} : IsClosedImmersion (coprod.inr : Q ⟶ P ⨿ Q).left :=
    Stacks.AlgebraicGeometry.left_coprod_inr P Q _ inferInstance (Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inr _ _)
  have over_inl {P Q : Over S} : IsClosedImmersion (coprod.inl : P ⟶ P ⨿ Q).left := by
    have hleg : IsClosedImmersion (coprod.inl : P.left ⟶ P.left ⨿ Q.left) :=
      Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inl _ _
    have : IsIso (coprodComparison (Over.forget S) P Q) :=
      (PreservesColimitPair.iso (Over.forget S) P Q).isIso_hom
    have heq : (coprod.inl : P.left ⟶ P.left ⨿ Q.left) ≫
        coprodComparison (Over.forget S) P Q = (coprod.inl : P ⟶ P ⨿ Q).left :=
      inl_coprodComparison (Over.forget S) P Q
    exact heq ▸ MorphismProperty.RespectsIso.postcomp _
      (coprodComparison (Over.forget S) P Q) coprod.inl hleg
  have props {Y : Over S} (i : Y ⟶ W) (incl : Y ⟶ (X ⨿ Bl) ⨿ Zc)
      (hincl : incl ≫ components = i) (himm : IsClosedImmersion incl.left) :
      IsClosedImmersion i.left ∧
        ∀ (U : Over S) (w : U ⟶ Y) (t : U ⟶ G),
          t • (w ≫ i) = w ≫ i := by
    refine ⟨?_, ?_⟩
    · rw [← hincl]
      exact IsClosedImmersion.comp incl.left components.left
    · have hfixed := (g.fixed_universal Y i).mpr
        ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
      change (G ◁ i) ≫ ModObj.smul (M := G) (X := W) = snd G Y ≫ i at hfixed
      intro U w t
      change lift t (w ≫ i) ≫ ModObj.smul (M := G) (X := W) = w ≫ i
      simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
        congrArg (fun morph => lift t w ≫ morph) hfixed
  cases F with
  | whole => exact (hF rfl).elim
  | X =>
    dsimp only [seidelMasterComponent]
    have hincl : (coprod.inl ≫ coprod.inl : X ⟶ (X ⨿ Bl) ⨿ Zc) ≫ components =
        g.infinityComponent := by
      change (coprod.inl ≫ coprod.inl) ≫
          coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
        g.infinityComponent
      rw [Category.assoc, coprod.inl_desc, coprod.inl_desc]
    have himm : IsClosedImmersion
        (coprod.inl ≫ coprod.inl : X ⟶ (X ⨿ Bl) ⨿ Zc).left := by
      have : IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Bl).left := over_inl
      have : IsClosedImmersion (coprod.inl : (X ⨿ Bl) ⟶ (X ⨿ Bl) ⨿ Zc).left := over_inl
      rw [Over.comp_left]
      exact IsClosedImmersion.comp (coprod.inl : X ⟶ X ⨿ Bl).left
        (coprod.inl : (X ⨿ Bl) ⟶ (X ⨿ Bl) ⨿ Zc).left
    exact props g.infinityComponent (coprod.inl ≫ coprod.inl) hincl himm
  | Z =>
    dsimp only [seidelMasterComponent]
    have hincl : (coprod.inr : Zc ⟶ (X ⨿ Bl) ⨿ Zc) ≫ components = g.centerComponent := by
      change (coprod.inr : Zc ⟶ (X ⨿ Bl) ⨿ Zc) ≫
          coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
        g.centerComponent
      rw [coprod.inr_desc]
    exact props g.centerComponent (coprod.inr : Zc ⟶ (X ⨿ Bl) ⨿ Zc) hincl
      (over_inr (P := X ⨿ Bl) (Q := Zc))
  | Xt =>
    dsimp only [seidelMasterComponent]
    have hincl : (coprod.inr ≫ coprod.inl : Bl ⟶ (X ⨿ Bl) ⨿ Zc) ≫ components =
        g.special := by
      change (coprod.inr ≫ coprod.inl) ≫
          coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
        g.special
      rw [Category.assoc, coprod.inl_desc, coprod.inr_desc]
    have himm : IsClosedImmersion
        (coprod.inr ≫ coprod.inl : Bl ⟶ (X ⨿ Bl) ⨿ Zc).left := by
      have : IsClosedImmersion (coprod.inr : Bl ⟶ X ⨿ Bl).left := over_inr
      have : IsClosedImmersion (coprod.inl : (X ⨿ Bl) ⟶ (X ⨿ Bl) ⨿ Zc).left := over_inl
      rw [Over.comp_left]
      exact IsClosedImmersion.comp (coprod.inr : Bl ⟶ X ⨿ Bl).left
        (coprod.inl : (X ⨿ Bl) ⟶ (X ⨿ Bl) ⨿ Zc).left
    exact props g.special (coprod.inr ≫ coprod.inl) hincl himm

end HodgeAtoms
