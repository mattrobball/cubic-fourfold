module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Hironaka.Scheme.ProjectiveBundle.Defs
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- If `f = c ≫ p` is Grothendieck projective and `p : Y ⟶ S` is separated, then `c` is
Grothendieck projective: the projective bundle of the pushforward witnessing `f` pulled back
to `Y` via `projective_bundle_base_change` receives `X` through the graph of `(i, c)`, and the
graph is a closed immersion (a section of a separated morphism followed by the base change of
the closed immersion `i`). -/
theorem isGrothendieckProjective_of_isGrothendieckProjective_comp_of_isSeparated
    {X Y S : Scheme.{u}} (p : Y ⟶ S) [IsSeparated p] (c : X ⟶ Y)
    (hc : IsGrothendieckProjective (c ≫ p)) : IsGrothendieckProjective c := by
  obtain ⟨E', hE'qc, hE'ft, i, hi_closed, hi⟩ := hc.exists_isClosedImmersion
  let E : Y.Modules := (Scheme.Modules.pullback p).obj E'
  have : E.IsQuasicoherent := inferInstance
  have : SheafOfModules.IsFiniteType.{u} E := inferInstance
  obtain ⟨hG, e, he⟩ := projective_bundle_base_change p E' E (Iso.refl _)
  letI : E.IsQuasicoherent := hG
  -- The morphism `X ⟶ pullback E'.projectiveBundleπ p` lifting `(i, c)`.
  let m : X ⟶ pullback E'.projectiveBundleπ p :=
    pullback.lift i c (by rw [hi])
  have hm₁ : m ≫ pullback.fst _ _ = i := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ _ = c := pullback.lift_snd _ _ _
  -- Factor `m` as a section of a separated morphism followed by the base change of `i`.
  let Q : Scheme.{u} := pullback i (pullback.fst E'.projectiveBundleπ p)
  have hmq : (𝟙 X) ≫ i = m ≫ pullback.fst E'.projectiveBundleπ p := by
    rw [Category.id_comp, hm₁]
  let q : X ⟶ Q := pullback.lift (𝟙 X) m hmq
  have hq1 : q ≫ pullback.fst i (pullback.fst E'.projectiveBundleπ p) = 𝟙 X :=
    pullback.lift_fst _ _ _
  have hq2 : q ≫ pullback.snd i (pullback.fst E'.projectiveBundleπ p) = m :=
    pullback.lift_snd _ _ _
  have hqI : IsClosedImmersion q := Scheme.Hom.isClosedImmersion_of_comp_eq_id q hq1
  have hbI : IsClosedImmersion (pullback.snd i (pullback.fst E'.projectiveBundleπ p)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback i _) hi_closed
  have hmI : IsClosedImmersion m := by
    rw [← hq2]
    infer_instance
  -- Descend to the pulled-back projective bundle.
  let j : X ⟶ E.projectiveBundle := m ≫ e.inv
  have hj : j ≫ E.projectiveBundleπ = c := by
    have he' : e.inv ≫ E.projectiveBundleπ = pullback.snd E'.projectiveBundleπ p := by
      rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [show j = m ≫ e.inv from rfl, Category.assoc, he', hm₂]
  have hjI : IsClosedImmersion j := by
    have : IsClosedImmersion e.inv := inferInstance
    dsimp only [j]
    infer_instance
  exact ⟨⟨E, hG, inferInstance, j, hjI, hj⟩⟩

end HodgeAtoms
