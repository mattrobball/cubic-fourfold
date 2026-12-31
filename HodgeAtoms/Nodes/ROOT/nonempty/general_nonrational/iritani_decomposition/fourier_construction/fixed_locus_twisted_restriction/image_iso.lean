module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.image_connected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_open
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- Test equality with the closed image of a connected stack by the
conormal of the induced closed immersion into the image scheme. -/
theorem bigJFixed_image_iso {G : StackInGroupoids.{0}} {Y F : Scheme.{0}}
    [IsLocallyNoetherian Y] [Nonempty F] [ConnectedSpace (StackPoints G)]
    (f : StackInGroupoids.Hom G (schemeStack Y)) (hf : Stack.IsClosedImmersion f)
    (i : F ⟶ Y) [IsClosedImmersion i]
    (w : G.toSchPseudofunctor.obj ⟨op F⟩)
    (hw : ((f.app ⟨op F⟩).toFunctor.obj w).down.as = i)
    (hz : ∀ (Z : Scheme.{0}) (j : Z ⟶ Y) [IsClosedImmersion j]
      (k : F ⟶ Z) [IsClosedImmersion k], k ≫ j = i →
      (∃ v, ((f.app ⟨op Z⟩).toFunctor.obj v).down.as = j) → Limits.IsZero k.conormal.obj) :
    ∀ (U : Scheme.{0}) (a : U ⟶ Y),
      (∃ v, ((f.app ⟨op U⟩).toFunctor.obj v).down.as = a) ↔ ∃ b : U ⟶ F, b ≫ i = a := by
  obtain ⟨Z,j,hj,h⟩ := bigJFixed_closed_model f hf
  have : ConnectedSpace Z := bigJFixed_image_connected f hf j h
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian j
  obtain ⟨k,hk⟩ := (h F i).mp ⟨w,hw⟩
  have : IsClosedImmersion (k ≫ j) := hk.symm ▸ (inferInstance : IsClosedImmersion i)
  have : IsClosedImmersion k := IsClosedImmersion.of_comp k j
  have : IsOpenImmersion k := bigJFixed_conormal_open k
    (hz Z j k hk ((h Z j).mpr ⟨𝟙 _,Category.id_comp _⟩))
  have hcl : IsClopen (Set.range k) :=
    ⟨k.isClosedEmbedding.isClosed_range,k.isOpenEmbedding.isOpen_range⟩
  have : IsIso k := (isIso_iff_isOpenImmersion_and_surjective k).mpr
    ⟨inferInstance,⟨Set.range_eq_univ.mp (hcl.eq_univ (Set.range_nonempty _))⟩⟩
  intro U a
  rw [h]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b ≫ inv k, by rw [← hk, Category.assoc, IsIso.inv_hom_id_assoc]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b ≫ k, by rw [Category.assoc, hk]⟩

end HodgeAtoms
