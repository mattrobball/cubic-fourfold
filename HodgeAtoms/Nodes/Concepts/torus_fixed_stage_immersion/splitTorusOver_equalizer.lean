module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HodgeAtoms

/-- Sections with open and closed equalizer over a split torus agree if they agree at the unit. -/
theorem splitTorusOver_equalizer {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (U : Over S)
    (F : Scheme.{u}ᵒᵖ ⥤ Type v) (s t : F.obj (op (pullback T.X.hom U.hom)))
    {E : Scheme.{u}} (e : E ⟶ pullback T.X.hom U.hom)
    [IsOpenImmersion e] [IsClosedImmersion e]
    (he : ∀ (V : Scheme.{u}) (a : V ⟶ pullback T.X.hom U.hom),
      F.map a.op s = F.map a.op t ↔ ∃ b : V ⟶ E, b ≫ e = a)
    (hunit :
      let η : U.left ⟶ pullback T.X.hom U.hom :=
        pullback.lift (U.hom ≫ (MonObj.one (X := T.X)).left) (𝟙 U.left)
          (by simp [Category.assoc, Over.w])
      F.map η.op s = F.map η.op t) :
    s = t := by
  obtain ⟨b, hb⟩ := (he U.left _).mp hunit
  have hr := splitTorusOver_clopen_of_unit hT U e.opensRange
    (IsClosedImmersion.isClosedEmbedding e).isClosed_range (by
      rintro _ ⟨x, rfl⟩
      exact ⟨b x, by rw [← Scheme.Hom.comp_apply, hb]⟩)
  have : IsIso e := isIso_of_isOpenImmersion_of_opensRange_eq_top e (SetLike.coe_injective hr)
  simpa using (he _ (𝟙 _)).mpr ⟨inv e, IsIso.inv_hom_id e⟩

end HodgeAtoms
