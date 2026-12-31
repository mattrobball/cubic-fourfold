module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.degree_substack_map_refinement_spreadout
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.degree_substack_curve_family_spreadout

/-! # Finite-presentation descent of the diagram of a genus-zero marked map -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Finite-presentation descent of the underlying marked-map diagram over an arbitrary affine
scheme `Spec A` over `Spec R`: it descends to `Spec A₀` for a finitely generated `R`-subalgebra
`A₀` of `A`. The descended diagram is not required to satisfy the object conditions of the
marked-map groupoid over `Spec A₀`. -/
@[blueprint "def.stack_layer.users.degree_substack.finite_presentation_data_spreadout"]
theorem finite_presentation_data_spreadout
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (ξ : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R A))) n) :
    ∃ A₀ : Subalgebra R A,
      ∃ hA₀ : A₀.FG,
        ∃ C₀ : Scheme.{u},
          ∃ π₀ : C₀ ⟶ Spec (.of A₀),
            ∃ hproper : IsProper π₀,
              ∃ hflat : Flat π₀,
                ∃ hlfp : LocallyOfFinitePresentation π₀,
                  ∃ hqc : QuasiCompact π₀,
                    ∃ hqs : QuasiSeparated π₀,
                      ∃ x₀ : Fin n → (Spec (.of A₀) ⟶ C₀),
                        ∃ hsection : ∀ i, x₀ i ≫ π₀ = 𝟙 _,
                          ∃ f₀ : C₀ ⟶ Y,
                            ∃ hmapR : f₀ ≫ sY = π₀ ≫
                              Spec.map (CommRingCat.ofHom (algebraMap R A₀)),
                              ∃ φ₀ : Spec (.of A) ⟶ Spec (.of A₀),
                                ∃ hφcanonical : φ₀ =
                                  Spec.map (CommRingCat.ofHom A₀.val.toRingHom),
                                  ∃ hφR : φ₀ ≫
                                    Spec.map (CommRingCat.ofHom (algebraMap R A₀)) =
                                      Spec.map (CommRingCat.ofHom (algebraMap R A)),
                                    ∃ e : pullback π₀ φ₀ ≅ ξ.of.obj.curve.total,
                                      ∃ hebase :
                                        e.hom ≫ ξ.of.obj.curve.toBase = pullback.snd π₀ φ₀,
                                        ∃ xU : Fin n → (Spec (.of A) ⟶ pullback π₀ φ₀),
                                          ∃ hxUfst : ∀ i,
                                            xU i ≫ pullback.fst π₀ φ₀ = φ₀ ≫ x₀ i,
                                            ∃ hxUsnd : ∀ i,
                                              xU i ≫ pullback.snd π₀ φ₀ = 𝟙 _,
                                              ∃ hex : ∀ i, xU i ≫ e.hom = ξ.of.obj.curve.marking i,
                                                e.hom ≫ (ξ.of.obj.map ≫ pullback.fst _ _) =
                                                  pullback.fst π₀ φ₀ ≫ f₀ := by
  obtain ⟨A₀, hA₀, C₀, π₀, hproper₀, hflat₀, hlfp₀, hqc₀, hqs₀,
      x₀, hsection₀, φ₀, hφcanonical₀, hφR₀, e₀, hebase₀, xU₀, hxUfst₀,
      hxUsnd₀, hex₀⟩ :=
    degree_substack_curve_family_spreadout R A ξ.of.obj.curve.total
      ξ.of.obj.curve.toBase inferInstance inferInstance inferInstance inferInstance
      inferInstance n ξ.of.obj.curve.marking ξ.of.obj.curve.marking_comp_toBase
  obtain ⟨A₁, hA₁, hA₀₁, hproper₁, hflat₁, hlfp₁, hqc₁, hqs₁,
      hsection₁, f₁, hmapR₁, φ₁, hφcanonical₁, hφR₁, e₁, _hecompat₁, hebase₁, xU₁,
      hxUfst₁, hxUsnd₁, hex₁⟩ :=
    degree_substack_map_refinement_spreadout R Y sY n A ξ A₀ hA₀ C₀ π₀
      hproper₀ hflat₀ hlfp₀ hqc₀ hqs₀ x₀ hsection₀ φ₀ hφcanonical₀ hφR₀
      e₀ hebase₀ xU₀ hxUfst₀ hxUsnd₀ hex₀
  let φ₀₁ : Spec (.of A₁) ⟶ Spec (.of A₀) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)
  let C₁ : Scheme.{u} := pullback π₀ φ₀₁
  let π₁ : C₁ ⟶ Spec (.of A₁) := pullback.snd π₀ φ₀₁
  let x₁ : Fin n → (Spec (.of A₁) ⟶ C₁) := fun i =>
    pullbackSection π₀ φ₀₁ (φ₀₁ ≫ x₀ i) (by
      rw [Category.assoc, hsection₀ i]
      simp)
  exact ⟨A₁, hA₁, C₁, π₁, hproper₁, hflat₁, hlfp₁, hqc₁, hqs₁,
    x₁, hsection₁, f₁, hmapR₁, φ₁, hφcanonical₁, hφR₁, e₁, hebase₁,
    xU₁, hxUfst₁, hxUsnd₁, hex₁⟩

end HodgeAtoms.Stack
