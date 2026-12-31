module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.incidence_patch_cover
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))


/-- A degree-one family of genus-zero two-pointed stable maps over a scheme `T` over `ℂ`,
in the form needed for the normal form: a proper flat finitely presented family of curves
`π : C ⟶ T` with a map `f : C ⟶ P^5`, two sections `σ₀`, `σ₁`, and an evaluation morphism
into the complement of the diagonal. The hypothesis `hfib` says that the fibre of `f` at
every field point is a line with the right twisting sheaf. -/
structure GoodLineFamily (T : Scheme.{0}) (s : T ⟶ Spec (CommRingCat.of ℂ)) where
  C : Scheme.{0}
  π : C ⟶ T
  proper : IsProper π
  flat : Flat π
  lfp : LocallyOfFinitePresentation π
  f : C ⟶ P5
  hf : f ≫ incidenceToBaseP5 = π ≫ s
  hfib : ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ T),
    ∃ e : pullback π t ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
      e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
        pullback.snd π t ∧
      Nonempty
        ((Scheme.Modules.pullback
            (e.inv ≫ pullback.fst π t ≫ f ≫
              (standardProjectiveComparison 5).inv)).obj
          (standardProjectiveO1 5).2.obj ≅
          Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)
  σ₀ : T ⟶ C
  σ₁ : T ⟶ C
  h₀ : σ₀ ≫ π = 𝟙 T
  h₁ : σ₁ ≫ π = 𝟙 T
  w : T ⟶ Inc
  hw₀ : w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 = σ₀ ≫ f
  hw₁ : w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 = σ₁ ≫ f

/-- The base change of a good line family along `a : T' ⟶ T`. -/
noncomputable def GoodLineFamily.baseChange {T T' : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of ℂ)}
    (G : GoodLineFamily T s) (a : T' ⟶ T) : GoodLineFamily T' (a ≫ s) where
  C := pullback G.π a
  π := pullback.snd G.π a
  proper := by have := G.proper; infer_instance
  flat := by have := G.flat; infer_instance
  lfp := by have := G.lfp; infer_instance
  f := pullback.fst G.π a ≫ G.f
  hf := by
    rw [Category.assoc, G.hf, ← Category.assoc, pullback.condition, Category.assoc]
  hfib := by
    intro K hK t'
    obtain ⟨e₀, he₀, htw₀⟩ := G.hfib K (t' ≫ a)
    let e := pullbackLeftPullbackSndIso G.π a t' ≪≫ e₀
    refine ⟨e, ?_, ?_⟩
    · rw [show e = pullbackLeftPullbackSndIso G.π a t' ≪≫ e₀ from rfl,
        Iso.trans_hom, Category.assoc, he₀, pullbackLeftPullbackSndIso_hom_snd]
    · obtain ⟨eTw⟩ := htw₀
      have h1 : e.inv ≫ pullback.fst (pullback.snd G.π a) t' ≫ pullback.fst G.π a =
          e₀.inv ≫ pullback.fst G.π (t' ≫ a) := by
        calc e.inv ≫ pullback.fst (pullback.snd G.π a) t' ≫ pullback.fst G.π a
            = e₀.inv ≫ (pullbackLeftPullbackSndIso G.π a t').inv ≫
                pullback.fst (pullback.snd G.π a) t' ≫ pullback.fst G.π a := by
              rw [show e.inv = e₀.inv ≫ (pullbackLeftPullbackSndIso G.π a t').inv from
                Iso.trans_inv _ _]
              simp only [Category.assoc]
          _ = e₀.inv ≫ pullback.fst G.π (t' ≫ a) := by
              rw [pullbackLeftPullbackSndIso_inv_fst]
      have e2 : e.inv ≫ pullback.fst (pullback.snd G.π a) t' ≫
            (pullback.fst G.π a ≫ G.f) ≫ (standardProjectiveComparison 5).inv =
          (e.inv ≫ pullback.fst (pullback.snd G.π a) t' ≫ pullback.fst G.π a) ≫ G.f ≫
            (standardProjectiveComparison 5).inv := by
        simp only [Category.assoc]
      have h2 : e.inv ≫ pullback.fst (pullback.snd G.π a) t' ≫
            (pullback.fst G.π a ≫ G.f) ≫ (standardProjectiveComparison 5).inv =
          e₀.inv ≫ pullback.fst G.π (t' ≫ a) ≫ G.f ≫
            (standardProjectiveComparison 5).inv := by
        rw [e2, h1]
        simp only [Category.assoc]
      exact ⟨h2 ▸ eTw⟩
  σ₀ := pullback.lift (a ≫ G.σ₀) (𝟙 T') (by
    rw [Category.assoc, G.h₀, Category.comp_id, Category.id_comp])
  σ₁ := pullback.lift (a ≫ G.σ₁) (𝟙 T') (by
    rw [Category.assoc, G.h₁, Category.comp_id, Category.id_comp])
  h₀ := pullback.lift_snd _ _ _
  h₁ := pullback.lift_snd _ _ _
  w := a ≫ G.w
  hw₀ := by
    have h : (a ≫ G.w) ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
        a ≫ (G.w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5) := Category.assoc _ _ _
    rw [h, G.hw₀, ← Category.assoc (pullback.lift _ _ _) (pullback.fst G.π a) G.f,
      pullback.lift_fst, Category.assoc]
  hw₁ := by
    have h : (a ≫ G.w) ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
        a ≫ (G.w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5) := Category.assoc _ _ _
    rw [h, G.hw₁, ← Category.assoc (pullback.lift _ _ _) (pullback.fst G.π a) G.f,
      pullback.lift_fst, Category.assoc]

end HodgeAtoms
