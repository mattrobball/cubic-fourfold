module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.locally_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_cover
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.whiskerLeft_open_immersion

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Changing the first factor along a morphism and the second along another gives a Cartesian square. -/
theorem isPullback_whisker_exchange {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B X Y : C} (σ : A ⟶ B) (g : X ⟶ Y) :
    IsPullback (σ ▷ X) (A ◁ g) (B ◁ g) (σ ▷ Y) := by
  refine IsPullback.of_bot ?_ (whisker_exchange σ g).symm (isPullback_whiskerRight_fst σ Y)
  rw [whiskerLeft_fst, whiskerLeft_fst]
  exact isPullback_whiskerRight_fst σ X

/-- The morphism of finite models of an equivariant morphism which is étale locally a product is étale
locally a product. -/
@[blueprint "HodgeAtoms.StandardBorelStage.isEtaleLocallyProduct"]
theorem StandardBorelStage.isEtaleLocallyProduct {s : ℕ} {b : StandardBorelBase s}
    {W W' : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ModObj (T₁).X W'.over] [MulAction ℂˣ (ComplexPoint W'.over)]
    (V : StandardBorelStage b W) (V' : StandardBorelStage b W') (g : W.over ⟶ W'.over)
    (hg : IsEtaleLocallyProduct g.left W'.structureMap) (G : V.variety.over ⟶ V'.variety.over)
    (hG : ∀ w, V.fibre w ≫ G = g ≫ V'.fibre w) (hb : G.left ≫ V'.bundle.hom = V.bundle.hom) :
    IsEtaleLocallyProduct G.left V'.variety.structureMap := by
  let E := (standardBorelPair s).torsorObject.E
  let π := (standardBorelPair s).torsorObject.π
  obtain ⟨hπs, hπj⟩ := StandardBorelStage.torsor_smooth_surjective s
  obtain ⟨U₀, e, σ₀, he, hes, hσ⟩ := exists_surjective_etale_section π.left
  let U : Over (Spec (CommRingCat.of ℂ)) := Over.mk (e ≫ (standardBorelPair s).quotient.hom)
  let σ : U ⟶ E := Over.homMk σ₀ (by
    change σ₀ ≫ E.hom = e ≫ (standardBorelPair s).quotient.hom
    rw [← hσ, Category.assoc, Over.w π])
  let cV : E ⊗ W.over ⟶ V.variety.over := V.cover
  let cV' : E ⊗ W'.over ⟶ V'.variety.over := V'.cover
  let c : U ⊗ W'.over ⟶ V'.variety.over := σ ▷ W'.over ≫ cV'
  have h1 := ((isPullback_whiskerRight_fst σ W'.over).paste_horiz V'.cover_isPullback).map
    (Over.forget _)
  have hbase : (σ ≫ π).left = e := hσ
  have hce : Etale c.left := MorphismProperty.of_isPullback (P := @Etale) h1.flip
    (show Etale (σ ≫ π).left by rw [hbase]; exact he)
  have hcs : Surjective c.left := MorphismProperty.of_isPullback (P := @Surjective) h1.flip
    (show Surjective (σ ≫ π).left by rw [hbase]; exact hes)
  have h2 : IsPullback (σ ▷ W.over ≫ cV) (U ◁ g) G c :=
    (isPullback_whisker_exchange σ g).paste_horiz (V.map_isPullback V' g G hG hb)
  have h3 : IsPullback (snd U W.over) (U ◁ g) g (snd U W'.over) :=
    (isPullback_whiskerLeft_snd U g).flip
  have h4 := hg.baseChange (h3.map (Over.forget _))
  have hw : (snd U W'.over).left ≫ W'.structureMap = c.left ≫ V'.variety.structureMap :=
    (Over.w (snd U W'.over)).trans (Over.w c).symm
  refine IsEtaleLocallyProduct.of_cover (c := c.left) (h2.map (Over.forget _)) ?_
  rw [← hw]
  exact h4

end HodgeAtoms
