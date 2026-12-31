module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
import StacksFrontier.CategoryTheory.Monoidal.Rigid
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
theorem pullback_proj_zero_of_eval_zero {Z P Y : Scheme.{0}} (p : P ⟶ Z) (g : Y ⟶ P)
    (C : FiniteLocallyFreeSheaf Z) {L : P.Modules}
    (b : L ⟶ (pback p).obj ((ihom C.obj).obj (𝟙_ Z.Modules)))
    (h : (pback g).map (((pback p).obj C.obj ◁ b) ≫
        inv (Functor.OplaxMonoidal.δ (pback p) C.obj ((ihom C.obj).obj (𝟙_ Z.Modules))) ≫
        (pback p).map ((ihom.ev C.obj).app (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso p).hom) = 0) :
    (pback g).map b = 0 := by
  have detect : ∀ (A D B : Y.Modules) [ExactPairing D A] (f : B ⟶ D),
      A ◁ f ≫ ε_ D A = 0 → f = 0 := by
    intro A D B ep f hf
    have hz := congrArg (fun t : 𝟙_ Y.Modules ⊗ D ⟶ D ⊗ 𝟙_ Y.Modules => (𝟙_ Y.Modules ◁ f) ≫ t) (ExactPairing.evaluation_coevaluation D A)
    rw [leftUnitor_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hf,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at hz
    apply (cancel_epi (λ_ B).hom).mp
    apply (cancel_mono (ρ_ D).inv).mp
    rw [Category.assoc, ← hz, comp_zero, zero_comp]
  let D := (ihom C.obj).obj (𝟙_ Z.Modules)
  let : ExactPairing D C.obj := TauCeti.exactPairingOfIsIsoDualTensorIhom
  let := Stacks.CategoryTheory.ExactPairing.map (pback p) D C.obj
  let := Stacks.CategoryTheory.ExactPairing.map (pback g) ((pback p).obj D) ((pback p).obj C.obj)
  apply detect ((pback g).obj ((pback p).obj C.obj)) ((pback g).obj ((pback p).obj D))
  rw [Stacks.CategoryTheory.ExactPairing.map_evaluation,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc,
    Stacks.CategoryTheory.ExactPairing.map_evaluation,
    TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation]
  rw [Functor.Monoidal.inv_δ] at h
  simp only [← Category.assoc, Functor.map_comp] at h
  have hz := (cancel_mono ((pback g).map (pullbackObjUnitIso p).hom)).mp (h.trans zero_comp.symm)
  dsimp only [D]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hz, zero_comp, comp_zero]

end HodgeAtoms
