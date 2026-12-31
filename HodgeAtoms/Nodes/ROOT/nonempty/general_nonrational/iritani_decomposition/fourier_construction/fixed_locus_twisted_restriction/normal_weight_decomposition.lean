module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The bundles `V α`, `α ∈ W`, are the weight summands of the normal bundle of a fixed component
`i : F ⟶ Y`, with the linearization induced by the action on `Y`, and no other integer is a weight
of the normal bundle. Weights are those of the action on normal vectors: a section on which the
torus acts with weight `α` is an eigensection of the coaction with character `-α`. -/
@[blueprint "is_normal_weight_decomposition"]
def IsNormalWeightDecomposition (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (i : F.over ⟶ Y.over) (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf F.scheme) : Prop :=
  letI : ModObj (T).X (Over.mk F.over.hom) := ModObj.trivialAction (T).X (Over.mk F.over.hom)
  letI : ModObj (T).X (Over.mk Y.over.hom) := inferInstanceAs (ModObj (T).X Y.over)
  letI : Flat (T).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  letI : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
  let i' : Over.mk F.over.hom ⟶ Over.mk Y.over.hom := i
  ∃ (_ : IsClosedImmersion i'.left) (_ : IsModHom (T).X i')
    (hC : Scheme.Modules.isFiniteLocallyFree F.over.left (Scheme.Hom.conormal i'.left).obj),
    let D := CharacterWeightDecomposition.ofLinearization F.over.hom
      (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i'.left).obj, hC⟩).obj
      (equivariantNormalLinearization (G := (T).X) i' hC) rfl
    let N (b : ℤ) : F.over.left.Modules := (D.summand (-b)).toSheafOfModules
    (∀ b ∉ W, IsZero (N b)) ∧ ∀ α : W, Nonempty ((V α).obj ≅ N α)

end HodgeAtoms
